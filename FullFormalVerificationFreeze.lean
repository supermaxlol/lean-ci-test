/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CertifiedAlgorithms

/-!
# Full formal verification freeze (Stage 1364)

Milestone 10, architecture and release. The closure map records
this target as partial: `verify_release` and `check_build_log`
exist as scripts, the verification manifest stops at Stage 1146,
and the gap is a green full build plus a harvest of audit logs at
the freeze head. This stage does not perform that build and does
not claim it. It formalises, inside Lean, exactly what a freeze
would have to establish, so that the eventual freeze is checked
against stated criteria rather than asserted: the manifest must
cover the frontier exactly (no missing stage, no orphan entry),
the build and the manifest must be at the same head, the build
must report no errors and no `sorry`, every declared endpoint
must appear in the harvested audit log and nothing else may, every
axiom used must be one of the three standard axioms, and the
toolchain must be the pinned one.

These criteria mirror the two retained-evidence scripts.
`verify_release.py` checks hash bindings between sources and
audit logs, rejects `sorry`/`admit`/`axiom`/`native_decide` in
sources and errors, warnings and `sorryAx` in logs, requires the
printed declaration list, the manifest list and the log list to
coincide in order, requires every axiom set to lie inside
`{propext, Classical.choice, Quot.sound}`, checks import closure
against the manifest, and pins dependency revisions and the
toolchain string. `check_build_log.py` checks a fresh build log
against the manifest: no `sorryAx`, no error lines, a successful
completion line, and every audited declaration present with a
standard axiom set. The manifest itself
(`evidence/verification-manifest.json`) records
`latest_stage = 1146`, 988 modules and 7101 audited endpoints;
those are documentation facts supplied to this stage, not
theorems proved here, and the frontier has since moved past
1146, which is precisely why no freeze is claimed.

**Results.**

* `FreezeEvidence` / `FreezeReady`: the evidence record (frontier,
  manifest, declared and printed declaration sets, axioms used,
  build and manifest heads, error and `sorry` counts, toolchain
  strings) and the nine-leg freeze predicate over it, each field
  on its own line with its own type.
* `freeze_ready_iff`: freeze readiness is exactly the conjunction
  of its nine legs, so no leg can be silently dropped or added.
* Necessity of every leg, as NEGATIVE results: a stale manifest
  missing a frontier stage cannot freeze
  (`stale_manifest_not_freeze`), an orphan manifest entry cannot
  freeze (`orphan_manifest_not_freeze`), a head mismatch cannot
  freeze (`head_mismatch_not_freeze`), a positive error count or
  `sorry` count cannot freeze (`errors_not_freeze`,
  `sorry_not_freeze`), a missing or extra audited declaration
  cannot freeze (`missing_audit_not_freeze`,
  `extra_audit_not_freeze`), a non-standard axiom cannot freeze
  (`nonstandard_axiom_not_freeze`, with `sorryAx` as the concrete
  case `sorry_axiom_not_freeze`), and an unpinned toolchain cannot
  freeze (`toolchain_not_freeze`).
* `missingStages` and its cardinality: the missing set is the
  frontier minus the manifest; under coverage its card is the
  difference of the cards (`missing_card`), it is empty exactly
  under coverage (`missing_empty_iff`), and a proper sub-manifest
  leaves a positive missing count (`missing_pos_of_proper`).
* The concrete stale state: `staleEvidence` with manifest
  `Icc 0 1146` against frontier `Icc 0 1290` is not freeze-ready
  (`stale_evidence_not_freeze`) and leaves exactly 144 missing
  stages (`stale_missing_card`). This is the supplied manifest
  position stated as arithmetic, not a build result.
* Freeze dynamics: adding a new stage to the frontier alone
  breaks a freeze (`extend_frontier_breaks_freeze`, NEGATIVE);
  adding it to frontier and manifest together preserves one
  (`extend_both_preserves_freeze`). A freeze is therefore a
  property of a head, not of a programme: evidence gathered at
  one head does not transfer to a different head
  (`freeze_not_transferable`, NEGATIVE).
* Audit harvest: `AuditLeg` packages the declaration-set and
  axiom legs; freeze implies it (`freeze_audit_leg`), it is
  equivalent to printed-equals-declared plus standard axioms
  (`audit_leg_iff`), and enlarging the printed set preserves
  completeness but destroys exactness when the new entry was not
  declared (`extra_print_breaks_exactness`, NEGATIVE).
* `standardAxioms` with its membership characterisation
  (`mem_standardAxioms_iff`): exactly `propext`,
  `Classical.choice` and `Quot.sound`; `sorryAx` is not among
  them (`sorry_axiom_not_standard`).
* `exemplar_width`: one landed audited declaration at numbers,
  Stage 1090 `CertifiedAlgorithms.bisection_width` giving width
  `8 / 2 ^ 3 = 1`, as the kind of endpoint a harvest records.
* `freeze_witness` (non-vacuity): a concrete evidence record at
  small numbers discharging all nine legs, alongside the stale
  record failing coverage at the supplied numbers, so the
  predicate is neither vacuous nor automatically satisfied.

**Built on.** Stage 1090 (`CertifiedAlgorithms.width`,
`CertifiedAlgorithms.bisection_width`, cited at numbers, not
re-derived); the retained-evidence scripts
`scripts/verify_release.py` and `scripts/check_build_log.py` and
the manifest `evidence/verification-manifest.json`
(`latest_stage = 1146`, 988 modules, 7101 audited endpoints) as
supplied documentation state. Stages 1362 and 1363 (canonical
architecture, global assumption audit) are prose neighbours only;
nothing from an unintegrated draft is imported.

**Status: PARTIAL.** The freeze criteria, the necessity of each
leg, the missing-stage arithmetic, the freeze dynamics and the
audit-harvest equivalence are proved. The freeze itself is not
achieved and not claimed: the manifest stops at 1146 while the
frontier is beyond it, no green full build at a freeze head is
in hand, and no harvest at such a head has been performed. The
gap is a compiler run and a manifest regeneration, not further
theorem-proving about the criteria.

**Not claimed.** That any build is green; that the manifest
covers the current frontier; that 988 modules or 7101 endpoints
describe the present library (they describe the retained
manifest); that hash binding, import closure or dependency
pinning — checked by the scripts, outside Lean — follow from
anything here; that satisfying `FreezeReady` for a record proves
the record faithfully describes a real build. The record is
supplied; the criteria over it are derived.
-/

namespace FullFormalVerificationFreeze

/-- The three standard axioms a harvested declaration may depend
on, matching the whitelist in both retained-evidence scripts. -/
def standardAxioms : Finset String :=
  {"propext", "Classical.choice", "Quot.sound"}

#print axioms FullFormalVerificationFreeze.standardAxioms

/-- Membership in the standard axiom set is exactly being one of
the three named axioms. -/
theorem mem_standardAxioms_iff (a : String) :
    (a ∈ standardAxioms ↔
      (a = "propext" ∨ a = "Classical.choice" ∨
        a = "Quot.sound")) := by
  simp [standardAxioms]

#print axioms FullFormalVerificationFreeze.mem_standardAxioms_iff

/-- `sorryAx` is not a standard axiom: a declaration depending on
it can never pass the harvest whitelist. -/
theorem sorry_axiom_not_standard : "sorryAx" ∉ standardAxioms := by
  decide

#print axioms FullFormalVerificationFreeze.sorry_axiom_not_standard

/-- The evidence record a freeze is judged on. Stage and
declaration sets are finite sets of natural-number identifiers;
heads are revision counters; counts and toolchain strings are
as reported by the build and the manifest. Every field is
supplied data; nothing in the record is derived. Each field on
its own line with its own type. -/
structure FreezeEvidence where
  frontier : Finset ℕ
  manifest : Finset ℕ
  declared : Finset ℕ
  printed : Finset ℕ
  axiomsUsed : Finset String
  buildHead : ℕ
  manifestHead : ℕ
  errorCount : ℕ
  sorryCount : ℕ
  toolchain : String
  pinnedToolchain : String

#print axioms FullFormalVerificationFreeze.FreezeEvidence

/-- Freeze readiness: the nine legs a full formal verification
freeze must establish over an evidence record. Coverage and
exactness of the manifest against the frontier, identity of
build and manifest heads, zero errors, zero `sorry`, audit
completeness and exactness of the harvested declaration list,
standard axioms only, and the pinned toolchain. Each field on
its own line with its own type. -/
structure FreezeReady (e : FreezeEvidence) : Prop where
  manifest_covers : e.frontier ⊆ e.manifest
  manifest_exact : e.manifest ⊆ e.frontier
  same_head : e.buildHead = e.manifestHead
  no_errors : e.errorCount = 0
  no_sorry : e.sorryCount = 0
  audit_complete : e.declared ⊆ e.printed
  audit_exact : e.printed ⊆ e.declared
  axioms_standard : e.axiomsUsed ⊆ standardAxioms
  toolchain_pinned : e.toolchain = e.pinnedToolchain

#print axioms FullFormalVerificationFreeze.FreezeReady

/-- **Freeze readiness is exactly its legs.** The predicate is
the conjunction of the nine stated conditions (coverage and
exactness counted separately), so a freeze claim can neither
drop a leg nor smuggle in an extra requirement. -/
theorem freeze_ready_iff (e : FreezeEvidence) :
    (FreezeReady e ↔
      (e.frontier ⊆ e.manifest ∧ e.manifest ⊆ e.frontier ∧
        e.buildHead = e.manifestHead ∧ e.errorCount = 0 ∧
        e.sorryCount = 0 ∧ e.declared ⊆ e.printed ∧
        e.printed ⊆ e.declared ∧
        e.axiomsUsed ⊆ standardAxioms ∧
        e.toolchain = e.pinnedToolchain)) := by
  constructor
  · intro h
    exact ⟨h.manifest_covers, h.manifest_exact, h.same_head,
      h.no_errors, h.no_sorry, h.audit_complete, h.audit_exact,
      h.axioms_standard, h.toolchain_pinned⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2⟩

#print axioms FullFormalVerificationFreeze.freeze_ready_iff

/-- A freeze-ready manifest equals the frontier: coverage plus
exactness is equality, so the manifest is neither stale nor
padded. -/
theorem freeze_manifest_eq_frontier {e : FreezeEvidence}
    (h : FreezeReady e) : e.manifest = e.frontier :=
  Finset.Subset.antisymm h.manifest_exact h.manifest_covers

#print axioms FullFormalVerificationFreeze.freeze_manifest_eq_frontier

/-- A freeze-ready harvest prints exactly the declared set. -/
theorem freeze_printed_eq_declared {e : FreezeEvidence}
    (h : FreezeReady e) : e.printed = e.declared :=
  Finset.Subset.antisymm h.audit_exact h.audit_complete

#print axioms FullFormalVerificationFreeze.freeze_printed_eq_declared

/-- **NEGATIVE: a stale manifest cannot freeze.** If some
frontier stage is absent from the manifest, no other leg can
compensate: coverage fails and the record is not freeze-ready,
whatever the build reported. -/
theorem stale_manifest_not_freeze {e : FreezeEvidence}
    {s : ℕ} (hs : s ∈ e.frontier) (hm : s ∉ e.manifest) :
    ¬ FreezeReady e := by
  intro h
  exact hm (h.manifest_covers hs)

#print axioms FullFormalVerificationFreeze.stale_manifest_not_freeze

/-- **NEGATIVE: an orphan manifest entry cannot freeze.** A
manifest entry outside the frontier breaks exactness; a padded
manifest is as disqualifying as a stale one. -/
theorem orphan_manifest_not_freeze {e : FreezeEvidence}
    {s : ℕ} (hs : s ∈ e.manifest) (hf : s ∉ e.frontier) :
    ¬ FreezeReady e := by
  intro h
  exact hf (h.manifest_exact hs)

#print axioms FullFormalVerificationFreeze.orphan_manifest_not_freeze

/-- **NEGATIVE: a head mismatch cannot freeze.** Evidence
harvested at one head does not freeze a build at another; the
manifest and the build must be the same revision. -/
theorem head_mismatch_not_freeze {e : FreezeEvidence}
    (h : e.buildHead ≠ e.manifestHead) : ¬ FreezeReady e := by
  intro hf
  exact h hf.same_head

#print axioms FullFormalVerificationFreeze.head_mismatch_not_freeze

/-- **NEGATIVE: build errors cannot freeze.** A positive error
count disqualifies the record outright. -/
theorem errors_not_freeze {e : FreezeEvidence}
    (h : 0 < e.errorCount) : ¬ FreezeReady e := by
  intro hf
  rw [hf.no_errors] at h
  exact lt_irrefl 0 h

#print axioms FullFormalVerificationFreeze.errors_not_freeze

/-- **NEGATIVE: a remaining `sorry` cannot freeze.** A positive
`sorry` count disqualifies the record outright, however clean
the rest of the evidence is. -/
theorem sorry_not_freeze {e : FreezeEvidence}
    (h : 0 < e.sorryCount) : ¬ FreezeReady e := by
  intro hf
  rw [hf.no_sorry] at h
  exact lt_irrefl 0 h

#print axioms FullFormalVerificationFreeze.sorry_not_freeze

/-- **NEGATIVE: a missing audited declaration cannot freeze.**
If a declared endpoint is absent from the harvested log, audit
completeness fails; the harvest must be regenerated, not
waived. -/
theorem missing_audit_not_freeze {e : FreezeEvidence}
    {d : ℕ} (hd : d ∈ e.declared) (hp : d ∉ e.printed) :
    ¬ FreezeReady e := by
  intro h
  exact hp (h.audit_complete hd)

#print axioms FullFormalVerificationFreeze.missing_audit_not_freeze

/-- **NEGATIVE: an extra audited declaration cannot freeze.**
A printed endpoint that was never declared breaks audit
exactness; the log and the manifest must name the same set. -/
theorem extra_audit_not_freeze {e : FreezeEvidence}
    {d : ℕ} (hp : d ∈ e.printed) (hd : d ∉ e.declared) :
    ¬ FreezeReady e := by
  intro h
  exact hd (h.audit_exact hp)

#print axioms FullFormalVerificationFreeze.extra_audit_not_freeze

/-- **NEGATIVE: a non-standard axiom cannot freeze.** Any used
axiom outside the standard three disqualifies the record. -/
theorem nonstandard_axiom_not_freeze {e : FreezeEvidence}
    {a : String} (ha : a ∈ e.axiomsUsed)
    (hs : a ∉ standardAxioms) : ¬ FreezeReady e := by
  intro h
  exact hs (h.axioms_standard ha)

#print axioms FullFormalVerificationFreeze.nonstandard_axiom_not_freeze

/-- **NEGATIVE: `sorryAx` cannot freeze.** The concrete
non-standard axiom a `sorry` leaves behind: its presence among
the used axioms disqualifies the record, matching the
`sorryAx` rejection in `check_build_log.py`. -/
theorem sorry_axiom_not_freeze {e : FreezeEvidence}
    (ha : "sorryAx" ∈ e.axiomsUsed) : ¬ FreezeReady e :=
  nonstandard_axiom_not_freeze ha sorry_axiom_not_standard

#print axioms FullFormalVerificationFreeze.sorry_axiom_not_freeze

/-- **NEGATIVE: an unpinned toolchain cannot freeze.** A build
under any toolchain other than the pinned one is evidence about
a different configuration. -/
theorem toolchain_not_freeze {e : FreezeEvidence}
    (h : e.toolchain ≠ e.pinnedToolchain) : ¬ FreezeReady e := by
  intro hf
  exact h hf.toolchain_pinned

#print axioms FullFormalVerificationFreeze.toolchain_not_freeze

/-- The stages a manifest is missing against a frontier. -/
def missingStages (e : FreezeEvidence) : Finset ℕ :=
  e.frontier \ e.manifest

#print axioms FullFormalVerificationFreeze.missingStages

/-- The missing set is empty exactly under coverage: nothing
missing is the same statement as the manifest covering the
frontier. -/
theorem missing_empty_iff (e : FreezeEvidence) :
    (missingStages e = ∅ ↔ e.frontier ⊆ e.manifest) := by
  simp [missingStages, Finset.sdiff_eq_empty_iff_subset]

#print axioms FullFormalVerificationFreeze.missing_empty_iff

/-- Under coverage of the manifest by the frontier, the missing
count is the difference of the two cards: each missing stage is
counted once and no other stage is. -/
theorem missing_card {e : FreezeEvidence}
    (h : e.manifest ⊆ e.frontier) :
    (missingStages e).card =
      e.frontier.card - e.manifest.card := by
  exact Finset.card_sdiff_of_subset h

#print axioms FullFormalVerificationFreeze.missing_card

/-- A proper sub-manifest leaves a positive missing count: if
the manifest sits strictly inside the frontier, at least one
stage is missing, so staleness is never a rounding matter. -/
theorem missing_pos_of_proper {e : FreezeEvidence}
    (h : e.manifest ⊂ e.frontier) :
    0 < (missingStages e).card := by
  rw [missing_card h.subset]
  have hcard : e.manifest.card < e.frontier.card :=
    Finset.card_lt_card h
  omega

#print axioms FullFormalVerificationFreeze.missing_pos_of_proper

/-- A freeze-ready record has no missing stages. -/
theorem freeze_missing_empty {e : FreezeEvidence}
    (h : FreezeReady e) : missingStages e = ∅ :=
  (missing_empty_iff e).mpr h.manifest_covers

#print axioms FullFormalVerificationFreeze.freeze_missing_empty

/-- A freeze-ready manifest and frontier have the same card:
the harvest counts in a frozen manifest are frontier counts,
not stale ones. -/
theorem freeze_card_eq {e : FreezeEvidence}
    (h : FreezeReady e) :
    e.manifest.card = e.frontier.card := by
  rw [freeze_manifest_eq_frontier h]

#print axioms FullFormalVerificationFreeze.freeze_card_eq

/-- The supplied stale position as a record: manifest through
Stage 1146, frontier through Stage 1290, every other leg
satisfied at small numbers, so that coverage is the sole
failing leg. The numbers 1146 and 1290 are supplied
documentation state (manifest `latest_stage` and the landed
frontier), not a build outcome. -/
def staleEvidence : FreezeEvidence where
  frontier := Finset.Icc 0 1290
  manifest := Finset.Icc 0 1146
  declared := {10, 20}
  printed := {10, 20}
  axiomsUsed := {"propext"}
  buildHead := 1290
  manifestHead := 1290
  errorCount := 0
  sorryCount := 0
  toolchain := "leanprover/lean4:v4.35.0"
  pinnedToolchain := "leanprover/lean4:v4.35.0"

#print axioms FullFormalVerificationFreeze.staleEvidence

/-- **NEGATIVE: the stale record is not freeze-ready.** Stage
1290 is on the frontier and absent from a manifest ending at
1146, so coverage fails and no freeze can be declared over
this record, even with every other leg satisfied. -/
theorem stale_evidence_not_freeze : ¬ FreezeReady staleEvidence := by
  apply stale_manifest_not_freeze (s := 1290)
  · simp [staleEvidence]
  · simp [staleEvidence]

#print axioms FullFormalVerificationFreeze.stale_evidence_not_freeze

/-- The stale record is missing exactly 144 stages: the
arithmetic size of the gap between a manifest at 1146 and a
frontier at 1290. -/
theorem stale_missing_card :
    (missingStages staleEvidence).card = 144 := by
  have hsub : staleEvidence.manifest ⊆ staleEvidence.frontier := by
    simp only [staleEvidence]
    exact Finset.Icc_subset_Icc (le_refl 0) (by norm_num)
  rw [missing_card hsub]
  simp [staleEvidence, Nat.card_Icc]

#print axioms FullFormalVerificationFreeze.stale_missing_card

/-- Every other leg of the stale record holds: the failure is
coverage alone, so regenerating the manifest to the frontier
head is the named repair, not a general rebuild of the
criteria. -/
theorem stale_other_legs :
    staleEvidence.manifest ⊆ staleEvidence.frontier ∧
    staleEvidence.buildHead = staleEvidence.manifestHead ∧
    staleEvidence.errorCount = 0 ∧
    staleEvidence.sorryCount = 0 ∧
    staleEvidence.declared ⊆ staleEvidence.printed ∧
    staleEvidence.printed ⊆ staleEvidence.declared ∧
    staleEvidence.axiomsUsed ⊆ standardAxioms ∧
    staleEvidence.toolchain = staleEvidence.pinnedToolchain := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · simp only [staleEvidence]
    exact Finset.Icc_subset_Icc (le_refl 0) (by norm_num)
  · decide
  · decide
  · decide

#print axioms FullFormalVerificationFreeze.stale_other_legs

/-- Adding a stage to the frontier alone: the programme moves,
the manifest does not. -/
def extendFrontier (e : FreezeEvidence) (s : ℕ) :
    FreezeEvidence where
  frontier := insert s e.frontier
  manifest := e.manifest
  declared := e.declared
  printed := e.printed
  axiomsUsed := e.axiomsUsed
  buildHead := e.buildHead
  manifestHead := e.manifestHead
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  toolchain := e.toolchain
  pinnedToolchain := e.pinnedToolchain

#print axioms FullFormalVerificationFreeze.extendFrontier

/-- Adding a stage to frontier and manifest together: the
programme and its evidence move in step. -/
def extendBoth (e : FreezeEvidence) (s : ℕ) :
    FreezeEvidence where
  frontier := insert s e.frontier
  manifest := insert s e.manifest
  declared := e.declared
  printed := e.printed
  axiomsUsed := e.axiomsUsed
  buildHead := e.buildHead
  manifestHead := e.manifestHead
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  toolchain := e.toolchain
  pinnedToolchain := e.pinnedToolchain

#print axioms FullFormalVerificationFreeze.extendBoth

/-- **NEGATIVE: extending the frontier alone breaks a freeze.**
A new stage not yet in the manifest uncovers the frontier;
yesterday's freeze does not cover today's programme. -/
theorem extend_frontier_breaks_freeze {e : FreezeEvidence}
    {s : ℕ} (hs : s ∉ e.manifest) :
    ¬ FreezeReady (extendFrontier e s) := by
  apply stale_manifest_not_freeze (s := s)
  · simp [extendFrontier]
  · exact hs

#print axioms FullFormalVerificationFreeze.extend_frontier_breaks_freeze

/-- Extending frontier and manifest together preserves a
freeze: the same evidence, carried forward in step, still
satisfies every leg. -/
theorem extend_both_preserves_freeze {e : FreezeEvidence}
    (h : FreezeReady e) (s : ℕ) :
    FreezeReady (extendBoth e s) := by
  refine ⟨?_, ?_, h.same_head, h.no_errors, h.no_sorry,
    h.audit_complete, h.audit_exact, h.axioms_standard,
    h.toolchain_pinned⟩
  · intro x hx
    simp only [extendBoth, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (h.manifest_covers hx)
  · intro x hx
    simp only [extendBoth, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (h.manifest_exact hx)

#print axioms FullFormalVerificationFreeze.extend_both_preserves_freeze

/-- Re-heading a record: the same evidence presented at a
different build head. -/
def rehead (e : FreezeEvidence) (k : ℕ) : FreezeEvidence where
  frontier := e.frontier
  manifest := e.manifest
  declared := e.declared
  printed := e.printed
  axiomsUsed := e.axiomsUsed
  buildHead := k
  manifestHead := e.manifestHead
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  toolchain := e.toolchain
  pinnedToolchain := e.pinnedToolchain

#print axioms FullFormalVerificationFreeze.rehead

/-- **NEGATIVE: a freeze does not transfer across heads.**
Evidence freeze-ready at its own head is not freeze-ready when
presented at any different build head; a freeze must be
re-earned at each head it is claimed for. -/
theorem freeze_not_transferable {e : FreezeEvidence}
    (_h : FreezeReady e) {k : ℕ} (hk : k ≠ e.manifestHead) :
    ¬ FreezeReady (rehead e k) := by
  apply head_mismatch_not_freeze
  exact hk

#print axioms FullFormalVerificationFreeze.freeze_not_transferable

/-- The audit-harvest legs packaged: declared inside printed,
printed inside declared, axioms standard. This is the part of
a freeze `check_build_log.py` judges from a fresh build log. -/
def AuditLeg (e : FreezeEvidence) : Prop :=
  e.declared ⊆ e.printed ∧ e.printed ⊆ e.declared ∧
    e.axiomsUsed ⊆ standardAxioms

#print axioms FullFormalVerificationFreeze.AuditLeg

/-- A freeze-ready record satisfies the audit-harvest legs. -/
theorem freeze_audit_leg {e : FreezeEvidence}
    (h : FreezeReady e) : AuditLeg e :=
  ⟨h.audit_complete, h.audit_exact, h.axioms_standard⟩

#print axioms FullFormalVerificationFreeze.freeze_audit_leg

/-- The audit-harvest legs are exactly printed-equals-declared
plus standard axioms: the harvest check is an equality check
on declaration sets, not a one-sided containment. -/
theorem audit_leg_iff (e : FreezeEvidence) :
    (AuditLeg e ↔
      (e.printed = e.declared ∧
        e.axiomsUsed ⊆ standardAxioms)) := by
  constructor
  · intro h
    exact ⟨Finset.Subset.antisymm h.2.1 h.1, h.2.2⟩
  · intro h
    refine ⟨?_, ?_, h.2⟩
    · rw [← h.1]
    · rw [h.1]

#print axioms FullFormalVerificationFreeze.audit_leg_iff

/-- Enlarging the printed set preserves audit completeness:
printing more declarations never loses a declared one. -/
theorem print_more_preserves_complete {e : FreezeEvidence}
    (h : e.declared ⊆ e.printed) (d : ℕ) :
    e.declared ⊆ insert d e.printed :=
  h.trans (Finset.subset_insert d e.printed)

#print axioms FullFormalVerificationFreeze.print_more_preserves_complete

/-- **NEGATIVE: printing an undeclared endpoint breaks
exactness.** Completeness is monotone in the printed set, but
exactness is not: one extra printed declaration and the
harvest no longer matches the manifest. -/
theorem extra_print_breaks_exactness {e : FreezeEvidence}
    {d : ℕ} (hd : d ∉ e.declared) :
    ¬ insert d e.printed ⊆ e.declared := by
  intro h
  exact hd (h (Finset.mem_insert_self d e.printed))

#print axioms FullFormalVerificationFreeze.extra_print_breaks_exactness

/-- Coverage is monotone in the manifest: enlarging the
manifest toward the frontier never uncovers a covered stage.
Exactness is the leg that bounds this growth. -/
theorem manifest_growth_preserves_coverage
    {e : FreezeEvidence} (h : e.frontier ⊆ e.manifest)
    (s : ℕ) : e.frontier ⊆ insert s e.manifest :=
  h.trans (Finset.subset_insert s e.manifest)

#print axioms FullFormalVerificationFreeze.manifest_growth_preserves_coverage

/-- An interval record: manifest through stage `m`, frontier
through stage `f`, every other leg satisfied. The stale record
above is the instance `m = 1146`, `f = 1290`; the general form
shows the obstruction depends only on `m < f`, not on the
particular numbers. -/
def intervalEvidence (m f : ℕ) : FreezeEvidence where
  frontier := Finset.Icc 0 f
  manifest := Finset.Icc 0 m
  declared := {10, 20}
  printed := {10, 20}
  axiomsUsed := {"propext"}
  buildHead := f
  manifestHead := f
  errorCount := 0
  sorryCount := 0
  toolchain := "leanprover/lean4:v4.35.0"
  pinnedToolchain := "leanprover/lean4:v4.35.0"

#print axioms FullFormalVerificationFreeze.intervalEvidence

/-- **NEGATIVE: any interval manifest behind its frontier
cannot freeze.** For `m < f` the frontier stage `f` is absent
from the manifest, so coverage fails at every such pair of
numbers, not only at the supplied ones. -/
theorem interval_stale_not_freeze {m f : ℕ} (h : m < f) :
    ¬ FreezeReady (intervalEvidence m f) := by
  apply stale_manifest_not_freeze (s := f)
  · simp [intervalEvidence]
  · simp [intervalEvidence, not_le.mpr h]

#print axioms FullFormalVerificationFreeze.interval_stale_not_freeze

/-- The missing count of an interval record with `m ≤ f` is
exactly `f - m`: the gap is the whole distance between
manifest and frontier, stage by stage. -/
theorem interval_missing_card {m f : ℕ} (h : m ≤ f) :
    (missingStages (intervalEvidence m f)).card = f - m := by
  have hsub :
      (intervalEvidence m f).manifest ⊆
        (intervalEvidence m f).frontier := by
    simp only [intervalEvidence]
    exact Finset.Icc_subset_Icc (le_refl 0) h
  rw [missing_card hsub]
  have hfrontier :
      (intervalEvidence m f).frontier.card = f + 1 := by
    simp [intervalEvidence, Nat.card_Icc]
  have hmanifest :
      (intervalEvidence m f).manifest.card = m + 1 := by
    simp [intervalEvidence, Nat.card_Icc]
  omega

#print axioms FullFormalVerificationFreeze.interval_missing_card

/-- An interval record at equal endpoints is freeze-ready:
when the manifest is regenerated to the frontier, the same
record shape satisfies every leg. The repair for staleness is
exactly closing the interval gap. -/
theorem interval_equal_freeze (f : ℕ) :
    FreezeReady (intervalEvidence f f) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _
  · intro a ha
    simp [intervalEvidence, standardAxioms] at ha ⊢
    exact Or.inl ha

#print axioms FullFormalVerificationFreeze.interval_equal_freeze

/-- The standard axiom whitelist has exactly three members:
the harvest admits no fourth axiom, standard-sounding or
otherwise. -/
theorem standardAxioms_card : standardAxioms.card = 3 := by
  decide

#print axioms FullFormalVerificationFreeze.standardAxioms_card

/-- Each standard axiom is admitted by the whitelist. -/
theorem standard_axioms_admitted :
    "propext" ∈ standardAxioms ∧
    "Classical.choice" ∈ standardAxioms ∧
    "Quot.sound" ∈ standardAxioms := by
  decide

#print axioms FullFormalVerificationFreeze.standard_axioms_admitted

/-- A freeze-ready record uses no axiom outside the whitelist,
stated pointwise: every used axiom is one of the three. -/
theorem freeze_axiom_named {e : FreezeEvidence}
    (h : FreezeReady e) {a : String} (ha : a ∈ e.axiomsUsed) :
    a = "propext" ∨ a = "Classical.choice" ∨ a = "Quot.sound" :=
  (mem_standardAxioms_iff a).mp (h.axioms_standard ha)

#print axioms FullFormalVerificationFreeze.freeze_axiom_named

/-- A freeze-ready record has equal declared and printed
cards: the harvested endpoint count is the declared endpoint
count, with none lost and none invented. -/
theorem freeze_audit_card_eq {e : FreezeEvidence}
    (h : FreezeReady e) :
    e.printed.card = e.declared.card := by
  rw [freeze_printed_eq_declared h]

#print axioms FullFormalVerificationFreeze.freeze_audit_card_eq

/-- **NEGATIVE: coverage without exactness is not a freeze.**
A manifest strictly containing the frontier covers it and
still cannot freeze; over-coverage is orphanhood, already
excluded leg by leg, here as a single statement. -/
theorem overcovered_not_freeze {e : FreezeEvidence}
    (h : e.frontier ⊂ e.manifest) : ¬ FreezeReady e := by
  obtain ⟨s, hs, hf⟩ := Finset.exists_of_ssubset h
  exact orphan_manifest_not_freeze hs hf

#print axioms FullFormalVerificationFreeze.overcovered_not_freeze

/-- **NEGATIVE: exactness without coverage is not a freeze.**
A manifest strictly inside the frontier is exact and still
cannot freeze; under-coverage is staleness. Together with
`overcovered_not_freeze` this pins the manifest to equality
with the frontier from both sides. -/
theorem undercovered_not_freeze {e : FreezeEvidence}
    (h : e.manifest ⊂ e.frontier) : ¬ FreezeReady e := by
  obtain ⟨s, hs, hf⟩ := Finset.exists_of_ssubset h
  exact stale_manifest_not_freeze hs hf

#print axioms FullFormalVerificationFreeze.undercovered_not_freeze

/-- **One landed audited declaration at numbers.** Stage 1090
`CertifiedAlgorithms.bisection_width`: three halvings of width
8 leave width 1. Endpoints of this kind are what a harvest
records, one `#print axioms` line each. -/
theorem exemplar_width :
    CertifiedAlgorithms.width 8 3 = 1 := by
  rw [CertifiedAlgorithms.bisection_width]
  norm_num

#print axioms FullFormalVerificationFreeze.exemplar_width

/-- The concrete witness record: frontier and manifest both
`{1, 2, 3}`, declared and printed both `{10, 20}`, only
`propext` used, heads equal, no errors, no `sorry`, pinned
toolchain. Small numbers, every leg discharged. -/
def witnessEvidence : FreezeEvidence where
  frontier := {1, 2, 3}
  manifest := {1, 2, 3}
  declared := {10, 20}
  printed := {10, 20}
  axiomsUsed := {"propext"}
  buildHead := 3
  manifestHead := 3
  errorCount := 0
  sorryCount := 0
  toolchain := "leanprover/lean4:v4.35.0"
  pinnedToolchain := "leanprover/lean4:v4.35.0"

#print axioms FullFormalVerificationFreeze.witnessEvidence

/-- The witness record is freeze-ready: all nine legs hold at
the stated numbers. -/
theorem witness_freeze_ready : FreezeReady witnessEvidence := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> decide

#print axioms FullFormalVerificationFreeze.witness_freeze_ready

/-- **Non-vacuity witness.** The freeze predicate is satisfied
at the witness record and fails at the stale record, the
missing count at the supplied numbers is 144, extending the
witness frontier alone breaks its freeze while extending both
sides preserves it, and the landed exemplar endpoint evaluates
at numbers. Every headline hypothesis is discharged where it
is stated; the predicate is neither vacuous nor automatic. -/
theorem freeze_witness :
    FreezeReady witnessEvidence ∧
    ¬ FreezeReady staleEvidence ∧
    (missingStages staleEvidence).card = 144 ∧
    ¬ FreezeReady (extendFrontier witnessEvidence 4) ∧
    FreezeReady (extendBoth witnessEvidence 4) ∧
    CertifiedAlgorithms.width 8 3 = 1 := by
  refine ⟨witness_freeze_ready, stale_evidence_not_freeze,
    stale_missing_card, ?_,
    extend_both_preserves_freeze witness_freeze_ready 4,
    exemplar_width⟩
  apply extend_frontier_breaks_freeze
  decide

#print axioms FullFormalVerificationFreeze.freeze_witness


/-- **Headline witness.** The freeze equivalence and manifest
equality applied to the witness record. All nine legs hold.
The manifest equals the frontier. -/
theorem freeze_ready_iff_witness :
    witnessEvidence.frontier ⊆ witnessEvidence.manifest ∧
      witnessEvidence.manifest ⊆ witnessEvidence.frontier ∧
      witnessEvidence.errorCount = 0 ∧
      witnessEvidence.sorryCount = 0 ∧
      witnessEvidence.manifest = witnessEvidence.frontier := by
  have h := (freeze_ready_iff witnessEvidence).mp
    witness_freeze_ready
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1,
    freeze_manifest_eq_frontier witness_freeze_ready⟩

#print axioms FullFormalVerificationFreeze.freeze_ready_iff_witness

/-- **NEGATIVE.** The witness record with one build error is
not freeze ready. Every other field is unchanged. The error
leg alone fails. -/
theorem one_error_not_freeze_NEGATIVE :
    ¬ FreezeReady { witnessEvidence with errorCount := 1 } :=
  errors_not_freeze (by decide)

#print axioms FullFormalVerificationFreeze.one_error_not_freeze_NEGATIVE

end FullFormalVerificationFreeze
