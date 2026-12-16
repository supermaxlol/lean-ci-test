/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SuppliedConsistencyAudit

/-!
# Global assumption and dependency audit (Stage 1363)

Milestone 10 (architecture and release). The closure map records
this stage as partial: an audit system already exists outside the
theorem library (checks for forbidden proof terms, forbidden
variable names, joint structure fields, unqualified axiom audits,
labels, witnesses, duplicates and orphans), together with a stage
map and a change log; the gap is a per-final-theorem assumption
audit and manifest synchronisation. This stage states that audit
inside Lean: what a ledger entry for one final theorem must
record, what the checks mean, and where the checks can be fooled
if they are run only one hop deep.

An audit entry records, for one theorem: its label, the
assumptions it rests on directly, the theorems it depends on
directly, the axioms its proof uses, and three discharge flags
(non-vacuity witness present, NEGATIVE boundary present,
hypothesis package satisfiable). An assumption entry records its
kind (supplied, derived, open gap, or NEGATIVE boundary), whether
it is discharged, and, for a derived assumption, which theorems
derive it. The audit then checks the transitive closure, not the
direct lists: a `provedLabel` entry passes only when every
assumption reachable through its dependency closure is clean,
its axioms are among the three standard ones, and its witness,
NEGATIVE and satisfiability flags are all set. A `partialLabel`
entry may rest on a recorded open gap, but the gap must be
listed and reachable in the ledger; an unlisted assumption fails
every label.

**Results.**

* `Reach`: transitive dependency reachability over an abstract
  dependency relation. `reach_trans`: reachability composes.
  `rank_lt_of_reach`: a ranking strictly decreasing along every
  dependency edge strictly decreases along every reachability
  path. `no_self_reach_of_rank` and `no_cycle_of_rank`: a ranked
  dependency relation has no self-dependency and no cycle, so a
  ranking is a certificate of acyclicity and a cycle is a proof
  that no ranking exists (`cycle_no_rank_NEGATIVE`).
* `AllReachableClean` and `allReachableClean_of_step`: if every
  assumption one step from every reachable node is clean, then
  every reachable assumption is clean. This is the abstract form
  of the transitive label check: cleanliness is a closure
  property, not a direct-list property.
* `Impacted`: change propagation. `impacted_of_reach` and
  `impacted_trans_of_reach`: when an assumption or theorem
  changes, every theorem reaching it is impacted, and impact
  propagates backwards along dependency paths. The concrete
  `impactedIds` computes the same set on a ledger.
* Ledger types `AssumptionKind`, `StageLabel`, `AssumptionEntry`,
  `TheoremEntry`, `Ledger`, each structure field on its own line
  with its own type. `assumptionClean`: a derived assumption is
  clean only when discharged and naming its deriving theorems; a
  supplied assumption only when discharged (recorded and
  instantiated by the witness); an open gap is never clean; a
  NEGATIVE boundary is clean when discharged.
* `closureIds` / `transitiveTheoremIds` /
  `transitiveAssumptionIds`: fuel-bounded transitive closure of
  the dependency graph recorded in a ledger.
  `directAssumptionsClean` checks one hop;
  `allTransitiveAssumptionsClean` checks the closure. The two
  differ, and the difference is the point of the stage.
* `labelHonest`, `theoremAuditPass`, `ledgerAuditPass`: the
  per-theorem and whole-ledger checks, including
  `assumptionsListed`, `dependenciesListed`, `axiomsClean`
  against `allowedAxiom` (the three standard axioms),
  `manifestSync` (every theorem in the manifest and every
  manifest entry a theorem), and duplicate-id checks.
  `proved_label_transitive_clean`: a passing `provedLabel` entry
  has every transitively reachable assumption listed and clean.
  `manifest_sync_of_ledger_pass`: a passing ledger is
  manifest-synchronised in both directions.
* `orphanIds`: theorems not reachable from a chosen final
  theorem. Orphanhood is relative to the final theorem: an
  orphan is not thereby false, it is unwired.
* `suppliedCount`, `derivedCount`, `openCount`, `negativeCount`:
  the supplied-versus-derived accounting of a ledger, so the
  balance is a computed number, not an impression.
* `stage1244_package_vacuous_audit_exhibit`: the landed Stage
  1247 audit finding, cited. Stage 1244's horizon hypothesis
  package is contradictory, so that theorem as landed was
  vacuous: the satisfiability flag in this stage exists because
  an implication with unsatisfiable hypotheses passes every
  implication-shaped check while saying nothing about any
  economy. `vacuous_implication` states the abstract reason.
* `hidden_assumption_NEGATIVE` (NEGATIVE, headline): a ledger
  whose headline theorem is labelled proved, whose direct
  assumptions are all clean, and which nevertheless rests,
  two dependency hops down, on an open gap. The direct check
  passes and the transitive check and the whole-ledger audit
  fail. A one-hop audit certifies this ledger; the closure
  audit does not.
* `audit_failure_modes_NEGATIVE` (NEGATIVE): the recorded
  failure modes, each exhibited. A stale manifest (theorems all
  passing, manifest missing the capstone) fails synchronisation.
  An unlisted assumption and an unlisted dependency each fail
  the listing checks. A derived assumption naming no deriving
  theorem, and a supplied assumption not discharged, are each
  not clean. An entry using a non-standard axiom name fails
  `axiomsClean`. Duplicate theorem ids fail the duplicate
  check. A theorem unreachable from the capstone is an orphan
  while the capstone reaches itself and its dependencies.
* `audit_witness` (non-vacuity): a three-theorem ledger at
  concrete numbers. One supplied assumption discharged, one
  derived assumption naming its deriving theorem, one NEGATIVE
  boundary, one recorded open gap; a proved lemma, a NEGATIVE
  boundary theorem depending on it, and a partial capstone
  depending on both and resting on the open gap. The whole
  ledger passes the audit at fuel `10`, the manifest is
  synchronised, the capstone's transitive assumptions are
  exactly the four recorded ones, the counts are one of each
  kind, changing the proved lemma impacts all three theorems,
  and changing the capstone impacts only itself.

**Built on.** The closure map row for 1363: partial, with the
external audit system, stage map and change log as the base and
the per-final-theorem assumption audit plus manifest sync as the
gap. Stage 1247 (`SuppliedConsistencyAudit`, imported):
`finite_horizon_hypotheses_contradictory` is cited as the
vacuity exhibit, with its section-implicit type parameters
supplied by name. Stage 1244
(`FiniteHorizonComputeEquilibriumExistence`) is the audited
theorem in that exhibit, named through the Stage 1247 statement.
The boundary-atlas practice of collecting NEGATIVE entries under
one index (Stage 1039) and the supplied-versus-derived labelling
discipline of the closure programme govern the entry format.
Draft stages 1317-1366 and 1291-1316 are not imported; where the
programme's own state is mentioned (a manifest that stops early,
an open canonical join) it is prose, and the ledger numbers here
are a worked example, not a measurement of the programme.

**Status: PARTIAL.** The audit specification, the closure and
ranking mathematics, the change-propagation statements, the
failure-mode exhibits and the witness ledger are proved here.
What is not built: the extraction of a real ledger from the
programme's modules (reading declarations, hypotheses and axiom
lists out of compiled modules), running this audit over the
landed library, and synchronising the real manifest. Those are
tooling outside the theorem library, and the closure map's gap
is closed here only at the level of specification: this stage
says exactly what a per-final-theorem audit must check and
proves that the checks mean what they claim, on the ledger as
recorded. A ledger that omits a dependency edge is not detected
by any check here; completeness of the recorded graph against
the compiled modules is the extraction step's burden, named
open.

**Not claimed.** No ledger of the actual programme is audited
here, and no count below describes the landed library. Passing
this audit does not show a theorem is true, economically
meaningful, or free of supplied hypotheses: a proved label with
discharged supplied assumptions is a theorem about economies
meeting those assumptions, and the audit records that rather
than removing it. The three-axiom allowlist is the programme's
standard, stated as a check, not derived. Fuel-bounded closure
at insufficient fuel under-reports reachability; the witness
fuel is exhibited, and a production audit must bound fuel by
the ledger size. The revision of the manifest, the stage map
and the change log themselves are outside this module.
-/

namespace GlobalAssumptionAndDependencyAudit

/-! ## Abstract dependency reachability -/

/-- Transitive dependency reachability: `Reach dep a b` when
`a` depends on `b` directly, or on some `c` that reaches `b`.
Dependency edges point from a theorem to what it rests on, so
reachability from a final theorem is its full assumption and
dependency closure. -/
inductive Reach (dep : Nat → Nat → Prop) : Nat → Nat → Prop where
  | direct {a : Nat} {b : Nat} : dep a b → Reach dep a b
  | step {a : Nat} {b : Nat} {c : Nat} :
      dep a b → Reach dep b c → Reach dep a c

#print axioms GlobalAssumptionAndDependencyAudit.Reach

/-- A direct dependency is a reachability path of length one. -/
theorem reach_of_dep (dep : Nat → Nat → Prop) (a : Nat)
    (b : Nat) (h : dep a b) : Reach dep a b :=
  Reach.direct h

#print axioms GlobalAssumptionAndDependencyAudit.reach_of_dep

/-- **Reachability composes.** If `a` reaches `b` and `b`
reaches `c`, then `a` reaches `c`: the closure of a closure is
already in the closure, so auditing the closure once is enough. -/
theorem reach_trans (dep : Nat → Nat → Prop) (a : Nat)
    (b : Nat) (c : Nat) (h1 : Reach dep a b)
    (h2 : Reach dep b c) : Reach dep a c := by
  revert h2
  induction h1 with
  | direct h =>
      intro h2
      exact Reach.step h h2
  | step h _ ih =>
      intro h2
      exact Reach.step h (ih h2)

#print axioms GlobalAssumptionAndDependencyAudit.reach_trans

/-- **Ranking decreases along reachability.** If a ranking of
nodes strictly decreases along every dependency edge, it
strictly decreases along every reachability path. A ranking is
therefore a finite certificate that the dependency graph is
acyclic, checkable edge by edge. -/
theorem rank_lt_of_reach (dep : Nat → Nat → Prop)
    (rank : Nat → Nat)
    (hrank : ∀ (x : Nat) (y : Nat), dep x y → rank y < rank x)
    (a : Nat) (b : Nat) (h : Reach dep a b) :
    rank b < rank a := by
  induction h with
  | direct h =>
      exact hrank _ _ h
  | step h _ ih =>
      exact Nat.lt_trans ih (hrank _ _ h)

#print axioms GlobalAssumptionAndDependencyAudit.rank_lt_of_reach

/-- **No self-dependency in a ranked graph.** A theorem in a
ranked dependency relation does not reach itself: circular
justification is excluded by the ranking certificate. -/
theorem no_self_reach_of_rank (dep : Nat → Nat → Prop)
    (rank : Nat → Nat)
    (hrank : ∀ (x : Nat) (y : Nat), dep x y → rank y < rank x)
    (a : Nat) : ¬ Reach dep a a := by
  intro h
  exact Nat.lt_irrefl (rank a) (rank_lt_of_reach dep rank hrank a a h)

#print axioms GlobalAssumptionAndDependencyAudit.no_self_reach_of_rank

/-- **No cycle in a ranked graph.** Two nodes in a ranked
dependency relation do not reach each other. Contrapositively,
exhibiting a cycle refutes every proposed ranking, which is how
a cyclic ledger is detected rather than merely suspected. -/
theorem no_cycle_of_rank (dep : Nat → Nat → Prop)
    (rank : Nat → Nat)
    (hrank : ∀ (x : Nat) (y : Nat), dep x y → rank y < rank x)
    (a : Nat) (b : Nat) (h1 : Reach dep a b)
    (h2 : Reach dep b a) : False := by
  have hlt1 : rank b < rank a :=
    rank_lt_of_reach dep rank hrank a b h1
  have hlt2 : rank a < rank b :=
    rank_lt_of_reach dep rank hrank b a h2
  omega

#print axioms GlobalAssumptionAndDependencyAudit.no_cycle_of_rank

/-- **NEGATIVE: a two-cycle has no ranking.** If node `1`
depends on node `2` and node `2` depends on node `1`, there is
no ranking decreasing along both edges. A cyclic dependency
ledger cannot be certified acyclic by any assignment of ranks;
the cycle must be broken, not relabelled. -/
theorem cycle_no_rank_NEGATIVE :
    ¬ ∃ (rank : Nat → Nat), rank 2 < rank 1 ∧ rank 1 < rank 2 := by
  rintro ⟨rank, h1, h2⟩
  omega

#print axioms GlobalAssumptionAndDependencyAudit.cycle_no_rank_NEGATIVE

/-- Every assumption reachable from `t` is clean, where
cleanliness is an abstract predicate on nodes. This is the
property a proved label must have; the ledger check below is
its computable form. -/
def AllReachableClean (dep : Nat → Nat → Prop)
    (clean : Nat → Prop) (t : Nat) : Prop :=
  ∀ (x : Nat), Reach dep t x → clean x

#print axioms GlobalAssumptionAndDependencyAudit.AllReachableClean

/-- **Cleanliness is a closure property.** If every node one
step from `t`, or from any node reachable from `t`, is clean,
then every node reachable from `t` is clean. Checking direct
assumptions of the final theorem alone is the first clause
without the second, and does not suffice; the hypothesis here
is exactly the strengthening that does. -/
theorem allReachableClean_of_step (dep : Nat → Nat → Prop)
    (clean : Nat → Prop) (t : Nat)
    (hstep : ∀ (y : Nat), (y = t ∨ Reach dep t y) →
      ∀ (x : Nat), dep y x → clean x) :
    AllReachableClean dep clean t := by
  intro x hx
  suffices key : ∀ (a : Nat) (z : Nat), Reach dep a z →
      (∀ (y : Nat), (y = a ∨ Reach dep a y) →
        ∀ (w : Nat), dep y w → clean w) → clean z from
    key t x hx hstep
  intro a z h
  induction h with
  | direct h =>
      intro hstep
      exact hstep _ (Or.inl rfl) _ h
  | step h _ ih =>
      intro hstep
      refine ih (fun (y : Nat) (hy : y = _ ∨ Reach dep _ y)
        (w : Nat) (hw : dep y w) => ?_)
      refine hstep y (Or.inr ?_) w hw
      cases hy with
      | inl hy =>
          rw [hy]
          exact Reach.direct h
      | inr hy =>
          exact reach_trans dep _ _ y (Reach.direct h) hy

#print axioms GlobalAssumptionAndDependencyAudit.allReachableClean_of_step

/-- Change impact: theorem `t` is impacted by a change at node
`changed` when `t` is that node or reaches it through
dependencies. Impact is reachability read backwards. -/
def Impacted (dep : Nat → Nat → Prop) (changed : Nat)
    (t : Nat) : Prop :=
  t = changed ∨ Reach dep t changed

#print axioms GlobalAssumptionAndDependencyAudit.Impacted

/-- A node is impacted by a change at itself. -/
theorem impacted_self (dep : Nat → Nat → Prop) (changed : Nat) :
    Impacted dep changed changed :=
  Or.inl rfl

#print axioms GlobalAssumptionAndDependencyAudit.impacted_self

/-- **Impact reaches backwards along dependencies.** If `t`
reaches the changed node, `t` is impacted: every transitive
dependent of a changed assumption or theorem must be re-audited. -/
theorem impacted_of_reach (dep : Nat → Nat → Prop)
    (changed : Nat) (t : Nat) (h : Reach dep t changed) :
    Impacted dep changed t :=
  Or.inr h

#print axioms GlobalAssumptionAndDependencyAudit.impacted_of_reach

/-- **Impact propagates through intermediate theorems.** If `t`
depends (transitively) on `u` and `u` is impacted by a change,
then `t` is impacted. There is no insulating layer: a change
two hops down reaches the final theorem. -/
theorem impacted_trans_of_reach (dep : Nat → Nat → Prop)
    (changed : Nat) (t : Nat) (u : Nat)
    (htu : Reach dep t u) (hu : Impacted dep changed u) :
    Impacted dep changed t := by
  cases hu with
  | inl hu =>
      rw [hu] at htu
      exact Or.inr htu
  | inr hu =>
      exact Or.inr (reach_trans dep t u changed htu hu)

#print axioms GlobalAssumptionAndDependencyAudit.impacted_trans_of_reach

/-- **NEGATIVE: a vacuous implication certifies nothing.** If
the hypothesis package `H` is unsatisfiable, then `H → C` holds
for every conclusion `C`, including false ones. An audit that
checks only that the implication is proved cannot distinguish
a theorem about an economy from a theorem about no economy;
the satisfiability flag in the ledger exists for this reason,
and Stage 1247 found exactly this failure in the landed
library. -/
theorem vacuous_implication (H : Prop) (C : Prop)
    (h : ¬ H) : H → C :=
  fun (hH : H) => absurd hH h

#print axioms GlobalAssumptionAndDependencyAudit.vacuous_implication

/-! ## The landed vacuity exhibit -/

/-- **The Stage 1244 hypothesis package is vacuous (Stage 1247,
cited).** There is no context path and no feasible initial state
at which Stage 1244's consistency hypothesis holds, so the
horizon existence theorem as landed proved nothing about any
economy. In ledger terms: the entry's satisfiability flag was
false while its implication was proved. This is the recorded
precedent that makes the satisfiability check mandatory rather
than decorative. Section-implicit type parameters of the cited
theorem are supplied by name. -/
theorem stage1244_package_vacuous_audit_exhibit
    {I : Type*} {κ : Type*} {J : Type*} {P : Type*}
    {ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Fintype ι]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) :
    ¬ ∃ (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
      (s0 : DynamicComputeEquilibriumState.DynamicState I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr ∧
      ∀ (t : ℕ)
        (s : DynamicComputeEquilibriumState.DynamicState I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        0 < s.K ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency
            par tr (ctx t) s :=
  SuppliedConsistencyAudit.finite_horizon_hypotheses_contradictory
    (I := I) (κ := κ) (J := J) (P := P) (ι := ι) par tr

#print axioms GlobalAssumptionAndDependencyAudit.stage1244_package_vacuous_audit_exhibit

/-! ## Ledger types -/

/-- The kind of a recorded assumption. `supplied`: assumed as a
hypothesis of the theorem, to be discharged by instantiation in
the witness. `derived`: proved from earlier theorems, which the
entry must name. `openGap`: a named gap, recorded and never
clean. `negativeBoundary`: a proved NEGATIVE boundary result
the theorem rests on. -/
inductive AssumptionKind where
  | supplied : AssumptionKind
  | derived : AssumptionKind
  | openGap : AssumptionKind
  | negativeBoundary : AssumptionKind
deriving DecidableEq, Repr

#print axioms GlobalAssumptionAndDependencyAudit.AssumptionKind

/-- The honest label of a recorded theorem. `provedLabel`:
proved with every reachable assumption clean. `partialLabel`:
proved modulo recorded open gaps. `openLabel`: stated, not
proved. `negativeLabel`: a proved NEGATIVE or boundary result.
The label is a claim the audit checks, not evidence by itself. -/
inductive StageLabel where
  | provedLabel : StageLabel
  | partialLabel : StageLabel
  | openLabel : StageLabel
  | negativeLabel : StageLabel
deriving DecidableEq, Repr

#print axioms GlobalAssumptionAndDependencyAudit.StageLabel

/-- One recorded assumption: its identifier, name and kind,
whether it is discharged, and the theorems deriving it (empty
for a supplied assumption, required nonempty for a derived
one). -/
structure AssumptionEntry where
  id : Nat
  name : String
  kind : AssumptionKind
  discharged : Bool
  derivationDeps : List Nat
deriving DecidableEq, Repr

#print axioms GlobalAssumptionAndDependencyAudit.AssumptionEntry

/-- One recorded theorem: its identifier, name and label, the
assumptions and theorems it rests on directly, the axioms its
proof uses, and the three discharge flags (non-vacuity witness
present, NEGATIVE boundary present, hypothesis package
satisfiable). -/
structure TheoremEntry where
  id : Nat
  name : String
  label : StageLabel
  assumptionIds : List Nat
  dependencyIds : List Nat
  axiomNames : List String
  hasWitness : Bool
  hasNegative : Bool
  hypothesisSatisfiable : Bool
deriving DecidableEq, Repr

#print axioms GlobalAssumptionAndDependencyAudit.TheoremEntry

/-- A whole audit ledger: the recorded assumptions, the
recorded theorems, and the manifest of theorem identifiers that
the release claims to contain. Manifest synchronisation is the
agreement of the third component with the second. -/
structure Ledger where
  assumptions : List AssumptionEntry
  theorems : List TheoremEntry
  manifestIds : List Nat
deriving DecidableEq, Repr

#print axioms GlobalAssumptionAndDependencyAudit.Ledger

/-! ## The checks -/

/-- The programme's standard axiom allowlist: propositional
extensionality, classical choice and quotient soundness. Any
other axiom name in an entry fails the audit, including the
name a forbidden proof term would introduce. -/
def allowedAxiom (s : String) : Bool :=
  s == "propext" || s == "Classical.choice" || s == "Quot.sound"

#print axioms GlobalAssumptionAndDependencyAudit.allowedAxiom

/-- An entry's axioms are clean when every recorded axiom name
is allowed. -/
def axiomsClean (t : TheoremEntry) : Bool :=
  t.axiomNames.all allowedAxiom

#print axioms GlobalAssumptionAndDependencyAudit.axiomsClean

/-- Look up a recorded assumption by identifier. -/
def assumptionById (l : Ledger) (i : Nat) :
    Option AssumptionEntry :=
  l.assumptions.find? (fun (a : AssumptionEntry) => a.id == i)

#print axioms GlobalAssumptionAndDependencyAudit.assumptionById

/-- Look up a recorded theorem by identifier. -/
def theoremById (l : Ledger) (i : Nat) : Option TheoremEntry :=
  l.theorems.find? (fun (t : TheoremEntry) => t.id == i)

#print axioms GlobalAssumptionAndDependencyAudit.theoremById

/-- **When an assumption is clean.** A derived assumption must
be discharged and name its deriving theorems: "derived" with
no derivation recorded is a relabelled supplied assumption. A
supplied assumption must be discharged, meaning recorded as an
explicit hypothesis and instantiated by the witness. An open
gap is never clean, however honestly recorded; recording it is
what a partial label is for. A NEGATIVE boundary must be
discharged. -/
def assumptionClean (a : AssumptionEntry) : Bool :=
  match a.kind with
  | AssumptionKind.derived =>
      a.discharged && !a.derivationDeps.isEmpty
  | AssumptionKind.supplied => a.discharged
  | AssumptionKind.openGap => false
  | AssumptionKind.negativeBoundary => a.discharged

#print axioms GlobalAssumptionAndDependencyAudit.assumptionClean

/-- One step of dependency expansion: the given theorem
identifiers together with their recorded direct dependencies.
Identifiers with no recorded theorem contribute nothing here
and are caught by the listing check instead. -/
def expandOnce (l : Ledger) (ids : List Nat) : List Nat :=
  ids ++ ids.flatMap (fun (i : Nat) =>
    match theoremById l i with
    | some t => t.dependencyIds
    | none => [])

#print axioms GlobalAssumptionAndDependencyAudit.expandOnce

/-- Fuel-bounded transitive closure of a set of theorem
identifiers under recorded dependencies. Fuel bounds the number
of expansion rounds; a production audit must take fuel at least
the ledger size, since insufficient fuel under-reports the
closure and can only make the audit more permissive. -/
def closureIds (l : Ledger) : Nat → List Nat → List Nat
  | 0, ids => ids
  | fuel + 1, ids => closureIds l fuel (expandOnce l ids)

#print axioms GlobalAssumptionAndDependencyAudit.closureIds

/-- Every theorem identifier reachable from `tid` within the
fuel bound, including `tid` itself. -/
def transitiveTheoremIds (l : Ledger) (fuel : Nat)
    (tid : Nat) : List Nat :=
  (closureIds l fuel [tid]).reverse.eraseDups.reverse

#print axioms GlobalAssumptionAndDependencyAudit.transitiveTheoremIds

/-- Every assumption identifier rested on by any theorem
reachable from `tid` within the fuel bound. This is the list a
proved label must have clean, not merely the direct list. -/
def transitiveAssumptionIds (l : Ledger) (fuel : Nat)
    (tid : Nat) : List Nat :=
  ((transitiveTheoremIds l fuel tid).flatMap (fun (i : Nat) =>
    match theoremById l i with
    | some t => t.assumptionIds
    | none => [])).reverse.eraseDups.reverse

#print axioms GlobalAssumptionAndDependencyAudit.transitiveAssumptionIds

/-- The one-hop check: every directly recorded assumption of
`t` exists in the ledger and is clean. Necessary, and by the
headline NEGATIVE not sufficient. -/
def directAssumptionsClean (l : Ledger)
    (t : TheoremEntry) : Bool :=
  t.assumptionIds.all (fun (i : Nat) =>
    match assumptionById l i with
    | some a => assumptionClean a
    | none => false)

#print axioms GlobalAssumptionAndDependencyAudit.directAssumptionsClean

/-- The closure check: every assumption reachable from `t`
through recorded dependencies exists in the ledger and is
clean. -/
def allTransitiveAssumptionsClean (l : Ledger) (fuel : Nat)
    (t : TheoremEntry) : Bool :=
  (transitiveAssumptionIds l fuel t.id).all (fun (i : Nat) =>
    match assumptionById l i with
    | some a => assumptionClean a
    | none => false)

#print axioms GlobalAssumptionAndDependencyAudit.allTransitiveAssumptionsClean

/-- Every assumption reachable from `t` is recorded in the
ledger. An unlisted assumption fails this check at every label:
a partial label may rest on a recorded gap, never on an
unrecorded one. -/
def assumptionsListed (l : Ledger) (fuel : Nat)
    (t : TheoremEntry) : Bool :=
  (transitiveAssumptionIds l fuel t.id).all (fun (i : Nat) =>
    match assumptionById l i with
    | some _ => true
    | none => false)

#print axioms GlobalAssumptionAndDependencyAudit.assumptionsListed

/-- Every theorem reachable from `t` is recorded in the ledger.
An unlisted dependency is a hole in the recorded graph: the
closure silently stops there, so the listing check must fail
loudly instead. -/
def dependenciesListed (l : Ledger) (fuel : Nat)
    (t : TheoremEntry) : Bool :=
  (transitiveTheoremIds l fuel t.id).all (fun (i : Nat) =>
    match theoremById l i with
    | some _ => true
    | none => false)

#print axioms GlobalAssumptionAndDependencyAudit.dependenciesListed

/-- **Label honesty.** A proved label requires the closure
check. A partial label may rest on recorded open gaps but
requires every reachable assumption to be listed. An open label
requires listing only: it claims nothing, but what it would rest
on is still recorded. A NEGATIVE label requires the closure
check, since a boundary result resting on an open gap is not
yet a boundary. -/
def labelHonest (l : Ledger) (fuel : Nat)
    (t : TheoremEntry) : Bool :=
  match t.label with
  | StageLabel.provedLabel =>
      allTransitiveAssumptionsClean l fuel t
  | StageLabel.partialLabel => assumptionsListed l fuel t
  | StageLabel.openLabel => assumptionsListed l fuel t
  | StageLabel.negativeLabel =>
      allTransitiveAssumptionsClean l fuel t

#print axioms GlobalAssumptionAndDependencyAudit.labelHonest

/-- **The per-theorem audit.** Label honest, assumptions and
dependencies listed, axioms clean, and the witness, NEGATIVE
and satisfiability flags all set. The flags are part of the
audit, not documentation: an entry without a non-vacuity
witness, without a NEGATIVE boundary, or with an unsatisfiable
hypothesis package fails however clean its closure is. -/
def theoremAuditPass (l : Ledger) (fuel : Nat)
    (t : TheoremEntry) : Bool :=
  labelHonest l fuel t && assumptionsListed l fuel t &&
    dependenciesListed l fuel t && axiomsClean t &&
    t.hasWitness && t.hasNegative && t.hypothesisSatisfiable

#print axioms GlobalAssumptionAndDependencyAudit.theoremAuditPass

/-- Manifest synchronisation in both directions: every recorded
theorem is in the manifest, and every manifest entry is a
recorded theorem. A manifest that stops early fails the first
direction; a manifest claiming a theorem the ledger does not
record fails the second. -/
def manifestSync (l : Ledger) : Bool :=
  l.theorems.all (fun (t : TheoremEntry) =>
    l.manifestIds.contains t.id) &&
  l.manifestIds.all (fun (i : Nat) =>
    (l.theorems.map (fun (t : TheoremEntry) => t.id)).contains i)

#print axioms GlobalAssumptionAndDependencyAudit.manifestSync

/-- No duplicate theorem identifiers in the ledger. -/
def noDuplicateTheoremIds (l : Ledger) : Bool :=
  (l.theorems.map (fun (t : TheoremEntry) => t.id)).reverse.eraseDups.reverse.length ==
    l.theorems.length

#print axioms GlobalAssumptionAndDependencyAudit.noDuplicateTheoremIds

/-- No duplicate assumption identifiers in the ledger. -/
def noDuplicateAssumptionIds (l : Ledger) : Bool :=
  (l.assumptions.map
    (fun (a : AssumptionEntry) => a.id)).reverse.eraseDups.reverse.length ==
    l.assumptions.length

#print axioms GlobalAssumptionAndDependencyAudit.noDuplicateAssumptionIds

/-- **The whole-ledger audit.** Every theorem passes its
per-theorem audit, the manifest is synchronised, and there are
no duplicate identifiers on either side. -/
def ledgerAuditPass (l : Ledger) (fuel : Nat) : Bool :=
  l.theorems.all (fun (t : TheoremEntry) =>
    theoremAuditPass l fuel t) &&
  manifestSync l && noDuplicateTheoremIds l &&
  noDuplicateAssumptionIds l

#print axioms GlobalAssumptionAndDependencyAudit.ledgerAuditPass

/-- Theorems not reachable from a chosen final theorem: the
orphans relative to that final theorem. An orphan may be true
and even proved; it is simply not wired into the final result,
and the audit reports it rather than assuming it is used. -/
def orphanIds (l : Ledger) (fuel : Nat)
    (finalId : Nat) : List Nat :=
  (l.theorems.map (fun (t : TheoremEntry) => t.id)).filter
    (fun (i : Nat) =>
      !(transitiveTheoremIds l fuel finalId).contains i)

#print axioms GlobalAssumptionAndDependencyAudit.orphanIds

/-- The computable impact set: recorded theorems whose
dependency closure contains the changed identifier. This is
`Impacted` computed on the ledger, within the fuel bound. -/
def impactedIds (l : Ledger) (fuel : Nat)
    (changed : Nat) : List Nat :=
  (l.theorems.filter (fun (t : TheoremEntry) =>
    (transitiveTheoremIds l fuel t.id).contains
      changed)).map (fun (t : TheoremEntry) => t.id)

#print axioms GlobalAssumptionAndDependencyAudit.impactedIds

/-- A ranking check on recorded edges: every edge goes from a
higher rank to a lower rank. Passing this check on the recorded
edges is the finite certificate behind `no_cycle_of_rank`. -/
def rankRespects (rank : Nat → Nat)
    (edges : List (Nat × Nat)) : Bool :=
  edges.all (fun (e : Nat × Nat) => rank e.2 < rank e.1)

#print axioms GlobalAssumptionAndDependencyAudit.rankRespects

/-- How many recorded assumptions are supplied. -/
def suppliedCount (l : Ledger) : Nat :=
  (l.assumptions.filter (fun (a : AssumptionEntry) =>
    decide (a.kind = AssumptionKind.supplied))).length

#print axioms GlobalAssumptionAndDependencyAudit.suppliedCount

/-- How many recorded assumptions are derived. -/
def derivedCount (l : Ledger) : Nat :=
  (l.assumptions.filter (fun (a : AssumptionEntry) =>
    decide (a.kind = AssumptionKind.derived))).length

#print axioms GlobalAssumptionAndDependencyAudit.derivedCount

/-- How many recorded assumptions are open gaps. -/
def openCount (l : Ledger) : Nat :=
  (l.assumptions.filter (fun (a : AssumptionEntry) =>
    decide (a.kind = AssumptionKind.openGap))).length

#print axioms GlobalAssumptionAndDependencyAudit.openCount

/-- How many recorded assumptions are NEGATIVE boundaries. -/
def negativeCount (l : Ledger) : Nat :=
  (l.assumptions.filter (fun (a : AssumptionEntry) =>
    decide (a.kind = AssumptionKind.negativeBoundary))).length

#print axioms GlobalAssumptionAndDependencyAudit.negativeCount

/-! ## What a passing audit means -/

/-- **A passing proved label has a clean closure.** If an entry
labelled proved passes the per-theorem audit, then every
assumption identifier reachable from it through recorded
dependencies is recorded in the ledger and clean. The label is
thereby a checked claim about the closure, not about the direct
list. -/
theorem proved_label_transitive_clean (l : Ledger)
    (fuel : Nat) (t : TheoremEntry)
    (hlabel : t.label = StageLabel.provedLabel)
    (hpass : theoremAuditPass l fuel t = true)
    (i : Nat) (hi : i ∈ transitiveAssumptionIds l fuel t.id) :
    ∃ (a : AssumptionEntry), assumptionById l i = some a ∧
      assumptionClean a = true := by
  have hclean : allTransitiveAssumptionsClean l fuel t = true := by
    have h := hpass
    unfold theoremAuditPass labelHonest at h
    rw [hlabel] at h
    simp only [Bool.and_eq_true_iff] at h
    exact h.1.1.1.1.1.1
  have hall := (List.all_eq_true).mp hclean i hi
  cases hlookup : assumptionById l i with
  | none =>
      rw [hlookup] at hall
      exact absurd hall (by decide)
  | some a =>
      rw [hlookup] at hall
      exact ⟨a, rfl, hall⟩

#print axioms GlobalAssumptionAndDependencyAudit.proved_label_transitive_clean

/-- **A passing ledger is manifest-synchronised.** Both
directions: every recorded theorem is in the manifest and every
manifest entry is a recorded theorem. Manifest drift in either
direction fails the whole-ledger audit. -/
theorem manifest_sync_of_ledger_pass (l : Ledger)
    (fuel : Nat) (hpass : ledgerAuditPass l fuel = true) :
    (∀ (t : TheoremEntry), t ∈ l.theorems →
      t.id ∈ l.manifestIds) ∧
    (∀ (i : Nat), i ∈ l.manifestIds →
      ∃ (t : TheoremEntry), t ∈ l.theorems ∧ t.id = i) := by
  have hsync : manifestSync l = true := by
    have h := hpass
    simp only [ledgerAuditPass, Bool.and_eq_true_iff] at h
    exact h.1.1.2
  have hboth := hsync
  simp only [manifestSync, Bool.and_eq_true_iff,
    List.all_eq_true] at hboth
  refine ⟨fun (t : TheoremEntry) (ht : t ∈ l.theorems) => ?_,
    fun (i : Nat) (hi : i ∈ l.manifestIds) => ?_⟩
  · have hmem := hboth.1 t ht
    exact (List.contains_iff_mem).mp hmem
  · have hmem := hboth.2 i hi
    have hmem' : i ∈ l.theorems.map
        (fun (t : TheoremEntry) => t.id) :=
      (List.contains_iff_mem).mp hmem
    obtain ⟨t, ht, hti⟩ := List.mem_map.mp hmem'
    exact ⟨t, ht, hti⟩

#print axioms GlobalAssumptionAndDependencyAudit.manifest_sync_of_ledger_pass

/-- **A passing entry carries its discharge flags.** Witness,
NEGATIVE and satisfiability are conjuncts of the audit, so a
passing entry has all three; none can be dropped silently while
keeping the pass. -/
theorem flags_of_theorem_pass (l : Ledger) (fuel : Nat)
    (t : TheoremEntry)
    (hpass : theoremAuditPass l fuel t = true) :
    t.hasWitness = true ∧ t.hasNegative = true ∧
      t.hypothesisSatisfiable = true := by
  have h := hpass
  simp only [theoremAuditPass, Bool.and_eq_true_iff] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

#print axioms GlobalAssumptionAndDependencyAudit.flags_of_theorem_pass

/-! ## The witness ledger -/

/-- Witness ledger at concrete numbers. Assumptions: `1`
supplied and discharged, `2` derived by theorem `101` and
discharged, `3` a discharged NEGATIVE boundary, `4` a recorded
open gap. Theorems: `101` a proved lemma resting on `1` and
`2`; `102` a NEGATIVE boundary theorem depending on `101` and
resting on `3`; `103` a partial capstone depending on `101` and
`102` and resting on the open gap `4`. The manifest lists all
three theorems. -/
def witnessLedger : Ledger where
  assumptions :=
    [ { id := 1
        name := "positive parameters"
        kind := AssumptionKind.supplied
        discharged := true
        derivationDeps := [] },
      { id := 2
        name := "derived clearing price"
        kind := AssumptionKind.derived
        discharged := true
        derivationDeps := [101] },
      { id := 3
        name := "two-cycle boundary"
        kind := AssumptionKind.negativeBoundary
        discharged := true
        derivationDeps := [102] },
      { id := 4
        name := "canonical join"
        kind := AssumptionKind.openGap
        discharged := false
        derivationDeps := [] } ]
  theorems :=
    [ { id := 101
        name := "derived price lemma"
        label := StageLabel.provedLabel
        assumptionIds := [1, 2]
        dependencyIds := []
        axiomNames := ["propext", "Quot.sound"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true },
      { id := 102
        name := "boundary negative"
        label := StageLabel.negativeLabel
        assumptionIds := [3]
        dependencyIds := [101]
        axiomNames := ["Classical.choice"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true },
      { id := 103
        name := "closure capstone"
        label := StageLabel.partialLabel
        assumptionIds := [4]
        dependencyIds := [101, 102]
        axiomNames := ["propext", "Classical.choice", "Quot.sound"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true } ]
  manifestIds := [101, 102, 103]

#print axioms GlobalAssumptionAndDependencyAudit.witnessLedger

/-- **Non-vacuity witness.** The witness ledger passes the
whole audit at fuel `10`: every label honest (the partial
capstone rests on the recorded open gap, the proved lemma and
the NEGATIVE theorem have clean closures), manifest
synchronised, no duplicate identifiers. The capstone's
transitive assumptions are exactly the four recorded ones, in
closure order; the supplied-versus-derived counts are one of
each kind; the capstone reaches all three theorems, so there
are no orphans relative to it; changing the proved lemma
impacts all three theorems and changing the capstone impacts
only itself; and the ranking `103 ↦ 3, 102 ↦ 2, 101 ↦ 1`
respects every recorded dependency edge. -/
theorem audit_witness :
    ledgerAuditPass witnessLedger 10 = true ∧
    manifestSync witnessLedger = true ∧
    transitiveAssumptionIds witnessLedger 10 103 = [4, 3, 1, 2] ∧
    suppliedCount witnessLedger = 1 ∧
    derivedCount witnessLedger = 1 ∧
    openCount witnessLedger = 1 ∧
    negativeCount witnessLedger = 1 ∧
    orphanIds witnessLedger 10 103 = [] ∧
    impactedIds witnessLedger 10 101 = [101, 102, 103] ∧
    impactedIds witnessLedger 10 103 = [103] ∧
    rankRespects
      (fun (i : Nat) => if i == 103 then 3
        else if i == 102 then 2 else 1)
      [(103, 101), (103, 102), (102, 101)] = true := by
  set_option maxRecDepth 8192 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms GlobalAssumptionAndDependencyAudit.audit_witness

/-! ## Failure modes -/

/-- Hidden-assumption ledger: theorem `201` is labelled proved
and rests directly only on the clean derived assumption `1`,
but depends on theorem `202`, which rests on the open gap `2`.
Every direct list of `201` is clean; its closure is not. -/
def hiddenLedger : Ledger where
  assumptions :=
    [ { id := 1
        name := "derived price"
        kind := AssumptionKind.derived
        discharged := true
        derivationDeps := [201] },
      { id := 2
        name := "unrecorded join"
        kind := AssumptionKind.openGap
        discharged := false
        derivationDeps := [] } ]
  theorems :=
    [ { id := 201
        name := "headline proved"
        label := StageLabel.provedLabel
        assumptionIds := [1]
        dependencyIds := [202]
        axiomNames := ["propext"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true },
      { id := 202
        name := "supporting lemma"
        label := StageLabel.partialLabel
        assumptionIds := [2]
        dependencyIds := []
        axiomNames := ["propext"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true } ]
  manifestIds := [201, 202]

#print axioms GlobalAssumptionAndDependencyAudit.hiddenLedger

/-- **NEGATIVE, headline: a one-hop audit is fooled, the
closure audit is not.** In `hiddenLedger` the headline theorem
`201` carries a proved label and passes the direct-assumption
check, yet rests through `202` on an open gap: the transitive
check fails, its label is dishonest, its per-theorem audit
fails, and the whole-ledger audit fails. Any audit that reads
only direct assumption lists certifies this ledger as proved.
The per-final-theorem audit must therefore be a closure audit,
which is the gap this stage closes at specification level. -/
theorem hidden_assumption_NEGATIVE :
    (match theoremById hiddenLedger 201 with
     | some t => directAssumptionsClean hiddenLedger t
     | none => false) = true ∧
    (match theoremById hiddenLedger 201 with
     | some t => allTransitiveAssumptionsClean hiddenLedger 10 t
     | none => true) = false ∧
    (match theoremById hiddenLedger 201 with
     | some t => labelHonest hiddenLedger 10 t
     | none => true) = false ∧
    (match theoremById hiddenLedger 201 with
     | some t => theoremAuditPass hiddenLedger 10 t
     | none => true) = false ∧
    ledgerAuditPass hiddenLedger 10 = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms GlobalAssumptionAndDependencyAudit.hidden_assumption_NEGATIVE

/-- **NEGATIVE: the recorded failure modes.** Each leg is a
ledger or entry that a weaker audit would pass. (i) Stale
manifest: the witness theorems all pass, but a manifest missing
the capstone fails synchronisation and the whole-ledger audit.
(ii) Unlisted assumption: resting on identifier `99`, which no
entry records, fails the listing and direct checks. (iii)
Unlisted dependency: depending on theorem `999`, which no entry
records, fails the dependency listing check. (iv) A derived
assumption naming no deriving theorem is not clean, and neither
is a supplied assumption that is not discharged. (v) A
non-standard axiom name fails the axiom check. (vi) Duplicate
theorem identifiers fail the duplicate check. (vii) Relative to
the proved lemma `101`, the boundary theorem and the capstone
are orphans: unwired into that final theorem, whatever their
own status. -/
theorem audit_failure_modes_NEGATIVE :
    manifestSync { witnessLedger with
      manifestIds := [101, 102] } = false ∧
    ledgerAuditPass { witnessLedger with
      manifestIds := [101, 102] } 10 = false ∧
    assumptionsListed
      { witnessLedger with
        theorems :=
          [ { id := 101
              name := "derived price lemma"
              label := StageLabel.provedLabel
              assumptionIds := [99]
              dependencyIds := []
              axiomNames := ["propext"]
              hasWitness := true
              hasNegative := true
              hypothesisSatisfiable := true } ] }
      10
      { id := 101
        name := "derived price lemma"
        label := StageLabel.provedLabel
        assumptionIds := [99]
        dependencyIds := []
        axiomNames := ["propext"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true } = false ∧
    dependenciesListed
      { witnessLedger with
        theorems :=
          [ { id := 101
              name := "derived price lemma"
              label := StageLabel.provedLabel
              assumptionIds := [1]
              dependencyIds := [999]
              axiomNames := ["propext"]
              hasWitness := true
              hasNegative := true
              hypothesisSatisfiable := true } ] }
      10
      { id := 101
        name := "derived price lemma"
        label := StageLabel.provedLabel
        assumptionIds := [1]
        dependencyIds := [999]
        axiomNames := ["propext"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true } = false ∧
    assumptionClean
      { id := 5
        name := "derived without derivation"
        kind := AssumptionKind.derived
        discharged := true
        derivationDeps := [] } = false ∧
    assumptionClean
      { id := 6
        name := "supplied not discharged"
        kind := AssumptionKind.supplied
        discharged := false
        derivationDeps := [] } = false ∧
    axiomsClean
      { id := 104
        name := "entry with extra foundation"
        label := StageLabel.provedLabel
        assumptionIds := []
        dependencyIds := []
        axiomNames := ["propext", "sorryAx"]
        hasWitness := true
        hasNegative := true
        hypothesisSatisfiable := true } = false ∧
    noDuplicateTheoremIds
      { witnessLedger with
        theorems := witnessLedger.theorems ++
          [ { id := 101
              name := "duplicate lemma"
              label := StageLabel.provedLabel
              assumptionIds := []
              dependencyIds := []
              axiomNames := []
              hasWitness := true
              hasNegative := true
              hypothesisSatisfiable := true } ] } = false ∧
    orphanIds witnessLedger 10 101 = [102, 103] := by
  set_option maxRecDepth 8192 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms GlobalAssumptionAndDependencyAudit.audit_failure_modes_NEGATIVE


/-- **Headline witness.** Manifest synchronisation and the
proved label closure applied to the witness ledger at fuel
ten. Theorem 103 is in the manifest. Assumption 1 is in the
closure of theorem 101. That assumption is clean. -/
theorem audit_headline_witness :
    (103 ∈ witnessLedger.manifestIds) ∧
      ∃ (a : AssumptionEntry),
        assumptionById witnessLedger 1 = some a ∧
          assumptionClean a = true := by
  have hsync := manifest_sync_of_ledger_pass witnessLedger 10
    audit_witness.1
  have hclean := proved_label_transitive_clean witnessLedger 10
    { id := 101
      name := "derived price lemma"
      label := StageLabel.provedLabel
      assumptionIds := [1, 2]
      dependencyIds := []
      axiomNames := ["propext", "Quot.sound"]
      hasWitness := true
      hasNegative := true
      hypothesisSatisfiable := true }
    rfl (by decide) 1 (by decide)
  have h103 := hsync.1
    { id := 103
      name := "closure capstone"
      label := StageLabel.partialLabel
      assumptionIds := [4]
      dependencyIds := [101, 102]
      axiomNames := ["propext", "Classical.choice", "Quot.sound"]
      hasWitness := true
      hasNegative := true
      hypothesisSatisfiable := true }
    (by decide)
  exact ⟨h103, hclean⟩

#print axioms GlobalAssumptionAndDependencyAudit.audit_headline_witness

end GlobalAssumptionAndDependencyAudit
