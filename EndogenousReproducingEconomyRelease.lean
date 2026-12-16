/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousReproducingEconomy
import InfiniteCapstone

/-!
# Endogenous reproducing economy release (Stage 1366)

Milestone 10, architecture and release; the capstone target of
the closure programme 1317–1366. The closure map records this
target as new: release machinery exists (squash, pages, a notes
draft), and the gap is the synthesis release after the primary
target 1331 (infinite reproducing economy) and 1346
(institutional), with the DOI decision still open and not to be
invented. This stage does not perform that release and does not
claim it. It formalises, inside Lean, exactly what the synthesis
release would have to establish, so that the eventual release is
checked against stated criteria rather than asserted: every
required milestone covered and nothing beyond them claimed, the
version advancing past the released v2.30, the tag matching the
citation version string, the DOI decision recorded (whichever
way it is taken; no DOI is chosen or invented here), release
notes present rather than drafted, the scope stated, no complete
economy claimed, no PARTIAL stage mislabelled as proved, no
build errors, no remaining `sorry`, and the verification
manifest current at the frontier.

The supplied position is concrete. The README records v2.30 as
released; `CITATION.cff` still carries version "2.29" and a DOI
whose concept-versus-version choice is open; the verification
manifest stops at Stage 1146 against a landed frontier beyond
it; and none of the required milestones 1321, 1331, 1346, 1362,
1363, 1364, 1365 is integrated — they are drafts, and nothing
from an unintegrated draft is imported here. `currentEvidence`
states that position as a record and the theorems below prove it
is not release-ready, with all seven milestones missing. Those
numbers are supplied documentation state, not build outcomes.

**Results.**

* `requiredMilestones`: the seven milestone stages the synthesis
  release must cover — 1321 (deterministic endogenous
  equilibrium), 1331 (infinite reproducing economy, the primary
  release target), 1346 (institutional), 1362 (canonical model
  architecture), 1363 (global assumption and dependency audit),
  1364 (full formal verification freeze) and 1365 (end-to-end
  economic case study) — with its membership characterisation
  and cardinality.
* `ReleaseEvidence` / `ReleaseReady`: the evidence record
  (covered and required milestone sets, previous and proposed
  version minors, tag and citation version strings, DOI-decision,
  notes, scope and complete-economy flags, mislabelled-PARTIAL,
  error and `sorry` counts, manifest and frontier positions) and
  the twelve-leg release predicate over it, each field on its
  own line with its own type.
* `release_ready_iff`: release readiness is exactly the
  conjunction of its twelve legs, so no leg can be silently
  dropped or added. `release_covered_eq_required`: a
  release-ready covered set equals the required set.
  `release_all_milestones_covered` and
  `release_primary_covered`: readiness covers every required
  milestone, 1331 in particular. `release_synthesis`: the
  headline consequences in one statement.
* Necessity of every leg, as NEGATIVE results: a missing
  milestone cannot release (`missing_milestone_not_release`, and
  the primary target specifically,
  `missing_primary_not_release`), an orphan covered milestone
  cannot release (`orphan_milestone_not_release`), a version
  that does not advance past the released one cannot release
  (`version_not_advancing_not_release`), a tag disagreeing with
  the citation version cannot release
  (`tag_mismatch_not_release`), an unrecorded DOI decision
  cannot release (`doi_undecided_not_release`), drafted-but-
  absent notes cannot release (`notes_absent_not_release`), an
  unstated scope cannot release (`scope_unstated_not_release`),
  claiming a complete economy cannot release
  (`no_complete_economy_claim_NEGATIVE`), a mislabelled PARTIAL
  stage cannot release (`mislabelled_partial_not_release`),
  positive error or `sorry` counts cannot release
  (`errors_not_release`, `sorry_not_release`), and a stale
  manifest cannot release (`manifest_stale_not_release`).
* `missingMilestones` and its arithmetic: the missing set is
  required minus covered; it is empty exactly under coverage
  (`missing_empty_iff`), under exactness its card is the
  difference of the cards (`missing_card`), a proper covered
  set leaves a positive missing count
  (`missing_pos_of_proper`), and completing a missing required
  milestone strictly decreases the missing count
  (`missing_card_lt_of_complete`).
* The concrete current state: `currentEvidence` (nothing
  covered, version minor 30 against released 30, tag "v2.30"
  against citation version "2.29", DOI decision unrecorded,
  notes absent, manifest at 1146 against frontier 1290, scope
  stated, no complete economy claimed, labels honest, counts
  zero) is not release-ready (`current_not_release`), is missing
  exactly seven milestones (`current_missing_card`), fails the
  six named legs (`current_failing_legs`) and satisfies the
  other six (`current_other_legs`), so the repairs are named,
  not general.
* Release dynamics: adding a required milestone the evidence
  does not cover breaks a release
  (`extend_required_breaks_release`, NEGATIVE); enlarging the
  covered set preserves coverage but an orphan addition breaks
  exactness (`cover_more_preserves_coverage`,
  `orphan_addition_breaks_exactness`, NEGATIVE); presenting the
  same evidence at the already-released version is not a release
  (`release_not_at_released_version`, NEGATIVE). A release is a
  property of a versioned head, not of a programme.
* Two landed exemplars of what the synthesis release would
  publish, cited at numbers, not re-derived: Stage 1186
  `EndogenousReproducingEconomy.worked_example_wave4` giving the
  stationary tuple `Kstar = 8`, `Cstar = 4`, `Ystar = 16`
  (`exemplar_reproducing`), and Stage 1276
  `InfiniteCapstone.infinite_capstone_witness` giving an
  infinite-horizon assumptions package whose stationary stocks
  are `K = 1`, `Kc = 1` (`exemplar_infinite`).
* `release_witness` (non-vacuity): a concrete evidence record
  discharging all twelve legs, alongside the current record
  failing, the missing count at the supplied numbers, milestone
  completion strictly reducing that count, and both landed
  exemplars at numbers, so the predicate is neither vacuous nor
  automatically satisfied.

**Built on.** Stage 1186 (`EndogenousReproducingEconomy`,
`worked_example_wave4`; the stationary functions
`StationaryPartialDepreciationComputeGE.Kstar`, `Cstar` and
`Ystar` it evaluates) and Stage 1276 (`InfiniteCapstone`,
`infinite_capstone_witness`, `InfiniteAssumptions`), signatures
grep-verified in the landed modules, the only imports. Supplied
documentation state, read directly: the README (v2.30
released), `CITATION.cff` (version "2.29", a DOI present, the
concept-versus-version choice open), the verification manifest
position (Stage 1146) against the landed frontier (1290), and
the closure map row for 1366 (synthesis release after 1331 and
1346; DOI decision open, do not invent). Stages 1321, 1331,
1346 and 1362–1365 are required milestones and prose neighbours
only; nothing from an unintegrated draft is imported.

**Status: PARTIAL.** The release criteria, the necessity of
each leg, the missing-milestone arithmetic, the release
dynamics and the current position stated as a record are
proved. The release itself is not achieved and not claimed:
no required milestone is integrated, the version has not
advanced past v2.30, the citation version still reads "2.29",
the DOI decision is unrecorded, the notes are a draft, and the
manifest is stale. The gap is integration, a green build and
release mechanics, not further theorem-proving about the
criteria.

**Not claimed.** That any build is green; that any required
milestone is integrated, proved or release-ready; that a
complete economy has been formalised — the predicate expressly
excludes claiming one, and the landed exemplars are a
stationary worked example and an assumptions package with
supplied legs, not a complete economy; that any particular DOI
should be used, or that the DOI in `CITATION.cff` is the right
one to cite for the synthesis release; that satisfying
`ReleaseReady` for a record proves the record faithfully
describes a real repository state. The record is supplied; the
criteria over it are derived. Empirical validity of anything.
-/

namespace EndogenousReproducingEconomyRelease

/-- The milestone stages the synthesis release must cover:
1321 deterministic endogenous equilibrium, 1331 infinite
reproducing economy (the primary release target), 1346
institutional, 1362 canonical model architecture, 1363 global
assumption and dependency audit, 1364 full formal verification
freeze, 1365 end-to-end economic case study. -/
def requiredMilestones : Finset ℕ :=
  {1321, 1331, 1346, 1362, 1363, 1364, 1365}

#print axioms EndogenousReproducingEconomyRelease.requiredMilestones

/-- Membership in the required milestone set is exactly being
one of the seven named stages. -/
theorem mem_requiredMilestones_iff (s : ℕ) :
    (s ∈ requiredMilestones ↔
      (s = 1321 ∨ s = 1331 ∨ s = 1346 ∨ s = 1362 ∨
        s = 1363 ∨ s = 1364 ∨ s = 1365)) := by
  simp [requiredMilestones]

#print axioms
  EndogenousReproducingEconomyRelease.mem_requiredMilestones_iff

/-- The synthesis release must cover exactly seven milestone
stages. -/
theorem requiredMilestones_card : requiredMilestones.card = 7 := by
  decide

#print axioms
  EndogenousReproducingEconomyRelease.requiredMilestones_card

/-- The primary release target, Stage 1331, is required: a
synthesis release that skipped it would not be the release the
closure map describes. -/
theorem primary_required : 1331 ∈ requiredMilestones := by
  decide

#print axioms EndogenousReproducingEconomyRelease.primary_required

/-- The evidence record a release is judged on. Milestone sets
are finite sets of stage numbers; version minors are the minor
component of the released and proposed versions (30 for v2.30);
the tag and citation version are strings; the four flags record
whether the DOI decision has been taken and recorded, whether
release notes are present in the release, whether the scope is
stated, and whether a complete economy is claimed; the counts
and manifest positions are as reported. Every field is supplied
data; nothing in the record is derived. Each field on its own
line with its own type. -/
structure ReleaseEvidence where
  covered : Finset ℕ
  required : Finset ℕ
  prevMinor : ℕ
  minor : ℕ
  tag : String
  versionString : String
  doiDecisionRecorded : Bool
  notesPresent : Bool
  scopeStated : Bool
  completeEconomyClaimed : Bool
  mislabelledPartial : ℕ
  errorCount : ℕ
  sorryCount : ℕ
  manifestFrontier : ℕ
  frontier : ℕ

#print axioms EndogenousReproducingEconomyRelease.ReleaseEvidence

/-- Release readiness: the twelve legs the synthesis release
must establish over an evidence record. Coverage and exactness
of the covered milestones against the required ones, version
advance past the released version, tag matching the citation
version string, DOI decision recorded, notes present, scope
stated, no complete economy claimed, no PARTIAL stage
mislabelled as proved, zero errors, zero `sorry`, and the
manifest current at the frontier. Each field on its own line
with its own type. -/
structure ReleaseReady (e : ReleaseEvidence) : Prop where
  milestones_cover : e.required ⊆ e.covered
  milestones_exact : e.covered ⊆ e.required
  version_advances : e.prevMinor < e.minor
  tag_matches : e.tag = e.versionString
  doi_recorded : e.doiDecisionRecorded = true
  notes_present : e.notesPresent = true
  scope_stated : e.scopeStated = true
  no_complete_claim : e.completeEconomyClaimed = false
  labels_honest : e.mislabelledPartial = 0
  no_errors : e.errorCount = 0
  no_sorry : e.sorryCount = 0
  manifest_current : e.manifestFrontier = e.frontier

#print axioms EndogenousReproducingEconomyRelease.ReleaseReady

/-- **Release readiness is exactly its legs.** The predicate is
the conjunction of the twelve stated conditions, so a release
claim can neither drop a leg nor smuggle in an extra
requirement. -/
theorem release_ready_iff (e : ReleaseEvidence) :
    (ReleaseReady e ↔
      (e.required ⊆ e.covered ∧ e.covered ⊆ e.required ∧
        e.prevMinor < e.minor ∧ e.tag = e.versionString ∧
        e.doiDecisionRecorded = true ∧ e.notesPresent = true ∧
        e.scopeStated = true ∧
        e.completeEconomyClaimed = false ∧
        e.mislabelledPartial = 0 ∧ e.errorCount = 0 ∧
        e.sorryCount = 0 ∧
        e.manifestFrontier = e.frontier)) := by
  constructor
  · intro h
    exact ⟨h.milestones_cover, h.milestones_exact,
      h.version_advances, h.tag_matches, h.doi_recorded,
      h.notes_present, h.scope_stated, h.no_complete_claim,
      h.labels_honest, h.no_errors, h.no_sorry,
      h.manifest_current⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

#print axioms EndogenousReproducingEconomyRelease.release_ready_iff

/-- A release-ready covered set equals the required set:
coverage plus exactness is equality, so the release claims
neither less nor more than the milestone list. -/
theorem release_covered_eq_required {e : ReleaseEvidence}
    (h : ReleaseReady e) : e.covered = e.required :=
  Finset.Subset.antisymm h.milestones_exact h.milestones_cover

#print axioms
  EndogenousReproducingEconomyRelease.release_covered_eq_required

/-- A release-ready record covers every required milestone,
stated stage by stage against the closure map list. -/
theorem release_all_milestones_covered {e : ReleaseEvidence}
    (h : ReleaseReady e)
    (hr : e.required = requiredMilestones) :
    1321 ∈ e.covered ∧ 1331 ∈ e.covered ∧ 1346 ∈ e.covered ∧
      1362 ∈ e.covered ∧ 1363 ∈ e.covered ∧ 1364 ∈ e.covered ∧
      1365 ∈ e.covered := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact h.milestones_cover (by rw [hr]; simp [requiredMilestones])

#print axioms
  EndogenousReproducingEconomyRelease.release_all_milestones_covered

/-- A release-ready record covers the primary target 1331 in
particular: the synthesis release is after 1331, not instead
of it. -/
theorem release_primary_covered {e : ReleaseEvidence}
    (h : ReleaseReady e)
    (hr : e.required = requiredMilestones) :
    1331 ∈ e.covered :=
  h.milestones_cover (by rw [hr]; exact primary_required)

#print axioms
  EndogenousReproducingEconomyRelease.release_primary_covered

/-- **Synthesis consequences.** A release-ready record against
the required milestone list covers the primary target, advances
the version, has the DOI decision recorded, claims no complete
economy and mislabels no PARTIAL stage: the headline content of
the capstone release in one statement. -/
theorem release_synthesis {e : ReleaseEvidence}
    (h : ReleaseReady e)
    (hr : e.required = requiredMilestones) :
    1331 ∈ e.covered ∧ e.prevMinor < e.minor ∧
      e.doiDecisionRecorded = true ∧
      e.completeEconomyClaimed = false ∧
      e.mislabelledPartial = 0 :=
  ⟨release_primary_covered h hr, h.version_advances,
    h.doi_recorded, h.no_complete_claim, h.labels_honest⟩

#print axioms EndogenousReproducingEconomyRelease.release_synthesis

/-- **NEGATIVE: a missing milestone cannot release.** If some
required stage is not covered, no other leg can compensate:
coverage fails and the record is not release-ready, whatever
the version or notes say. -/
theorem missing_milestone_not_release {e : ReleaseEvidence}
    {s : ℕ} (hs : s ∈ e.required) (hc : s ∉ e.covered) :
    ¬ ReleaseReady e := by
  intro h
  exact hc (h.milestones_cover hs)

#print axioms
  EndogenousReproducingEconomyRelease.missing_milestone_not_release

/-- **NEGATIVE: missing the primary target cannot release.**
The concrete case the closure map names: without 1331 covered
there is no synthesis release, even if every later milestone
were in place. -/
theorem missing_primary_not_release {e : ReleaseEvidence}
    (hr : e.required = requiredMilestones)
    (hc : 1331 ∉ e.covered) : ¬ ReleaseReady e :=
  missing_milestone_not_release
    (by rw [hr]; exact primary_required) hc

#print axioms
  EndogenousReproducingEconomyRelease.missing_primary_not_release

/-- **NEGATIVE: an orphan covered milestone cannot release.**
Claiming a stage outside the required list breaks exactness; a
padded milestone list is as disqualifying as a short one. -/
theorem orphan_milestone_not_release {e : ReleaseEvidence}
    {s : ℕ} (hs : s ∈ e.covered) (hr : s ∉ e.required) :
    ¬ ReleaseReady e := by
  intro h
  exact hr (h.milestones_exact hs)

#print axioms
  EndogenousReproducingEconomyRelease.orphan_milestone_not_release

/-- **NEGATIVE: a version that does not advance cannot
release.** Reissuing at or below the released minor is not a
new release, however much work the record describes. -/
theorem version_not_advancing_not_release {e : ReleaseEvidence}
    (h : e.minor ≤ e.prevMinor) : ¬ ReleaseReady e := by
  intro hf
  exact not_lt.mpr h hf.version_advances

#print axioms
  EndogenousReproducingEconomyRelease.version_not_advancing_not_release

/-- **NEGATIVE: a tag disagreeing with the citation version
cannot release.** The tagged version and the version a reader
is told to cite must be the same string. -/
theorem tag_mismatch_not_release {e : ReleaseEvidence}
    (h : e.tag ≠ e.versionString) : ¬ ReleaseReady e := by
  intro hf
  exact h hf.tag_matches

#print axioms
  EndogenousReproducingEconomyRelease.tag_mismatch_not_release

/-- **NEGATIVE: an unrecorded DOI decision cannot release.**
The concept-versus-version DOI choice must be taken and
recorded before the synthesis release; this stage records the
requirement and does not take the decision. -/
theorem doi_undecided_not_release {e : ReleaseEvidence}
    (h : e.doiDecisionRecorded = false) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.doi_recorded] at h
  exact Bool.noConfusion h

#print axioms
  EndogenousReproducingEconomyRelease.doi_undecided_not_release

/-- **NEGATIVE: absent release notes cannot release.** A notes
draft outside the release does not discharge the leg; the
notes must be present in what is released. -/
theorem notes_absent_not_release {e : ReleaseEvidence}
    (h : e.notesPresent = false) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.notes_present] at h
  exact Bool.noConfusion h

#print axioms
  EndogenousReproducingEconomyRelease.notes_absent_not_release

/-- **NEGATIVE: an unstated scope cannot release.** What the
release does and does not establish must be stated in the
release itself. -/
theorem scope_unstated_not_release {e : ReleaseEvidence}
    (h : e.scopeStated = false) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.scope_stated] at h
  exact Bool.noConfusion h

#print axioms
  EndogenousReproducingEconomyRelease.scope_unstated_not_release

/-- **NEGATIVE: no complete economy claim.** A record claiming
a complete economy cannot release under these criteria: the
synthesis release publishes milestone results with stated
scope, and a completeness claim over the whole economy is
exactly what the criteria exclude. -/
theorem no_complete_economy_claim_NEGATIVE {e : ReleaseEvidence}
    (h : e.completeEconomyClaimed = true) :
    ¬ ReleaseReady e := by
  intro hf
  rw [hf.no_complete_claim] at h
  exact Bool.noConfusion h

#print axioms
  EndogenousReproducingEconomyRelease.no_complete_economy_claim_NEGATIVE

/-- A release-ready record does not claim a complete economy,
stated positively: readiness and the completeness claim are
incompatible, not merely unconnected. -/
theorem release_no_complete_claim {e : ReleaseEvidence}
    (h : ReleaseReady e) :
    e.completeEconomyClaimed ≠ true := by
  rw [h.no_complete_claim]
  decide

#print axioms
  EndogenousReproducingEconomyRelease.release_no_complete_claim

/-- **NEGATIVE: a mislabelled PARTIAL stage cannot release.**
One stage labelled proved beyond what its proof earns
disqualifies the record; honest labels are a release leg, not
documentation polish. -/
theorem mislabelled_partial_not_release {e : ReleaseEvidence}
    (h : 0 < e.mislabelledPartial) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.labels_honest] at h
  exact lt_irrefl 0 h

#print axioms
  EndogenousReproducingEconomyRelease.mislabelled_partial_not_release

/-- **NEGATIVE: build errors cannot release.** A positive
error count disqualifies the record outright. -/
theorem errors_not_release {e : ReleaseEvidence}
    (h : 0 < e.errorCount) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.no_errors] at h
  exact lt_irrefl 0 h

#print axioms EndogenousReproducingEconomyRelease.errors_not_release

/-- **NEGATIVE: a remaining `sorry` cannot release.** A
positive `sorry` count disqualifies the record outright,
however complete the milestone list is. -/
theorem sorry_not_release {e : ReleaseEvidence}
    (h : 0 < e.sorryCount) : ¬ ReleaseReady e := by
  intro hf
  rw [hf.no_sorry] at h
  exact lt_irrefl 0 h

#print axioms EndogenousReproducingEconomyRelease.sorry_not_release

/-- **NEGATIVE: a stale manifest cannot release.** Evidence
harvested behind the frontier does not certify the frontier;
the manifest must be regenerated to the release head. -/
theorem manifest_stale_not_release {e : ReleaseEvidence}
    (h : e.manifestFrontier ≠ e.frontier) :
    ¬ ReleaseReady e := by
  intro hf
  exact h hf.manifest_current

#print axioms
  EndogenousReproducingEconomyRelease.manifest_stale_not_release

/-- The milestones a record is missing against its required
list. -/
def missingMilestones (e : ReleaseEvidence) : Finset ℕ :=
  e.required \ e.covered

#print axioms EndogenousReproducingEconomyRelease.missingMilestones

/-- The missing set is empty exactly under coverage: nothing
missing is the same statement as the covered set covering the
required list. -/
theorem missing_empty_iff (e : ReleaseEvidence) :
    (missingMilestones e = ∅ ↔ e.required ⊆ e.covered) := by
  simp [missingMilestones, Finset.sdiff_eq_empty_iff_subset]

#print axioms EndogenousReproducingEconomyRelease.missing_empty_iff

/-- Under exactness, the missing count is the difference of
the two cards: each missing milestone is counted once and no
other stage is. -/
theorem missing_card {e : ReleaseEvidence}
    (h : e.covered ⊆ e.required) :
    (missingMilestones e).card =
      e.required.card - e.covered.card :=
  Finset.card_sdiff_of_subset h

#print axioms EndogenousReproducingEconomyRelease.missing_card

/-- A covered set strictly inside the required list leaves a
positive missing count: partial milestone coverage is never a
rounding matter. -/
theorem missing_pos_of_proper {e : ReleaseEvidence}
    (h : e.covered ⊂ e.required) :
    0 < (missingMilestones e).card := by
  rw [missing_card h.subset]
  have hcard : e.covered.card < e.required.card :=
    Finset.card_lt_card h
  omega

#print axioms
  EndogenousReproducingEconomyRelease.missing_pos_of_proper

/-- A release-ready record has no missing milestones. -/
theorem release_missing_empty {e : ReleaseEvidence}
    (h : ReleaseReady e) : missingMilestones e = ∅ :=
  (missing_empty_iff e).mpr h.milestones_cover

#print axioms
  EndogenousReproducingEconomyRelease.release_missing_empty

/-- A release-ready covered set and required list have the
same card: against the closure map list, a release covers
exactly seven milestones. -/
theorem release_covered_card {e : ReleaseEvidence}
    (h : ReleaseReady e)
    (hr : e.required = requiredMilestones) :
    e.covered.card = 7 := by
  rw [release_covered_eq_required h, hr, requiredMilestones_card]

#print axioms EndogenousReproducingEconomyRelease.release_covered_card

/-- **NEGATIVE: coverage without exactness is not a release.**
A covered set strictly containing the required list covers it
and still cannot release; over-claiming is orphanhood, here as
a single statement. -/
theorem overcovered_not_release {e : ReleaseEvidence}
    (h : e.required ⊂ e.covered) : ¬ ReleaseReady e := by
  obtain ⟨s, hs, hr⟩ := Finset.exists_of_ssubset h
  exact orphan_milestone_not_release hs hr

#print axioms
  EndogenousReproducingEconomyRelease.overcovered_not_release

/-- **NEGATIVE: exactness without coverage is not a release.**
A covered set strictly inside the required list claims nothing
extra and still cannot release. Together with
`overcovered_not_release` this pins the covered set to equality
with the required list from both sides. -/
theorem undercovered_not_release {e : ReleaseEvidence}
    (h : e.covered ⊂ e.required) : ¬ ReleaseReady e := by
  obtain ⟨s, hs, hc⟩ := Finset.exists_of_ssubset h
  exact missing_milestone_not_release hs hc

#print axioms
  EndogenousReproducingEconomyRelease.undercovered_not_release

/-- The supplied current position as a record: no required
milestone integrated, version minor 30 against released v2.30,
tag "v2.30" against citation version "2.29", DOI decision
unrecorded, release notes absent (a draft exists outside the
release), scope stated, no complete economy claimed, labels
honest, error and `sorry` counts zero as recorded here, and
the manifest at Stage 1146 against frontier 1290. The numbers
are supplied documentation state, not a build outcome. -/
def currentEvidence : ReleaseEvidence where
  covered := ∅
  required := requiredMilestones
  prevMinor := 30
  minor := 30
  tag := "v2.30"
  versionString := "2.29"
  doiDecisionRecorded := false
  notesPresent := false
  scopeStated := true
  completeEconomyClaimed := false
  mislabelledPartial := 0
  errorCount := 0
  sorryCount := 0
  manifestFrontier := 1146
  frontier := 1290

#print axioms EndogenousReproducingEconomyRelease.currentEvidence

/-- **NEGATIVE: the current record is not release-ready.**
Stage 1331 is required and not covered, so coverage fails and
no synthesis release can be declared over this record. -/
theorem current_not_release : ¬ ReleaseReady currentEvidence :=
  missing_primary_not_release rfl (by decide)

#print axioms EndogenousReproducingEconomyRelease.current_not_release

/-- The current record is missing exactly seven milestones:
the whole required list, since none of it is integrated. -/
theorem current_missing_card :
    (missingMilestones currentEvidence).card = 7 := by
  simp [missingMilestones, currentEvidence, requiredMilestones]

#print axioms
  EndogenousReproducingEconomyRelease.current_missing_card

/-- The six failing legs of the current record, named:
milestone coverage, version advance, tag agreement, DOI
decision, notes presence and manifest currency. Each is a
named repair, and each alone already blocks the release. -/
theorem current_failing_legs :
    ¬ currentEvidence.required ⊆ currentEvidence.covered ∧
    ¬ currentEvidence.prevMinor < currentEvidence.minor ∧
    currentEvidence.tag ≠ currentEvidence.versionString ∧
    currentEvidence.doiDecisionRecorded = false ∧
    currentEvidence.notesPresent = false ∧
    currentEvidence.manifestFrontier ≠
      currentEvidence.frontier := by
  refine ⟨?_, by decide, by decide, rfl, rfl, by decide⟩
  intro hsub
  have h1331 : 1331 ∈ currentEvidence.covered :=
    hsub (by decide)
  exact (by decide : 1331 ∉ currentEvidence.covered) h1331

#print axioms
  EndogenousReproducingEconomyRelease.current_failing_legs

/-- The six satisfied legs of the current record: exactness
(nothing extra claimed), scope stated, no complete economy
claimed, honest labels, and zero error and `sorry` counts as
recorded. The obstruction is the six failing legs, not the
criteria. -/
theorem current_other_legs :
    currentEvidence.covered ⊆ currentEvidence.required ∧
    currentEvidence.scopeStated = true ∧
    currentEvidence.completeEconomyClaimed = false ∧
    currentEvidence.mislabelledPartial = 0 ∧
    currentEvidence.errorCount = 0 ∧
    currentEvidence.sorryCount = 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  decide

#print axioms EndogenousReproducingEconomyRelease.current_other_legs

/-- Completing a milestone: the same evidence with one more
stage covered. -/
def completeMilestone (e : ReleaseEvidence) (s : ℕ) :
    ReleaseEvidence where
  covered := insert s e.covered
  required := e.required
  prevMinor := e.prevMinor
  minor := e.minor
  tag := e.tag
  versionString := e.versionString
  doiDecisionRecorded := e.doiDecisionRecorded
  notesPresent := e.notesPresent
  scopeStated := e.scopeStated
  completeEconomyClaimed := e.completeEconomyClaimed
  mislabelledPartial := e.mislabelledPartial
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  manifestFrontier := e.manifestFrontier
  frontier := e.frontier

#print axioms EndogenousReproducingEconomyRelease.completeMilestone

/-- Completing a missing required milestone strictly decreases
the missing count: milestone work moves the record measurably
toward coverage, one stage at a time. -/
theorem missing_card_lt_of_complete {e : ReleaseEvidence}
    {s : ℕ} (hsr : s ∈ e.required) (hsc : s ∉ e.covered) :
    (missingMilestones (completeMilestone e s)).card <
      (missingMilestones e).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp only [missingMilestones, completeMilestone,
      Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
    exact ⟨hx.1, fun hxc => hx.2 (Or.inr hxc)⟩
  · intro hsuper
    have hs_mem : s ∈ missingMilestones e := by
      simp only [missingMilestones, Finset.mem_sdiff]
      exact ⟨hsr, hsc⟩
    have hs_new := hsuper hs_mem
    simp only [missingMilestones, completeMilestone,
      Finset.mem_sdiff, Finset.mem_insert] at hs_new
    exact hs_new.2 (Or.inl trivial)

#print axioms
  EndogenousReproducingEconomyRelease.missing_card_lt_of_complete

/-- Coverage is monotone in the covered set: covering more
never uncovers a covered milestone. Exactness is the leg that
bounds this growth. -/
theorem cover_more_preserves_coverage {e : ReleaseEvidence}
    (h : e.required ⊆ e.covered) (s : ℕ) :
    e.required ⊆ insert s e.covered :=
  h.trans (Finset.subset_insert s e.covered)

#print axioms
  EndogenousReproducingEconomyRelease.cover_more_preserves_coverage

/-- **NEGATIVE: covering an unrequired stage breaks
exactness.** Coverage is monotone in the covered set, but
exactness is not: one orphan claim and the record no longer
matches the milestone list. -/
theorem orphan_addition_breaks_exactness {e : ReleaseEvidence}
    {s : ℕ} (hs : s ∉ e.required) :
    ¬ insert s e.covered ⊆ e.required := by
  intro h
  exact hs (h (Finset.mem_insert_self s e.covered))

#print axioms
  EndogenousReproducingEconomyRelease.orphan_addition_breaks_exactness

/-- Adding a stage to the required list alone: the programme
grows a new milestone, the evidence does not. -/
def extendRequired (e : ReleaseEvidence) (s : ℕ) :
    ReleaseEvidence where
  covered := e.covered
  required := insert s e.required
  prevMinor := e.prevMinor
  minor := e.minor
  tag := e.tag
  versionString := e.versionString
  doiDecisionRecorded := e.doiDecisionRecorded
  notesPresent := e.notesPresent
  scopeStated := e.scopeStated
  completeEconomyClaimed := e.completeEconomyClaimed
  mislabelledPartial := e.mislabelledPartial
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  manifestFrontier := e.manifestFrontier
  frontier := e.frontier

#print axioms EndogenousReproducingEconomyRelease.extendRequired

/-- **NEGATIVE: extending the required list alone breaks a
release.** A new required milestone not yet covered uncovers
the list; yesterday's release does not cover today's
programme. -/
theorem extend_required_breaks_release {e : ReleaseEvidence}
    {s : ℕ} (hs : s ∉ e.covered) :
    ¬ ReleaseReady (extendRequired e s) := by
  apply missing_milestone_not_release (s := s)
  · simp [extendRequired]
  · exact hs

#print axioms
  EndogenousReproducingEconomyRelease.extend_required_breaks_release

/-- Re-versioning a record: the same evidence presented at a
different proposed minor. -/
def withMinor (e : ReleaseEvidence) (k : ℕ) :
    ReleaseEvidence where
  covered := e.covered
  required := e.required
  prevMinor := e.prevMinor
  minor := k
  tag := e.tag
  versionString := e.versionString
  doiDecisionRecorded := e.doiDecisionRecorded
  notesPresent := e.notesPresent
  scopeStated := e.scopeStated
  completeEconomyClaimed := e.completeEconomyClaimed
  mislabelledPartial := e.mislabelledPartial
  errorCount := e.errorCount
  sorryCount := e.sorryCount
  manifestFrontier := e.manifestFrontier
  frontier := e.frontier

#print axioms EndogenousReproducingEconomyRelease.withMinor

/-- **NEGATIVE: a release does not transfer to the released
version.** Evidence release-ready at an advancing version is
not release-ready when presented at the already-released
minor; each release must advance on its predecessor. -/
theorem release_not_at_released_version {e : ReleaseEvidence}
    (_h : ReleaseReady e) :
    ¬ ReleaseReady (withMinor e e.prevMinor) := by
  apply version_not_advancing_not_release
  exact le_refl e.prevMinor

#print axioms
  EndogenousReproducingEconomyRelease.release_not_at_released_version

/-- **One landed reproducing-economy exemplar at numbers.**
Stage 1186 `worked_example_wave4`: at its explicit rational
parameters the stationary tuple is goods capital 8, consumption
4 and output 16. Results of this kind, with supplied legs
stated, are what the synthesis release would publish. -/
theorem exemplar_reproducing :
    StationaryPartialDepreciationComputeGE.Kstar
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 8 ∧
      StationaryPartialDepreciationComputeGE.Cstar
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 4 ∧
      StationaryPartialDepreciationComputeGE.Ystar
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 16 :=
  ⟨EndogenousReproducingEconomy.worked_example_wave4.2.2.1,
    EndogenousReproducingEconomy.worked_example_wave4.2.2.2.1,
    EndogenousReproducingEconomy.worked_example_wave4.2.2.2.2.1⟩

#print axioms
  EndogenousReproducingEconomyRelease.exemplar_reproducing

/-- **One landed infinite-horizon exemplar.** Stage 1276
`infinite_capstone_witness`: an infinite-horizon assumptions
package exists whose stationary goods and compute stocks are
both 1. The package carries supplied legs, which is why the
release criteria require the scope to be stated rather than a
complete economy claimed. -/
theorem exemplar_infinite :
    ∃ A : InfiniteCapstone.InfiniteAssumptions (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      A.st.sStar.K = 1 ∧ A.st.sStar.Kc = 1 := by
  obtain ⟨A, -, hK, hKc, -⟩ :=
    InfiniteCapstone.infinite_capstone_witness
  exact ⟨A, hK, hKc⟩

#print axioms EndogenousReproducingEconomyRelease.exemplar_infinite

/-- The concrete witness record: all seven milestones covered
and required, version minor 31 advancing past released 30, tag
and citation version both "v2.31", DOI decision recorded,
notes present, scope stated, no complete economy claimed,
counts zero, manifest current at frontier 1366. Small numbers,
every leg discharged; the version string is an illustration of
the criteria, not a version decision. -/
def witnessEvidence : ReleaseEvidence where
  covered := {1321, 1331, 1346, 1362, 1363, 1364, 1365}
  required := {1321, 1331, 1346, 1362, 1363, 1364, 1365}
  prevMinor := 30
  minor := 31
  tag := "v2.31"
  versionString := "v2.31"
  doiDecisionRecorded := true
  notesPresent := true
  scopeStated := true
  completeEconomyClaimed := false
  mislabelledPartial := 0
  errorCount := 0
  sorryCount := 0
  manifestFrontier := 1366
  frontier := 1366

#print axioms EndogenousReproducingEconomyRelease.witnessEvidence

/-- The witness record is release-ready: all twelve legs hold
at the stated numbers. -/
theorem witness_release_ready : ReleaseReady witnessEvidence := by
  refine ⟨?_, ?_, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩ <;> decide

#print axioms
  EndogenousReproducingEconomyRelease.witness_release_ready

/-- **Non-vacuity witness.** The release predicate is satisfied
at the witness record and fails at the current record, the
current missing count is seven and completing the primary
target strictly reduces it, the witness covers 1331 while
claiming no complete economy, and both landed exemplars hold
at numbers. Every headline hypothesis is discharged where it
is stated; the predicate is neither vacuous nor automatic. -/
theorem release_witness :
    ReleaseReady witnessEvidence ∧
    ¬ ReleaseReady currentEvidence ∧
    (missingMilestones currentEvidence).card = 7 ∧
    (missingMilestones
        (completeMilestone currentEvidence 1331)).card <
      (missingMilestones currentEvidence).card ∧
    1331 ∈ witnessEvidence.covered ∧
    witnessEvidence.completeEconomyClaimed = false ∧
    StationaryPartialDepreciationComputeGE.Kstar
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 8 ∧
    (∃ A : InfiniteCapstone.InfiniteAssumptions (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      A.st.sStar.K = 1 ∧ A.st.sStar.Kc = 1) := by
  refine ⟨witness_release_ready, current_not_release,
    current_missing_card, ?_, by decide, rfl,
    exemplar_reproducing.1, exemplar_infinite⟩
  apply missing_card_lt_of_complete
  · decide
  · decide

#print axioms EndogenousReproducingEconomyRelease.release_witness

end EndogenousReproducingEconomyRelease
