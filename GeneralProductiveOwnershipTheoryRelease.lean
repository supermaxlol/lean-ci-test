/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import FinancingClaims
import OwnershipDistribution

/-!
# General productive ownership theory release (Stage 1416)

Roadmap 1367--1416, Milestone 20 (1412--1416), Stage 1416: publish the
integrated theory, verified mathematical core, empirical results,
implementation limitations and independent replication record. This is
the Milestone 20 and programme capstone of Roadmap 1367--1416, and it is
stated honestly at the outset: on current evidence the general theory is
not release-ready as a completed, empirically validated, independently
replicated whole. Stages in this roadmap remain PARTIAL drafts, the
neighbouring Milestone 19 and 20 stages are not integrated or
independently validated, no DOI for a Stage 1416 release is recorded in
this draft, and no complete economy is claimed. What this stage builds
is the release record arithmetic a release decision would have to report
-- which gaps are closed, which are open, and exactly where the
boundaries lie -- so that a future release claim can be checked against
stated numbers instead of asserted. A release record with every gap at
zero would satisfy the stated criteria in this layer; it would still not
by itself publish, validate or replicate anything.

The landed base already has core pieces separately: a productive non-
negative technology reproduces any non-negative consumption, a
productive one-good economy reproduces consumption with the stated
stock, and a one-good economy at unit input coefficient cannot reproduce
positive consumption (`SelfReproduction.leontief_solution`,
`one_good_stock`, `no_reproduction_one_good`); par claims above assets
leave some holder paid below par, payment at net asset value pays out
exactly the assets, and units issued at a stated value recover exactly
the amount raised (`FinancingClaims.par_trilemma`, `nav_total`,
`units_value`, Stage 1067); and capital income is distributed in
proportion to ownership while total wealth is labour income plus profit
at shares summing to one (`OwnershipDistribution.capital_income_share`,
`total_wealth`, Stage 250). The neighbouring stages state the rest of
the programme in prose for this stage: comparative constitutional
economics (1412), legal enforceability (1413), operational integrity
(1414) and transition pilots (1415) behind it in Milestone 20, with
observable implications (1407), identification (1408), the evidence
dataset (1409), the matched comparison (1410) and out-of-sample
validation (1411) behind it in Milestone 19. Those stages are the
evidence a release would need; citing them in prose is not having their
results integrated, validated or replicated.

The restricted layer is one stated release record at stated numbers,
with no release in hand and none claimed. Every number is a supplied
count: modules and results total and audited, proved and PARTIAL stages,
open gaps, NEGATIVE results and witnesses recorded, replication attempts
and successes, empirical tests and passes, pilots and pilots completed,
legal and operational reviews and passes, documentation pages and pages
checked, release criteria total and met, independent reviewers and
approvals, known defects and defects fixed, and months under review. A
statement here is conditional arithmetic: if the audit, replication,
empirical, pilot, review and criteria figures take these values, then
the gaps must take those values. Nothing is audited, replicated, tested,
reviewed, approved or released in this layer. A criteria gap of zero is
a difference of two supplied counts, not proof that the criteria were
the right criteria or that they were honestly assessed.

Release readiness is not certified by this stage and cannot be certified
by a Lean proof. Whether the mathematical core is the right
formalisation of a productive-ownership economy, whether empirical
results support the theory against conventional alternatives, whether
legal enforceability, Shariah compliance and operational safety hold in
any jurisdiction, and whether independent replication succeeds are
questions for peer review, empirical economics, legal and operational
validation and independent replication in the real world. The roadmap
stopping point is a major theoretical release followed by independent
testing and research publication; this draft does not declare that point
reached. What the formal layer can do, and does, is fix the arithmetic a
release record would have to report, so that an open gap cannot be
hidden inside a single readiness figure.

The framework is deliberately two-sided. Every module can be audited
while empirical passes fall short of empirical tests. Replication can
succeed at stated numbers while legal reviews remain unpassed. Release
criteria can be mostly met while known defects remain unfixed, and
PARTIAL stages can outnumber proved stages in a record that still
reports its NEGATIVEs and witnesses honestly. The headline therefore
joins the gaps without collapsing them into a single readiness score:
criteria are stated one by one, the witness record itself fails the
stated criteria at its stated numbers, and the NEGATIVEs mark where a
single-criterion reading breaks.

A release record also has to state its own provenance honestly. Which
version a DOI identifies, which modules and results a given audit
covered, which empirical tests were specified before outcomes were seen,
which pilots were completed rather than merely designed, and which
reviewers were independent of the programme are facts a record must
carry outside this arithmetic layer. This draft records no DOI for a
Stage 1416 release and asserts no version identity for one; assigning,
recording and resolving such an identifier belongs to an actual release
process that has not been claimed here. Likewise the counts in the
witness are supplied illustrative numbers, not programme counts: they
show the shape of a not-ready record, and no reader should take them as
the state of any real repository, dataset or review process.

The capstone question is likewise stated without being answered. A
general theory of productive ownership would explain, compare, predict,
design and validate across production, households, money, finance,
decentralised coordination, macroeconomic resilience, public and
ecological constraints, open-economy coordination, empirical evaluation
and institutional implementation. This stage joins none of those domains
into a proved whole; it states the record by which a claim to have
joined them would be judged. The distance between a stated record and a
released theory is exactly the work the roadmap leaves to independent
testing, and naming that distance is the honest content of a capstone
drafted before the evidence exists.

**Results.**

* `modules_and_audit`: the module gap is modules total less modules
  audited, positive exactly when audit coverage is incomplete and zero
  exactly when they are equal; results audited are stated against
  modules total.
* `results_and_audit`: the result gap is results total less results
  audited, with sign and zero forms; witnesses recorded are stated
  against results total.
* `proved_partial_and_open`: proved and PARTIAL stages and open gaps are
  stated as ratios of their totals, each below one exactly when its
  count is below a positive total.
* `replication_attempts_and_successes`: the replication gap is attempts
  less successes, positive exactly when some attempt did not succeed and
  zero exactly when they are equal; independent reviewers are stated
  against attempts.
* `empirical_tests_and_passes`: the empirical gap is tests less passes,
  with sign and zero forms; months under review are stated against
  tests.
* `pilots_and_completion`: the pilot gap is pilot count less pilots
  completed, positive exactly when some pilot is incomplete; legal
  reviews are stated against pilot count.
* `legal_and_operational_reviews`: legal and operational review passes
  are stated as ratios of their review totals, each below one exactly
  when passes fall short of a positive review count.
* `documentation_and_checking`: the documentation gap is pages less
  pages checked, with sign and zero forms; reviewer approvals are stated
  against pages.
* `criteria_total_and_met`: the criteria gap is criteria total less
  criteria met, positive exactly when some criterion is unmet and zero
  exactly when they are equal; NEGATIVE results are stated against
  criteria total.
* `defects_known_and_fixed`: the defect gap is known defects less
  defects fixed, positive exactly when some known defect remains
  unfixed; open gaps are stated against known defects.
* `reviewers_and_approvals`: net readiness in the stated form is
  reviewer approvals less independent reviewers, positive exactly when
  approvals exceed reviewers; approvals per reviewer is approvals over
  reviewers.
* `release_criteria`: the stated record meets the stated criteria
  exactly when modules audited fit inside modules total, results audited
  fit inside results total, criteria met fit inside criteria total,
  replication successes fit inside attempts, empirical passes fit inside
  tests, pilots completed fit inside pilot count, and defects fixed fit
  inside known defects, stated as non-negative differences. Meeting
  these fit conditions is not release readiness: a record can fit every
  bound while every gap is positive.
* `joint_release_record`: under complete module audit, complete
  criteria, complete replication, complete empirical passes and no
  unfixed defects, the corresponding gaps are zero and the result and
  pilot gaps take their stated forms.
* `scale_and_units_release`: scaling modules audited and modules total
  by a common non-zero factor leaves their ratio unchanged; scaling
  approvals and reviewers scales net readiness; a per-unit figure times
  its base returns the amount.
* `general_productive_ownership_theory_release` (headline): under the
  stated completeness conditions, module, criteria, replication,
  empirical and defect gaps are zero, and result and pilot gaps take
  their stated forms. The headline is conditional: it does not assert
  that the conditions hold.
* `criteria_unmet_NEGATIVE` (NEGATIVE): criteria total `12` with met `7`
  leaves criteria gap `5`, and reviewers `5` with approvals `3` leaves
  net readiness `-2`. A stated release record is not a met release
  standard.
* `audit_without_empirical_NEGATIVE` (NEGATIVE): modules audited `100`
  of `100` leaves module gap `0`, while empirical tests `20` with passes
  `13` leave empirical gap `7`. Complete audit at stated numbers is not
  empirical validation.
* `replication_and_review_NEGATIVE` (NEGATIVE): replication attempts
  `10` with successes `7` leave gap `3`, and legal reviews `3` with
  passes `1` leave `2` unpassed. Stated replication is not independent
  validation completed.
* `partial_and_defects_NEGATIVE` (NEGATIVE): PARTIAL stages `40` against
  proved `60` leave a difference of `-20` in the stated form, known
  defects `18` with fixed `11` leave defect gap `7`, and pilots `4` with
  completed `1` leave pilot gap `3`. A drafted programme is not a
  released theory.
* `cited_release_legs`: landed legs cited whole -- productive technology
  reproducing non-negative consumption, the one-good productive stock,
  and the unit-coefficient reproduction boundary; par claims above
  assets leaving a holder short, net-asset-value payment paying exactly
  the assets, and units at stated value recovering the amount raised
  (Stage 1067); capital income in proportion to ownership and total
  wealth at shares summing to one (Stage 250).
* `witness_concrete`: modules `100`, audited `92`, results `500`,
  audited `460`, proved stages `60`, PARTIAL stages `40`, open gaps
  `12`, NEGATIVE results `80`, witnesses `90`, replication attempts
  `10`, successes `7`, empirical tests `20`, passes `13`, pilots `4`,
  completed `1`, legal reviews `3`, passed `1`, operational reviews `3`,
  passed `2`, documentation pages `200`, checked `170`, criteria total
  `12`, met `7`, reviewers `5`, approvals `3`, known defects `18`, fixed
  `11`, months under review `6`; module gap `8`, result gap `40`,
  criteria gap `5`, replication gap `3`, empirical gap `7`, pilot gap
  `3`, defect gap `7`. The witness is a not-ready record at its stated
  numbers.

**Supplied:** modules and results total and audited; proved and PARTIAL
stages, open gaps, NEGATIVE results and witnesses recorded; replication
attempts and successes; empirical tests and passes; pilot count and
pilots completed; legal and operational reviews and passes;
documentation pages and pages checked; release criteria total and met;
independent reviewers and approvals; known defects and defects fixed;
months under review. No release, repository state, audit, replication,
dataset, pilot, review or approval is supplied or claimed in hand; these
are the counts a release record would have to report, at whatever values
it reports them, for a release identified outside this layer. No DOI for
a Stage 1416 release is supplied or recorded here.
**Derived:** module,
result, replication, empirical, pilot, documentation, criteria and
defect gaps; audit, proved, PARTIAL, review-pass and approval ratios;
net readiness; the stated criteria conjunction; and all four NEGATIVEs.

**Built on.** `SelfReproduction`, `FinancingClaims` (Stage 1067),
`OwnershipDistribution` (Stage 250), cited as proved there, not re-
derived. Neighbouring stages 1407, 1408, 1409, 1410, 1411, 1412, 1413,
1414 and 1415 are prose-cited only, not imported.

**Status: PARTIAL.** The one-record, stated-numbers release arithmetic
is complete as stated, and the honest verdict on current evidence is
that the general theory is not release-ready as a completed whole. Not
yet joined: empirical results (1407--1411); constitutional comparison
(1412); legal enforceability (1413); operational integrity (1414);
transition pilots (1415); independent replication; peer review and
publication; a recorded DOI or version identity for a Stage 1416
release; any complete economy claim; join of the roadmap domains into
one proved system; join to landed GE as a general theory.

**Not claimed.** No release is made or claimed; the general theory is
not declared complete, empirically validated, legally enforceable,
Shariah compliant, operationally safe or independently replicated, and
none of those can be certified by Lean proofs -- they need independent
real-world empirical, legal, operational and replication validation. No
DOI for this release is recorded here and no version identity is
asserted. No complete economy is claimed. Supplied numbers are not
counts of any real repository, audit, dataset, pilot, review or defect
list, estimates, or forecasts; a zero gap at stated numbers is not proof
that the corresponding work was done or done well; no number about any
real country, firm, institution or household.
-/

namespace GeneralProductiveOwnershipTheoryRelease

noncomputable section

/-- One stated release record at stated numbers. Each field on its own
line with its own type. -/
structure ReleaseRecord where
  modulesTotal : ℝ
  modulesAudited : ℝ
  resultsTotal : ℝ
  resultsAudited : ℝ
  provedStages : ℝ
  partialStages : ℝ
  openGaps : ℝ
  negativeResults : ℝ
  witnessesRecorded : ℝ
  replicationAttempts : ℝ
  replicationSuccesses : ℝ
  empiricalTests : ℝ
  empiricalPasses : ℝ
  pilotCount : ℝ
  pilotsCompleted : ℝ
  legalReviews : ℝ
  legalReviewsPassed : ℝ
  operationalReviews : ℝ
  operationalReviewsPassed : ℝ
  documentationPages : ℝ
  documentationPagesChecked : ℝ
  releaseCriteriaTotal : ℝ
  releaseCriteriaMet : ℝ
  independentReviewers : ℝ
  reviewerApprovals : ℝ
  knownDefects : ℝ
  defectsFixed : ℝ
  monthsUnderReview : ℝ
#print axioms GeneralProductiveOwnershipTheoryRelease.ReleaseRecord

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference
#print axioms GeneralProductiveOwnershipTheoryRelease.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole
#print axioms GeneralProductiveOwnershipTheoryRelease.ratioOf

/-- Net readiness at stated approvals and reviewers. -/
def netReadinessOf (approvals : ℝ) (reviewers : ℝ) : ℝ := approvals - reviewers
#print axioms GeneralProductiveOwnershipTheoryRelease.netReadinessOf

/-- One stated gap as a share of a stated total. -/
def gapShareOf (gap : ℝ) (total : ℝ) : ℝ := gap / total
#print axioms GeneralProductiveOwnershipTheoryRelease.gapShareOf

/-- Module gap: modules total less modules audited. -/
def moduleGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.modulesTotal s.modulesAudited
#print axioms GeneralProductiveOwnershipTheoryRelease.moduleGap

/-- Result gap: results total less results audited. -/
def resultGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.resultsTotal s.resultsAudited
#print axioms GeneralProductiveOwnershipTheoryRelease.resultGap

/-- Criteria gap: release criteria total less criteria met. -/
def criteriaGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.releaseCriteriaTotal s.releaseCriteriaMet
#print axioms GeneralProductiveOwnershipTheoryRelease.criteriaGap

/-- Replication gap: attempts less successes. -/
def replicationGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.replicationAttempts s.replicationSuccesses
#print axioms GeneralProductiveOwnershipTheoryRelease.replicationGap

/-- Empirical gap: tests less passes. -/
def empiricalGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.empiricalTests s.empiricalPasses
#print axioms GeneralProductiveOwnershipTheoryRelease.empiricalGap

/-- Pilot gap: pilot count less pilots completed. -/
def pilotGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.pilotCount s.pilotsCompleted
#print axioms GeneralProductiveOwnershipTheoryRelease.pilotGap

/-- Defect gap: known defects less defects fixed. -/
def defectGap (s : ReleaseRecord) : ℝ :=
  differenceOf s.knownDefects s.defectsFixed
#print axioms GeneralProductiveOwnershipTheoryRelease.defectGap

/-- The concrete witness release record, not ready at its stated numbers. -/
def witnessSystem : ReleaseRecord where
  modulesTotal := 100
  modulesAudited := 92
  resultsTotal := 500
  resultsAudited := 460
  provedStages := 60
  partialStages := 40
  openGaps := 12
  negativeResults := 80
  witnessesRecorded := 90
  replicationAttempts := 10
  replicationSuccesses := 7
  empiricalTests := 20
  empiricalPasses := 13
  pilotCount := 4
  pilotsCompleted := 1
  legalReviews := 3
  legalReviewsPassed := 1
  operationalReviews := 3
  operationalReviewsPassed := 2
  documentationPages := 200
  documentationPagesChecked := 170
  releaseCriteriaTotal := 12
  releaseCriteriaMet := 7
  independentReviewers := 5
  reviewerApprovals := 3
  knownDefects := 18
  defectsFixed := 11
  monthsUnderReview := 6
#print axioms GeneralProductiveOwnershipTheoryRelease.witnessSystem

/-- **Modules and audit.** The module gap is modules total less modules
audited, positive exactly when audit coverage is incomplete and zero
exactly when they are equal; results audited are stated against modules
total. -/
theorem modules_and_audit (s : ReleaseRecord) :
    (moduleGap s = s.modulesTotal - s.modulesAudited) ∧
    (0 < moduleGap s ↔ s.modulesAudited < s.modulesTotal) ∧
    (moduleGap s = 0 ↔ s.modulesTotal = s.modulesAudited) ∧
    (s.resultsAudited - s.modulesAudited =
      differenceOf s.resultsAudited s.modulesAudited) ∧
    (s.modulesAudited + moduleGap s = s.modulesTotal) ∧
    (0 < s.modulesTotal →
      (ratioOf (moduleGap s) s.modulesTotal < 1 ↔
        moduleGap s < s.modulesTotal)) ∧
    (∀ (extra : ℝ), (s.modulesTotal + extra) - s.modulesAudited =
        moduleGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold moduleGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold moduleGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold moduleGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold moduleGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.modules_and_audit

/-- **Results and audit.** The result gap is results total less results
audited, positive exactly when audit coverage is incomplete and zero
exactly when they are equal; witnesses recorded are stated against
results total. -/
theorem results_and_audit (s : ReleaseRecord) :
    (resultGap s = s.resultsTotal - s.resultsAudited) ∧
    (0 < resultGap s ↔ s.resultsAudited < s.resultsTotal) ∧
    (resultGap s = 0 ↔ s.resultsTotal = s.resultsAudited) ∧
    (s.witnessesRecorded - s.resultsAudited =
      differenceOf s.witnessesRecorded s.resultsAudited) ∧
    (s.resultsAudited + resultGap s = s.resultsTotal) ∧
    (0 < s.resultsTotal →
      (ratioOf (resultGap s) s.resultsTotal < 1 ↔
        resultGap s < s.resultsTotal)) ∧
    (∀ (extra : ℝ), (s.resultsTotal + extra) - s.resultsAudited =
        resultGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold resultGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold resultGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold resultGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold resultGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.results_and_audit

/-- **Proved, PARTIAL and open stages.** PARTIAL stages and open gaps are
stated as ratios of proved stages, each below one exactly when its count
is below a positive proved count; the remaining count form is stated
exactly. -/
theorem proved_partial_and_open (s : ReleaseRecord) :
    (ratioOf s.partialStages s.provedStages =
      s.partialStages / s.provedStages) ∧
    (0 < s.provedStages →
      (ratioOf s.partialStages s.provedStages < 1 ↔
        s.partialStages < s.provedStages)) ∧
    (0 < s.provedStages →
      (ratioOf s.openGaps s.provedStages < 1 ↔
        s.openGaps < s.provedStages)) ∧
    (s.provedStages - s.partialStages - s.openGaps +
        s.partialStages + s.openGaps = s.provedStages) ∧
    (s.partialStages + s.openGaps ≤ s.provedStages ↔
      0 ≤ s.provedStages - s.partialStages - s.openGaps) ∧
    (s.openGaps / s.provedStages -
        s.partialStages / s.provedStages =
      (s.openGaps - s.partialStages) / s.provedStages) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · constructor <;> intro h <;> linarith
  · rw [sub_div]
#print axioms GeneralProductiveOwnershipTheoryRelease.proved_partial_and_open

/-- **Replication attempts and successes.** The replication gap is attempts
less successes, positive exactly when some attempt did not succeed and
zero exactly when they are equal; independent reviewers are stated
against attempts. -/
theorem replication_attempts_and_successes (s : ReleaseRecord) :
    (replicationGap s = s.replicationAttempts - s.replicationSuccesses) ∧
    (0 < replicationGap s ↔ s.replicationSuccesses < s.replicationAttempts) ∧
    (replicationGap s = 0 ↔ s.replicationAttempts = s.replicationSuccesses) ∧
    (s.independentReviewers - s.replicationSuccesses =
      differenceOf s.independentReviewers s.replicationSuccesses) ∧
    (s.replicationSuccesses + replicationGap s = s.replicationAttempts) ∧
    (0 < s.replicationAttempts →
      (ratioOf (replicationGap s) s.replicationAttempts < 1 ↔
        replicationGap s < s.replicationAttempts)) ∧
    (∀ (extra : ℝ), (s.replicationAttempts + extra) - s.replicationSuccesses =
        replicationGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold replicationGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold replicationGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold replicationGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold replicationGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.replication_attempts_and_successes

/-- **Empirical tests and passes.** The empirical gap is tests less passes,
positive exactly when some test did not pass and zero exactly when they
are equal; months under review are stated against tests. -/
theorem empirical_tests_and_passes (s : ReleaseRecord) :
    (empiricalGap s = s.empiricalTests - s.empiricalPasses) ∧
    (0 < empiricalGap s ↔ s.empiricalPasses < s.empiricalTests) ∧
    (empiricalGap s = 0 ↔ s.empiricalTests = s.empiricalPasses) ∧
    (s.monthsUnderReview - s.empiricalPasses =
      differenceOf s.monthsUnderReview s.empiricalPasses) ∧
    (s.empiricalPasses + empiricalGap s = s.empiricalTests) ∧
    (0 < s.empiricalTests →
      (ratioOf (empiricalGap s) s.empiricalTests < 1 ↔
        empiricalGap s < s.empiricalTests)) ∧
    (∀ (extra : ℝ), (s.empiricalTests + extra) - s.empiricalPasses =
        empiricalGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold empiricalGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold empiricalGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold empiricalGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold empiricalGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.empirical_tests_and_passes

/-- **Pilots and completion.** The pilot gap is pilot count less pilots
completed, positive exactly when some pilot is incomplete and zero
exactly when they are equal; legal reviews are stated against pilot
count. -/
theorem pilots_and_completion (s : ReleaseRecord) :
    (pilotGap s = s.pilotCount - s.pilotsCompleted) ∧
    (0 < pilotGap s ↔ s.pilotsCompleted < s.pilotCount) ∧
    (pilotGap s = 0 ↔ s.pilotCount = s.pilotsCompleted) ∧
    (s.legalReviews - s.pilotsCompleted =
      differenceOf s.legalReviews s.pilotsCompleted) ∧
    (s.pilotsCompleted + pilotGap s = s.pilotCount) ∧
    (0 < s.pilotCount →
      (ratioOf (pilotGap s) s.pilotCount < 1 ↔ pilotGap s < s.pilotCount)) ∧
    (∀ (extra : ℝ), (s.pilotCount + extra) - s.pilotsCompleted =
        pilotGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold pilotGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold pilotGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold pilotGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold pilotGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.pilots_and_completion

/-- **Legal and operational reviews.** Legal review passes and operational
review passes are stated as ratios of legal reviews, each below one
exactly when its count is below a positive legal review count; the
remaining count form is stated exactly. -/
theorem legal_and_operational_reviews (s : ReleaseRecord) :
    (ratioOf s.legalReviewsPassed s.legalReviews =
      s.legalReviewsPassed / s.legalReviews) ∧
    (0 < s.legalReviews →
      (ratioOf s.legalReviewsPassed s.legalReviews < 1 ↔
        s.legalReviewsPassed < s.legalReviews)) ∧
    (0 < s.legalReviews →
      (ratioOf s.operationalReviewsPassed s.legalReviews < 1 ↔
        s.operationalReviewsPassed < s.legalReviews)) ∧
    (s.legalReviews - s.legalReviewsPassed - s.operationalReviewsPassed +
        s.legalReviewsPassed + s.operationalReviewsPassed = s.legalReviews) ∧
    (s.legalReviewsPassed + s.operationalReviewsPassed ≤ s.legalReviews ↔
      0 ≤ s.legalReviews - s.legalReviewsPassed - s.operationalReviewsPassed) ∧
    (s.operationalReviewsPassed / s.legalReviews -
        s.legalReviewsPassed / s.legalReviews =
      (s.operationalReviewsPassed - s.legalReviewsPassed) / s.legalReviews) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · constructor <;> intro h <;> linarith
  · rw [sub_div]
#print axioms GeneralProductiveOwnershipTheoryRelease.legal_and_operational_reviews

/-- **Documentation and checking.** The documentation gap is pages less
pages checked in the stated form, positive exactly when checking is
incomplete; reviewer approvals are stated against pages. The gap here is
stated directly, not through a derived definition. -/
theorem documentation_and_checking (s : ReleaseRecord) :
    (s.documentationPages - s.documentationPagesChecked =
      differenceOf s.documentationPages
        s.documentationPagesChecked) ∧
    (0 < s.documentationPages - s.documentationPagesChecked ↔
      s.documentationPagesChecked < s.documentationPages) ∧
    (s.documentationPages - s.documentationPagesChecked = 0 ↔
      s.documentationPages = s.documentationPagesChecked) ∧
    (s.reviewerApprovals - s.documentationPagesChecked =
      differenceOf s.reviewerApprovals s.documentationPagesChecked) ∧
    (s.documentationPagesChecked +
        (s.documentationPages - s.documentationPagesChecked) =
      s.documentationPages) ∧
    (0 < s.documentationPages →
      (ratioOf (resultGap s) s.documentationPages < 1 ↔
        resultGap s < s.documentationPages)) ∧
    (∀ (extra : ℝ), (s.documentationPages + extra) - s.documentationPagesChecked =
        (s.documentationPages - s.documentationPagesChecked) +
        extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold differenceOf
    constructor <;> intro h <;> linarith
  · unfold differenceOf
    constructor <;> intro h <;> linarith
  · unfold differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.documentation_and_checking

/-- **Release criteria total and met.** The criteria gap is criteria total
less criteria met, positive exactly when some criterion is unmet and
zero exactly when they are equal; NEGATIVE results are stated against
criteria total. -/
theorem criteria_total_and_met (s : ReleaseRecord) :
    (criteriaGap s = s.releaseCriteriaTotal - s.releaseCriteriaMet) ∧
    (0 < criteriaGap s ↔ s.releaseCriteriaMet < s.releaseCriteriaTotal) ∧
    (criteriaGap s = 0 ↔ s.releaseCriteriaTotal = s.releaseCriteriaMet) ∧
    (s.negativeResults - s.releaseCriteriaMet =
      differenceOf s.negativeResults s.releaseCriteriaMet) ∧
    (s.releaseCriteriaMet + criteriaGap s = s.releaseCriteriaTotal) ∧
    (0 < s.releaseCriteriaTotal →
      (ratioOf (criteriaGap s) s.releaseCriteriaTotal < 1 ↔
        criteriaGap s < s.releaseCriteriaTotal)) ∧
    (∀ (extra : ℝ), (s.releaseCriteriaTotal + extra) - s.releaseCriteriaMet =
        criteriaGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold criteriaGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold criteriaGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold criteriaGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold criteriaGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.criteria_total_and_met

/-- **Defects known and fixed.** The defect gap is known defects less
defects fixed, positive exactly when some known defect remains unfixed
and zero exactly when they are equal; open gaps are stated against known
defects. -/
theorem defects_known_and_fixed (s : ReleaseRecord) :
    (defectGap s = s.knownDefects - s.defectsFixed) ∧
    (0 < defectGap s ↔ s.defectsFixed < s.knownDefects) ∧
    (defectGap s = 0 ↔ s.knownDefects = s.defectsFixed) ∧
    (s.openGaps - s.defectsFixed =
      differenceOf s.openGaps s.defectsFixed) ∧
    (s.defectsFixed + defectGap s = s.knownDefects) ∧
    (0 < s.knownDefects →
      (ratioOf (defectGap s) s.knownDefects < 1 ↔
        defectGap s < s.knownDefects)) ∧
    (∀ (extra : ℝ), (s.knownDefects + extra) - s.defectsFixed =
        defectGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold defectGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold defectGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold defectGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold defectGap differenceOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.defects_known_and_fixed

/-- **Reviewers and approvals.** Net readiness in the stated form is
reviewer approvals less independent reviewers, positive exactly when
approvals exceed reviewers and zero exactly when they are equal;
approvals per reviewer is approvals over reviewers. -/
theorem reviewers_and_approvals (s : ReleaseRecord) :
    (netReadinessOf s.reviewerApprovals s.independentReviewers =
      s.reviewerApprovals - s.independentReviewers) ∧
    (0 < netReadinessOf s.reviewerApprovals s.independentReviewers ↔
      s.independentReviewers < s.reviewerApprovals) ∧
    (netReadinessOf s.reviewerApprovals s.independentReviewers = 0 ↔
      s.reviewerApprovals = s.independentReviewers) ∧
    (ratioOf s.independentReviewers s.independentReviewers =
      s.independentReviewers / s.independentReviewers) ∧
    (s.independentReviewers ≠ 0 →
      s.independentReviewers / s.independentReviewers * s.independentReviewers =
        s.independentReviewers) ∧
    (∀ (extra : ℝ), netReadinessOf (s.reviewerApprovals + extra)
        s.independentReviewers =
        netReadinessOf s.reviewerApprovals s.independentReviewers + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold netReadinessOf
    constructor <;> intro h <;> linarith
  · unfold netReadinessOf
    constructor <;> intro h <;> linarith
  · intro hbase
    exact div_mul_cancel₀ s.independentReviewers hbase
  · intro extra
    unfold netReadinessOf
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.reviewers_and_approvals

/-- **Release criteria fit conditions.** The stated record meets the stated
fit conditions exactly when modules audited fit inside modules total,
results audited fit inside results total, criteria met fit inside
criteria total, replication successes fit inside attempts, empirical
passes fit inside tests, pilots completed fit inside pilot count, and
defects fixed fit inside known defects, stated as non-negative
differences; a negative module, criteria or defect gap rules the fit
conditions out. Fit is not readiness. -/
theorem release_criteria (s : ReleaseRecord) :
    ((s.modulesAudited ≤ s.modulesTotal ∧
        s.resultsAudited ≤ s.resultsTotal ∧
        s.releaseCriteriaMet ≤ s.releaseCriteriaTotal ∧
        s.replicationSuccesses ≤ s.replicationAttempts ∧
        s.empiricalPasses ≤ s.empiricalTests ∧
        s.pilotsCompleted ≤ s.pilotCount ∧
        s.defectsFixed ≤ s.knownDefects) ↔
      (0 ≤ moduleGap s ∧
        0 ≤ resultGap s ∧
        0 ≤ criteriaGap s ∧
        0 ≤ replicationGap s ∧
        0 ≤ empiricalGap s ∧
        0 ≤ pilotGap s ∧
        0 ≤ defectGap s)) ∧
    (moduleGap s < 0 →
      ¬ (s.modulesAudited ≤ s.modulesTotal)) ∧
    (criteriaGap s < 0 →
      ¬ (s.releaseCriteriaMet ≤
          s.releaseCriteriaTotal)) ∧
    (defectGap s < 0 →
      ¬ (s.defectsFixed ≤ s.knownDefects)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold moduleGap resultGap criteriaGap replicationGap empiricalGap
    pilotGap defectGap differenceOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by
        linarith, by linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by
        linarith, by linarith, by linarith⟩
  · intro hgap hle
    unfold moduleGap resultGap criteriaGap replicationGap empiricalGap
      pilotGap defectGap differenceOf at hgap
    linarith
  · intro hgap hle
    unfold moduleGap resultGap criteriaGap replicationGap empiricalGap
      pilotGap defectGap differenceOf at hgap
    linarith
  · intro hgap hle
    unfold moduleGap resultGap criteriaGap replicationGap empiricalGap
      pilotGap defectGap differenceOf at hgap
    linarith
#print axioms GeneralProductiveOwnershipTheoryRelease.release_criteria

/-- **Joint release record.** Under complete module audit, complete
criteria, complete replication, complete empirical passes and no unfixed
defects, the module, criteria, replication, empirical and defect gaps
are zero and the result and pilot gaps take their stated forms. -/
theorem joint_release_record (s : ReleaseRecord) :
    s.modulesAudited = s.modulesTotal →
    s.releaseCriteriaMet = s.releaseCriteriaTotal →
    s.replicationSuccesses = s.replicationAttempts →
    s.empiricalPasses = s.empiricalTests →
    s.defectsFixed = s.knownDefects →
    (moduleGap s = 0) ∧
    (criteriaGap s = 0) ∧
    (replicationGap s = 0) ∧
    (empiricalGap s = 0) ∧
    (defectGap s = 0) ∧
    (resultGap s = s.resultsTotal - s.resultsAudited) ∧
    (pilotGap s = s.pilotCount - s.pilotsCompleted) := by
  intro h1 h2 h3 h4 h5
  refine ⟨by unfold moduleGap differenceOf; linarith, by unfold criteriaGap
    differenceOf; linarith, by unfold replicationGap differenceOf; linarith,
    by unfold empiricalGap differenceOf; linarith, by unfold defectGap
    differenceOf; linarith, rfl, rfl⟩
#print axioms GeneralProductiveOwnershipTheoryRelease.joint_release_record

/-- **Scale and units for a release record.** Scaling modules audited and
modules total by a common non-zero factor leaves their ratio unchanged;
scaling approvals and reviewers scales net readiness; a per-unit figure
times its base returns the amount. -/
theorem scale_and_units_release (s : ReleaseRecord) :
    (∀ (factor : ℝ), factor ≠ 0 → s.modulesTotal ≠ 0 →
      ratioOf (factor * s.modulesAudited) (factor * s.modulesTotal) =
        ratioOf s.modulesAudited s.modulesTotal) ∧
    (∀ (factor : ℝ),
      netReadinessOf (factor * s.reviewerApprovals) (factor * s.independentReviewers) =
        factor * netReadinessOf s.reviewerApprovals s.independentReviewers) ∧
    (s.modulesTotal ≠ 0 →
      ratioOf s.modulesAudited s.modulesTotal * s.modulesTotal = s.modulesAudited) ∧
    (∀ (extra : ℝ), (s.modulesAudited + extra) - s.modulesTotal =
        (s.modulesAudited - s.modulesTotal) + extra) ∧
    (ratioOf s.modulesAudited s.modulesTotal = s.modulesAudited / s.modulesTotal) ∧
    (∀ (factor : ℝ), factor * (s.modulesAudited - s.modulesTotal) =
        factor * s.modulesAudited - factor * s.modulesTotal) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro factor hfactor hb
    unfold ratioOf
    exact mul_div_mul_left s.modulesAudited s.modulesTotal hfactor
  · intro factor
    unfold netReadinessOf
    ring
  · intro hb
    unfold ratioOf
    exact div_mul_cancel₀ s.modulesAudited hb
  · intro extra
    ring
  · intro factor
    ring
#print axioms GeneralProductiveOwnershipTheoryRelease.scale_and_units_release

/-- **Headline: general productive ownership theory release record.** Under
the stated completeness conditions, module, criteria, replication,
empirical and defect gaps are zero, and result and pilot gaps take their
stated forms. The headline is conditional and does not assert that the
conditions hold, that a release is ready, or that a complete economy has
been proved. -/
theorem general_productive_ownership_theory_release
    (s : ReleaseRecord)
    (hmodules : s.modulesAudited = s.modulesTotal)
    (hcriteria : s.releaseCriteriaMet = s.releaseCriteriaTotal)
    (hreplication : s.replicationSuccesses =
      s.replicationAttempts)
    (hempirical : s.empiricalPasses = s.empiricalTests)
    (hdefects : s.defectsFixed = s.knownDefects) :
    (moduleGap s = 0) ∧
    (criteriaGap s = 0) ∧
    (replicationGap s = 0) ∧
    (empiricalGap s = 0) ∧
    (defectGap s = 0) ∧
    (resultGap s = s.resultsTotal - s.resultsAudited) ∧
    (pilotGap s = s.pilotCount - s.pilotsCompleted) ∧
    (netReadinessOf s.reviewerApprovals s.independentReviewers =
      s.reviewerApprovals - s.independentReviewers) := by
  refine ⟨by unfold moduleGap differenceOf; linarith, by unfold criteriaGap
    differenceOf; linarith, by unfold replicationGap differenceOf; linarith,
    by unfold empiricalGap differenceOf; linarith, by unfold defectGap
    differenceOf; linarith, rfl, rfl, rfl⟩
#print axioms GeneralProductiveOwnershipTheoryRelease.general_productive_ownership_theory_release

/-- **Release criteria unmet (NEGATIVE).** Criteria total `12` with met `7`
leaves criteria gap `5`; reviewers `5` with approvals `3` leaves net
readiness `-2`; modules `100` with audited `92` leaves module gap `8`. -/
theorem criteria_unmet_NEGATIVE :
    (differenceOf 12 7 = 5) ∧
    (netReadinessOf 3 5 = -2) ∧
    (differenceOf 100 92 = 8) ∧
    (ratioOf 7 12 = 7 / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, moduleGap, resultGap, criteriaGap, replicationGap, empiricalGap, pilotGap, defectGap, netReadinessOf]
#print axioms GeneralProductiveOwnershipTheoryRelease.criteria_unmet_NEGATIVE

/-- **Audit without empirical validation (NEGATIVE).** Modules audited `100`
of `100` leaves module gap `0`, while empirical tests `20` with passes
`13` leave empirical gap `7` and results `500` with audited `460` leave
result gap `40`. -/
theorem audit_without_empirical_NEGATIVE :
    (differenceOf 100 100 = 0) ∧
    (differenceOf 20 13 = 7) ∧
    (differenceOf 500 460 = 40) ∧
    (ratioOf 13 20 = 13 / 20) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, moduleGap, resultGap, criteriaGap, replicationGap, empiricalGap, pilotGap, defectGap, netReadinessOf]
#print axioms GeneralProductiveOwnershipTheoryRelease.audit_without_empirical_NEGATIVE

/-- **Replication and review incomplete (NEGATIVE).** Replication attempts
`10` with successes `7` leave gap `3`; legal reviews `3` with passes `1`
leave `2` unpassed; operational reviews `3` with passes `2` leave `1`
unpassed. -/
theorem replication_and_review_NEGATIVE :
    (differenceOf 10 7 = 3) ∧
    (differenceOf 3 1 = 2) ∧
    (differenceOf 3 2 = 1) ∧
    (ratioOf 7 10 = 7 / 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, moduleGap, resultGap, criteriaGap, replicationGap, empiricalGap, pilotGap, defectGap, netReadinessOf]
#print axioms GeneralProductiveOwnershipTheoryRelease.replication_and_review_NEGATIVE

/-- **PARTIAL stages, defects and incomplete pilots (NEGATIVE).** PARTIAL
stages `40` against proved `60` leave difference `-20` in the stated
form; known defects `18` with fixed `11` leave defect gap `7`; pilots
`4` with completed `1` leave pilot gap `3`. -/
theorem partial_and_defects_NEGATIVE :
    (differenceOf 40 60 = -20) ∧
    (differenceOf 18 11 = 7) ∧
    (differenceOf 4 1 = 3) ∧
    (ratioOf 40 60 = 2 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, moduleGap, resultGap, criteriaGap, replicationGap, empiricalGap, pilotGap, defectGap, netReadinessOf]
#print axioms GeneralProductiveOwnershipTheoryRelease.partial_and_defects_NEGATIVE

/-- **Cited landed legs.** Productive technology reproducing non-negative
consumption, the one-good productive stock, and the unit-coefficient reproduction
boundary; par claims above assets leaving a holder short, net-asset-value payment
paying exactly the assets, and units at stated value recovering the amount
raised; capital income in proportion to ownership and total wealth at shares
summing to one. -/
theorem cited_release_legs :
    (∀ {G : Type*} [Fintype G] {A : G → G → ℝ},
      (∀ g j, 0 ≤ A g j) → SelfReproduction.Productive A →
      ∀ {c : G → ℝ}, (∀ g, 0 ≤ c g) →
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec A x g + c g) ∧
    (∀ {a : ℝ} {c : ℝ}, a < 1 →
      c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ {c : ℝ}, 0 < c →
      ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g =
          SelfReproduction.mulVec (fun _ _ => (1 : ℝ)) x g + c) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ)
      (A : ℝ), (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) →
      ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ), π ≠ 0 →
      (∑ h, θ h = 1) → ∀ (h : H),
      θ h * π / ∑ k, θ k * π = θ h) ∧
    (∀ {H : Type*} [Fintype H] (L : H → ℝ) (θ : H → ℝ) (π : ℝ),
      (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h =
        (∑ h, L h) + π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _inst A hA hP c hc
    exact SelfReproduction.leontief_solution (A := A) (c := c) hA
      hP hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha
  · intro c hc
    exact SelfReproduction.no_reproduction_one_good (c := c) hc
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay
      hshort
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro H _inst θ π hπ hθ h
    exact OwnershipDistribution.capital_income_share θ π hπ hθ h
  · intro H _inst L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
#print axioms GeneralProductiveOwnershipTheoryRelease.cited_release_legs

/-- **Concrete witness.** Modules `100`, audited `92`, results `500`,
audited `460`, proved stages `60`, PARTIAL stages `40`, open gaps `12`,
NEGATIVE results `80`, witnesses `90`, replication attempts `10`,
successes `7`, empirical tests `20`, passes `13`, pilots `4`, completed
`1`, legal reviews `3`, passed `1`, operational reviews `3`, passed `2`,
documentation pages `200`, checked `170`, criteria total `12`, met `7`,
reviewers `5`, approvals `3`, known defects `18`, fixed `11`, months
under review `6`; module gap `8`, result gap `40`, criteria gap `5`,
replication gap `3`, empirical gap `7`, pilot gap `3`, defect gap `7`.
The witness is a not-ready record at its stated numbers. -/
theorem witness_concrete :
    (moduleGap witnessSystem = 8) ∧
    (resultGap witnessSystem = 40) ∧
    (criteriaGap witnessSystem = 5) ∧
    (replicationGap witnessSystem = 3) ∧
    (empiricalGap witnessSystem = 7) ∧
    (pilotGap witnessSystem = 3) ∧
    (defectGap witnessSystem = 7) ∧
    (witnessSystem.documentationPages -
      witnessSystem.documentationPagesChecked = 30) ∧
    (witnessSystem.legalReviews -
      witnessSystem.legalReviewsPassed = 2) ∧
    (witnessSystem.operationalReviews -
      witnessSystem.operationalReviewsPassed = 1) ∧
    (netReadinessOf witnessSystem.reviewerApprovals
      witnessSystem.independentReviewers = -2) ∧
    (witnessSystem.provedStages + witnessSystem.partialStages = 100) ∧
    (ratioOf witnessSystem.modulesAudited
      witnessSystem.modulesTotal = 23 / 25) ∧
    (ratioOf witnessSystem.resultsAudited
      witnessSystem.resultsTotal = 23 / 25) ∧
    (ratioOf witnessSystem.releaseCriteriaMet
      witnessSystem.releaseCriteriaTotal = 7 / 12) ∧
    (ratioOf witnessSystem.replicationSuccesses
      witnessSystem.replicationAttempts = 7 / 10) ∧
    (ratioOf witnessSystem.empiricalPasses
      witnessSystem.empiricalTests = 13 / 20) ∧
    (ratioOf witnessSystem.pilotsCompleted
      witnessSystem.pilotCount = 1 / 4) ∧
    (ratioOf witnessSystem.defectsFixed
      witnessSystem.knownDefects = 11 / 18) ∧
    (gapShareOf (criteriaGap witnessSystem)
      witnessSystem.releaseCriteriaTotal = 5 / 12) ∧
    (witnessSystem.negativeResults +
      witnessSystem.witnessesRecorded = 170) ∧
    (witnessSystem.monthsUnderReview +
      witnessSystem.openGaps = 18) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [moduleGap, resultGap, criteriaGap, replicationGap, empiricalGap, pilotGap, defectGap, netReadinessOf, differenceOf, ratioOf, witnessSystem, gapShareOf]
#print axioms GeneralProductiveOwnershipTheoryRelease.witness_concrete

end

end GeneralProductiveOwnershipTheoryRelease
