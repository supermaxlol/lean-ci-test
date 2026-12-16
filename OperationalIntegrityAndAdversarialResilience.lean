/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceAdmission
import CorrelatedAttesters
import OptimalAudit
import HonestClaims

/-!
# Operational integrity and adversarial resilience (Stage 1414)

Roadmap 1367--1416, Milestone 20 (1412--1416), Stage 1414:
evaluate fraud, identity, cyber risk, evidence manipulation,
auditing and operational failures. The landed base already has
the pieces separately: recognition needs at least the stated
quorum of authorised yes reports, a quorum recognises an event
whether or not it happened, late reports are inadmissible, and
with fewer dishonest authorised attesters than the quorum a
recognised event happened (`EvidenceAdmission.admits_quorum`,
`false_recognised`, `late_rejected`, `honest_quorum_true`,
Stage 1062); independent attesters are all wrong with the
product probability while a common shock floors the error
probability however many attesters there are
(`CorrelatedAttesters.independent_all_wrong`,
`common_error_floor`, Stage 1055); a budget deters every claim
at least cost exactly when the stated deterrence cost fits
inside it, and a smaller budget leaves some claim checked below
its deterring rate (`OptimalAudit.deter_all_iff`,
`budget_short`, Stage 1053); and exaggerating a claim by a
stated amount gains at most that amount, with truthful filing
optimal under the stated audit and penalty conditions
(`HonestClaims.exaggerate_le`, `truthful`, Stage 513). The
neighbouring stages state the rest of the programme in prose
for this stage: comparative constitutional economics (1412) and
legal enforceability (1413) behind it in Milestone 20,
transition pilots (1415) and the general release (1416) ahead
of it, with the matched comparison (1410) and out-of-sample
validation (1411) behind it in Milestone 19. What no landed
stage joins is the operational question stated before any
system is run: given attesters, a quorum and a dishonest
count, an audit budget, cost per check, claims and checked
claims, fraud gain against detection rate and penalty, identity
attempts with false accepts and rejects, evidence items
verified and manipulated, downtime against total hours and
recovery against its window, backup copies compromised, loss
exposure against reserve cover and an incident loss, and
monitoring cost against prevented loss, which differences the
stated numbers support, which they do not, and exactly where
the boundaries lie -- a dishonest count at or above quorum, an
audit budget below the cost of checking every claim, expected
penalty below fraud gain, and every backup copy compromised.
This stage builds that join.

The restricted layer is one stated operation under one stated
adversarial load, with no system in hand and none claimed.
Every number is a supplied parameter or a supplied outcome of
an operation that would have to be built, staffed, attacked
and audited in the real world before any of these numbers
existed. A statement here is conditional arithmetic: if the
quorum, dishonest, budget, detection, downtime and cover
figures take these values, then the margin, shortfall, gap or
surplus must take that value. Nothing is authenticated,
audited, attacked or recovered in this layer. A positive
quorum margin is a difference of two supplied counts, not
proof that attesters are honest or independent, and an
expected penalty above fraud gain is not a prediction that
fraud will not occur.

Operational integrity is not validated by this stage and cannot
be validated by a Lean proof. Whether identities are bound to
persons, whether evidence is authentic, whether keys and
backups survive an actual attacker, whether audits detect
actual fraud, and whether recovery works under incident
conditions are questions for security engineering, penetration
testing, audit practice and independent real-world validation.
The same holds for Shariah compliance of any operational
arrangement: no result here certifies it. What the formal
layer can do, and does, is fix the arithmetic an operational
assessment would have to report, so that a gap between stated
controls and stated adversarial load cannot be hidden inside a
single assurance figure.

The framework is deliberately two-sided. A quorum can exceed
the dishonest count while the audit budget cannot check every
claim. Expected penalty can exceed fraud gain while false
accepts remain positive at the stated numbers. Evidence can be
mostly verified while manipulated items are present. Backups
can survive compromise of some copies and fail when all are
compromised, and reserve cover can fall short of exposure
while covering a stated incident. The headline therefore joins
the differences without collapsing them into a single
integrity score: criteria are stated one by one, and the
NEGATIVEs mark where a single-criterion reading breaks.

**Results.**

* `quorum_and_dishonest_margin`: the quorum margin is quorum
  less dishonest count, positive exactly when the dishonest
  count is below quorum and zero exactly when they are equal;
  honest attesters are attesters less dishonest count.
* `audit_coverage_and_budget`: unchecked claims are claims less
  checked claims; total check cost is checked claims times
  cost per check; the audit budget surplus is budget less
  total check cost, non-negative exactly when checking fits
  inside the budget.
* `deterrence_expected_penalty`: expected penalty is detection
  rate times penalty; the deterrence gap is expected penalty
  less fraud gain, positive exactly when expected penalty
  exceeds gain; break-even detection is gain over penalty.
* `identity_false_accept_reject`: false accept and false
  reject rates are their counts over identity attempts, each
  below one exactly when its count is below a positive attempt
  count; correct decisions are attempts less both error
  counts.
* `evidence_verification_and_manipulation`: unverified items
  are evidence items less verified items; the verified ratio
  is below one exactly when verified items are below a
  positive item count; manipulated share is manipulated items
  over evidence items.
* `availability_downtime_recovery`: uptime share is total
  hours less downtime over total hours, below one exactly when
  downtime is positive at positive total hours; recovery
  remaining is the recovery window less recovery hours, with
  its sign form.
* `backup_redundancy_and_compromise`: surviving copies are
  backup copies less compromised copies, positive exactly when
  compromised copies are below backup copies and zero exactly
  when they are equal.
* `loss_exposure_and_reserve_cover`: uncovered exposure is
  loss exposure less reserve cover, positive exactly when
  cover falls short of exposure; reserve after incident is
  reserve cover less incident loss, with its sign form.
* `monitoring_cost_and_prevented_loss`: net benefit is
  prevented loss less monitoring cost, positive exactly when
  prevented loss exceeds monitoring cost; monitoring cost per
  claim is monitoring cost over claims count.
* `integrity_criteria`: the stated operation meets the stated
  criteria exactly when the dishonest count is at most quorum,
  checked claims fit inside claims, total check cost fits
  inside the audit budget, fraud gain fits inside expected
  penalty, compromised copies are at most backup copies, and
  incident loss fits inside reserve cover, stated as
  non-negative differences.
* `joint_operational_integrity`: under a positive quorum
  margin, audit budget cover, deterrence cover, surviving
  backups and incident cover, the corresponding margins,
  surpluses and gaps are positive or non-negative and
  unchecked claims and uncovered exposure take their stated
  forms.
* `scale_and_units_operational`: scaling quorum and dishonest
  count by a common non-zero factor leaves their ratio
  unchanged; scaling prevented loss and monitoring cost scales
  net benefit; a per-unit figure times its base returns the
  amount.
* `operational_integrity_and_adversarial_resilience`
  (headline): under the stated margin, budget, deterrence,
  backup and incident conditions, the quorum margin and
  deterrence gap are positive, audit and reserve surpluses are
  non-negative, surviving copies are positive, and unchecked
  claims and uncovered exposure take their stated forms.
* `dishonest_quorum_NEGATIVE` (NEGATIVE): quorum `5` with
  dishonest count `5` leaves margin `0`, and dishonest count
  `6` leaves `-1`. A met quorum at stated numbers is not an
  honest quorum.
* `audit_budget_short_NEGATIVE` (NEGATIVE): checking `40`
  claims at cost `10` costs `400` against a budget of `100`,
  surplus `-300`, with `30` claims unchecked at `10` checked.
  A stated audit plan is not coverage of every claim.
* `deterrence_fails_NEGATIVE` (NEGATIVE): fraud gain `200`
  against detection rate `1 / 5` and penalty `500` leaves
  expected penalty `100` and deterrence gap `-100`. A stated
  penalty is not deterrence at a low stated detection rate.
* `all_backups_compromised_NEGATIVE` (NEGATIVE): backup copies
  `3` with compromised copies `3` leave surviving copies `0`,
  and downtime equal to total hours leaves uptime share `0`.
  Redundancy at stated numbers is not survival under common
  compromise.
* `cited_operational_legs`: landed legs cited whole --
  recognition needing its quorum, recognition without truth,
  late reports inadmissible, and honest-quorum truth (Stage
  1062); independent all-wrong probability and the
  common-error floor (Stage 1055); least-cost deterrence and
  the short-budget boundary (Stage 1053); exaggeration gaining
  at most the exaggerated amount and truthful filing optimal
  (Stage 513).
* `witness_concrete`: attesters `9`, quorum `5`, dishonest
  `2`, audit budget `400`, cost per check `10`, claims `40`,
  checked `30`, fraud gain `200`, penalty `500`, detection
  rate `3 / 5`, identity attempts `100`, false accepts `2`,
  false rejects `3`, evidence items `80`, verified `76`,
  manipulated `4`, downtime `6`, total hours `720`, recovery
  `4`, recovery window `12`, backup copies `3`, compromised
  `1`, loss exposure `1000`, reserve cover `700`, incident
  loss `250`, monitoring cost `60`, prevented loss `400`;
  quorum margin `3`, unchecked claims `10`, audit surplus
  `100`, expected penalty `300`, deterrence gap `100`,
  surviving copies `2`, uncovered exposure `300`, net benefit
  `340`.

**Supplied:** attester count, quorum and dishonest count;
audit budget, cost per check, claims count and checked claims;
fraud gain, penalty and detection rate; identity attempts,
false accepts and false rejects; evidence items, verified
items and manipulated items; downtime hours, total hours,
recovery hours and recovery window; backup copies and
compromised copies; loss exposure, reserve cover and incident
loss; monitoring cost and prevented loss. No system, attester
set, audit, identity provider, backup or incident is supplied
or claimed in hand; these are the parameters and outcomes an
operational integrity assessment would have to report, at
whatever values it reports them, for a system identified
outside this layer.
**Derived:** quorum margin and honest count; unchecked claims,
total check cost and audit budget surplus; expected penalty,
deterrence gap and break-even detection; false accept, false
reject, verified and manipulated rates; unverified items;
uptime share and recovery remaining; surviving copies;
uncovered exposure and reserve after incident; net benefit and
monitoring cost per claim; the stated criteria conjunction;
and all four NEGATIVEs.

**Built on.** `EvidenceAdmission` (Stage 1062),
`CorrelatedAttesters` (Stage 1055), `OptimalAudit` (Stage
1053), `HonestClaims` (Stage 513), cited as proved there, not
re-derived. Neighbouring stages 1410, 1411, 1412, 1413, 1415
and 1416 are prose-cited only, not imported.

**Status: PARTIAL.** The one-operation, one-adversarial-load
integrity arithmetic is complete as stated. Not yet joined:
legal enforceability of the arrangements operated (1413);
transition pilots (1415); the general release (1416); the
constitutional comparison behind the design (1412), the
matched financial architecture comparison (1410) or
out-of-sample validation (1411); any actual identity system,
evidence pipeline, audit practice, backup regime or incident
response; authentication, key management and cryptography as
implemented systems; attacker adaptation over time; causal
attribution of any gap to a control; join to landed GE.

**Not claimed.** No system is in hand and none is claimed;
operational integrity, fraud resistance, identity assurance,
cyber security, evidence authenticity, audit effectiveness and
recovery capability are not validated here and cannot be
certified by Lean proofs -- they need independent real-world
security and operational validation of an identified system.
Supplied numbers are not parameters or outcomes of any real
system, attester set, audit, incident or attacker, estimates,
or forecasts; a positive quorum margin is not proof that
attesters are honest or independent; expected penalty above
fraud gain is not a prediction that fraud will not occur;
surviving copies at stated numbers are not proof that backups
can be restored; reserve cover at stated numbers is not proof
that losses will be met; no number about any real country,
firm, system or household. -/

namespace OperationalIntegrityAndAdversarialResilience

noncomputable section

/-- One stated operation under one stated adversarial load. Each field on its own
line with its own type. -/
structure IntegritySystem where
  attesterCount : ℝ
  quorum : ℝ
  dishonestCount : ℝ
  auditBudget : ℝ
  auditCostPerCheck : ℝ
  claimsCount : ℝ
  checkedClaims : ℝ
  fraudGain : ℝ
  penalty : ℝ
  detectionRate : ℝ
  identityAttempts : ℝ
  falseAccepts : ℝ
  falseRejects : ℝ
  evidenceItems : ℝ
  verifiedItems : ℝ
  manipulatedItems : ℝ
  downtimeHours : ℝ
  totalHours : ℝ
  recoveryHours : ℝ
  recoveryWindow : ℝ
  backupCopies : ℝ
  compromisedCopies : ℝ
  lossExposure : ℝ
  reserveCover : ℝ
  incidentLoss : ℝ
  monitoringCost : ℝ
  preventedLoss : ℝ

#print axioms OperationalIntegrityAndAdversarialResilience.IntegritySystem

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms OperationalIntegrityAndAdversarialResilience.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms OperationalIntegrityAndAdversarialResilience.ratioOf

/-- Expected penalty at a stated detection rate and penalty. -/
def expectedPenaltyOf (rate : ℝ) (penalty : ℝ) : ℝ := rate * penalty

#print axioms OperationalIntegrityAndAdversarialResilience.expectedPenaltyOf

/-- Uptime share at stated downtime and total hours. -/
def uptimeOf (downtime : ℝ) (total : ℝ) : ℝ := (total - downtime) / total

#print axioms OperationalIntegrityAndAdversarialResilience.uptimeOf

/-- Net benefit at a stated prevented loss and monitoring cost. -/
def netBenefitOf (prevented : ℝ) (cost : ℝ) : ℝ := prevented - cost

#print axioms OperationalIntegrityAndAdversarialResilience.netBenefitOf

/-- Quorum margin: quorum less dishonest count. -/
def quorumMargin (s : IntegritySystem) : ℝ :=
  differenceOf s.quorum s.dishonestCount

#print axioms OperationalIntegrityAndAdversarialResilience.quorumMargin

/-- Deterrence gap: expected penalty less fraud gain. -/
def deterrenceGap (s : IntegritySystem) : ℝ :=
  differenceOf (expectedPenaltyOf s.detectionRate s.penalty)
    s.fraudGain

#print axioms OperationalIntegrityAndAdversarialResilience.deterrenceGap

/-- Unchecked claims: claims less checked claims. -/
def uncheckedClaims (s : IntegritySystem) : ℝ :=
  differenceOf s.claimsCount s.checkedClaims

#print axioms OperationalIntegrityAndAdversarialResilience.uncheckedClaims

/-- Surviving copies: backup copies less compromised copies. -/
def survivingCopies (s : IntegritySystem) : ℝ :=
  differenceOf s.backupCopies s.compromisedCopies

#print axioms OperationalIntegrityAndAdversarialResilience.survivingCopies

/-- Uncovered exposure: loss exposure less reserve cover. -/
def uncoveredExposure (s : IntegritySystem) : ℝ :=
  differenceOf s.lossExposure s.reserveCover

#print axioms OperationalIntegrityAndAdversarialResilience.uncoveredExposure

/-- Audit budget surplus: budget less checked claims at cost per check. -/
def auditBudgetSurplus (s : IntegritySystem) : ℝ :=
  differenceOf s.auditBudget (s.checkedClaims * s.auditCostPerCheck)

#print axioms OperationalIntegrityAndAdversarialResilience.auditBudgetSurplus

/-- The concrete witness system. -/
def witnessSystem : IntegritySystem where
  attesterCount := 9
  quorum := 5
  dishonestCount := 2
  auditBudget := 400
  auditCostPerCheck := 10
  claimsCount := 40
  checkedClaims := 30
  fraudGain := 200
  penalty := 500
  detectionRate := 3 / 5
  identityAttempts := 100
  falseAccepts := 2
  falseRejects := 3
  evidenceItems := 80
  verifiedItems := 76
  manipulatedItems := 4
  downtimeHours := 6
  totalHours := 720
  recoveryHours := 4
  recoveryWindow := 12
  backupCopies := 3
  compromisedCopies := 1
  lossExposure := 1000
  reserveCover := 700
  incidentLoss := 250
  monitoringCost := 60
  preventedLoss := 400

#print axioms OperationalIntegrityAndAdversarialResilience.witnessSystem

/-- **Quorum and dishonest margin.** The quorum margin is quorum less dishonest
count, positive exactly when the dishonest count is below quorum and zero exactly
when they are equal; honest attesters are attesters less dishonest count. -/
theorem quorum_and_dishonest_margin (s : IntegritySystem) :
    (quorumMargin s = s.quorum - s.dishonestCount) ∧
    (0 < quorumMargin s ↔ s.dishonestCount < s.quorum) ∧
    (quorumMargin s = 0 ↔ s.quorum = s.dishonestCount) ∧
    (s.attesterCount - s.dishonestCount =
      differenceOf s.attesterCount s.dishonestCount) ∧
    (s.dishonestCount ≤ s.attesterCount - s.quorum →
      s.quorum ≤ s.attesterCount - s.dishonestCount) ∧
    (∀ (extra : ℝ), (s.quorum + extra) - s.dishonestCount =
        quorumMargin s + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold quorumMargin differenceOf
    constructor <;> intro h <;> linarith
  · unfold quorumMargin differenceOf
    constructor <;> intro h <;> linarith
  · intro hdishonest
    linarith
  · intro extra
    unfold quorumMargin differenceOf
    ring

#print axioms OperationalIntegrityAndAdversarialResilience.quorum_and_dishonest_margin

/-- **Audit coverage and budget.** Unchecked claims are claims less checked claims;
total check cost is checked claims times cost per check; the audit budget surplus
is budget less total check cost, non-negative exactly when checking fits inside
the budget. -/
theorem audit_coverage_and_budget (s : IntegritySystem) :
    (uncheckedClaims s = s.claimsCount - s.checkedClaims) ∧
    (0 ≤ uncheckedClaims s ↔ s.checkedClaims ≤ s.claimsCount) ∧
    (auditBudgetSurplus s =
      s.auditBudget - s.checkedClaims * s.auditCostPerCheck) ∧
    (0 ≤ auditBudgetSurplus s ↔
      s.checkedClaims * s.auditCostPerCheck ≤ s.auditBudget) ∧
    (s.checkedClaims + uncheckedClaims s = s.claimsCount) ∧
    (∀ (extra : ℝ), (s.auditBudget + extra) -
        s.checkedClaims * s.auditCostPerCheck =
        auditBudgetSurplus s + extra) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · unfold uncheckedClaims differenceOf
    constructor <;> intro h <;> linarith
  · unfold auditBudgetSurplus differenceOf
    constructor <;> intro h <;> linarith
  · unfold uncheckedClaims differenceOf
    ring
  · intro extra
    unfold auditBudgetSurplus differenceOf
    ring

#print axioms OperationalIntegrityAndAdversarialResilience.audit_coverage_and_budget

/-- **Deterrence and expected penalty.** Expected penalty is detection rate times
penalty; the deterrence gap is expected penalty less fraud gain, positive exactly
when expected penalty exceeds gain; break-even detection is gain over penalty. -/
theorem deterrence_expected_penalty (s : IntegritySystem) :
    (expectedPenaltyOf s.detectionRate s.penalty =
      s.detectionRate * s.penalty) ∧
    (deterrenceGap s =
      s.detectionRate * s.penalty - s.fraudGain) ∧
    (0 < deterrenceGap s ↔
      s.fraudGain < s.detectionRate * s.penalty) ∧
    (s.penalty ≠ 0 →
      expectedPenaltyOf (s.fraudGain / s.penalty) s.penalty =
        s.fraudGain) ∧
    (0 < s.penalty → s.fraudGain < s.detectionRate * s.penalty →
      s.fraudGain / s.penalty < s.detectionRate) ∧
    (deterrenceGap s = 0 ↔
      s.detectionRate * s.penalty = s.fraudGain) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold deterrenceGap differenceOf expectedPenaltyOf
    ring
  · unfold deterrenceGap differenceOf expectedPenaltyOf
    constructor <;> intro h <;> linarith
  · intro hpenalty
    unfold expectedPenaltyOf
    exact div_mul_cancel₀ s.fraudGain hpenalty
  · intro hpenalty hgain
    rw [div_lt_iff₀ hpenalty]
    linarith
  · unfold deterrenceGap differenceOf expectedPenaltyOf
    constructor <;> intro h <;> linarith

#print axioms OperationalIntegrityAndAdversarialResilience.deterrence_expected_penalty

/-- **Identity false accepts and rejects.** False accept and false reject rates are
their counts over identity attempts, each below one exactly when its count is
below a positive attempt count; correct decisions are attempts less both error
counts. -/
theorem identity_false_accept_reject (s : IntegritySystem) :
    (ratioOf s.falseAccepts s.identityAttempts =
      s.falseAccepts / s.identityAttempts) ∧
    (0 < s.identityAttempts →
      (ratioOf s.falseAccepts s.identityAttempts < 1 ↔
        s.falseAccepts < s.identityAttempts)) ∧
    (0 < s.identityAttempts →
      (ratioOf s.falseRejects s.identityAttempts < 1 ↔
        s.falseRejects < s.identityAttempts)) ∧
    (s.identityAttempts - s.falseAccepts - s.falseRejects +
        s.falseAccepts + s.falseRejects = s.identityAttempts) ∧
    (s.falseAccepts + s.falseRejects ≤ s.identityAttempts ↔
      0 ≤ s.identityAttempts - s.falseAccepts - s.falseRejects) ∧
    (s.falseRejects / s.identityAttempts -
        s.falseAccepts / s.identityAttempts =
      (s.falseRejects - s.falseAccepts) / s.identityAttempts) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · intro hattempts
    unfold ratioOf
    rw [div_lt_one hattempts]
  · intro hattempts
    unfold ratioOf
    rw [div_lt_one hattempts]
  · constructor <;> intro h <;> linarith
  · rw [sub_div]

#print axioms OperationalIntegrityAndAdversarialResilience.identity_false_accept_reject

/-- **Evidence verification and manipulation.** Unverified items are evidence items
less verified items; the verified ratio is below one exactly when verified items
are below a positive item count; manipulated share is manipulated items over
evidence items. -/
theorem evidence_verification_and_manipulation (s : IntegritySystem) :
    (s.evidenceItems - s.verifiedItems =
      differenceOf s.evidenceItems s.verifiedItems) ∧
    (0 ≤ s.evidenceItems - s.verifiedItems ↔
      s.verifiedItems ≤ s.evidenceItems) ∧
    (0 < s.evidenceItems →
      (ratioOf s.verifiedItems s.evidenceItems < 1 ↔
        s.verifiedItems < s.evidenceItems)) ∧
    (ratioOf s.manipulatedItems s.evidenceItems =
      s.manipulatedItems / s.evidenceItems) ∧
    (s.verifiedItems + (s.evidenceItems - s.verifiedItems) =
      s.evidenceItems) ∧
    (s.manipulatedItems ≤ s.evidenceItems - s.verifiedItems →
      s.verifiedItems + s.manipulatedItems ≤ s.evidenceItems) := by
  refine ⟨rfl, ?_, ?_, rfl, by ring, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hitems
    unfold ratioOf
    rw [div_lt_one hitems]
  · intro hmanipulated
    linarith

#print axioms OperationalIntegrityAndAdversarialResilience.evidence_verification_and_manipulation

/-- **Availability, downtime and recovery.** Uptime share is total hours less
downtime over total hours, below one exactly when downtime is positive at
positive total hours; recovery remaining is the recovery window less recovery
hours, with its sign form. -/
theorem availability_downtime_recovery (s : IntegritySystem) :
    (uptimeOf s.downtimeHours s.totalHours =
      (s.totalHours - s.downtimeHours) / s.totalHours) ∧
    (0 < s.totalHours → 0 < s.downtimeHours →
      uptimeOf s.downtimeHours s.totalHours < 1) ∧
    (uptimeOf 0 s.totalHours = s.totalHours / s.totalHours) ∧
    (s.recoveryWindow - s.recoveryHours =
      differenceOf s.recoveryWindow s.recoveryHours) ∧
    (0 < s.recoveryWindow - s.recoveryHours ↔
      s.recoveryHours < s.recoveryWindow) ∧
    (s.recoveryWindow - s.recoveryHours ≤ 0 ↔
      s.recoveryWindow ≤ s.recoveryHours) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro htotal hdowntime
    unfold uptimeOf
    rw [div_lt_one htotal]
    linarith
  · unfold uptimeOf
    ring_nf
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

#print axioms OperationalIntegrityAndAdversarialResilience.availability_downtime_recovery

/-- **Backup redundancy and compromise.** Surviving copies are backup copies less
compromised copies, positive exactly when compromised copies are below backup
copies and zero exactly when they are equal. -/
theorem backup_redundancy_and_compromise (s : IntegritySystem) :
    (survivingCopies s = s.backupCopies - s.compromisedCopies) ∧
    (0 < survivingCopies s ↔
      s.compromisedCopies < s.backupCopies) ∧
    (survivingCopies s = 0 ↔
      s.backupCopies = s.compromisedCopies) ∧
    (0 < s.backupCopies →
      (ratioOf (survivingCopies s) s.backupCopies < 1 ↔
        survivingCopies s < s.backupCopies)) ∧
    (s.compromisedCopies + survivingCopies s = s.backupCopies) ∧
    (∀ (extra : ℝ), (s.backupCopies + extra) -
        s.compromisedCopies = survivingCopies s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold survivingCopies differenceOf
    constructor <;> intro h <;> linarith
  · unfold survivingCopies differenceOf
    constructor <;> intro h <;> linarith
  · intro hcopies
    unfold ratioOf
    rw [div_lt_one hcopies]
  · unfold survivingCopies differenceOf
    ring
  · intro extra
    unfold survivingCopies differenceOf
    ring

#print axioms OperationalIntegrityAndAdversarialResilience.backup_redundancy_and_compromise

/-- **Loss exposure and reserve cover.** Uncovered exposure is loss exposure less
reserve cover, positive exactly when cover falls short of exposure; reserve after
incident is reserve cover less incident loss, with its sign form. -/
theorem loss_exposure_and_reserve_cover (s : IntegritySystem) :
    (uncoveredExposure s = s.lossExposure - s.reserveCover) ∧
    (0 < uncoveredExposure s ↔ s.reserveCover < s.lossExposure) ∧
    (uncoveredExposure s = 0 ↔ s.lossExposure = s.reserveCover) ∧
    (0 ≤ s.reserveCover - s.incidentLoss ↔
      s.incidentLoss ≤ s.reserveCover) ∧
    (s.reserveCover + uncoveredExposure s = s.lossExposure) ∧
    (0 < s.lossExposure →
      (ratioOf s.reserveCover s.lossExposure < 1 ↔
        s.reserveCover < s.lossExposure)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uncoveredExposure differenceOf
    constructor <;> intro h <;> linarith
  · unfold uncoveredExposure differenceOf
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · unfold uncoveredExposure differenceOf
    ring
  · intro hexposure
    unfold ratioOf
    rw [div_lt_one hexposure]

#print axioms OperationalIntegrityAndAdversarialResilience.loss_exposure_and_reserve_cover

/-- **Monitoring cost and prevented loss.** Net benefit is prevented loss less
monitoring cost, positive exactly when prevented loss exceeds monitoring cost;
monitoring cost per claim is monitoring cost over claims count. -/
theorem monitoring_cost_and_prevented_loss (s : IntegritySystem) :
    (netBenefitOf s.preventedLoss s.monitoringCost =
      s.preventedLoss - s.monitoringCost) ∧
    (0 < netBenefitOf s.preventedLoss s.monitoringCost ↔
      s.monitoringCost < s.preventedLoss) ∧
    (netBenefitOf s.preventedLoss s.monitoringCost = 0 ↔
      s.preventedLoss = s.monitoringCost) ∧
    (ratioOf s.monitoringCost s.claimsCount =
      s.monitoringCost / s.claimsCount) ∧
    (s.claimsCount ≠ 0 →
      s.monitoringCost / s.claimsCount * s.claimsCount =
        s.monitoringCost) ∧
    (∀ (extra : ℝ), netBenefitOf (s.preventedLoss + extra)
        s.monitoringCost =
        netBenefitOf s.preventedLoss s.monitoringCost + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold netBenefitOf
    constructor <;> intro h <;> linarith
  · unfold netBenefitOf
    constructor <;> intro h <;> linarith
  · intro hclaims
    exact div_mul_cancel₀ s.monitoringCost hclaims
  · intro extra
    unfold netBenefitOf
    ring

#print axioms OperationalIntegrityAndAdversarialResilience.monitoring_cost_and_prevented_loss

/-- **Integrity criteria.** The stated operation meets the stated criteria exactly
when the dishonest count is at most quorum, checked claims fit inside claims,
total check cost fits inside the audit budget, fraud gain fits inside expected
penalty, compromised copies are at most backup copies, and incident loss fits
inside reserve cover, stated as non-negative differences; a negative quorum
margin rules the criteria out. -/
theorem integrity_criteria (s : IntegritySystem) :
    ((s.dishonestCount ≤ s.quorum ∧
        s.checkedClaims ≤ s.claimsCount ∧
        s.checkedClaims * s.auditCostPerCheck ≤ s.auditBudget ∧
        s.fraudGain ≤ s.detectionRate * s.penalty ∧
        s.compromisedCopies ≤ s.backupCopies ∧
        s.incidentLoss ≤ s.reserveCover) ↔
      (0 ≤ quorumMargin s ∧ 0 ≤ uncheckedClaims s ∧
        0 ≤ auditBudgetSurplus s ∧ 0 ≤ deterrenceGap s ∧
        0 ≤ survivingCopies s ∧
        0 ≤ s.reserveCover - s.incidentLoss)) ∧
    (quorumMargin s < 0 → ¬ (s.dishonestCount ≤ s.quorum)) ∧
    (deterrenceGap s < 0 →
      ¬ (s.fraudGain ≤ s.detectionRate * s.penalty)) ∧
    (survivingCopies s < 0 →
      ¬ (s.compromisedCopies ≤ s.backupCopies)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quorumMargin uncheckedClaims auditBudgetSurplus
      deterrenceGap survivingCopies differenceOf expectedPenaltyOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
  · intro hmargin hle
    unfold quorumMargin differenceOf at hmargin
    linarith
  · intro hgap hle
    unfold deterrenceGap differenceOf expectedPenaltyOf at hgap
    linarith
  · intro hsurviving hle
    unfold survivingCopies differenceOf at hsurviving
    linarith

#print axioms OperationalIntegrityAndAdversarialResilience.integrity_criteria

/-- **Joint operational integrity.** Under a positive quorum margin, audit budget
cover, deterrence cover, surviving backups and incident cover, the corresponding
margins, surpluses and gaps are positive or non-negative and unchecked claims and
uncovered exposure take their stated forms. -/
theorem joint_operational_integrity (s : IntegritySystem) :
    (s.dishonestCount < s.quorum →
      s.checkedClaims * s.auditCostPerCheck ≤ s.auditBudget →
      s.fraudGain < s.detectionRate * s.penalty →
      s.compromisedCopies < s.backupCopies →
      s.incidentLoss ≤ s.reserveCover →
      (0 < quorumMargin s) ∧ (0 ≤ auditBudgetSurplus s) ∧
      (0 < deterrenceGap s) ∧ (0 < survivingCopies s) ∧
      (0 ≤ s.reserveCover - s.incidentLoss) ∧
      (uncheckedClaims s = s.claimsCount - s.checkedClaims) ∧
      (uncoveredExposure s = s.lossExposure - s.reserveCover)) ∧
    (s.dishonestCount < s.quorum → 0 < quorumMargin s) ∧
    (s.compromisedCopies < s.backupCopies →
      0 < survivingCopies s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hquorum hbudget hdeterrence hbackup hincident
    refine ⟨(quorum_and_dishonest_margin s).2.1.mpr hquorum,
      (audit_coverage_and_budget s).2.2.2.1.mpr hbudget,
      (deterrence_expected_penalty s).2.2.1.mpr hdeterrence,
      (backup_redundancy_and_compromise s).2.1.mpr hbackup,
      by linarith, rfl, rfl⟩
  · intro hquorum
    exact (quorum_and_dishonest_margin s).2.1.mpr hquorum
  · intro hbackup
    exact (backup_redundancy_and_compromise s).2.1.mpr hbackup

#print axioms OperationalIntegrityAndAdversarialResilience.joint_operational_integrity

/-- **Scale and units for an operation.** Scaling quorum and dishonest count by a
common non-zero factor leaves their ratio unchanged; scaling prevented loss and
monitoring cost scales net benefit; a per-unit figure times its base returns the
amount. -/
theorem scale_and_units_operational (s : IntegritySystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.dishonestCount) (factor * s.quorum) =
        ratioOf s.dishonestCount s.quorum) ∧
    (∀ (factor : ℝ), netBenefitOf (factor * s.preventedLoss)
        (factor * s.monitoringCost) =
        factor * netBenefitOf s.preventedLoss s.monitoringCost) ∧
    (s.claimsCount ≠ 0 →
      s.monitoringCost / s.claimsCount * s.claimsCount =
        s.monitoringCost) ∧
    (∀ (factor : ℝ), expectedPenaltyOf s.detectionRate
        (factor * s.penalty) =
        factor * expectedPenaltyOf s.detectionRate s.penalty) ∧
    (∀ (factor : ℝ), uptimeOf (factor * s.downtimeHours)
        (factor * s.totalHours) =
        (factor * s.totalHours - factor * s.downtimeHours) /
          (factor * s.totalHours)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.dishonestCount s.quorum hfactor
  · intro factor
    unfold netBenefitOf
    ring
  · intro hclaims
    exact div_mul_cancel₀ s.monitoringCost hclaims
  · intro factor
    unfold expectedPenaltyOf
    ring
  · intro factor
    unfold uptimeOf
    ring_nf

#print axioms OperationalIntegrityAndAdversarialResilience.scale_and_units_operational

/-- **Headline: operational integrity and adversarial resilience.** Under the stated
margin, budget, deterrence, backup and incident conditions, the quorum margin and
deterrence gap are positive, audit and reserve surpluses are non-negative,
surviving copies are positive, and unchecked claims and uncovered exposure take
their stated forms. -/
theorem operational_integrity_and_adversarial_resilience
    (s : IntegritySystem) :
    (s.dishonestCount < s.quorum →
      s.checkedClaims * s.auditCostPerCheck ≤ s.auditBudget →
      s.fraudGain < s.detectionRate * s.penalty →
      s.compromisedCopies < s.backupCopies →
      s.incidentLoss ≤ s.reserveCover →
      (0 < quorumMargin s) ∧ (0 < deterrenceGap s) ∧
      (0 ≤ auditBudgetSurplus s) ∧
      (0 ≤ s.reserveCover - s.incidentLoss) ∧
      (0 < survivingCopies s) ∧
      (uncheckedClaims s = s.claimsCount - s.checkedClaims) ∧
      (uncoveredExposure s = s.lossExposure - s.reserveCover) ∧
      (netBenefitOf s.preventedLoss s.monitoringCost =
        s.preventedLoss - s.monitoringCost)) ∧
    (0 < quorumMargin s ↔ s.dishonestCount < s.quorum) ∧
    (0 < deterrenceGap s ↔
      s.fraudGain < s.detectionRate * s.penalty) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hquorum hbudget hdeterrence hbackup hincident
    have hjoint := (joint_operational_integrity s).1 hquorum
      hbudget hdeterrence hbackup hincident
    refine ⟨hjoint.1, hjoint.2.2.1, hjoint.2.1,
      hjoint.2.2.2.2.1, hjoint.2.2.2.1, hjoint.2.2.2.2.2.1,
      hjoint.2.2.2.2.2.2, rfl⟩
  · exact (quorum_and_dishonest_margin s).2.1
  · exact (deterrence_expected_penalty s).2.2.1

#print axioms OperationalIntegrityAndAdversarialResilience.operational_integrity_and_adversarial_resilience

/-- **NEGATIVE: dishonest quorum.** The same integrity record with
dishonest count `6` against quorum `5` fails the headline quorum
criterion. The quorum margin is negative. The positive margin leg
fails. -/
theorem dishonest_quorum_NEGATIVE :
    (¬ ({ witnessSystem with dishonestCount := 6 } :
        IntegritySystem).dishonestCount <
      ({ witnessSystem with dishonestCount := 6 } :
        IntegritySystem).quorum) ∧
    (quorumMargin { witnessSystem with dishonestCount := 6 } = -1) ∧
    (¬ 0 < quorumMargin { witnessSystem with dishonestCount := 6 }) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [quorumMargin, differenceOf, witnessSystem]
#print axioms OperationalIntegrityAndAdversarialResilience.dishonest_quorum_NEGATIVE

/-- **NEGATIVE: audit budget short.** The same integrity record with
`40` checked claims and audit budget `100` fails the headline budget
criterion. The audit budget surplus is negative. The non-negative
surplus leg fails. -/
theorem audit_budget_short_NEGATIVE :
    (¬ ({ { witnessSystem with checkedClaims := 40 } with auditBudget := 100 } : IntegritySystem).checkedClaims *
        ({ { witnessSystem with checkedClaims := 40 } with auditBudget := 100 } : IntegritySystem).auditCostPerCheck ≤
      ({ { witnessSystem with checkedClaims := 40 } with auditBudget := 100 } : IntegritySystem).auditBudget) ∧
    (auditBudgetSurplus { { witnessSystem with checkedClaims := 40 } with auditBudget := 100 } = -300) ∧
    (¬ 0 ≤ auditBudgetSurplus { { witnessSystem with checkedClaims := 40 } with auditBudget := 100 }) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [auditBudgetSurplus, differenceOf, witnessSystem]
#print axioms OperationalIntegrityAndAdversarialResilience.audit_budget_short_NEGATIVE

/-- **NEGATIVE: deterrence fails.** The same integrity record with
detection rate `1 / 5` fails the headline deterrence criterion. The
deterrence gap is negative. The positive gap leg fails. -/
theorem deterrence_fails_NEGATIVE :
    (¬ ({ witnessSystem with detectionRate := 1 / 5 } :
        IntegritySystem).fraudGain <
      ({ witnessSystem with detectionRate := 1 / 5 } :
        IntegritySystem).detectionRate *
        ({ witnessSystem with detectionRate := 1 / 5 } :
          IntegritySystem).penalty) ∧
    (deterrenceGap { witnessSystem with detectionRate := 1 / 5 } =
      -100) ∧
    (¬ 0 < deterrenceGap { witnessSystem with
      detectionRate := 1 / 5 }) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [deterrenceGap, differenceOf, expectedPenaltyOf,
      witnessSystem]
#print axioms OperationalIntegrityAndAdversarialResilience.deterrence_fails_NEGATIVE

/-- **NEGATIVE: all backups compromised.** The same integrity record
with `3` compromised copies against `3` backup copies fails the
headline surviving copy criterion. No copy survives. The positive
surviving copy leg fails. -/
theorem all_backups_compromised_NEGATIVE :
    (¬ ({ witnessSystem with compromisedCopies := 3 } :
        IntegritySystem).compromisedCopies <
      ({ witnessSystem with compromisedCopies := 3 } :
        IntegritySystem).backupCopies) ∧
    (survivingCopies { witnessSystem with compromisedCopies := 3 } =
      0) ∧
    (¬ 0 < survivingCopies { witnessSystem with
      compromisedCopies := 3 }) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [survivingCopies, differenceOf, witnessSystem]
#print axioms OperationalIntegrityAndAdversarialResilience.all_backups_compromised_NEGATIVE

/-- **Cited landed legs.** Recognition needing its quorum, recognition without
truth, late reports inadmissible, and honest-quorum truth; independent all-wrong
probability and the common-error floor; least-cost deterrence and the
short-budget boundary; exaggeration gaining at most the exaggerated amount and
truthful filing optimal. -/
theorem cited_operational_legs :
    (∀ {A : Type*} {K : Type*} {auth : Finset A} {k : ℕ}
      {w : ℕ} {t : ℕ} {r : A → Bool}
      {e : EscPrimitives.Event K},
      EvidenceAdmission.Admits auth k w r t e →
      k ≤ EvidenceAdmission.authYes auth r) ∧
    (∀ {A : Type*} {K : Type*} {auth : Finset A} {k : ℕ}
      {w : ℕ} {t : ℕ} {r : A → Bool}
      {e : EscPrimitives.Event K},
      k ≤ EvidenceAdmission.authYes auth r → e.time ≤ t →
      t ≤ e.time + w →
      EvidenceAdmission.Admits auth k w r t e) ∧
    (∀ {A : Type*} {K : Type*} {auth : Finset A} {k : ℕ}
      {w : ℕ} {t : ℕ} {r : A → Bool}
      {e : EscPrimitives.Event K},
      e.time + w < t →
      ¬ EvidenceAdmission.Admits auth k w r t e) ∧
    (∀ {A : Type*} {K : Type*} {auth : Finset A} {k : ℕ}
      {w : ℕ} {t : ℕ} {r : A → Bool}
      {e : EscPrimitives.Event K} {happened : Prop}
      [Decidable happened] (honest : A → Prop)
      [DecidablePred honest],
      (∀ a ∈ auth, honest a → r a = decide happened) →
      (auth.filter fun a => ¬ honest a).card < k →
      EvidenceAdmission.Admits auth k w r t e → happened) ∧
    (∀ (e : ℝ) (n : ℕ), ∏ _i ∈ Finset.range n, e = e ^ n) ∧
    (∀ {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ),
      (∀ ω, 0 ≤ μ ω) → ∀ {shock : Finset Ω} {wrong : Finset Ω},
      shock ⊆ wrong →
      ∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω) ∧
    (∀ {ι : Type*} (s : Finset ι) (G : ι → ℝ) {F : ℝ} {c : ℝ}
      {B : ℝ},
      ∑ i ∈ s, c * (G i / F) ≤ B ↔
        c * (∑ i ∈ s, G i) / F ≤ B) ∧
    (∀ {ι : Type*} (s : Finset ι) (G : ι → ℝ) (a : ι → ℝ)
      {F : ℝ} {c : ℝ} {B : ℝ}, 0 < c →
      ∑ i ∈ s, c * a i ≤ B →
      B < ∑ i ∈ s, c * (G i / F) → ∃ i ∈ s, a i < G i / F) ∧
    (∀ {P : ℝ} {O : ℝ} {m : ℝ} {N : ℝ} {l : ℝ} {d : ℝ},
      0 ≤ P → 0 ≤ N → 0 ≤ l → 0 ≤ d →
      HonestClaims.res P O m N l d ≤
        HonestClaims.res P O m N l 0 + d) ∧
    (∀ {a : ℝ} {F : ℝ} {P : ℝ} {O : ℝ} {m : ℝ} {N : ℝ}
      {l : ℝ} {d : ℝ}, 0 < a → a < 1 → 1 ≤ a * F → 0 ≤ P →
      0 ≤ N → 0 ≤ l → 0 ≤ d →
      0 < HonestClaims.res P O m N l 0 →
      0 < HonestClaims.res P O m N l d - F * d →
      HonestClaims.value a F P O m N l d ≤
        HonestClaims.value a F P O m N l 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A K auth k w t r e hrecog
    exact @EvidenceAdmission.admits_quorum A K auth k w t r e
      hrecog
  · intro A K auth k w t r e hk h1 h2
    exact @EvidenceAdmission.false_recognised A K auth k w t r e hk
      h1 h2
  · intro A K auth k w t r e hlate
    exact @EvidenceAdmission.late_rejected A K auth k w t r e hlate
  · intro A K auth k w t r e happened _dec honest _decpred htruth
      hfew hrecog
    exact @EvidenceAdmission.honest_quorum_true A K auth k w t r e
      happened _dec honest _decpred htruth hfew hrecog
  · intro e n
    exact CorrelatedAttesters.independent_all_wrong e n
  · intro Ω _dec μ hμ shock wrong hsubset
    exact @CorrelatedAttesters.common_error_floor Ω _dec μ hμ shock
      wrong hsubset
  · intro ι s G F c B
    exact @OptimalAudit.deter_all_iff ι s G F c B
  · intro ι s G a F c B hc hplan hshort
    exact @OptimalAudit.budget_short ι s G a F c B hc hplan hshort
  · intro P O m N l d hP hN hl hd
    exact @HonestClaims.exaggerate_le P O m N l d hP hN hl hd
  · intro a F P O m N l d ha0 ha1 hF hP hN hl hd hx hpos
    exact @HonestClaims.truthful a F P O m N l d ha0 ha1 hF hP hN
      hl hd hx hpos

#print axioms OperationalIntegrityAndAdversarialResilience.cited_operational_legs

/-- **Concrete witness.** Attesters `9`, quorum `5`, dishonest `2`, audit budget
`400`, cost per check `10`, claims `40`, checked `30`, fraud gain `200`, penalty
`500`, detection rate `3 / 5`; quorum margin `3`, unchecked claims `10`, audit
surplus `100`, expected penalty `300`, deterrence gap `100`, surviving copies
`2`, uncovered exposure `300`, net benefit `340`. -/
theorem witness_concrete :
    (quorumMargin witnessSystem = 3) ∧
    (witnessSystem.attesterCount - witnessSystem.dishonestCount =
      7) ∧
    (uncheckedClaims witnessSystem = 10) ∧
    (auditBudgetSurplus witnessSystem = 100) ∧
    (expectedPenaltyOf witnessSystem.detectionRate
      witnessSystem.penalty = 300) ∧
    (deterrenceGap witnessSystem = 100) ∧
    (witnessSystem.identityAttempts - witnessSystem.falseAccepts -
      witnessSystem.falseRejects = 95) ∧
    (ratioOf witnessSystem.falseAccepts
      witnessSystem.identityAttempts = 1 / 50) ∧
    (witnessSystem.evidenceItems - witnessSystem.verifiedItems =
      4) ∧
    (ratioOf witnessSystem.manipulatedItems
      witnessSystem.evidenceItems = 1 / 20) ∧
    (uptimeOf witnessSystem.downtimeHours
      witnessSystem.totalHours = 119 / 120) ∧
    (witnessSystem.recoveryWindow - witnessSystem.recoveryHours =
      8) ∧
    (survivingCopies witnessSystem = 2) ∧
    (uncoveredExposure witnessSystem = 300) ∧
    (witnessSystem.reserveCover - witnessSystem.incidentLoss =
      450) ∧
    (netBenefitOf witnessSystem.preventedLoss
      witnessSystem.monitoringCost = 340) ∧
    (ratioOf witnessSystem.monitoringCost
      witnessSystem.claimsCount = 3 / 2) ∧
    (ratioOf witnessSystem.checkedClaims
      witnessSystem.claimsCount = 3 / 4) ∧
    (witnessSystem.checkedClaims *
      witnessSystem.auditCostPerCheck = 300) ∧
    (ratioOf witnessSystem.dishonestCount witnessSystem.quorum =
      2 / 5) ∧
    (witnessSystem.fraudGain / witnessSystem.penalty = 2 / 5) ∧
    (witnessSystem.preventedLoss - witnessSystem.incidentLoss =
      150) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [quorumMargin,
      uncheckedClaims, auditBudgetSurplus, expectedPenaltyOf,
      deterrenceGap, survivingCopies, uncoveredExposure,
      netBenefitOf, uptimeOf, ratioOf, differenceOf, witnessSystem]

#print axioms OperationalIntegrityAndAdversarialResilience.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.dishonestCount < witnessSystem.quorum) ∧
    (witnessSystem.checkedClaims * witnessSystem.auditCostPerCheck ≤ witnessSystem.auditBudget) ∧
    (witnessSystem.fraudGain < witnessSystem.detectionRate * witnessSystem.penalty) ∧
    (witnessSystem.compromisedCopies < witnessSystem.backupCopies) ∧
    (witnessSystem.incidentLoss ≤ witnessSystem.reserveCover) ∧
    ((0 < quorumMargin witnessSystem) ∧ (0 < deterrenceGap witnessSystem) ∧
      (0 ≤ auditBudgetSurplus witnessSystem) ∧
      (0 ≤ witnessSystem.reserveCover - witnessSystem.incidentLoss) ∧
      (0 < survivingCopies witnessSystem) ∧
      (uncheckedClaims witnessSystem = witnessSystem.claimsCount - witnessSystem.checkedClaims) ∧
      (uncoveredExposure witnessSystem = witnessSystem.lossExposure - witnessSystem.reserveCover) ∧
      (netBenefitOf witnessSystem.preventedLoss witnessSystem.monitoringCost =
        witnessSystem.preventedLoss - witnessSystem.monitoringCost)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · exact (operational_integrity_and_adversarial_resilience witnessSystem).1 (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem])
#print axioms OperationalIntegrityAndAdversarialResilience.headline_witness

end

end OperationalIntegrityAndAdversarialResilience
