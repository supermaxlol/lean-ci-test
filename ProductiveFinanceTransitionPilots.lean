/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims
import OwnershipDistribution
import DynamicSettlement

/-!
# Productive finance transition pilots (Stage 1415)

Roadmap 1367--1416, Milestone 20 (1412--1416), Stage 1415: design
practical pilots for productive asset finance, shared ownership and
institutional settlement. The landed base already has the pieces
separately: units issued at a stated value recover exactly the amount
raised, a claims waterfall pays out the smaller of the pool and the
total claim, par claims above assets leave some holder paid below par,
payment at net asset value pays out exactly the assets, and reserves at
least the par claims make payment at par feasible
(`FinancingClaims.units_value`, `waterfall_sum`, `par_trilemma`,
`nav_total`, `reserved_par`, Stage 1067); capital income is distributed
in proportion to ownership and total wealth is labour income plus profit
at shares summing to one (`OwnershipDistribution.capital_income_share`,
`total_wealth`, Stage 250); and paying a settled total out by the
governance rule returns the total while the settlement waterfall pays
the smaller of pool and claims (`DynamicSettlement.distribution_total`,
`waterfall_total`, Stage 1104). The neighbouring stages state the rest
of the programme in prose for this stage: comparative constitutional
economics (1412), legal enforceability (1413) and operational integrity
(1414) behind it in Milestone 20, the general release (1416) ahead of
it, with the matched comparison (1410) and out-of-sample validation
(1411) behind it in Milestone 19. What no landed stage joins is the
pilot-design question stated before any pilot is run: given eligible,
enrolled, completed and dropped participants against a minimum viable
and a target count, an asset cost against participant, sponsor and
reserve contributions, ownership units at a stated unit value, asset
output against operating cost, a distribution pool against distributions
due and paid, settlement claims settled and unsettled, a pilot budget
against administration cost per participant, baseline, pilot and
comparison output, evaluation months elapsed and remaining, adverse
events and a subsidy, which differences the stated numbers support,
which they do not, and exactly where the boundaries lie -- enrolment
below the minimum viable count, contributions below asset cost,
distributions paid below distributions due, and pilot output below the
comparison output once the subsidy is counted. This stage builds that
join.

The restricted layer is one stated pilot design at stated numbers, with
no pilot in hand and none claimed. Every number is a supplied parameter
or a supplied outcome of a pilot that would have to be recruited,
financed, operated, settled and evaluated in the real world before any
of these numbers existed. A statement here is conditional arithmetic: if
the enrolment, contribution, output, distribution and budget figures
take these values, then the gap, surplus, margin or gain must take that
value. Nothing is recruited, financed, owned, settled or evaluated in
this layer. Enrolment above a stated minimum is a difference of two
supplied counts, not proof that participants exist, consent or stay, and
pilot output above baseline is not a causal effect of the pilot.

A pilot is not validated by this stage and cannot be validated by a Lean
proof. Whether participants can be recruited without coercion or
selection that destroys the comparison, whether the asset produces the
stated output, whether shared ownership is legally effective and Shariah
compliant in the pilot jurisdiction, whether settlement survives
operational failure, and whether outcomes generalise beyond the pilot
site are questions for institutional design, legal review, operational
testing and independent real-world evaluation. The same holds for any
claim that a successful pilot would scale: scale-up is a separate
empirical and institutional question. What the formal layer can do, and
does, is fix the arithmetic a pilot design and its evaluation would have
to report, so that a gap between stated design and stated outcome cannot
be hidden inside a single success figure.

A pilot design also has to state what would count as failure before it
starts, and this layer states those boundaries as arithmetic rather than
as narrative. Enrolment below the minimum viable count, contributions
below asset cost, distributions paid below distributions due, settled
claims below settlement claims, administration cost above the pilot
budget, elapsed months beyond the evaluation window and gain that
vanishes once subsidy is counted are each a signed difference, so an
evaluation cannot report the favourable differences and omit the
unfavourable ones without changing the stated numbers. Pre-stating the
differences is not pre-registration and does not bind any evaluator; it
fixes what an honest report would have to show.

The transition question is likewise stated without being answered. A
pilot is a transition device: participants move from an existing
arrangement to shared ownership of a productive asset, finance moves
from sponsor and reserve contributions toward participant ownership
units, and settlement moves from institutional promise to paid
distributions. Each movement has a stated stock and a stated flow in
this layer -- units issued against asset cost, contributions against
asset cost, distributions paid against distributions due -- and the gaps
between stock and flow are exactly the transition risk. Whether the
transition completes in any real place, at what cost to whom, and
whether participants are better off than under the arrangement they
left, are not settled by the gaps closing at stated numbers.

The framework is deliberately two-sided. Enrolment can clear the minimum
viable count while falling short of target. Contributions can cover
asset cost while distributions paid fall short of distributions due.
Pilot output can exceed baseline while trailing the comparison once
subsidy is counted, and the budget can cover administration at the
stated enrolment while leaving most settlement claims unsettled. The
headline therefore joins the differences without collapsing them into a
single pilot score: criteria are stated one by one, and the NEGATIVEs
mark where a single-criterion reading breaks.

**Results.**

* `enrolment_and_viability`: the enrolment gap is eligible less enrolled
  participants, positive exactly when enrolment is below eligibility and
  zero exactly when they are equal; the viability margin is enrolled
  less the minimum viable count.
* `completion_and_dropout`: the completion gap is enrolled less
  completed participants, with its sign and zero forms; dropped
  participants are stated against enrolment as a ratio.
* `funding_and_contributions`: total contribution is participant plus
  sponsor plus reserve contribution; the funding surplus is total
  contribution less asset cost, non-negative exactly when contributions
  cover the asset.
* `units_and_unit_value`: issued value is ownership units issued times
  unit value; the unit-value gap is issued value less asset cost, with
  break-even unit value as asset cost over units issued.
* `output_and_operating_cost`: net output is asset output less operating
  cost, positive exactly when output exceeds operating cost; operating
  cost per enrolled participant is operating cost over enrolment.
* `distribution_pool_and_payment`: the distribution gap is distributions
  due less distributions paid, positive exactly when payment falls short
  of what is due; the pool remainder is the distribution pool less
  distributions paid.
* `settlement_claims_and_budget`: unsettled claims are settlement claims
  less settled claims; total administration cost is enrolled
  participants times cost per participant; the budget surplus is pilot
  budget less total administration cost, non-negative exactly when
  administration fits inside the budget.
* `baseline_pilot_comparison`: output gain is pilot output less baseline
  output; the comparison gap is pilot output less comparison output;
  gain net of subsidy is output gain less the subsidy amount.
* `evaluation_window_and_events`: months remaining are evaluation months
  less elapsed months, with sign forms; adverse events per enrolled
  participant is adverse events over enrolment.
* `target_and_scale_gap`: the target gap is target less enrolled
  participants, with sign and zero forms; eligible participants are
  stated against the target count.
* `subsidy_and_admin_burden`: subsidy net of operating cost is subsidy
  less operating cost at stated numbers, with sign forms; subsidy per
  enrolled participant is subsidy over enrolment.
* `pilot_criteria`: the stated design meets the stated criteria exactly
  when enrolled participants fit inside eligible participants, completed
  fit inside enrolled, asset cost fits inside total contribution,
  distributions paid fit inside distributions due, total administration
  cost fits inside the pilot budget, and the minimum viable count fits
  inside enrolment, stated as non-negative differences.
* `joint_pilot_design`: under viability, funding cover, distribution
  cover, budget cover and a positive output gain, the corresponding
  margins, surpluses and gains are positive or non-negative and the
  enrolment and completion gaps take their stated forms.
* `scale_and_units_pilot`: scaling enrolled and eligible participants by
  a common non-zero factor leaves their ratio unchanged; scaling pilot
  and baseline output scales output gain; a per-unit figure times its
  base returns the amount.
* `productive_finance_transition_pilots` (headline): under the stated
  viability, funding, distribution, budget and gain conditions, the
  viability margin and output gain are positive, funding and budget
  surpluses are non-negative, and enrolment, completion and distribution
  gaps take their stated forms.
* `below_minimum_viable_NEGATIVE` (NEGATIVE): enrolled `40` against a
  minimum viable count of `50` leaves viability margin `-10`, and target
  `100` leaves a shortfall of `60`. A stated pilot design is not a
  viable pilot at low stated enrolment.
* `funding_shortfall_NEGATIVE` (NEGATIVE): contributions `300` plus
  `300` plus `100` total `700` against asset cost `1000`, funding
  surplus `-300`. A stated asset is not a financed asset.
* `distribution_shortfall_NEGATIVE` (NEGATIVE): distributions due `500`
  with paid `350` leave a distribution gap of `150`, and settlement
  claims `40` with settled `10` leave `30` unsettled. A stated
  distribution pool is not payment of what is due.
* `subsidy_masked_gain_NEGATIVE` (NEGATIVE): pilot output `900` against
  baseline `700` gains `200`, but subsidy `250` leaves gain net of
  subsidy `-50`, and comparison output `950` leaves comparison gap
  `-50`. Output above baseline is not an unsubsidised gain or a gain
  over the comparison.
* `cited_pilot_legs`: landed legs cited whole -- units at stated value
  recovering the amount raised, the waterfall paying the smaller of pool
  and claims, par claims above assets leaving a holder short, net-asset-
  value payment paying exactly the assets, and reserves covering par
  claims making par payment feasible (Stage 1067); capital income in
  proportion to ownership and total wealth at shares summing to one
  (Stage 250); settled-total distribution returning the total and the
  settlement waterfall bound (Stage 1104).
* `witness_concrete`: eligible `120`, enrolled `80`, completed `64`,
  dropped `16`, minimum viable `50`, target `100`, asset cost `1000`,
  contributions `400`, `400` and `200`, units issued `80`, unit value
  `5`, asset output `900`, operating cost `300`, distribution pool
  `600`, due `500`, paid `450`, settlement claims `40`, settled `36`,
  pilot budget `500`, administration cost per participant `2`, baseline
  `700`, pilot output `900`, comparison `750`, evaluation months `12`,
  elapsed `9`, adverse events `3`, subsidy `100`; enrolment gap `40`,
  completion gap `16`, viability margin `30`, funding surplus `0`, net
  output `600`, distribution gap `50`, budget surplus `340`, output gain
  `200`, gain net of subsidy `100`.

**Supplied:** eligible, enrolled, completed and dropped participants,
minimum viable and target counts; asset cost and participant, sponsor
and reserve contributions; ownership units issued and unit value; asset
output and operating cost; distribution pool, distributions due and
paid; settlement claims and settled claims; pilot budget and
administration cost per participant; baseline, pilot and comparison
output; evaluation months and elapsed months; adverse events; subsidy
amount. No pilot, participant, asset, sponsor, settlement system or
evaluation is supplied or claimed in hand; these are the parameters and
outcomes a pilot design and its evaluation would have to report, at
whatever values they report them, for a pilot identified outside this
layer.
**Derived:** enrolment gap, completion gap and viability margin;
total contribution and funding surplus; issued value and unit-value gap;
net output and operating cost per participant; distribution gap and pool
remainder; unsettled claims, total administration cost and budget
surplus; output gain, comparison gap and gain net of subsidy; months
remaining and adverse events per participant; the stated criteria
conjunction; and all four NEGATIVEs.

**Built on.** `FinancingClaims` (Stage 1067), `OwnershipDistribution`
(Stage 250), `DynamicSettlement` (Stage 1104), cited as proved there,
not re-derived. Neighbouring stages 1410, 1411, 1412, 1413, 1414 and
1416 are prose-cited only, not imported.

**Status: PARTIAL.** The one-design, stated-numbers pilot arithmetic is
complete as stated. Not yet joined: any actual pilot, site, participant
cohort or asset; recruitment, consent and selection; legal
enforceability of the pilot contracts (1413); operational integrity of
pilot settlement (1414); the constitutional comparison behind the design
(1412); the matched financial architecture comparison (1410) or out-of-
sample validation (1411); the general release (1416); causal
identification of pilot effects; scale-up from pilot to general
provision; join to landed GE.

**Not claimed.** No pilot is in hand and none is claimed; pilot
feasibility, participant welfare, asset performance, shared-ownership
effectiveness, settlement safety, legal enforceability and Shariah
compliance are not validated here and cannot be certified by Lean proofs
-- they need independent real-world institutional, legal and operational
validation of an identified pilot. Supplied numbers are not parameters
or outcomes of any real pilot, participant, asset or sponsor, estimates,
or forecasts; enrolment above a stated minimum is not proof that
participants exist or consent; output above baseline is not a causal
effect; contributions covering asset cost at stated numbers are not
proof that finance can be raised; no number about any real country,
firm, pilot or household.
-/

namespace ProductiveFinanceTransitionPilots

noncomputable section

/-- One stated pilot design at stated numbers. Each field on its own
line with its own type. -/
structure PilotDesign where
  eligibleParticipants : ℝ
  enrolledParticipants : ℝ
  completedParticipants : ℝ
  droppedParticipants : ℝ
  minimumViableParticipants : ℝ
  targetParticipants : ℝ
  assetCost : ℝ
  participantContribution : ℝ
  sponsorContribution : ℝ
  reserveContribution : ℝ
  ownershipUnitsIssued : ℝ
  unitValue : ℝ
  assetOutput : ℝ
  operatingCost : ℝ
  distributionPool : ℝ
  distributionsDue : ℝ
  distributionsPaid : ℝ
  settlementClaims : ℝ
  settledClaims : ℝ
  pilotBudget : ℝ
  adminCostPerParticipant : ℝ
  baselineOutput : ℝ
  pilotOutput : ℝ
  comparisonOutput : ℝ
  evaluationMonths : ℝ
  elapsedMonths : ℝ
  adverseEvents : ℝ
  subsidyAmount : ℝ
#print axioms ProductiveFinanceTransitionPilots.PilotDesign

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference
#print axioms ProductiveFinanceTransitionPilots.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole
#print axioms ProductiveFinanceTransitionPilots.ratioOf

/-- Issued value at a stated unit count and unit value. -/
def issuedValueOf (units : ℝ) (value : ℝ) : ℝ := units * value
#print axioms ProductiveFinanceTransitionPilots.issuedValueOf

/-- Net output at a stated asset output and operating cost. -/
def netOutputOf (output : ℝ) (cost : ℝ) : ℝ := output - cost
#print axioms ProductiveFinanceTransitionPilots.netOutputOf

/-- Output gain at a stated pilot output and baseline output. -/
def outputGainOf (pilot : ℝ) (baseline : ℝ) : ℝ := pilot - baseline
#print axioms ProductiveFinanceTransitionPilots.outputGainOf

/-- Enrolment gap: eligible less enrolled participants. -/
def enrolmentGap (s : PilotDesign) : ℝ :=
  differenceOf s.eligibleParticipants s.enrolledParticipants
#print axioms ProductiveFinanceTransitionPilots.enrolmentGap

/-- Completion gap: enrolled less completed participants. -/
def completionGap (s : PilotDesign) : ℝ :=
  differenceOf s.enrolledParticipants s.completedParticipants
#print axioms ProductiveFinanceTransitionPilots.completionGap

/-- Viability margin: enrolled less minimum viable participants. -/
def viabilityMargin (s : PilotDesign) : ℝ :=
  differenceOf s.enrolledParticipants s.minimumViableParticipants
#print axioms ProductiveFinanceTransitionPilots.viabilityMargin

/-- Funding surplus: total contribution less asset cost. -/
def fundingSurplus (s : PilotDesign) : ℝ :=
  differenceOf (s.participantContribution + s.sponsorContribution +
      s.reserveContribution) s.assetCost
#print axioms ProductiveFinanceTransitionPilots.fundingSurplus

/-- Distribution gap: distributions due less distributions paid. -/
def distributionGap (s : PilotDesign) : ℝ :=
  differenceOf s.distributionsDue s.distributionsPaid
#print axioms ProductiveFinanceTransitionPilots.distributionGap

/-- Budget surplus: pilot budget less administration at stated enrolment. -/
def budgetSurplus (s : PilotDesign) : ℝ :=
  differenceOf s.pilotBudget
    (s.enrolledParticipants * s.adminCostPerParticipant)
#print axioms ProductiveFinanceTransitionPilots.budgetSurplus

/-- The concrete witness pilot design. -/
def witnessSystem : PilotDesign where
  eligibleParticipants := 120
  enrolledParticipants := 80
  completedParticipants := 64
  droppedParticipants := 16
  minimumViableParticipants := 50
  targetParticipants := 100
  assetCost := 1000
  participantContribution := 400
  sponsorContribution := 400
  reserveContribution := 200
  ownershipUnitsIssued := 80
  unitValue := 5
  assetOutput := 900
  operatingCost := 300
  distributionPool := 600
  distributionsDue := 500
  distributionsPaid := 450
  settlementClaims := 40
  settledClaims := 36
  pilotBudget := 500
  adminCostPerParticipant := 2
  baselineOutput := 700
  pilotOutput := 900
  comparisonOutput := 750
  evaluationMonths := 12
  elapsedMonths := 9
  adverseEvents := 3
  subsidyAmount := 100
#print axioms ProductiveFinanceTransitionPilots.witnessSystem

/-- **Enrolment and viability.** The enrolment gap is eligible less enrolled
participants, positive exactly when enrolment is below eligibility and
zero exactly when they are equal; the viability margin is enrolled less
the minimum viable count. -/
theorem enrolment_and_viability (s : PilotDesign) :
    (enrolmentGap s = s.eligibleParticipants - s.enrolledParticipants) ∧
    (0 < enrolmentGap s ↔ s.enrolledParticipants < s.eligibleParticipants) ∧
    (enrolmentGap s = 0 ↔ s.eligibleParticipants = s.enrolledParticipants) ∧
    (s.targetParticipants - s.enrolledParticipants =
      differenceOf s.targetParticipants s.enrolledParticipants) ∧
    (s.enrolledParticipants + enrolmentGap s = s.eligibleParticipants) ∧
    (0 < s.eligibleParticipants →
      (ratioOf (enrolmentGap s) s.eligibleParticipants < 1 ↔
        enrolmentGap s < s.eligibleParticipants)) ∧
    (∀ (extra : ℝ), (s.eligibleParticipants + extra) - s.enrolledParticipants =
        enrolmentGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold enrolmentGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold enrolmentGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold enrolmentGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold enrolmentGap differenceOf
    ring
#print axioms ProductiveFinanceTransitionPilots.enrolment_and_viability

/-- **Completion and dropout.** The completion gap is enrolled less
completed participants, positive exactly when completion is below
enrolment and zero exactly when they are equal; dropped participants are
stated against the target count. -/
theorem completion_and_dropout (s : PilotDesign) :
    (completionGap s = s.enrolledParticipants - s.completedParticipants) ∧
    (0 < completionGap s ↔ s.completedParticipants < s.enrolledParticipants) ∧
    (completionGap s = 0 ↔ s.enrolledParticipants = s.completedParticipants) ∧
    (s.droppedParticipants - s.completedParticipants =
      differenceOf s.droppedParticipants s.completedParticipants) ∧
    (s.completedParticipants + completionGap s = s.enrolledParticipants) ∧
    (0 < s.enrolledParticipants →
      (ratioOf (completionGap s) s.enrolledParticipants < 1 ↔
        completionGap s < s.enrolledParticipants)) ∧
    (∀ (extra : ℝ), (s.enrolledParticipants + extra) - s.completedParticipants =
        completionGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold completionGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold completionGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold completionGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold completionGap differenceOf
    ring
#print axioms ProductiveFinanceTransitionPilots.completion_and_dropout

/-- **Funding and contributions.** Total contribution is participant plus sponsor
plus reserve contribution; the funding surplus is total contribution less asset
cost, non-negative exactly when contributions cover the asset. -/
theorem funding_and_contributions (s : PilotDesign) :
    (fundingSurplus s =
      s.participantContribution + s.sponsorContribution +
        s.reserveContribution - s.assetCost) ∧
    (0 ≤ fundingSurplus s ↔
      s.assetCost ≤ s.participantContribution +
        s.sponsorContribution + s.reserveContribution) ∧
    (fundingSurplus s = 0 ↔
      s.participantContribution + s.sponsorContribution +
        s.reserveContribution = s.assetCost) ∧
    (s.assetCost + fundingSurplus s =
      s.participantContribution + s.sponsorContribution +
        s.reserveContribution) ∧
    (0 < s.assetCost →
      (ratioOf (fundingSurplus s) s.assetCost < 1 ↔
        fundingSurplus s < s.assetCost)) ∧
    (∀ (extra : ℝ),
      (s.participantContribution + extra) +
          s.sponsorContribution + s.reserveContribution -
          s.assetCost =
        fundingSurplus s + extra) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fundingSurplus differenceOf
    ring
  · unfold fundingSurplus differenceOf
    constructor <;> intro h <;> linarith
  · unfold fundingSurplus differenceOf
    constructor <;> intro h <;> linarith
  · unfold fundingSurplus differenceOf
    ring
  · intro hcost
    unfold ratioOf
    rw [div_lt_one hcost]
  · intro extra
    unfold fundingSurplus differenceOf
    ring
#print axioms ProductiveFinanceTransitionPilots.funding_and_contributions

/-- **Units and unit value.** Issued value is ownership units issued times unit
value; the unit-value gap is issued value less asset cost, positive exactly when
issued value exceeds asset cost; break-even unit value is asset cost over units
issued. -/
theorem units_and_unit_value (s : PilotDesign) :
    (issuedValueOf s.ownershipUnitsIssued s.unitValue =
      s.ownershipUnitsIssued * s.unitValue) ∧
    (differenceOf
        (issuedValueOf s.ownershipUnitsIssued s.unitValue)
        s.assetCost =
      s.ownershipUnitsIssued * s.unitValue - s.assetCost) ∧
    (0 < differenceOf
        (issuedValueOf s.ownershipUnitsIssued s.unitValue)
        s.assetCost ↔
      s.assetCost < s.ownershipUnitsIssued * s.unitValue) ∧
    (s.ownershipUnitsIssued ≠ 0 →
      issuedValueOf s.ownershipUnitsIssued
          (s.assetCost / s.ownershipUnitsIssued) =
        s.assetCost) ∧
    (0 < s.ownershipUnitsIssued →
      s.assetCost < s.ownershipUnitsIssued * s.unitValue →
      s.assetCost / s.ownershipUnitsIssued < s.unitValue) ∧
    (differenceOf
        (issuedValueOf s.ownershipUnitsIssued s.unitValue)
        s.assetCost = 0 ↔
      s.ownershipUnitsIssued * s.unitValue = s.assetCost) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold differenceOf issuedValueOf
    ring
  · unfold differenceOf issuedValueOf
    constructor <;> intro h <;> linarith
  · intro hunits
    unfold issuedValueOf
    rw [mul_div_cancel₀ s.assetCost hunits]
  · intro hunits hcost
    rw [div_lt_iff₀ hunits]
    linarith
  · unfold differenceOf issuedValueOf
    constructor <;> intro h <;> linarith
#print axioms ProductiveFinanceTransitionPilots.units_and_unit_value

/-- **Output and operating cost.** Net output is asset output less operating
cost, positive exactly when output exceeds operating cost and zero
exactly when they are equal; operating cost per enrolled participant is
operating cost over enrolment. -/
theorem output_and_operating_cost (s : PilotDesign) :
    (netOutputOf s.assetOutput s.operatingCost =
      s.assetOutput - s.operatingCost) ∧
    (0 < netOutputOf s.assetOutput s.operatingCost ↔
      s.operatingCost < s.assetOutput) ∧
    (netOutputOf s.assetOutput s.operatingCost = 0 ↔
      s.assetOutput = s.operatingCost) ∧
    (ratioOf s.operatingCost s.enrolledParticipants =
      s.operatingCost / s.enrolledParticipants) ∧
    (s.enrolledParticipants ≠ 0 →
      s.operatingCost / s.enrolledParticipants * s.enrolledParticipants =
        s.operatingCost) ∧
    (∀ (extra : ℝ), netOutputOf (s.assetOutput + extra)
        s.operatingCost =
        netOutputOf s.assetOutput s.operatingCost + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold netOutputOf
    constructor <;> intro h <;> linarith
  · unfold netOutputOf
    constructor <;> intro h <;> linarith
  · intro hbase
    exact div_mul_cancel₀ s.operatingCost hbase
  · intro extra
    unfold netOutputOf
    ring
#print axioms ProductiveFinanceTransitionPilots.output_and_operating_cost

/-- **Distribution pool and payment.** The distribution gap is distributions
due less distributions paid, positive exactly when payment falls short
of what is due and zero exactly when they are equal; the pool remainder
is stated against the distribution pool. -/
theorem distribution_pool_and_payment (s : PilotDesign) :
    (distributionGap s = s.distributionsDue - s.distributionsPaid) ∧
    (0 < distributionGap s ↔ s.distributionsPaid < s.distributionsDue) ∧
    (distributionGap s = 0 ↔ s.distributionsDue = s.distributionsPaid) ∧
    (s.distributionPool - s.distributionsPaid =
      differenceOf s.distributionPool s.distributionsPaid) ∧
    (s.distributionsPaid + distributionGap s = s.distributionsDue) ∧
    (0 < s.distributionsDue →
      (ratioOf (distributionGap s) s.distributionsDue < 1 ↔
        distributionGap s < s.distributionsDue)) ∧
    (∀ (extra : ℝ), (s.distributionsDue + extra) - s.distributionsPaid =
        distributionGap s + extra) := by
  refine ⟨rfl, ?_, ?_,, rfl ?_, ?_, ?_⟩
  · unfold distributionGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold distributionGap differenceOf
    constructor <;> intro h <;> linarith
  · unfold distributionGap differenceOf
    ring
  · intro hpos
    unfold ratioOf
    rw [div_lt_one hpos]
  · intro extra
    unfold distributionGap differenceOf
    ring
#print axioms ProductiveFinanceTransitionPilots.distribution_pool_and_payment

/-- **Settlement claims and budget.** Unsettled claims are settlement claims
less settled claims; total administration cost is enrolled participants
times cost per participant; the budget surplus is pilot budget less
total administration cost, non-negative exactly when administration fits
inside the budget. -/
theorem settlement_claims_and_budget (s : PilotDesign) :
    (s.settlementClaims - s.settledClaims =
      differenceOf s.settlementClaims s.settledClaims) ∧
    (s.settledClaims * s.adminCostPerParticipant =
      s.adminCostPerParticipant * s.settledClaims) ∧
    (budgetSurplus s =
      s.pilotBudget - s.settledClaims * s.adminCostPerParticipant) ∧
    (0 ≤ budgetSurplus s ↔
      s.settledClaims * s.adminCostPerParticipant ≤ s.pilotBudget) ∧
    (0 < s.settlementClaims →
      (ratioOf s.settledClaims s.settlementClaims < 1 ↔
        s.settledClaims < s.settlementClaims)) ∧
    (s.settledClaims + (s.settlementClaims - s.settledClaims) =
      s.settlementClaims) := by
  refine ⟨rfl, by ring, ?_, ?_, ?_, ?_⟩
  · unfold budgetSurplus differenceOf
    ring
  · unfold budgetSurplus differenceOf
    constructor <;> intro h <;> linarith
  · intro htotal
    unfold ratioOf
    rw [div_lt_one htotal]
  · ring
#print axioms ProductiveFinanceTransitionPilots.settlement_claims_and_budget

/-- **Baseline, pilot and comparison output.** Output gain is pilot output less
baseline output, positive exactly when pilot output exceeds baseline; the
comparison gap is pilot output less comparison output; gain net of subsidy is
output gain less the subsidy amount. -/
theorem baseline_pilot_comparison (s : PilotDesign) :
    (outputGainOf s.pilotOutput s.baselineOutput =
      s.pilotOutput - s.baselineOutput) ∧
    (0 < outputGainOf s.pilotOutput s.baselineOutput ↔
      s.baselineOutput < s.pilotOutput) ∧
    (s.pilotOutput - s.comparisonOutput =
      differenceOf s.pilotOutput s.comparisonOutput) ∧
    (0 < s.pilotOutput - s.comparisonOutput ↔
      s.comparisonOutput < s.pilotOutput) ∧
    (outputGainOf s.pilotOutput s.baselineOutput -
        s.subsidyAmount =
      s.pilotOutput - s.baselineOutput - s.subsidyAmount) ∧
    (s.subsidyAmount <
        outputGainOf s.pilotOutput s.baselineOutput ↔
      0 < outputGainOf s.pilotOutput s.baselineOutput -
        s.subsidyAmount) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · unfold outputGainOf
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · unfold outputGainOf
    ring
  · unfold outputGainOf
    constructor <;> intro h <;> linarith
#print axioms ProductiveFinanceTransitionPilots.baseline_pilot_comparison

/-- **Evaluation window and adverse events.** Elapsed months and adverse
events are stated as ratios of evaluation months, each below one exactly
when its count is below a positive evaluation window; months remaining
are evaluation months less elapsed months in the difference form. -/
theorem evaluation_window_and_events (s : PilotDesign) :
    (ratioOf s.elapsedMonths s.evaluationMonths =
      s.elapsedMonths / s.evaluationMonths) ∧
    (0 < s.evaluationMonths →
      (ratioOf s.elapsedMonths s.evaluationMonths < 1 ↔
        s.elapsedMonths < s.evaluationMonths)) ∧
    (0 < s.evaluationMonths →
      (ratioOf s.adverseEvents s.evaluationMonths < 1 ↔
        s.adverseEvents < s.evaluationMonths)) ∧
    (s.evaluationMonths - s.elapsedMonths - s.adverseEvents +
        s.elapsedMonths + s.adverseEvents = s.evaluationMonths) ∧
    (s.elapsedMonths + s.adverseEvents ≤ s.evaluationMonths ↔
      0 ≤ s.evaluationMonths - s.elapsedMonths - s.adverseEvents) ∧
    (s.adverseEvents / s.evaluationMonths -
        s.elapsedMonths / s.evaluationMonths =
      (s.adverseEvents - s.elapsedMonths) / s.evaluationMonths) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · intro hden
    unfold ratioOf
    rw [div_lt_one hden]
  · constructor <;> intro h <;> linarith
  · rw [sub_div]
#print axioms ProductiveFinanceTransitionPilots.evaluation_window_and_events

/-- **Target and scale gap.** The target gap is target less enrolled
participants, positive exactly when enrolment is below target and zero
exactly when they are equal; eligible participants are stated against
the target count. -/
theorem target_and_scale_gap (s : PilotDesign) :
    (s.targetParticipants - s.enrolledParticipants =
      differenceOf s.targetParticipants s.enrolledParticipants) ∧
    (0 < s.targetParticipants - s.enrolledParticipants ↔
      s.enrolledParticipants < s.targetParticipants) ∧
    (s.targetParticipants - s.enrolledParticipants = 0 ↔
      s.targetParticipants = s.enrolledParticipants) ∧
    (s.eligibleParticipants - s.enrolledParticipants =
      differenceOf s.eligibleParticipants s.enrolledParticipants) ∧
    (s.enrolledParticipants +
        (s.targetParticipants - s.enrolledParticipants) =
      s.targetParticipants) ∧
    (0 < s.targetParticipants →
      (ratioOf (enrolmentGap s) s.targetParticipants < 1 ↔
        enrolmentGap s < s.targetParticipants)) ∧
    (∀ (extra : ℝ), (s.targetParticipants + extra) - s.enrolledParticipants =
        (s.targetParticipants - s.enrolledParticipants) + extra) := by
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
#print axioms ProductiveFinanceTransitionPilots.target_and_scale_gap

/-- **Subsidy and administration burden.** Subsidy net of administration
cost is subsidy less operating cost in the stated form, positive exactly
when subsidy exceeds that cost; subsidy per enrolled participant is
subsidy over enrolment. -/
theorem subsidy_and_admin_burden (s : PilotDesign) :
    (netOutputOf s.subsidyAmount s.operatingCost =
      s.subsidyAmount - s.operatingCost) ∧
    (0 < netOutputOf s.subsidyAmount s.operatingCost ↔
      s.operatingCost < s.subsidyAmount) ∧
    (netOutputOf s.subsidyAmount s.operatingCost = 0 ↔
      s.subsidyAmount = s.operatingCost) ∧
    (ratioOf s.operatingCost s.enrolledParticipants =
      s.operatingCost / s.enrolledParticipants) ∧
    (s.enrolledParticipants ≠ 0 →
      s.operatingCost / s.enrolledParticipants * s.enrolledParticipants =
        s.operatingCost) ∧
    (∀ (extra : ℝ), netOutputOf (s.subsidyAmount + extra)
        s.operatingCost =
        netOutputOf s.subsidyAmount s.operatingCost + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold netOutputOf
    constructor <;> intro h <;> linarith
  · unfold netOutputOf
    constructor <;> intro h <;> linarith
  · intro hbase
    exact div_mul_cancel₀ s.operatingCost hbase
  · intro extra
    unfold netOutputOf
    ring
#print axioms ProductiveFinanceTransitionPilots.subsidy_and_admin_burden

/-- **Pilot criteria.** The stated design meets the stated criteria exactly
when enrolled participants fit inside eligible participants, completed
fit inside enrolled, asset cost fits inside total contribution,
distributions paid fit inside distributions due, total administration
cost fits inside the pilot budget, and the minimum viable count fits
inside enrolment, stated as non-negative differences; a negative
enrolment gap, funding surplus or viability margin rules the criteria
out. -/
theorem pilot_criteria (s : PilotDesign) :
    ((s.enrolledParticipants ≤ s.eligibleParticipants ∧
        s.completedParticipants ≤ s.enrolledParticipants ∧
        s.assetCost ≤ s.participantContribution +
          s.sponsorContribution + s.reserveContribution ∧
        s.distributionsPaid ≤ s.distributionsDue ∧
        s.enrolledParticipants * s.adminCostPerParticipant ≤
          s.pilotBudget ∧
        s.minimumViableParticipants ≤ s.enrolledParticipants) ↔
      (0 ≤ enrolmentGap s ∧
        0 ≤ completionGap s ∧
        0 ≤ fundingSurplus s ∧
        0 ≤ distributionGap s ∧
        0 ≤ budgetSurplus s ∧
        0 ≤ viabilityMargin s)) ∧
    (enrolmentGap s < 0 →
      ¬ (s.enrolledParticipants ≤ s.eligibleParticipants)) ∧
    (fundingSurplus s < 0 →
      ¬ (s.assetCost ≤ s.participantContribution +
          s.sponsorContribution + s.reserveContribution)) ∧
    (viabilityMargin s < 0 →
      ¬ (s.minimumViableParticipants ≤
          s.enrolledParticipants)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold enrolmentGap completionGap fundingSurplus distributionGap
    budgetSurplus viabilityMargin differenceOf
    constructor
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by
        linarith, by linarith⟩
    · intro h
      refine ⟨by linarith, by linarith, by linarith, by linarith, by
        linarith, by linarith⟩
  · intro hgap hle
    unfold enrolmentGap completionGap fundingSurplus distributionGap
      budgetSurplus viabilityMargin differenceOf at hgap
    linarith
  · intro hgap hle
    unfold enrolmentGap completionGap fundingSurplus distributionGap
      budgetSurplus viabilityMargin differenceOf at hgap
    linarith
  · intro hgap hle
    unfold enrolmentGap completionGap fundingSurplus distributionGap
      budgetSurplus viabilityMargin differenceOf at hgap
    linarith
#print axioms ProductiveFinanceTransitionPilots.pilot_criteria

/-- **Joint pilot design.** Under viability, funding cover, distribution
cover, budget cover and a positive output gain, the viability margin and
output gain are positive, funding and budget surpluses are non-negative,
and the enrolment, completion and distribution gaps take their stated
forms. -/
theorem joint_pilot_design (s : PilotDesign) :
    s.minimumViableParticipants < s.enrolledParticipants →
    s.assetCost ≤ s.participantContribution + s.sponsorContribution +
      s.reserveContribution →
    s.distributionsPaid ≤ s.distributionsDue →
    s.enrolledParticipants * s.adminCostPerParticipant ≤ s.pilotBudget →
    s.baselineOutput < s.pilotOutput →
    (0 < viabilityMargin s) ∧
    (0 ≤ fundingSurplus s) ∧
    (0 ≤ distributionGap s) ∧
    (0 ≤ budgetSurplus s) ∧
    (0 < outputGainOf s.pilotOutput s.baselineOutput) ∧
    (enrolmentGap s = s.eligibleParticipants - s.enrolledParticipants) ∧
    (completionGap s = s.enrolledParticipants - s.completedParticipants) := by
  intro h1 h2 h3 h4 h5
  refine ⟨by unfold viabilityMargin differenceOf; linarith, by unfold
    fundingSurplus differenceOf; linarith, by unfold distributionGap
    differenceOf; linarith, by unfold budgetSurplus differenceOf; linarith,
    by unfold outputGainOf; linarith, rfl, rfl⟩
#print axioms ProductiveFinanceTransitionPilots.joint_pilot_design

/-- **Scale and units for a pilot.** Scaling enrolled and eligible
participants by a common non-zero factor leaves their ratio unchanged;
scaling pilot and baseline output scales output gain; a per-unit figure
times its base returns the amount. -/
theorem scale_and_units_pilot (s : PilotDesign) :
    (∀ (factor : ℝ), factor ≠ 0 → s.eligibleParticipants ≠ 0 →
      ratioOf (factor * s.enrolledParticipants) (factor * s.eligibleParticipants) =
        ratioOf s.enrolledParticipants s.eligibleParticipants) ∧
    (∀ (factor : ℝ),
      outputGainOf (factor * s.pilotOutput) (factor * s.baselineOutput) =
        factor * outputGainOf s.pilotOutput s.baselineOutput) ∧
    (s.eligibleParticipants ≠ 0 →
      ratioOf s.enrolledParticipants s.eligibleParticipants *
        s.eligibleParticipants = s.enrolledParticipants) ∧
    (∀ (extra : ℝ), (s.enrolledParticipants + extra) - s.eligibleParticipants =
        (s.enrolledParticipants - s.eligibleParticipants) + extra) ∧
    (ratioOf s.enrolledParticipants s.eligibleParticipants =
      s.enrolledParticipants / s.eligibleParticipants) ∧
    (∀ (factor : ℝ), factor * (s.enrolledParticipants - s.eligibleParticipants) =
        factor * s.enrolledParticipants - factor * s.eligibleParticipants) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro factor hfactor hb
    unfold ratioOf
    exact mul_div_mul_left s.enrolledParticipants s.eligibleParticipants hfactor
  · intro factor
    unfold outputGainOf
    ring
  · intro hb
    unfold ratioOf
    exact div_mul_cancel₀ s.enrolledParticipants hb
  · intro extra
    ring
  · intro factor
    ring
#print axioms ProductiveFinanceTransitionPilots.scale_and_units_pilot

/-- **Headline: productive finance transition pilots.** Under the stated
viability, funding, distribution, budget and gain conditions, the
viability margin and output gain are positive, funding and budget
surpluses are non-negative, and enrolment, completion and distribution
gaps take their stated forms. -/
theorem productive_finance_transition_pilots
    (s : PilotDesign)
    (hviable : s.minimumViableParticipants < s.enrolledParticipants)
    (hfunding : s.assetCost ≤ s.participantContribution +
      s.sponsorContribution + s.reserveContribution)
    (hdistribution : s.distributionsPaid ≤ s.distributionsDue)
    (hbudget : s.enrolledParticipants * s.adminCostPerParticipant ≤
      s.pilotBudget)
    (hgain : s.baselineOutput < s.pilotOutput) :
    (0 < viabilityMargin s) ∧
    (0 < outputGainOf s.pilotOutput s.baselineOutput) ∧
    (0 ≤ fundingSurplus s) ∧
    (0 ≤ budgetSurplus s) ∧
    (0 ≤ distributionGap s) ∧
    (enrolmentGap s = s.eligibleParticipants - s.enrolledParticipants) ∧
    (completionGap s = s.enrolledParticipants - s.completedParticipants) ∧
    (distributionGap s = s.distributionsDue - s.distributionsPaid) := by
  refine ⟨by unfold viabilityMargin differenceOf; linarith, by unfold
    outputGainOf; linarith, by unfold fundingSurplus differenceOf; linarith,
    by unfold budgetSurplus differenceOf; linarith, by unfold
    distributionGap differenceOf; linarith, rfl, rfl, rfl⟩
#print axioms ProductiveFinanceTransitionPilots.productive_finance_transition_pilots

/-- **Below minimum viable enrolment (NEGATIVE).** Enrolled `40` against a
minimum viable count of `50` leaves viability margin `-10`; target `100`
leaves a shortfall of `60`; eligible `120` leaves enrolment gap `80`. -/
theorem below_minimum_viable_NEGATIVE :
    (differenceOf 40 50 = -10) ∧
    (differenceOf 100 40 = 60) ∧
    (differenceOf 120 40 = 80) ∧
    (ratioOf 40 100 = 2 / 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, enrolmentGap, completionGap, fundingSurplus, distributionGap, budgetSurplus, viabilityMargin, netOutputOf, outputGainOf]
#print axioms ProductiveFinanceTransitionPilots.below_minimum_viable_NEGATIVE

/-- **Funding shortfall (NEGATIVE).** Contributions `300` plus `300` plus
`100` total `700` against asset cost `1000`, funding surplus `-300`;
units `80` at unit value `5` issue value `400`, below asset cost by
`600`. -/
theorem funding_shortfall_NEGATIVE :
    (300 + 300 + 100 = 700) ∧
    (differenceOf 700 1000 = -300) ∧
    (80 * 5 = 400) ∧
    (differenceOf 400 1000 = -600) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, enrolmentGap, completionGap, fundingSurplus, distributionGap, budgetSurplus, viabilityMargin, netOutputOf, outputGainOf]
#print axioms ProductiveFinanceTransitionPilots.funding_shortfall_NEGATIVE

/-- **Distribution and settlement shortfall (NEGATIVE).** Distributions due
`500` with paid `350` leave a distribution gap of `150`; settlement
claims `40` with settled `10` leave `30` unsettled; pool `600` less paid
`350` leaves remainder `250`. -/
theorem distribution_shortfall_NEGATIVE :
    (differenceOf 500 350 = 150) ∧
    (differenceOf 40 10 = 30) ∧
    (differenceOf 600 350 = 250) ∧
    (ratioOf 10 40 = 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, enrolmentGap, completionGap, fundingSurplus, distributionGap, budgetSurplus, viabilityMargin, netOutputOf, outputGainOf]
#print axioms ProductiveFinanceTransitionPilots.distribution_shortfall_NEGATIVE

/-- **Subsidy-masked gain (NEGATIVE).** Pilot output `900` against baseline
`700` gains `200`, but subsidy `250` leaves gain net of subsidy `-50`,
and comparison output `950` leaves comparison gap `-50`. -/
theorem subsidy_masked_gain_NEGATIVE :
    (outputGainOf 900 700 = 200) ∧
    (outputGainOf 900 700 - 250 = -50) ∧
    (differenceOf 900 950 = -50) ∧
    (netOutputOf 900 300 = 600) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [differenceOf, ratioOf, enrolmentGap, completionGap, fundingSurplus, distributionGap, budgetSurplus, viabilityMargin, netOutputOf, outputGainOf]
#print axioms ProductiveFinanceTransitionPilots.subsidy_masked_gain_NEGATIVE

/-- **Cited landed legs.** Units at stated value recovering the amount raised,
the waterfall paying the smaller of pool and total claim, par claims above assets
leaving a holder short, net-asset-value payment paying exactly the assets, and
reserves covering par claims making par payment feasible; capital income in
proportion to ownership and total wealth at shares summing to one; settled-total
distribution returning the total and the settlement waterfall bound. -/
theorem cited_pilot_legs :
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ (P : ℕ) (cs : List ℕ),
      (FinancingClaims.waterfall P cs).sum = min P cs.sum) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ)
      (A : ℝ), (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) →
      ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (R : ℝ),
      ∑ i ∈ s, D i ≤ R →
      ∃ pay : ι → ℝ, (∀ i ∈ s, pay i = D i) ∧
        ∑ i ∈ s, pay i ≤ R) ∧
    (∀ {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ), π ≠ 0 →
      (∑ h, θ h = 1) → ∀ (h : H),
      θ h * π / ∑ k, θ k * π = θ h) ∧
    (∀ {H : Type*} [Fintype H] (L : H → ℝ) (θ : H → ℝ) (π : ℝ),
      (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h =
        (∑ h, L h) + π) ∧
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ},
      (∑ i, x i = 1) → ∀ (μ : ℝ) (T : ℝ),
      ∑ i, GovernanceComparison.mix μ T x i = T) ∧
    (∀ (Pool : ℕ) (cs : List ℕ),
      (FinancingClaims.waterfall Pool cs).sum =
        min Pool cs.sum) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro P cs
    exact FinancingClaims.waterfall_sum P cs
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay
      hshort
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro ι s D R hR
    exact FinancingClaims.reserved_par (ι := ι) s D R hR
  · intro H _inst θ π hπ hθ h
    exact OwnershipDistribution.capital_income_share θ π hπ hθ h
  · intro H _inst L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
  · intro ι _inst _nonempty x hx μ T
    exact DynamicSettlement.distribution_total (μ := μ) (T := T)
      hx
  · intro Pool cs
    exact DynamicSettlement.waterfall_total Pool cs
#print axioms ProductiveFinanceTransitionPilots.cited_pilot_legs

/-- **Concrete witness.** Eligible `120`, enrolled `80`, completed `64`,
dropped `16`, minimum viable `50`, target `100`, asset cost `1000`,
contributions `400`, `400` and `200`, units issued `80`, unit value `5`,
asset output `900`, operating cost `300`, distribution pool `600`, due
`500`, paid `450`, settlement claims `40`, settled `36`, pilot budget
`500`, administration cost per participant `2`, baseline `700`, pilot
output `900`, comparison `750`; enrolment gap `40`, completion gap `16`,
viability margin `30`, funding surplus `0`, net output `600`,
distribution gap `50`, budget surplus `340`, output gain `200`, gain net
of subsidy `100`. -/
theorem witness_concrete :
    (enrolmentGap witnessSystem = 40) ∧
    (completionGap witnessSystem = 16) ∧
    (viabilityMargin witnessSystem = 30) ∧
    (fundingSurplus witnessSystem = 0) ∧
    (witnessSystem.participantContribution +
      witnessSystem.sponsorContribution +
      witnessSystem.reserveContribution = 1000) ∧
    (issuedValueOf witnessSystem.ownershipUnitsIssued
      witnessSystem.unitValue = 400) ∧
    (netOutputOf witnessSystem.assetOutput
      witnessSystem.operatingCost = 600) ∧
    (distributionGap witnessSystem = 50) ∧
    (witnessSystem.distributionPool -
      witnessSystem.distributionsPaid = 150) ∧
    (witnessSystem.settlementClaims -
      witnessSystem.settledClaims = 4) ∧
    (budgetSurplus witnessSystem = 340) ∧
    (witnessSystem.enrolledParticipants *
      witnessSystem.adminCostPerParticipant = 160) ∧
    (outputGainOf witnessSystem.pilotOutput
      witnessSystem.baselineOutput = 200) ∧
    (outputGainOf witnessSystem.pilotOutput
        witnessSystem.baselineOutput -
      witnessSystem.subsidyAmount = 100) ∧
    (witnessSystem.pilotOutput -
      witnessSystem.comparisonOutput = 150) ∧
    (witnessSystem.evaluationMonths -
      witnessSystem.elapsedMonths = 3) ∧
    (ratioOf witnessSystem.completedParticipants
      witnessSystem.enrolledParticipants = 4 / 5) ∧
    (ratioOf witnessSystem.enrolledParticipants
      witnessSystem.eligibleParticipants = 2 / 3) ∧
    (ratioOf witnessSystem.settledClaims
      witnessSystem.settlementClaims = 9 / 10) ∧
    (ratioOf witnessSystem.adverseEvents
      witnessSystem.enrolledParticipants = 3 / 80) ∧
    (witnessSystem.targetParticipants -
      witnessSystem.enrolledParticipants = 20) ∧
    (witnessSystem.assetCost /
      witnessSystem.ownershipUnitsIssued = 25 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [enrolmentGap, completionGap, fundingSurplus, distributionGap, budgetSurplus, viabilityMargin, netOutputOf, outputGainOf, differenceOf, ratioOf, witnessSystem, issuedValueOf]
#print axioms ProductiveFinanceTransitionPilots.witness_concrete

end

end ProductiveFinanceTransitionPilots
