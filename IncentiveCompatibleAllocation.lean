/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StrategyProofAllocationVCG
import MedianStrategyProof
import Screening

/-!
# Incentive-compatible allocation (Stage 1389)

Roadmap 1367--1416, Milestone 15 (1387--1391), Stage 1389: allocation mechanisms that
account for private information and strategic behaviour. The landed base already proves
dominant-strategy incentive compatibility and ex-post individual rationality for the
general Clarke-pivot mechanism, and that zero payments destroy that compatibility when
there are at least two agents and two outcomes
(`StrategyProofAllocationVCG.clarke_project_allocation_dsic_and_ir`,
`StrategyProofAllocationVCG.QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare`,
Stage 864), strategy-proofness of the weighted-median retention vote under single-peaked
preferences (`MedianStrategyProof.rmed_strategyproof`, Stage 755), and that profit
sharing does not select on risk among equal-mean types (`Screening.ps_no_selection`,
Stage 314). Screening and monitoring technology is Stage 1383 and hidden-action agency
is Stage 1384, both drafted in parallel and prose-cited only. No landed stage states the
allocation problem itself as one object: two applicants for one unit of productive
capital, each privately knowing the value the capital creates in their hands, each
reporting a value the allocator cannot directly see, an allocation rule, a payment rule,
participation, the budget surplus and what it can fund, the information rent, and the
ways the mechanism breaks -- no payments, first-price payments, collusion, capped
reports -- side by side, together with the revelation principle that justifies studying
direct report mechanisms at all. This stage builds that object and proves where truth
is a dominant strategy, what it costs, and where it fails.

An `AllocationProblem` has the two true values, the two reports, an audit probability
and penalty for a detected misreport, and a reserve need the budget surplus may be
required to fund. The allocation rule gives the unit to the higher report, ties to
applicant one; the Clarke payment charges the winner the loser's report and the loser
nothing. Every payoff below is a function of these fields, so the private information
is in the formulas, not asserted around them.

**Results.**

* `revelation_principle_restricted`: for two agents with private types, any indirect
  mechanism with dominant strategies induces a direct mechanism -- report your type,
  the mechanism plays your dominant strategy for you -- in which truthful reporting is
  dominant for both, with identical outcomes, and participation inherited. Studying
  direct mechanisms loses no implementable outcome in this class.
* `allocation_exhaustion_and_exclusivity`: the unit is allocated whole to exactly one
  applicant at every report profile; shares are non-negative, sum to one, and are never
  both positive. Scarcity is exact, not approximate.
* `threshold_and_own_report_independence`: applicant one wins exactly when their report
  reaches the other's, applicant two exactly when theirs strictly exceeds; conditional
  on winning, each payment is the opponent's report and does not move with the winner's
  own report. The payment prices the externality, not the claim.
* `truthful_efficiency`: at truthful reports the unit goes to a highest-value applicant
  and welfare equals the maximum of the two values, at least each value separately.
* `dsic_clarke`: truthful reporting is a dominant strategy for both applicants, against
  every opponent report and every deviation, with no sign restriction on values or
  reports. Private information does not have to be verified for truth to pay.
* `individual_rationality_and_rent`: truthful utilities are non-negative for both, the
  loser gets zero, and total truthful utility -- the information rent -- is exactly the
  gap between the two values. The rent is the price of the winner's private advantage.
* `budget_surplus_and_balance`: the budget surplus is exactly the smaller report,
  payments are non-negative at non-negative reports, utilities plus surplus exhaust
  welfare at every report profile, and the reserve need is funded exactly when it does
  not exceed the smaller report.
* `audit_deterrence`: an expected audit penalty deters a deviation exactly when the
  penalty reaches the deviation gain divided by the audit probability; below that
  threshold the deviation still pays in expectation. Verification substitutes for
  mechanism payments only at or above the derived threshold.
* `incentive_compatible_allocation` (headline): efficiency, dominant-strategy truth,
  individual rationality, the rent identity and the surplus identity in one tuple,
  joining the revelation principle above with the landed general Clarke mechanism, the
  median-vote strategy-proofness and the no-selection leg in `cited_mechanism_legs`.
* `zero_payment_manipulation_NEGATIVE` (NEGATIVE): with the same efficient allocation
  rule but no payments, a lower-value applicant who overstates past the opponent's
  value takes the unit and gains their whole value over truthful reporting. Efficient
  allocation without payments is manipulable; the payment is load-bearing.
* `first_price_shading_NEGATIVE` (NEGATIVE): charging the winner their own report
  makes truthful reporting yield zero and shading to the midpoint of the two values
  yield half the value gap. First-price payments reward understating value.
* `collusion_NEGATIVE` (NEGATIVE): dominant-strategy truth is not coalition-proof.
  When applicant one has the higher value, joint reports of zero hand them the unit
  payment-free; joint utility rises by exactly the lower value and the budget surplus
  falls to zero. Individual incentive compatibility does not imply group stability.
* `capped_report_NEGATIVE` (NEGATIVE): if reports are capped and both applicants
  report the cap, the tie rule allocates to applicant one whatever the true values;
  when applicant two's value is higher, welfare falls short of the maximum by exactly
  the value gap, and the surplus is stuck at the cap. A report cap pools types the
  mechanism needed to separate.
* `exact_balance_NEGATIVE` (NEGATIVE): at strictly positive reports the Clarke surplus
  is strictly positive, so exact budget balance fails; and by the zero-payment
  NEGATIVE, deleting the payments to force balance destroys dominant-strategy truth.
  In this class, efficiency with truth-telling leaves a surplus that must be assigned,
  rebated by a rule that does not depend on the recipient's own report, or held as
  reserve -- it cannot simply be wished away.
* `cited_mechanism_legs`: landed legs cited whole --
  `StrategyProofAllocationVCG.clarke_project_allocation_dsic_and_ir`,
  `StrategyProofAllocationVCG.QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare`,
  `MedianStrategyProof.rmed_strategyproof`, `Screening.ps_no_selection`.
* `witness_concrete`: values `90` and `60`, truthful reports, audit probability `1 / 4`,
  penalty `240`, reserve need `50`: allocation `1` / `0`, payments `60` / `0`,
  utilities `30` / `0`, welfare `90`, surplus `60` funding the reserve with `10` to
  spare, rent `30`, the deterring penalty for a gain of `60` exactly `240`, collusive
  joint utility `90` against `30`, first-price shading gain `15`, zero-payment
  overstatement gain `60` -- every identity attained at non-degenerate values.

**Supplied:** the two true values, the two reports, the audit probability and penalty,
the reserve need; the restricted mechanism class itself (one indivisible unit, two
applicants, quasilinear utilities, tie to applicant one); in the revelation lemma, the
type and message spaces, utilities, outcome rule and dominant strategies.
**Derived:** the revelation principle in the two-agent class, exhaustion and
exclusivity, the winning thresholds and own-report independence of payments, truthful
efficiency, dominant-strategy truth, individual rationality, the rent and surplus
identities, reserve funding, the audit deterrence threshold, and all five NEGATIVEs.

**Built on.** `StrategyProofAllocationVCG` (Stage 864:
`clarke_project_allocation_dsic_and_ir`,
`QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare`), `MedianStrategyProof`
(Stage 755: `rmed_strategyproof`), `Screening` (Stage 314: `ps_no_selection`), cited
as proved there, not re-derived. Neighbouring Milestone 15 stages 1387, 1388, 1390,
1391 and Milestone 14 stages 1383, 1384 are prose-cited only, not imported.

**Status: PARTIAL.** The two-applicant, one-unit, quasilinear problem is complete as
stated, and the revelation lemma is exact for two agents with dominant strategies.
Not yet joined: many applicants and many units inside this same object (the landed
Stage 864 mechanism is general, but its budget, rent and collusion analysis is not
carried here), divisible capital with diminishing returns, Bayesian incentive
compatibility under type distributions rather than dominant strategies, risk aversion,
wealth constraints that cap payments below the Clarke charge, coalition stability
beyond the two-agent collusion NEGATIVE (Stage 1390), screening technology behind the
audit probability (Stage 1383), hidden effort after allocation (Stage 1384), repeated
allocation and reputation, join to landed GE.

**Not claimed.** The Clarke mechanism is not claimed optimal, fair or preferable in
general; efficiency is total value at supplied values, not welfare under risk aversion,
distribution weights or ownership constraints. Dominant-strategy truth is proved for
individual deviations only -- the collusion NEGATIVE shows it is not group
strategy-proof. The surplus identity assigns the surplus to no one; who should hold it
is an institutional question this stage does not settle. Audit deterrence assumes
detection at the stated probability and a collectible penalty. No number about any
real economy, applicant or market.
-/

namespace IncentiveCompatibleAllocation

open scoped BigOperators

/-- The direct outcome induced by an indirect mechanism `g` and strategy
functions `s1`, `s2`: report a type, the mechanism plays the strategy. -/
def directOutcome {T1 : Type*} {T2 : Type*} {M1 : Type*} {M2 : Type*}
    {X : Type*} (g : M1 → M2 → X) (s1 : T1 → M1) (s2 : T2 → M2)
    (t1 : T1) (t2 : T2) : X :=
  g (s1 t1) (s2 t2)

#print axioms IncentiveCompatibleAllocation.directOutcome

/-- **Revelation principle, two-agent dominant-strategy form.** If `s1`, `s2`
are dominant strategies in the indirect mechanism `g`, then truthful type
reporting is dominant in the induced direct mechanism, outcomes are
identical, and participation at the dominant strategies is inherited. -/
theorem revelation_principle_restricted
    {T1 : Type*} {T2 : Type*} {M1 : Type*} {M2 : Type*} {X : Type*}
    {g : M1 → M2 → X} {s1 : T1 → M1} {s2 : T2 → M2}
    {u1 : T1 → X → ℝ} {u2 : T2 → X → ℝ}
    (hdom1 : ∀ (t1 : T1) (m1 : M1) (m2 : M2),
      u1 t1 (g m1 m2) ≤ u1 t1 (g (s1 t1) m2))
    (hdom2 : ∀ (t2 : T2) (m1 : M1) (m2 : M2),
      u2 t2 (g m1 m2) ≤ u2 t2 (g m1 (s2 t2))) :
    (∀ (t1 : T1) (t2 : T2) (t1' : T1),
      u1 t1 (directOutcome g s1 s2 t1' t2)
        ≤ u1 t1 (directOutcome g s1 s2 t1 t2)) ∧
    (∀ (t1 : T1) (t2 : T2) (t2' : T2),
      u2 t2 (directOutcome g s1 s2 t1 t2')
        ≤ u2 t2 (directOutcome g s1 s2 t1 t2)) ∧
    (∀ (t1 : T1) (t2 : T2),
      directOutcome g s1 s2 t1 t2 = g (s1 t1) (s2 t2)) ∧
    ((∀ (t1 : T1) (t2 : T2), 0 ≤ u1 t1 (g (s1 t1) (s2 t2))) →
      ∀ (t1 : T1) (t2 : T2),
        0 ≤ u1 t1 (directOutcome g s1 s2 t1 t2)) ∧
    ((∀ (t1 : T1) (t2 : T2), 0 ≤ u2 t2 (g (s1 t1) (s2 t2))) →
      ∀ (t1 : T1) (t2 : T2),
        0 ≤ u2 t2 (directOutcome g s1 s2 t1 t2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t1 t2 t1'
    exact hdom1 t1 (s1 t1') (s2 t2)
  · intro t1 t2 t2'
    exact hdom2 t2 (s1 t1) (s2 t2')
  · intro t1 t2
    rfl
  · intro h t1 t2
    exact h t1 t2
  · intro h t1 t2
    exact h t1 t2

#print axioms IncentiveCompatibleAllocation.revelation_principle_restricted

/-- Two applicants for one unit of productive capital. Each field on its
own line with its own type. -/
structure AllocationProblem where
  valueOne : ℝ
  valueTwo : ℝ
  reportOne : ℝ
  reportTwo : ℝ
  auditProb : ℝ
  auditPenalty : ℝ
  reserveNeed : ℝ

#print axioms IncentiveCompatibleAllocation.AllocationProblem

/-- Allocation share of applicant one at reports `x`, `y`: the unit goes
to the higher report, ties to applicant one. -/
noncomputable def allocOneAt (x : ℝ) (y : ℝ) : ℝ := if y ≤ x then 1 else 0

#print axioms IncentiveCompatibleAllocation.allocOneAt

/-- Allocation share of applicant two at reports `x`, `y`. -/
noncomputable def allocTwoAt (x : ℝ) (y : ℝ) : ℝ := if x < y then 1 else 0

#print axioms IncentiveCompatibleAllocation.allocTwoAt

/-- Clarke payment of applicant one: the opponent's report if allocated,
else zero. -/
noncomputable def payOneAt (x : ℝ) (y : ℝ) : ℝ := if y ≤ x then y else 0

#print axioms IncentiveCompatibleAllocation.payOneAt

/-- Clarke payment of applicant two: the opponent's report if allocated,
else zero. -/
noncomputable def payTwoAt (x : ℝ) (y : ℝ) : ℝ := if x < y then x else 0

#print axioms IncentiveCompatibleAllocation.payTwoAt

/-- Quasilinear utility of applicant one with true value `v` at reports
`x`, `y`. -/
noncomputable def utilityOneAt (v : ℝ) (x : ℝ) (y : ℝ) : ℝ :=
  allocOneAt x y * v - payOneAt x y

#print axioms IncentiveCompatibleAllocation.utilityOneAt

/-- Quasilinear utility of applicant two with true value `w` at reports
`x`, `y`. -/
noncomputable def utilityTwoAt (w : ℝ) (x : ℝ) (y : ℝ) : ℝ :=
  allocTwoAt x y * w - payTwoAt x y

#print axioms IncentiveCompatibleAllocation.utilityTwoAt

/-- Total value created at reports `x`, `y` given true values `v`, `w`. -/
noncomputable def welfareAt (v : ℝ) (w : ℝ) (x : ℝ) (y : ℝ) : ℝ :=
  allocOneAt x y * v + allocTwoAt x y * w

#print axioms IncentiveCompatibleAllocation.welfareAt

/-- Budget surplus collected by the mechanism at reports `x`, `y`. -/
noncomputable def budgetSurplusAt (x : ℝ) (y : ℝ) : ℝ := payOneAt x y + payTwoAt x y

#print axioms IncentiveCompatibleAllocation.budgetSurplusAt

/-- Utility of applicant one under the same allocation rule with no
payments. -/
noncomputable def zeroPayUtilityOneAt (v : ℝ) (x : ℝ) (y : ℝ) : ℝ := allocOneAt x y * v

#print axioms IncentiveCompatibleAllocation.zeroPayUtilityOneAt

/-- Utility of applicant two under the same allocation rule with no
payments. -/
noncomputable def zeroPayUtilityTwoAt (w : ℝ) (x : ℝ) (y : ℝ) : ℝ := allocTwoAt x y * w

#print axioms IncentiveCompatibleAllocation.zeroPayUtilityTwoAt

/-- First-price payment of applicant one: their own report if allocated. -/
noncomputable def firstPricePayOneAt (x : ℝ) (y : ℝ) : ℝ := if y ≤ x then x else 0

#print axioms IncentiveCompatibleAllocation.firstPricePayOneAt

/-- Utility of applicant one under first-price payment. -/
noncomputable def firstPriceUtilityOneAt (v : ℝ) (x : ℝ) (y : ℝ) : ℝ :=
  allocOneAt x y * v - firstPricePayOneAt x y

#print axioms IncentiveCompatibleAllocation.firstPriceUtilityOneAt

/-- Least audit penalty deterring a deviation gain at audit probability
`q`: gain over probability. -/
noncomputable def minDeterringPenalty (q : ℝ) (gain : ℝ) : ℝ := gain / q

#print axioms IncentiveCompatibleAllocation.minDeterringPenalty

/-- The unit is allocated whole to exactly one applicant at every report
profile. -/
theorem allocation_exhaustion_and_exclusivity (x : ℝ) (y : ℝ) :
    0 ≤ allocOneAt x y ∧
    0 ≤ allocTwoAt x y ∧
    allocOneAt x y + allocTwoAt x y = 1 ∧
    allocOneAt x y * allocTwoAt x y = 0 ∧
    (allocOneAt x y = 1 ∨ allocTwoAt x y = 1) := by
  by_cases h : y ≤ x
  · have h2 : ¬ x < y := not_lt.mpr h
    simp [allocOneAt, allocTwoAt, h, h2]
  · have h2 : x < y := not_le.mp h
    simp [allocOneAt, allocTwoAt, h, h2]

#print axioms IncentiveCompatibleAllocation.allocation_exhaustion_and_exclusivity

/-- Winning thresholds, and conditional on winning each payment is the
opponent's report, independent of the winner's own report. -/
theorem threshold_and_own_report_independence
    (x : ℝ) (y : ℝ) (x' : ℝ) (y' : ℝ) :
    (allocOneAt x y = 1 ↔ y ≤ x) ∧
    (allocTwoAt x y = 1 ↔ x < y) ∧
    (y ≤ x → y ≤ x' → payOneAt x y = payOneAt x' y) ∧
    (x < y → x < y' → payTwoAt x y = payTwoAt x y') ∧
    (y ≤ x → payOneAt x y = y) ∧
    (x < y → payTwoAt x y = x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : y ≤ x <;> simp [allocOneAt, h]
  · by_cases h : x < y <;> simp [allocTwoAt, h]
  · intro h h'
    simp [payOneAt, h, h']
  · intro h h'
    simp [payTwoAt, h, h']
  · intro h
    simp [payOneAt, h]
  · intro h
    simp [payTwoAt, h]

#print axioms IncentiveCompatibleAllocation.threshold_and_own_report_independence

/-- At truthful reports the unit goes to a highest-value applicant and
welfare is the maximum of the two values. -/
theorem truthful_efficiency (v : ℝ) (w : ℝ) :
    welfareAt v w v w = max v w ∧
    v ≤ welfareAt v w v w ∧
    w ≤ welfareAt v w v w ∧
    (w ≤ v → allocOneAt v w = 1) ∧
    (v < w → allocTwoAt v w = 1) := by
  by_cases h : w ≤ v
  · have h2 : ¬ v < w := not_lt.mpr h
    simp [welfareAt, allocOneAt, allocTwoAt, h, h2, max_eq_left h]
  · have h2 : v < w := not_le.mp h
    simp [welfareAt, allocOneAt, allocTwoAt, h, h2, max_eq_right h2.le]
    exact h2.le

#print axioms IncentiveCompatibleAllocation.truthful_efficiency

/-- **Dominant-strategy incentive compatibility.** Truthful reporting is
a dominant strategy for both applicants, against every opponent report
and every deviation. -/
theorem dsic_clarke (v : ℝ) (w : ℝ) (x : ℝ) (y : ℝ) :
    utilityOneAt v x y ≤ utilityOneAt v v y ∧
    utilityTwoAt w x y ≤ utilityTwoAt w x w := by
  constructor
  · by_cases h : y ≤ v
    · by_cases hx : y ≤ x
      · simp [utilityOneAt, allocOneAt, payOneAt, h, hx]
      · simp [utilityOneAt, allocOneAt, payOneAt, h, hx]
    · have hv : v < y := not_le.mp h
      by_cases hx : y ≤ x
      · simp [utilityOneAt, allocOneAt, payOneAt, h, hx]
        linarith
      · simp [utilityOneAt, allocOneAt, payOneAt, h, hx]
  · by_cases h : x < w
    · by_cases hy : x < y
      · simp [utilityTwoAt, allocTwoAt, payTwoAt, h, hy]
      · simp [utilityTwoAt, allocTwoAt, payTwoAt, h, hy]
        linarith
    · have hw : w ≤ x := not_lt.mp h
      by_cases hy : x < y
      · simp [utilityTwoAt, allocTwoAt, payTwoAt, h, hy]
        linarith
      · simp [utilityTwoAt, allocTwoAt, payTwoAt, h, hy]

#print axioms IncentiveCompatibleAllocation.dsic_clarke

/-- Truthful utilities are non-negative, the loser gets zero, and total
truthful utility -- the information rent -- is the value gap. -/
theorem individual_rationality_and_rent (v : ℝ) (w : ℝ) :
    0 ≤ utilityOneAt v v w ∧
    0 ≤ utilityTwoAt w v w ∧
    (w ≤ v → utilityTwoAt w v w = 0) ∧
    (v < w → utilityOneAt v v w = 0) ∧
    utilityOneAt v v w + utilityTwoAt w v w = max v w - min v w := by
  by_cases h : w ≤ v
  · have h2 : ¬ v < w := not_lt.mpr h
    simp [utilityOneAt, utilityTwoAt, allocOneAt, allocTwoAt, payOneAt,
      payTwoAt, h, h2, max_eq_left h, min_eq_right h]
  · have h2 : v < w := not_le.mp h
    simp [utilityOneAt, utilityTwoAt, allocOneAt, allocTwoAt, payOneAt,
      payTwoAt, h, h2, max_eq_right h2.le, min_eq_left h2.le]
    exact h2.le

#print axioms IncentiveCompatibleAllocation.individual_rationality_and_rent

/-- The budget surplus is the smaller report; utilities plus surplus
exhaust welfare; the reserve need is funded exactly when it does not
exceed the smaller report. -/
theorem budget_surplus_and_balance
    (v : ℝ) (w : ℝ) (x : ℝ) (y : ℝ) (reserve : ℝ) :
    budgetSurplusAt x y = min x y ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ payOneAt x y ∧ 0 ≤ payTwoAt x y) ∧
    utilityOneAt v x y + utilityTwoAt w x y + budgetSurplusAt x y
      = welfareAt v w x y ∧
    (reserve ≤ budgetSurplusAt x y ↔ reserve ≤ min x y) ∧
    (reserve ≤ min x y → 0 ≤ budgetSurplusAt x y - reserve) := by
  by_cases h : y ≤ x
  · have h2 : ¬ x < y := not_lt.mpr h
    simp [budgetSurplusAt, payOneAt, payTwoAt, utilityOneAt, utilityTwoAt,
      welfareAt, allocOneAt, allocTwoAt, h, h2, min_eq_right h]
  · have h2 : x < y := not_le.mp h
    simp [budgetSurplusAt, payOneAt, payTwoAt, utilityOneAt, utilityTwoAt,
      welfareAt, allocOneAt, allocTwoAt, h, h2, min_eq_left h2.le]
    intro h3 h4
    linarith

#print axioms IncentiveCompatibleAllocation.budget_surplus_and_balance

/-- **Audit deterrence threshold.** An expected audit penalty deters a
deviation exactly when the penalty reaches the deviation gain over the
audit probability. -/
theorem audit_deterrence {q : ℝ} (hq : 0 < q)
    (truth : ℝ) (dev : ℝ) (penalty : ℝ) :
    (dev - q * penalty ≤ truth ↔
      minDeterringPenalty q (dev - truth) ≤ penalty) ∧
    dev - q * minDeterringPenalty q (dev - truth) = truth := by
  constructor
  · unfold minDeterringPenalty
    rw [div_le_iff₀ hq]
    constructor <;> intro h <;> linarith [h]
  · unfold minDeterringPenalty
    field_simp
    ring

#print axioms IncentiveCompatibleAllocation.audit_deterrence

/-- **Headline package.** Efficiency, dominant-strategy truth, individual
rationality, the rent identity and the surplus identity for the problem's
own fields, with reserve funding at the problem's reserve need. -/
theorem incentive_compatible_allocation (p : AllocationProblem) :
    welfareAt p.valueOne p.valueTwo p.valueOne p.valueTwo
      = max p.valueOne p.valueTwo ∧
    (∀ x : ℝ, utilityOneAt p.valueOne x p.reportTwo
      ≤ utilityOneAt p.valueOne p.valueOne p.reportTwo) ∧
    (∀ y : ℝ, utilityTwoAt p.valueTwo p.reportOne y
      ≤ utilityTwoAt p.valueTwo p.reportOne p.valueTwo) ∧
    0 ≤ utilityOneAt p.valueOne p.valueOne p.valueTwo ∧
    0 ≤ utilityTwoAt p.valueTwo p.valueOne p.valueTwo ∧
    utilityOneAt p.valueOne p.valueOne p.valueTwo
        + utilityTwoAt p.valueTwo p.valueOne p.valueTwo
      = max p.valueOne p.valueTwo - min p.valueOne p.valueTwo ∧
    budgetSurplusAt p.reportOne p.reportTwo
      = min p.reportOne p.reportTwo ∧
    (p.reserveNeed ≤ budgetSurplusAt p.reportOne p.reportTwo ↔
      p.reserveNeed ≤ min p.reportOne p.reportTwo) := by
  refine ⟨(truthful_efficiency p.valueOne p.valueTwo).1, ?_, ?_,
    (individual_rationality_and_rent p.valueOne p.valueTwo).1,
    (individual_rationality_and_rent p.valueOne p.valueTwo).2.1,
    (individual_rationality_and_rent p.valueOne p.valueTwo).2.2.2.2,
    (budget_surplus_and_balance p.valueOne p.valueTwo p.reportOne
      p.reportTwo p.reserveNeed).1,
    (budget_surplus_and_balance p.valueOne p.valueTwo p.reportOne
      p.reportTwo p.reserveNeed).2.2.2.1⟩
  · intro x
    exact (dsic_clarke p.valueOne p.valueTwo x p.reportTwo).1
  · intro y
    exact (dsic_clarke p.valueOne p.valueTwo p.reportOne y).2

#print axioms IncentiveCompatibleAllocation.incentive_compatible_allocation

/-- **NEGATIVE: zero payments are manipulable.** A lower-value applicant
who overstates past the opponent's value takes the unit and gains their
whole value over truthful reporting. Restated: as first drafted
the applicants were swapped and the stated utilities were the
reverse of the definitions. -/
theorem zero_payment_manipulation_NEGATIVE
    {v : ℝ} {w : ℝ} (hv : 0 < v) (hvw : v < w) :
    zeroPayUtilityTwoAt w v w = w ∧
    zeroPayUtilityOneAt v v w = 0 ∧
    zeroPayUtilityOneAt v (w + v) w = v ∧
    zeroPayUtilityOneAt v v w < zeroPayUtilityOneAt v (w + v) w ∧
    ¬ (∀ x : ℝ, zeroPayUtilityOneAt v x w
      ≤ zeroPayUtilityOneAt v v w) := by
  have h1 : ¬ w ≤ v := not_le.mpr hvw
  have h3 : w ≤ w + v := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [zeroPayUtilityTwoAt, allocTwoAt, hvw]
  · simp [zeroPayUtilityOneAt, allocOneAt, h1]
  · simp [zeroPayUtilityOneAt, allocOneAt, h3]
  · simp [zeroPayUtilityOneAt, allocOneAt, h1, h3, hv]
  · intro h
    have hle := h (w + v)
    simp [zeroPayUtilityOneAt, allocOneAt, h1, h3] at hle
    linarith

#print axioms IncentiveCompatibleAllocation.zero_payment_manipulation_NEGATIVE

/-- **NEGATIVE: first-price payments reward shading.** Truthful reporting
yields zero; shading to the midpoint of the values yields half the gap. -/
theorem first_price_shading_NEGATIVE
    {v : ℝ} {w : ℝ} (hvw : w < v) :
    firstPriceUtilityOneAt v v w = 0 ∧
    firstPriceUtilityOneAt v ((v + w) / 2) w = (v - w) / 2 ∧
    firstPriceUtilityOneAt v v w
      < firstPriceUtilityOneAt v ((v + w) / 2) w := by
  have h1 : w ≤ v := hvw.le
  have h2 : w ≤ (v + w) / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [firstPriceUtilityOneAt, allocOneAt, firstPricePayOneAt, h1]
  · simp [firstPriceUtilityOneAt, allocOneAt, firstPricePayOneAt, h2]
    ring
  · simp [firstPriceUtilityOneAt, allocOneAt, firstPricePayOneAt, h1, h2]
    linarith

#print axioms IncentiveCompatibleAllocation.first_price_shading_NEGATIVE

/-- **NEGATIVE: dominant-strategy truth is not coalition-proof.** Joint
zero reports hand the higher-value applicant the unit payment-free;
joint utility rises by the lower value and the surplus falls to zero. -/
theorem collusion_NEGATIVE
    {v : ℝ} {w : ℝ} (hw : 0 < w) (hvw : w ≤ v) :
    utilityOneAt v 0 0 + utilityTwoAt w 0 0 = v ∧
    utilityOneAt v v w + utilityTwoAt w v w = v - w ∧
    utilityOneAt v v w + utilityTwoAt w v w
      < utilityOneAt v 0 0 + utilityTwoAt w 0 0 ∧
    budgetSurplusAt 0 0 = 0 ∧
    budgetSurplusAt v w = w := by
  have h1 : (0 : ℝ) ≤ 0 := le_rfl
  have h2 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
  have h3 : ¬ v < w := not_lt.mpr hvw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [utilityOneAt, utilityTwoAt, allocOneAt, allocTwoAt, payOneAt,
      payTwoAt, budgetSurplusAt, h1, h2, h3, hvw, min_eq_right hvw] <;>
    linarith

#print axioms IncentiveCompatibleAllocation.collusion_NEGATIVE

/-- **NEGATIVE: capped reports pool types.** Both applicants reporting
the cap allocate by tie rule to applicant one; when applicant two's
value is higher, welfare falls short by exactly the gap and the surplus
is stuck at the cap. -/
theorem capped_report_NEGATIVE
    {v : ℝ} {w : ℝ} {cap : ℝ} (hvw : v < w) :
    allocOneAt cap cap = 1 ∧
    allocTwoAt cap cap = 0 ∧
    welfareAt v w cap cap = v ∧
    welfareAt v w cap cap = max v w - (w - v) ∧
    welfareAt v w cap cap < max v w ∧
    budgetSurplusAt cap cap = cap := by
  have h1 : cap ≤ cap := le_rfl
  have h2 : ¬ cap < cap := lt_irrefl cap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [welfareAt, allocOneAt, allocTwoAt, budgetSurplusAt, payOneAt,
      payTwoAt, h1, h2, max_eq_right hvw.le] <;>
    linarith

#print axioms IncentiveCompatibleAllocation.capped_report_NEGATIVE

/-- **NEGATIVE: exact budget balance fails, and forcing it breaks
truth.** At strictly positive reports the Clarke surplus is strictly
positive; deleting payments to force balance is the manipulable
zero-payment rule. -/
theorem exact_balance_NEGATIVE
    {v : ℝ} {w : ℝ} {x : ℝ} {y : ℝ}
    (hv : 0 < v) (hvw : v < w) (hx : 0 < x) (hy : 0 < y) :
    0 < budgetSurplusAt x y ∧
    budgetSurplusAt x y ≠ 0 ∧
    ¬ (∀ z : ℝ, zeroPayUtilityOneAt v z w
      ≤ zeroPayUtilityOneAt v v w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(budget_surplus_and_balance v w x y 0).1]
    exact lt_min hx hy
  · have h := (budget_surplus_and_balance v w x y 0).1
    rw [h]
    exact ne_of_gt (lt_min hx hy)
  · exact (zero_payment_manipulation_NEGATIVE hv hvw).2.2.2.2

#print axioms IncentiveCompatibleAllocation.exact_balance_NEGATIVE

set_option maxHeartbeats 1600000 in
/-- Landed mechanism legs, cited whole: the general Clarke mechanism is
efficient, dominant-strategy truthful and ex-post individually rational;
zero payments destroy truth with at least two agents and outcomes; the
weighted-median vote is strategy-proof under single-peaked preferences;
profit sharing does not select on risk among equal-mean types. -/
theorem cited_mechanism_legs
    {I : Type*} {Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    [Nonempty Ω]
    {ι : Type*} {α : Type*} [Fintype ι] [Fintype α]
    (hι : 1 < Fintype.card ι) (hα : 1 < Fintype.card α)
    {f : (ι → α → ℝ) → α}
    (hf : StrategyProofAllocationVCG.QuasilinearCore.MaximizesWelfare f)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {weights : κ → ℝ} {ideals : κ → ℝ}
    (hweights : ∀ k : κ, 0 ≤ weights k)
    (hideals : ∀ k : κ, ideals k ∈ Set.Icc (0 : ℝ) 1)
    (voter : κ) {U : ℝ → ℝ}
    (hsp : ∀ a b : ℝ,
      (ideals voter ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ ideals voter) →
        U b ≤ U a)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {S : Type*} [Fintype S] {π : S → ℝ} {π' : S → ℝ} {y : S → ℝ}
    {θ : ℝ} {μ : ℝ} {u0 : ℝ}
    (hμ : Screening.Ex π y = μ) (hμ' : Screening.Ex π' y = μ) :
    (let g := StrategyProofAllocationVCG.QuasilinearCore.welfareMaximizer
        (ι := I) (α := Ω)
      let V : I → Set (Ω → ℝ) := fun _ => {v : Ω → ℝ | ∀ a, 0 ≤ v a}
      StrategyProofAllocationVCG.QuasilinearCore.MaximizesWelfare g ∧
      StrategyProofAllocationVCG.QuasilinearCore.IsDSIC g
        (StrategyProofAllocationVCG.QuasilinearCore.clarkePayment g) ∧
      StrategyProofAllocationVCG.QuasilinearCore.IsExPostIROn g
        (StrategyProofAllocationVCG.QuasilinearCore.clarkePayment g) V) ∧
    ¬ StrategyProofAllocationVCG.QuasilinearCore.IsDSIC f 0 ∧
    U (RetentionVote.rmed weights (Function.update ideals voter r))
      ≤ U (RetentionVote.rmed weights ideals) ∧
    (u0 ≤ Screening.Ex π (fun ω => (1 - θ) * y ω) ↔
      u0 ≤ Screening.Ex π' (fun ω => (1 - θ) * y ω)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @StrategyProofAllocationVCG.clarke_project_allocation_dsic_and_ir
      I Ω _ _ _ _
  · exact @StrategyProofAllocationVCG.QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare
      ι α _ _ hι hα f hf
  · have h := @MedianStrategyProof.rmed_strategyproof κ _ weights ideals
      hweights hideals voter U hsp r hr
    convert h using 2
    congr 1
    ext k
    by_cases hk : k = voter <;> simp [Function.update_apply, hk]
  · exact @Screening.ps_no_selection S _ π π' y θ μ u0 hμ hμ'

#print axioms IncentiveCompatibleAllocation.cited_mechanism_legs

/-- Concrete witness problem: values `90` and `60`, truthful reports,
audit probability `1 / 4`, penalty `240`, reserve need `50`. -/
noncomputable def witnessProblem : AllocationProblem where
  valueOne := 90
  valueTwo := 60
  reportOne := 90
  reportTwo := 60
  auditProb := 1 / 4
  auditPenalty := 240
  reserveNeed := 50

#print axioms IncentiveCompatibleAllocation.witnessProblem

/-- **Non-vacuity witness.** Allocation `1` / `0`, payments `60` / `0`,
utilities `30` / `0`, welfare `90`, surplus `60` funding the reserve need
`50`, rent `30`, deterring penalty for a gain of `60` at audit probability
`1 / 4` exactly `240`, collusive joint utility `90` against truthful
`30`, first-price shading gain `15`, zero-payment overstatement gain
`60`. -/
theorem witness_concrete :
    0 < witnessProblem.valueTwo ∧
    witnessProblem.valueTwo < witnessProblem.valueOne ∧
    witnessProblem.reportOne = witnessProblem.valueOne ∧
    witnessProblem.reportTwo = witnessProblem.valueTwo ∧
    0 < witnessProblem.auditProb ∧
    witnessProblem.auditProb < 1 ∧
    allocOneAt witnessProblem.reportOne witnessProblem.reportTwo = 1 ∧
    allocTwoAt witnessProblem.reportOne witnessProblem.reportTwo = 0 ∧
    payOneAt witnessProblem.reportOne witnessProblem.reportTwo = 60 ∧
    payTwoAt witnessProblem.reportOne witnessProblem.reportTwo = 0 ∧
    utilityOneAt witnessProblem.valueOne witnessProblem.reportOne
      witnessProblem.reportTwo = 30 ∧
    utilityTwoAt witnessProblem.valueTwo witnessProblem.reportOne
      witnessProblem.reportTwo = 0 ∧
    welfareAt witnessProblem.valueOne witnessProblem.valueTwo
      witnessProblem.reportOne witnessProblem.reportTwo = 90 ∧
    budgetSurplusAt witnessProblem.reportOne witnessProblem.reportTwo
      = 60 ∧
    witnessProblem.reserveNeed
      ≤ budgetSurplusAt witnessProblem.reportOne witnessProblem.reportTwo ∧
    budgetSurplusAt witnessProblem.reportOne witnessProblem.reportTwo
      - witnessProblem.reserveNeed = 10 ∧
    max witnessProblem.valueOne witnessProblem.valueTwo
      - min witnessProblem.valueOne witnessProblem.valueTwo = 30 ∧
    minDeterringPenalty witnessProblem.auditProb 60 = 240 ∧
    minDeterringPenalty witnessProblem.auditProb 60
      = witnessProblem.auditPenalty ∧
    utilityOneAt witnessProblem.valueOne 0 0
      + utilityTwoAt witnessProblem.valueTwo 0 0 = 90 ∧
    firstPriceUtilityOneAt witnessProblem.valueOne
      witnessProblem.valueOne witnessProblem.valueTwo = 0 ∧
    firstPriceUtilityOneAt witnessProblem.valueOne 75
      witnessProblem.valueTwo = 15 ∧
    zeroPayUtilityTwoAt witnessProblem.valueTwo witnessProblem.valueOne
      91 = 60 ∧
    zeroPayUtilityTwoAt witnessProblem.valueTwo witnessProblem.valueOne
      witnessProblem.valueTwo = 0 ∧
    welfareAt witnessProblem.valueOne witnessProblem.valueTwo 50 50
      = 90 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessProblem, allocOneAt, allocTwoAt, payOneAt, payTwoAt,
      utilityOneAt, utilityTwoAt, welfareAt, budgetSurplusAt,
      minDeterringPenalty, firstPriceUtilityOneAt, firstPricePayOneAt,
      zeroPayUtilityTwoAt]

#print axioms IncentiveCompatibleAllocation.witness_concrete

end IncentiveCompatibleAllocation
