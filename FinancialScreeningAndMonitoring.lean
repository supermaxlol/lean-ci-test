/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Screening
import EvidenceCost
import OptimalAudit
import CostlyVerification

/-!
# Financial screening and monitoring (Stage 1383)

Roadmap 1367--1416, Milestone 14 (1382--1386), Stage 1383: how investors
assess projects, managers, productive assets and information quality before
and after funding. The landed base already proves that profit sharing does
not select on risk among equal-mean types (`Screening.ps_no_selection`),
that the safe type exits first under a fixed face
(`Screening.safe_exits_first`), that the least deterring audit rate is gain
over penalty (`EvidenceCost.least_audit`), that a short audit budget leaves
some claim under-checked (`OptimalAudit.budget_short`), and that lender net
receipts rise when payments rise and verification shrinks
(`CostlyVerification.lnet_mono`). No landed stage states the assessment
technology itself as one object: a signal of given precision and cost, the
posterior it induces, the acceptance rule it supports, what the information
is worth, and the monitoring intensity that balances detection against its
cost. This stage builds that object for a two-type project pool and one
manager-diversion margin, and proves where assessment helps, where it
cannot, and what it costs.

A `ScreeningProblem` has a prior probability that a project is good, the net
values of good and bad projects if funded, a symmetric signal precision `q`
(a good project passes with probability `q`, a bad project passes with
probability `1 - q`), a per-applicant screening cost, and a monitoring
margin: diversion gain, penalty, diversion loss, and a quadratic
monitoring-cost coefficient. Posteriors, conditional values, thresholds and
monitoring gains are functions of precision or intensity, so information
quality is in the formulas, not asserted around them.

**Results.**

* `posterior_bounds`: pass and fail probabilities sum to one, and both
  posteriors lie in `[0, 1]`.
* `posterior_order`: at precision at least `1 / 2` the fail posterior is at
  most the prior and the pass posterior at least the prior, both strict at
  precision above `1 / 2` with an interior prior. A pass is good news and a
  fail is bad news, in proportion to precision.
* `posterior_monotonicity`: the pass posterior rises and the fail posterior
  falls as precision rises. Better information separates beliefs further.
* `pooling_and_separating`: precision `1 / 2` is pooling -- both posteriors
  equal the prior and screened gross value equals unscreened value;
  precision `1` is separating -- posteriors `1` and `0`, screened gross
  value equals perfect-information value.
* `acceptance_threshold_rule`: with good value positive and bad value
  negative, the pass group is worth funding exactly when precision reaches
  the threshold `(1 - p) * (-Vb) / (p * Vg + (1 - p) * (-Vb))`, the fail
  group exactly when precision is at most one minus that threshold; above
  both, accept-on-pass and reject-on-fail is the separating acceptance rule.
* `value_of_information_bounds`: gross value of information is non-negative
  and at most the perfect-information gain; screening pays exactly when its
  cost is at most the gross value of information.
* `screened_value_monotone_in_precision`: screened gross value rises with
  precision on `[1 / 2, 1]`. More precise assessment never lowers gross
  funding value.
* `monitoring_deterrence`: expected penalty is intensity times penalty,
  deterrence holds exactly at intensity at least gain over penalty, and
  expected undetected loss falls with intensity from the full loss to zero.
* `monitoring_optimum`: with quadratic monitoring cost, optimal intensity is
  `min 1 (loss / cost coefficient)`, interior with marginal benefit equal to
  marginal cost when loss is at most the coefficient, at the boundary `1`
  otherwise, and it beats no monitoring.
* `financial_screening_and_monitoring`: the headline package -- posterior
  order, threshold acceptance, value-of-information bounds, screening
  worthwhile exactly when cost is covered, optimal monitoring, and the
  deterrence threshold.
* `below_threshold_NEGATIVE` (NEGATIVE): below the acceptance threshold even
  the pass group has strictly negative conditional value; accepting on a
  pass loses money in expectation. Weak signals cannot support the
  acceptance rule their labels suggest.
* `screening_errors_NEGATIVE` (NEGATIVE): at any precision below `1`, good
  projects are rejected and bad projects accepted with strictly positive
  probability, total error `1 - q`, and the pass posterior stays strictly
  below `1`. Imperfect screening errs both ways.
* `costly_screening_NEGATIVE` (NEGATIVE): paying a positive cost for an
  uninformative signal strictly lowers net value, and any screening cost
  above the perfect-information gain makes screening strictly worse than not
  screening, at every precision.
* `monitoring_limits_NEGATIVE` (NEGATIVE): below certain monitoring the
  expected undetected loss is strictly positive; zero loss needs intensity
  `1` at strictly positive cost; and if diversion gain exceeds the penalty
  cap, no feasible intensity deters.
* `exclusion_NEGATIVE` (NEGATIVE): at the witness numbers screening raises
  funding value from `4` to `6` but funds only half the pool and rejects
  good projects with probability `1 / 8`, where pooling funds everyone.
  Precision buys value with access.
* `cited_screening_legs`: landed legs cited whole --
  `Screening.ps_no_selection`, `Screening.safe_exits_first`,
  `EvidenceCost.least_audit`, `OptimalAudit.budget_short`,
  `CostlyVerification.lnet_mono`.
* `witness_concrete`: prior `1 / 2`, good value `20`, bad value `-12`,
  precision `3 / 4`, screening cost `1`, diversion gain `6`, penalty `12`,
  diversion loss `8`, monitoring coefficient `16`: pass and fail
  probabilities `1 / 2`, posteriors `3 / 4` and `1 / 4`, prior value `4`,
  pass value `6`, fail value `-2`, conditional values `12` and `-4`,
  acceptance threshold `3 / 8`, screened gross `6`, unscreened `4`, perfect
  `10`, gross value of information `2`, net `1`, screened net `5`, each
  error probability `1 / 8`, optimal monitoring and deterrence threshold
  both `1 / 2`, monitoring gain `2` there and `0` at both endpoints,
  undetected loss `4`, monitoring cost `2`, expected penalty `6` exactly the
  diversion gain.

**Supplied:** prior, good and bad values, precision, screening cost,
diversion gain, penalty, diversion loss, monitoring-cost coefficient, and
the landed legs. **Derived:** posterior bounds, order and monotonicity,
pooling and separating limits, the acceptance threshold and separating
region, value-of-information bounds and the worthwhile-screening condition,
monotonicity of screened value in precision, deterrence threshold, optimal
monitoring with its interior and boundary characterisation, and all five
NEGATIVEs.

**Built on.** `Screening` (`ps_no_selection`, `safe_exits_first`),
`EvidenceCost` (`least_audit`), `OptimalAudit` (`budget_short`),
`CostlyVerification` (`lnet_mono`), cited as proved there, not re-derived.
Neighbouring Milestone 14 stages are drafted in parallel, prose-cited only,
not imported.

**Status: PARTIAL.** The two-type symmetric-signal pool and one diversion
margin are complete as stated. Not yet joined: many types and asymmetric or
continuous signals, endogenous precision choice and signal production by
managers and asset reporters, strategic disclosure and manipulation of the
signal, correlated projects and portfolio screening, dynamic monitoring and
reputation, competition among screeners and pricing of information, effort
and moral hazard beyond the diversion margin, intermediation of screening,
join to landed GE.

**Not claimed.** The symmetric signal and quadratic monitoring cost are
supplied technologies, not derived from any reporting game; precision is not
claimed available at the stated cost in any real market; the acceptance rule
maximises expected net value only, with no risk aversion, liquidity or
distributional weight; exclusion is measured as funded share, not welfare;
no number about any real economy, project or manager.
-/

namespace FinancialScreeningAndMonitoring

open scoped BigOperators

/-- A two-type project pool with a symmetric screening signal and one
manager-diversion monitoring margin. Each field on its own line with its own
type. -/
structure ScreeningProblem where
  prior : ℝ
  goodValue : ℝ
  badValue : ℝ
  precision : ℝ
  screeningCost : ℝ
  diversionGain : ℝ
  penalty : ℝ
  diversionLoss : ℝ
  monitorCost : ℝ

#print axioms FinancialScreeningAndMonitoring.ScreeningProblem

/-- Probability of a pass at precision `q`: good projects pass with probability
`q`, bad with probability `1 - q`. -/
def passProbAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * q + (1 - m.prior) * (1 - q)

#print axioms FinancialScreeningAndMonitoring.passProbAt

/-- Probability of a fail at precision `q`. -/
def failProbAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * (1 - q) + (1 - m.prior) * q

#print axioms FinancialScreeningAndMonitoring.failProbAt

/-- Posterior probability the project is good, given a pass at precision `q`. -/
noncomputable def posteriorPassAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * q / passProbAt m q

#print axioms FinancialScreeningAndMonitoring.posteriorPassAt

/-- Posterior probability the project is good, given a fail at precision `q`. -/
noncomputable def posteriorFailAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * (1 - q) / failProbAt m q

#print axioms FinancialScreeningAndMonitoring.posteriorFailAt

/-- Expected net value of funding an unscreened project. -/
def priorValue (m : ScreeningProblem) : ℝ :=
  m.prior * m.goodValue + (1 - m.prior) * m.badValue

#print axioms FinancialScreeningAndMonitoring.priorValue

/-- Unconditional value contribution of the pass group at precision `q`: pass
probability times conditional value. -/
def passValueAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * q * m.goodValue + (1 - m.prior) * (1 - q) * m.badValue

#print axioms FinancialScreeningAndMonitoring.passValueAt

/-- Unconditional value contribution of the fail group at precision `q`. -/
def failValueAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  m.prior * (1 - q) * m.goodValue + (1 - m.prior) * q * m.badValue

#print axioms FinancialScreeningAndMonitoring.failValueAt

/-- Conditional expected net value given a pass. -/
noncomputable def conditionalPassAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  passValueAt m q / passProbAt m q

#print axioms FinancialScreeningAndMonitoring.conditionalPassAt

/-- Conditional expected net value given a fail. -/
noncomputable def conditionalFailAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  failValueAt m q / failProbAt m q

#print axioms FinancialScreeningAndMonitoring.conditionalFailAt

/-- Precision threshold at which the pass group breaks even: bad-value exposure
over total value exposure. -/
noncomputable def acceptanceThreshold (m : ScreeningProblem) : ℝ :=
  (1 - m.prior) * (-m.badValue) / (m.prior * m.goodValue
      + (1 - m.prior) * (-m.badValue))

#print axioms FinancialScreeningAndMonitoring.acceptanceThreshold

/-- Gross value of funding exactly the groups with positive value contribution,
at precision `q`, before screening cost. -/
def screenedGrossAt (m : ScreeningProblem) (q : ℝ) : ℝ :=
  max (passValueAt m q) 0 + max (failValueAt m q) 0

#print axioms FinancialScreeningAndMonitoring.screenedGrossAt

/-- Screened value at the supplied precision, net of the per-applicant screening
cost. -/
def screenedNet (m : ScreeningProblem) : ℝ :=
  screenedGrossAt m m.precision - m.screeningCost

#print axioms FinancialScreeningAndMonitoring.screenedNet

/-- Value of the best unscreened decision: fund everyone or no one. -/
def unscreenedValue (m : ScreeningProblem) : ℝ := max (priorValue m) 0

#print axioms FinancialScreeningAndMonitoring.unscreenedValue

/-- Perfect-information value: fund exactly the good projects. -/
def perfectValue (m : ScreeningProblem) : ℝ := max (m.prior * m.goodValue) 0
    + max ((1 - m.prior) * m.badValue) 0

#print axioms FinancialScreeningAndMonitoring.perfectValue

/-- Gross value of the signal at the supplied precision, over the best
unscreened decision. -/
def grossValueOfInformation (m : ScreeningProblem) : ℝ :=
  screenedGrossAt m m.precision - unscreenedValue m

#print axioms FinancialScreeningAndMonitoring.grossValueOfInformation

/-- Net value of the signal after screening cost. -/
def netValueOfInformation (m : ScreeningProblem) : ℝ :=
  grossValueOfInformation m - m.screeningCost

#print axioms FinancialScreeningAndMonitoring.netValueOfInformation

/-- Probability a good project is rejected at the supplied precision. -/
def goodRejectedProb (m : ScreeningProblem) : ℝ := m.prior * (1 - m.precision)

#print axioms FinancialScreeningAndMonitoring.goodRejectedProb

/-- Probability a bad project is accepted at the supplied precision. -/
def badAcceptedProb (m : ScreeningProblem) : ℝ :=
  (1 - m.prior) * (1 - m.precision)

#print axioms FinancialScreeningAndMonitoring.badAcceptedProb

/-- Expected penalty at monitoring intensity `a`: detection probability `a`
times the penalty. -/
def expectedPenalty (m : ScreeningProblem) (a : ℝ) : ℝ := a * m.penalty

#print axioms FinancialScreeningAndMonitoring.expectedPenalty

/-- Expected undetected diversion loss at intensity `a`. -/
def undetectedLoss (m : ScreeningProblem) (a : ℝ) : ℝ :=
  (1 - a) * m.diversionLoss

#print axioms FinancialScreeningAndMonitoring.undetectedLoss

/-- Quadratic monitoring cost at intensity `a`. -/
noncomputable def monitoringCostAt (m : ScreeningProblem) (a : ℝ) : ℝ :=
  m.monitorCost * a ^ 2 / 2

#print axioms FinancialScreeningAndMonitoring.monitoringCostAt

/-- Net gain of monitoring at intensity `a` over no monitoring: avoided loss
minus monitoring cost. -/
noncomputable def monitoringGain (m : ScreeningProblem) (a : ℝ) : ℝ :=
  a * m.diversionLoss - monitoringCostAt m a

#print axioms FinancialScreeningAndMonitoring.monitoringGain

/-- Cost-benefit optimal monitoring intensity: loss over cost coefficient,
capped at certain monitoring. -/
noncomputable def optimalMonitoring (m : ScreeningProblem) : ℝ :=
  min 1 (m.diversionLoss / m.monitorCost)

#print axioms FinancialScreeningAndMonitoring.optimalMonitoring

/-- Least monitoring intensity that deters diversion: gain over penalty. -/
noncomputable def deterrenceThreshold (m : ScreeningProblem) : ℝ :=
  m.diversionGain / m.penalty

#print axioms FinancialScreeningAndMonitoring.deterrenceThreshold

/-- **Posterior bounds.** Pass and fail probabilities sum to one and both
posteriors lie in `[0, 1]` at precision in `[1 / 2, 1]` with an interior
prior. -/
theorem posterior_bounds {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hq0 : 1 / 2 ≤ m.precision) (hq1 : m.precision ≤ 1) :
    passProbAt m m.precision + failProbAt m m.precision = 1 ∧
    0 < passProbAt m m.precision ∧ 0 < failProbAt m m.precision ∧
    0 ≤ posteriorPassAt m m.precision ∧ posteriorPassAt m m.precision ≤ 1 ∧
    0 ≤ posteriorFailAt m m.precision ∧
    posteriorFailAt m m.precision ≤ 1 := by
  have hpass : 0 < passProbAt m m.precision := by
    unfold passProbAt
    have h1 : 0 < m.prior * m.precision := mul_pos hp0 (by linarith)
    have h2 : 0 ≤ (1 - m.prior) * (1 - m.precision) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hfail : 0 < failProbAt m m.precision := by
    unfold failProbAt
    have h1 : 0 ≤ m.prior * (1 - m.precision) :=
      mul_nonneg hp0.le (by linarith)
    have h2 : 0 < (1 - m.prior) * m.precision :=
      mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨by unfold passProbAt failProbAt; ring, hpass, hfail, ?_, ?_, ?_, ?_⟩
  · unfold posteriorPassAt
    exact div_nonneg (mul_nonneg hp0.le (by linarith)) hpass.le
  · unfold posteriorPassAt
    rw [div_le_one hpass]
    unfold passProbAt
    have h : 0 ≤ (1 - m.prior) * (1 - m.precision) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · unfold posteriorFailAt
    exact div_nonneg (mul_nonneg hp0.le (by linarith)) hfail.le
  · unfold posteriorFailAt
    rw [div_le_one hfail]
    unfold failProbAt
    have h : 0 ≤ (1 - m.prior) * m.precision :=
      mul_nonneg (by linarith) (by linarith)
    linarith

#print axioms FinancialScreeningAndMonitoring.posterior_bounds

/-- **Posterior order.** At precision at least `1 / 2` a fail is bad news and a
pass is good news relative to the prior, both strict above `1 / 2`. -/
theorem posterior_order {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hq0 : 1 / 2 ≤ m.precision) (hq1 : m.precision ≤ 1) :
    posteriorFailAt m m.precision ≤ m.prior ∧
    m.prior ≤ posteriorPassAt m m.precision ∧
    (1 / 2 < m.precision → posteriorFailAt m m.precision < m.prior ∧
      m.prior < posteriorPassAt m m.precision) := by
  have hb := posterior_bounds (m := m) hp0 hp1 hq0 hq1
  have hpass := hb.2.1
  have hfail := hb.2.2.1
  have hgap : 0 ≤ m.prior * (1 - m.prior)
      * (2 * m.precision - 1) :=
    mul_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold posteriorFailAt
    rw [div_le_iff₀ hfail]
    unfold failProbAt
    nlinarith [hgap]
  · unfold posteriorPassAt
    rw [le_div_iff₀ hpass]
    unfold passProbAt
    nlinarith [hgap]
  · intro hq
    have hgap' : 0 < m.prior * (1 - m.prior)
        * (2 * m.precision - 1) :=
      mul_pos (mul_pos hp0 (by linarith)) (by linarith)
    refine ⟨?_, ?_⟩
    · unfold posteriorFailAt
      rw [div_lt_iff₀ hfail]
      unfold failProbAt
      nlinarith [hgap']
    · unfold posteriorPassAt
      rw [lt_div_iff₀ hpass]
      unfold passProbAt
      nlinarith [hgap']

#print axioms FinancialScreeningAndMonitoring.posterior_order

/-- **Posterior monotonicity in precision.** As precision rises, the pass
posterior rises and the fail posterior falls: beliefs separate. -/
theorem posterior_monotonicity {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1) :
    ∀ q : ℝ, ∀ q' : ℝ, 1 / 2 ≤ q → q ≤ q' → q' ≤ 1 →
      posteriorPassAt m q ≤ posteriorPassAt m q' ∧
      posteriorFailAt m q' ≤ posteriorFailAt m q := by
  intro q q' hq hqq' hq'1
  have hgap : 0 ≤ m.prior * (1 - m.prior) * (q' - q) :=
    mul_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
  have hpass : ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → 0 < passProbAt m r := by
    intro r hr0 hr1
    unfold passProbAt
    have h1 : 0 < m.prior * r := mul_pos hp0 (by linarith)
    have h2 : 0 ≤ (1 - m.prior) * (1 - r) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hfail : ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → 0 < failProbAt m r := by
    intro r hr0 hr1
    unfold failProbAt
    have h1 : 0 ≤ m.prior * (1 - r) := mul_nonneg hp0.le (by linarith)
    have h2 : 0 < (1 - m.prior) * r := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · unfold posteriorPassAt
    rw [div_le_div_iff₀ (hpass q hq (by linarith))
      (hpass q' (by linarith) hq'1)]
    unfold passProbAt
    nlinarith [hgap]
  · unfold posteriorFailAt
    rw [div_le_div_iff₀ (hfail q' (by linarith) hq'1)
      (hfail q hq (by linarith))]
    unfold failProbAt
    nlinarith [hgap]

#print axioms FinancialScreeningAndMonitoring.posterior_monotonicity

/-- **Pooling and separating limits.** Precision `1 / 2` leaves both posteriors
at the prior and screened gross value at the unscreened value; precision `1`
separates completely and reaches perfect-information value. -/
theorem pooling_and_separating {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (_hp1 : m.prior < 1) :
    posteriorPassAt m (1 / 2) = m.prior ∧
    posteriorFailAt m (1 / 2) = m.prior ∧
    screenedGrossAt m (1 / 2) = unscreenedValue m ∧ posteriorPassAt m 1 = 1 ∧
    posteriorFailAt m 1 = 0 ∧ screenedGrossAt m 1 = perfectValue m := by
  have hpassHalf : passProbAt m (1 / 2) = 1 / 2 := by
    unfold passProbAt; ring
  have hfailHalf : failProbAt m (1 / 2) = 1 / 2 := by
    unfold failProbAt; ring
  have hpassOne : passProbAt m 1 = m.prior := by
    unfold passProbAt; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold posteriorPassAt
    rw [hpassHalf]
    field_simp
  · unfold posteriorFailAt
    rw [hfailHalf]
    field_simp
    norm_num
  · have hpassVal : passValueAt m (1 / 2) = priorValue m / 2 := by
      unfold passValueAt priorValue; ring
    have hfailVal : failValueAt m (1 / 2) = priorValue m / 2 := by
      unfold failValueAt priorValue; ring
    unfold screenedGrossAt unscreenedValue
    rw [hpassVal, hfailVal]
    rcases le_total (priorValue m) 0 with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]
      norm_num
    · rw [max_eq_left (by linarith), max_eq_left h]
      ring
  · unfold posteriorPassAt
    rw [hpassOne]
    exact mul_div_cancel_left₀ 1 hp0.ne'
  · unfold posteriorFailAt
    have h : m.prior * (1 - (1 : ℝ)) = 0 := by ring
    rw [h, zero_div]
  · have hpassVal : passValueAt m 1 = m.prior * m.goodValue := by
      unfold passValueAt; ring
    have hfailVal : failValueAt m 1 = (1 - m.prior) * m.badValue := by
      unfold failValueAt; ring
    unfold screenedGrossAt perfectValue
    rw [hpassVal, hfailVal]

#print axioms FinancialScreeningAndMonitoring.pooling_and_separating

/-- **The acceptance threshold rule.** The pass group is worth funding exactly
when precision reaches the acceptance threshold, the fail group exactly when
precision is at most one minus the threshold; above both bounds the
separating rule accepts passes and rejects fails. -/
theorem acceptance_threshold_rule {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hVg : 0 < m.goodValue) (hVb : m.badValue < 0)
    {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1) : 0 ≤ acceptanceThreshold m ∧
    acceptanceThreshold m ≤ 1 ∧
    (0 ≤ passValueAt m q ↔ acceptanceThreshold m ≤ q) ∧
    (0 ≤ conditionalPassAt m q ↔ acceptanceThreshold m ≤ q) ∧
    (0 ≤ failValueAt m q ↔ q ≤ 1 - acceptanceThreshold m) ∧
    ((acceptanceThreshold m ≤ q ∧ 1 - acceptanceThreshold m < q) →
      0 ≤ conditionalPassAt m q ∧ conditionalFailAt m q < 0) := by
  have hD : 0 < m.prior * m.goodValue + (1 - m.prior) * (-m.badValue) :=
    add_pos_of_pos_of_nonneg (mul_pos hp0 hVg)
      (mul_nonneg (by linarith) (by linarith))
  have hpassProb : 0 < passProbAt m q := by
    unfold passProbAt
    have h1 : 0 < m.prior * q := mul_pos hp0 (by linarith)
    have h2 : 0 ≤ (1 - m.prior) * (1 - q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hfailProb : 0 < failProbAt m q := by
    unfold failProbAt
    have h1 : 0 ≤ m.prior * (1 - q) := mul_nonneg hp0.le (by linarith)
    have h2 : 0 < (1 - m.prior) * q := mul_pos (by linarith) (by linarith)
    linarith
  have hpassId : passValueAt m q = q * (m.prior * m.goodValue
          + (1 - m.prior) * (-m.badValue))
        - (1 - m.prior) * (-m.badValue) := by
    unfold passValueAt; ring
  have hfailId : failValueAt m q = m.prior * m.goodValue
        - q * (m.prior * m.goodValue + (1 - m.prior) * (-m.badValue)) := by
    unfold failValueAt; ring
  have hthr : (acceptanceThreshold m ≤ q) ↔ (1 - m.prior) * (-m.badValue)
        ≤ q * (m.prior * m.goodValue + (1 - m.prior) * (-m.badValue)) := by
    unfold acceptanceThreshold
    rw [div_le_iff₀ hD]
  have honeSub : 1 - acceptanceThreshold m = m.prior * m.goodValue
        / (m.prior * m.goodValue + (1 - m.prior) * (-m.badValue)) := by
    unfold acceptanceThreshold
    rw [eq_div_iff hD.ne', sub_mul, one_mul, div_mul_cancel₀ _ hD.ne']
    ring
  have hpassIff : (0 ≤ passValueAt m q) ↔ acceptanceThreshold m ≤ q := by
    rw [hthr, hpassId]
    constructor <;> intro h <;> linarith
  have hfailIff : (0 ≤ failValueAt m q) ↔ q ≤ 1 - acceptanceThreshold m := by
    rw [honeSub, le_div_iff₀ hD, hfailId]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, hpassIff, ?_, hfailIff, ?_⟩
  · unfold acceptanceThreshold
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
  · unfold acceptanceThreshold
    rw [div_le_one hD]
    have h : 0 ≤ m.prior * m.goodValue := mul_nonneg hp0.le hVg.le
    linarith
  · constructor
    · intro h
      apply hpassIff.mp
      have hmul : conditionalPassAt m q
          * passProbAt m q = passValueAt m q := by
        unfold conditionalPassAt
        exact div_mul_cancel₀ _ hpassProb.ne'
      have hnonneg := mul_nonneg h hpassProb.le
      rw [hmul] at hnonneg
      exact hnonneg
    · intro h
      have hval := hpassIff.mpr h
      unfold conditionalPassAt
      exact div_nonneg hval hpassProb.le
  · intro h
    refine ⟨?_, ?_⟩
    · have hval := hpassIff.mpr h.1
      unfold conditionalPassAt
      exact div_nonneg hval hpassProb.le
    · have hfailNeg : failValueAt m q < 0 := by
        by_contra hcon
        push Not at hcon
        have hle := hfailIff.mp hcon
        linarith [h.2]
      unfold conditionalFailAt
      exact div_neg_of_neg_of_pos hfailNeg hfailProb

#print axioms FinancialScreeningAndMonitoring.acceptance_threshold_rule

/-- **Value of information bounds.** Gross value of information is non-negative
and at most the perfect-information gain; screening pays exactly when its
cost is at most the gross value, and net value is gross value minus cost. -/
theorem value_of_information_bounds {m : ScreeningProblem}
    (_hp0 : 0 ≤ m.prior) (_hp1 : m.prior ≤ 1)
    (hq0 : 0 ≤ m.precision) (hq1 : m.precision ≤ 1) :
    unscreenedValue m ≤ screenedGrossAt m m.precision ∧
    screenedGrossAt m m.precision ≤ perfectValue m ∧
    0 ≤ grossValueOfInformation m ∧
    grossValueOfInformation m ≤ perfectValue m - unscreenedValue m ∧
    netValueOfInformation m = grossValueOfInformation m - m.screeningCost ∧
    (unscreenedValue m ≤ screenedNet m ↔
      m.screeningCost ≤ grossValueOfInformation m) ∧
    (m.screeningCost < grossValueOfInformation m →
      unscreenedValue m < screenedNet m) := by
  have hsum : passValueAt m m.precision
      + failValueAt m m.precision = priorValue m := by
    unfold passValueAt failValueAt priorValue; ring
  have hunscreened : unscreenedValue m ≤ screenedGrossAt m m.precision := by
    unfold unscreenedValue screenedGrossAt
    apply max_le
    · have h1 := le_max_left (passValueAt m m.precision) 0
      have h2 := le_max_left (failValueAt m m.precision) 0
      linarith
    · have h1 := le_max_right (passValueAt m m.precision) 0
      have h2 := le_max_right (failValueAt m m.precision) 0
      linarith
  have hpassId : passValueAt m m.precision
      = m.precision * (m.prior * m.goodValue) + (1 - m.precision)
          * ((1 - m.prior) * m.badValue) := by
    unfold passValueAt
    ring
  have hfailId : failValueAt m m.precision
      = (1 - m.precision) * (m.prior * m.goodValue)
        + m.precision * ((1 - m.prior) * m.badValue) := by
    unfold failValueAt
    ring
  have hpassBound : max (passValueAt m m.precision) 0
      ≤ m.precision * max (m.prior * m.goodValue) 0 + (1 - m.precision)
          * max ((1 - m.prior) * m.badValue) 0 := by
    apply max_le
    · rw [hpassId]
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_left (m.prior * m.goodValue) 0) hq0
      have h2 := mul_le_mul_of_nonneg_left
        (le_max_left ((1 - m.prior) * m.badValue) 0)
        (by linarith : (0 : ℝ) ≤ 1 - m.precision)
      linarith
    · exact add_nonneg (mul_nonneg hq0 (le_max_right _ _))
        (mul_nonneg (by linarith) (le_max_right _ _))
  have hfailBound : max (failValueAt m m.precision) 0
      ≤ (1 - m.precision) * max (m.prior * m.goodValue) 0 + m.precision
          * max ((1 - m.prior) * m.badValue) 0 := by
    apply max_le
    · rw [hfailId]
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_left (m.prior * m.goodValue) 0)
        (by linarith : (0 : ℝ) ≤ 1 - m.precision)
      have h2 := mul_le_mul_of_nonneg_left
        (le_max_left ((1 - m.prior) * m.badValue) 0) hq0
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
        (mul_nonneg hq0 (le_max_right _ _))
  have hperfect : screenedGrossAt m m.precision ≤ perfectValue m := by
    unfold screenedGrossAt perfectValue
    have hsumBound : (m.precision
          * max (m.prior * m.goodValue) 0
          + (1 - m.precision)
            * max ((1 - m.prior) * m.badValue) 0)
        + ((1 - m.precision)
            * max (m.prior * m.goodValue) 0
          + m.precision
            * max ((1 - m.prior) * m.badValue) 0)
        = max (m.prior * m.goodValue) 0
          + max ((1 - m.prior) * m.badValue) 0 := by ring
    linarith [hpassBound, hfailBound, hsumBound]
  refine ⟨hunscreened, hperfect, ?_, ?_, rfl, ?_, ?_⟩
  · unfold grossValueOfInformation
    linarith
  · unfold grossValueOfInformation
    linarith
  · unfold screenedNet grossValueOfInformation
    constructor <;> intro h <;> linarith
  · intro h
    unfold grossValueOfInformation at h
    unfold screenedNet
    linarith

#print axioms FinancialScreeningAndMonitoring.value_of_information_bounds

/-- **Screened value rises with precision.** On `[1 / 2, 1]`, with good value
non-negative and bad value non-positive, a more precise signal never lowers
gross screened value. -/
theorem screened_value_monotone_in_precision {m : ScreeningProblem}
    (hp0 : 0 ≤ m.prior) (hp1 : m.prior ≤ 1)
    (hVg : 0 ≤ m.goodValue) (hVb : m.badValue ≤ 0) :
    ∀ q : ℝ, ∀ q' : ℝ, 1 / 2 ≤ q → q ≤ q' → q' ≤ 1 →
      screenedGrossAt m q ≤ screenedGrossAt m q' := by
  intro q q' hq hqq' hq'1
  have hAB : 0 ≤ m.prior * m.goodValue - (1 - m.prior) * m.badValue := by
    have h1 : 0 ≤ m.prior * m.goodValue := mul_nonneg hp0 hVg
    have h2 : (1 - m.prior) * m.badValue ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hVb
    linarith
  have hpassMono : passValueAt m q ≤ passValueAt m q' := by
    have h : 0 ≤ (q' - q) * (m.prior * m.goodValue
        - (1 - m.prior) * m.badValue) :=
      mul_nonneg (by linarith) hAB
    unfold passValueAt
    linarith
  have hsum : ∀ r : ℝ, passValueAt m r + failValueAt m r = priorValue m := by
    intro r
    unfold passValueAt failValueAt priorValue
    ring
  have hpassGeFail : failValueAt m q ≤ passValueAt m q' := by
    have hid : passValueAt m q' - failValueAt m q
        = (q' + q - 1) * (m.prior * m.goodValue
          - (1 - m.prior) * m.badValue) := by
      unfold passValueAt failValueAt
      ring
    have h : 0 ≤ (q' + q - 1) * (m.prior * m.goodValue
        - (1 - m.prior) * m.badValue) :=
      mul_nonneg (by linarith) hAB
    linarith
  unfold screenedGrossAt
  rcases le_total (failValueAt m q) 0 with hf | hf
  · rw [max_eq_right hf]
    have h1 : max (passValueAt m q) 0 ≤ max (passValueAt m q') 0 :=
      max_le_max hpassMono le_rfl
    have h2 := le_max_right (failValueAt m q') 0
    linarith
  · rcases le_total (passValueAt m q) 0 with hp | hp
    · rw [max_eq_right hp, max_eq_left hf]
      have h1 : passValueAt m q' ≤ max (passValueAt m q') 0 := le_max_left _ _
      have h2 := le_max_right (failValueAt m q') 0
      linarith
    · rw [max_eq_left hp, max_eq_left hf]
      have h1 : passValueAt m q' ≤ max (passValueAt m q') 0 := le_max_left _ _
      have h2 : failValueAt m q' ≤ max (failValueAt m q') 0 := le_max_left _ _
      have h3 := hsum q
      have h4 := hsum q'
      linarith

#print axioms FinancialScreeningAndMonitoring.screened_value_monotone_in_precision

/-- **Monitoring and deterrence.** Expected penalty rises with intensity,
deterrence holds exactly at intensity at least gain over penalty, and
expected undetected loss falls from the full loss at no monitoring to zero
at certain monitoring. -/
theorem monitoring_deterrence {m : ScreeningProblem}
    (hF : 0 < m.penalty) (hL : 0 ≤ m.diversionLoss) :
    (∀ a : ℝ, ∀ a' : ℝ, a ≤ a' → expectedPenalty m a ≤ expectedPenalty m a') ∧
    (∀ a : ℝ, (m.diversionGain ≤ expectedPenalty m a ↔
      deterrenceThreshold m ≤ a)) ∧
    (∀ a : ℝ, ∀ a' : ℝ, a ≤ a' → undetectedLoss m a' ≤ undetectedLoss m a) ∧
    undetectedLoss m 0 = m.diversionLoss ∧ undetectedLoss m 1 = 0 ∧
    monitoringGain m 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a a' haa'
    unfold expectedPenalty
    exact mul_le_mul_of_nonneg_right haa' hF.le
  · intro a
    unfold expectedPenalty deterrenceThreshold
    rw [div_le_iff₀ hF]
  · intro a a' haa'
    unfold undetectedLoss
    have h : (1 - a') * m.diversionLoss ≤ (1 - a) * m.diversionLoss :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    exact h
  · unfold undetectedLoss
    ring
  · unfold undetectedLoss
    ring
  · unfold monitoringGain monitoringCostAt
    ring

#print axioms FinancialScreeningAndMonitoring.monitoring_deterrence

/-- **Optimal monitoring.** With quadratic cost, optimal intensity is loss over
cost coefficient capped at one; it maximises monitoring gain on `[0, 1]`,
beats no monitoring, is interior with marginal benefit equal to marginal
cost when loss is at most the coefficient, and at the boundary otherwise. -/
theorem monitoring_optimum {m : ScreeningProblem}
    (hL : 0 < m.diversionLoss) (hc : 0 < m.monitorCost) :
    0 ≤ optimalMonitoring m ∧ optimalMonitoring m ≤ 1 ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → monitoringGain m a
        ≤ monitoringGain m (optimalMonitoring m)) ∧
    monitoringGain m 0 ≤ monitoringGain m (optimalMonitoring m) ∧
    (m.diversionLoss ≤ m.monitorCost → optimalMonitoring m
        = m.diversionLoss / m.monitorCost ∧
      m.diversionLoss = m.monitorCost * optimalMonitoring m) ∧
    (m.monitorCost ≤ m.diversionLoss → optimalMonitoring m = 1) := by
  have hgain : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → monitoringGain m a
        ≤ monitoringGain m (optimalMonitoring m) := by
    intro a ha0 ha1
    rcases le_total m.diversionLoss m.monitorCost with h | h
    · have hopt : optimalMonitoring m = m.diversionLoss / m.monitorCost := by
        unfold optimalMonitoring
        exact min_eq_right ((div_le_one hc).mpr h)
      rw [hopt]
      have hid : monitoringGain m (m.diversionLoss / m.monitorCost)
          - monitoringGain m a
          = m.monitorCost / 2
            * (a - m.diversionLoss / m.monitorCost) ^ 2 := by
        unfold monitoringGain monitoringCostAt
        field_simp [hc.ne']
        ring
      have hnonneg : 0 ≤ m.monitorCost / 2
          * (a - m.diversionLoss / m.monitorCost) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    · have hopt : optimalMonitoring m = 1 := by
        unfold optimalMonitoring
        refine min_eq_left ?_
        rw [le_div_iff₀ hc]
        linarith
      rw [hopt]
      have hid : monitoringGain m 1 - monitoringGain m a
          = (1 - a) * (m.diversionLoss - m.monitorCost * (1 + a) / 2) := by
        unfold monitoringGain monitoringCostAt
        ring
      have hfactor : 0 ≤ m.diversionLoss - m.monitorCost * (1 + a) / 2 := by
        nlinarith [mul_nonneg hc.le (show (0 : ℝ) ≤ 1 - a by linarith)]
      have hnonneg : 0 ≤ (1 - a) * (m.diversionLoss
          - m.monitorCost * (1 + a) / 2) :=
        mul_nonneg (by linarith) hfactor
      linarith
  have hoptBounds : 0 ≤ optimalMonitoring m ∧ optimalMonitoring m ≤ 1 := by
    unfold optimalMonitoring
    refine ⟨le_min (by norm_num) (div_nonneg hL.le hc.le), min_le_left _ _⟩
  refine ⟨hoptBounds.1, hoptBounds.2, hgain,
    hgain 0 le_rfl (by norm_num), ?_, ?_⟩
  · intro h
    have hopt : optimalMonitoring m = m.diversionLoss / m.monitorCost := by
      unfold optimalMonitoring
      exact min_eq_right ((div_le_one hc).mpr h)
    refine ⟨hopt, ?_⟩
    rw [hopt]
    exact (mul_div_cancel₀ _ hc.ne').symm
  · intro h
    unfold optimalMonitoring
    refine min_eq_left ?_
    rw [le_div_iff₀ hc]
    linarith

#print axioms FinancialScreeningAndMonitoring.monitoring_optimum

/-- **Headline package.** Posterior order, threshold acceptance at the supplied
precision, value-of-information bounds with the worthwhile-screening
condition, optimal monitoring, and the deterrence threshold, at an interior
prior, positive good value, negative bad value, precision in `[1 / 2, 1]`,
and positive penalty, loss and monitoring coefficient. -/
theorem financial_screening_and_monitoring {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hVg : 0 < m.goodValue) (hVb : m.badValue < 0)
    (hq0 : 1 / 2 ≤ m.precision) (hq1 : m.precision ≤ 1)
    (hF : 0 < m.penalty) (hL : 0 < m.diversionLoss) (hc : 0 < m.monitorCost) :
    posteriorFailAt m m.precision ≤ m.prior ∧
    m.prior ≤ posteriorPassAt m m.precision ∧
    (0 ≤ conditionalPassAt m m.precision ↔
      acceptanceThreshold m ≤ m.precision) ∧ 0 ≤ grossValueOfInformation m ∧
    grossValueOfInformation m ≤ perfectValue m - unscreenedValue m ∧
    (unscreenedValue m ≤ screenedNet m ↔
      m.screeningCost ≤ grossValueOfInformation m) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → monitoringGain m a
        ≤ monitoringGain m (optimalMonitoring m)) ∧
    (∀ a : ℝ, (m.diversionGain ≤ expectedPenalty m a ↔
      deterrenceThreshold m ≤ a)) ∧
    screenedGrossAt m (1 / 2) = unscreenedValue m ∧
    screenedGrossAt m 1 = perfectValue m := by
  have horder := posterior_order (m := m) hp0 hp1 hq0 hq1
  have hthr := acceptance_threshold_rule (m := m) hp0 hp1
    hVg hVb (q := m.precision) hq0 hq1
  have hvoi := value_of_information_bounds (m := m) hp0.le
    hp1.le (by linarith) hq1
  have hmon := monitoring_optimum (m := m) hL hc
  have hdet := monitoring_deterrence (m := m) hF hL.le
  have hpool := pooling_and_separating (m := m) hp0 hp1
  exact ⟨horder.1, horder.2.1, hthr.2.2.2.1, hvoi.2.2.1,
    hvoi.2.2.2.1, hvoi.2.2.2.2.2.1, hmon.2.2.1,
    hdet.2.1, hpool.2.2.1, hpool.2.2.2.2.2⟩

#print axioms FinancialScreeningAndMonitoring.financial_screening_and_monitoring

/-- **NEGATIVE: below the threshold, a pass still loses.** At precision below
the acceptance threshold the pass group has strictly negative value
contribution and strictly negative conditional value. -/
theorem below_threshold_NEGATIVE {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hVg : 0 < m.goodValue) (hVb : m.badValue < 0)
    {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hbelow : q < acceptanceThreshold m) :
    passValueAt m q < 0 ∧ conditionalPassAt m q < 0 := by
  have hthr := acceptance_threshold_rule (m := m) hp0 hp1
    hVg hVb (q := q) hq0 hq1
  have hpassNeg : passValueAt m q < 0 := by
    by_contra hcon
    push Not at hcon
    have hle := hthr.2.2.1.mp hcon
    linarith
  refine ⟨hpassNeg, ?_⟩
  have hprob : 0 < passProbAt m q := by
    unfold passProbAt
    have h1 : 0 < m.prior * q := mul_pos hp0 (by linarith)
    have h2 : 0 ≤ (1 - m.prior) * (1 - q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  unfold conditionalPassAt
  exact div_neg_of_neg_of_pos hpassNeg hprob

#print axioms FinancialScreeningAndMonitoring.below_threshold_NEGATIVE

/-- **NEGATIVE: imperfect screening errs both ways.** At precision below one,
good projects are rejected and bad projects accepted with strictly positive
probability, total error `1 - precision`, and a pass never certifies a good
project. -/
theorem screening_errors_NEGATIVE {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hq0 : 1 / 2 ≤ m.precision) (hq1 : m.precision < 1) :
    0 < goodRejectedProb m ∧ 0 < badAcceptedProb m ∧
    goodRejectedProb m + badAcceptedProb m = 1 - m.precision ∧
    posteriorPassAt m m.precision < 1 := by
  have hb := posterior_bounds (m := m) hp0 hp1 hq0 hq1.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold goodRejectedProb
    exact mul_pos hp0 (by linarith)
  · unfold badAcceptedProb
    exact mul_pos (by linarith) (by linarith)
  · unfold goodRejectedProb badAcceptedProb
    ring
  · unfold posteriorPassAt
    rw [div_lt_one hb.2.1]
    unfold passProbAt
    have h : 0 < (1 - m.prior) * (1 - m.precision) :=
      mul_pos (by linarith) (by linarith)
    linarith

#print axioms FinancialScreeningAndMonitoring.screening_errors_NEGATIVE

/-- **NEGATIVE: screening can cost more than it is worth.** A positive cost for
an uninformative signal strictly lowers net value, and a cost above the
perfect-information gain makes screening strictly worse than not screening
at the supplied precision. -/
theorem costly_screening_NEGATIVE {m : ScreeningProblem}
    (hp0 : 0 < m.prior) (hp1 : m.prior < 1)
    (hq0 : 0 ≤ m.precision) (hq1 : m.precision ≤ 1) :
    (m.precision = 1 / 2 → 0 < m.screeningCost →
      screenedNet m < unscreenedValue m) ∧
    (perfectValue m - unscreenedValue m < m.screeningCost →
      screenedNet m < unscreenedValue m) := by
  refine ⟨?_, ?_⟩
  · intro hq hk
    have hpool := pooling_and_separating (m := m) hp0 hp1
    unfold screenedNet
    rw [hq, hpool.2.2.1]
    linarith
  · intro hk
    have hvoi := value_of_information_bounds (m := m) hp0.le hp1.le hq0 hq1
    unfold screenedNet
    linarith [hvoi.2.1]

#print axioms FinancialScreeningAndMonitoring.costly_screening_NEGATIVE

/-- **NEGATIVE: monitoring has hard limits.** Below certain monitoring expected
undetected loss is strictly positive, zero loss holds exactly at certain
monitoring where cost is strictly positive, and diversion gain above the
penalty cap cannot be deterred at any feasible intensity. -/
theorem monitoring_limits_NEGATIVE {m : ScreeningProblem}
    (hL : 0 < m.diversionLoss) (hF : 0 < m.penalty) (hc : 0 < m.monitorCost) :
    (∀ a : ℝ, a < 1 → 0 < undetectedLoss m a) ∧
    (∀ a : ℝ, (undetectedLoss m a = 0 ↔ a = 1)) ∧
    monitoringCostAt m 1 = m.monitorCost / 2 ∧ 0 < monitoringCostAt m 1 ∧
    (m.penalty < m.diversionGain → ∀ a : ℝ, a ≤ 1 →
        expectedPenalty m a < m.diversionGain) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    unfold undetectedLoss
    exact mul_pos (by linarith) hL
  · intro a
    unfold undetectedLoss
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · linarith
    · intro h
      rw [h]
      ring
  · unfold monitoringCostAt
    ring
  · unfold monitoringCostAt
    have h : m.monitorCost * (1 : ℝ) ^ 2 / 2 = m.monitorCost / 2 := by ring
    rw [h]
    linarith
  · intro hgain a ha
    unfold expectedPenalty
    have h : a * m.penalty ≤ m.penalty := mul_le_of_le_one_left hF.le ha
    linarith

#print axioms FinancialScreeningAndMonitoring.monitoring_limits_NEGATIVE

/-- **Landed legs, cited whole.** Profit sharing does not select on risk and the
safe type exits first; the least deterring audit rate is gain over penalty;
a short audit budget leaves some claim under-checked; lender net receipts
rise with payments and a smaller verification set. -/
theorem cited_screening_legs {Ω ι S : Type*} [Fintype Ω] [Fintype S]
    (π π' : Ω → ℝ) (y : Ω → ℝ) (θ μ u0 Rr : ℝ)
    (hπ : ∀ ω : Ω, 0 ≤ π ω) (h1 : ∑ ω, π ω = 1) (hμ : Screening.Ex π y = μ)
    (hμ' : Screening.Ex π' y = μ) (hsafe : u0 ≤ max (μ - Rr) 0)
    (s : Finset ι) (G a : ι → ℝ) (Fpen cAudit Bbud : ℝ) (hcAudit : 0 < cAudit)
    (hplan : ∑ i ∈ s, cAudit * a i ≤ Bbud)
    (hshort : Bbud < ∑ i ∈ s, cAudit * (G i / Fpen))
    (Ggain Fpen2 : ℝ) (hFpen2 : 0 < Fpen2)
    (πS : S → ℝ) (hπS : ∀ s' : S, 0 ≤ πS s') (cVer : ℝ) (hcVer : 0 ≤ cVer)
    (r r' : S → ℝ) (V V' : Finset S)
    (hr : ∀ s' : S, r s' ≤ r' s') (hV : V' ⊆ V) :
    (u0 ≤ Screening.Ex π (fun ω : Ω => (1 - θ) * y ω) ↔
      u0 ≤ Screening.Ex π' (fun ω : Ω => (1 - θ) * y ω)) ∧
    u0 ≤ Screening.Ex π (fun ω : Ω => max (y ω - Rr) 0) ∧
    (∃ i : ι, i ∈ s ∧ a i < G i / Fpen) ∧ Ggain ≤ Ggain / Fpen2 * Fpen2 ∧
    (∀ a' : ℝ, Ggain ≤ a' * Fpen2 → Ggain / Fpen2 ≤ a') ∧
    CostlyVerification.lnet πS cVer r V
      ≤ CostlyVerification.lnet πS cVer r' V' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Screening.ps_no_selection (Ω := Ω) π π' y θ μ u0 hμ hμ'
  · exact Screening.safe_exits_first (Ω := Ω) π y Rr μ u0 hπ h1 hμ hsafe
  · exact OptimalAudit.budget_short (ι := ι) (F := Fpen)
      (c := cAudit) (B := Bbud) s G a hcAudit hplan hshort
  · exact (EvidenceCost.least_audit (G := Ggain) (F := Fpen2) hFpen2).1
  · exact (EvidenceCost.least_audit (G := Ggain) (F := Fpen2) hFpen2).2
  · exact CostlyVerification.lnet_mono (S := S) πS hπS
      cVer hcVer r r' V V' hr hV

#print axioms FinancialScreeningAndMonitoring.cited_screening_legs

/-- Concrete witness: prior `1 / 2`, good value `20`, bad value `-12`, precision
`3 / 4`, screening cost `1`, diversion gain `6`, penalty `12`, diversion
loss `8`, monitoring coefficient `16`. -/
noncomputable def witnessScreening : ScreeningProblem where
  prior := 1 / 2
  goodValue := 20
  badValue := -12
  precision := 3 / 4
  screeningCost := 1
  diversionGain := 6
  penalty := 12
  diversionLoss := 8
  monitorCost := 16

#print axioms FinancialScreeningAndMonitoring.witnessScreening

/-- **Non-vacuity witness.** Every headline quantity at the witness numbers,
with headline hypotheses discharged in the statement itself. -/
theorem witness_concrete : 0 < witnessScreening.prior ∧
    witnessScreening.prior < 1 ∧ 0 < witnessScreening.goodValue ∧
    witnessScreening.badValue < 0 ∧ 1 / 2 ≤ witnessScreening.precision ∧
    witnessScreening.precision ≤ 1 ∧ 0 < witnessScreening.penalty ∧
    0 < witnessScreening.diversionLoss ∧ 0 < witnessScreening.monitorCost ∧
    passProbAt witnessScreening witnessScreening.precision = 1 / 2 ∧
    failProbAt witnessScreening witnessScreening.precision = 1 / 2 ∧
    posteriorPassAt witnessScreening witnessScreening.precision = 3 / 4 ∧
    posteriorFailAt witnessScreening witnessScreening.precision = 1 / 4 ∧
    priorValue witnessScreening = 4 ∧
    passValueAt witnessScreening witnessScreening.precision = 6 ∧
    failValueAt witnessScreening witnessScreening.precision = -2 ∧
    conditionalPassAt witnessScreening witnessScreening.precision = 12 ∧
    conditionalFailAt witnessScreening witnessScreening.precision = -4 ∧
    acceptanceThreshold witnessScreening = 3 / 8 ∧
    acceptanceThreshold witnessScreening ≤ witnessScreening.precision ∧
    screenedGrossAt witnessScreening witnessScreening.precision = 6 ∧
    unscreenedValue witnessScreening = 4 ∧
    perfectValue witnessScreening = 10 ∧
    grossValueOfInformation witnessScreening = 2 ∧
    netValueOfInformation witnessScreening = 1 ∧
    screenedNet witnessScreening = 5 ∧
    goodRejectedProb witnessScreening = 1 / 8 ∧
    badAcceptedProb witnessScreening = 1 / 8 ∧
    optimalMonitoring witnessScreening = 1 / 2 ∧
    deterrenceThreshold witnessScreening = 1 / 2 ∧
    monitoringGain witnessScreening (1 / 2) = 2 ∧
    monitoringGain witnessScreening 0 = 0 ∧
    monitoringGain witnessScreening 1 = 0 ∧
    undetectedLoss witnessScreening (1 / 2) = 4 ∧
    monitoringCostAt witnessScreening (1 / 2) = 2 ∧
    expectedPenalty witnessScreening (1 / 2) = 6 ∧
    expectedPenalty witnessScreening (1 / 2)
      = witnessScreening.diversionGain ∧
    screenedGrossAt witnessScreening (1 / 2) = 4 ∧
    screenedGrossAt witnessScreening 1 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [witnessScreening, passProbAt, failProbAt,
      posteriorPassAt, posteriorFailAt, priorValue,
      passValueAt, failValueAt, conditionalPassAt,
      conditionalFailAt, acceptanceThreshold,
      screenedGrossAt, unscreenedValue, perfectValue,
      grossValueOfInformation, netValueOfInformation,
      screenedNet, goodRejectedProb, badAcceptedProb,
      optimalMonitoring, deterrenceThreshold,
      monitoringGain, monitoringCostAt, undetectedLoss,
      expectedPenalty]

#print axioms FinancialScreeningAndMonitoring.witness_concrete

/-- **NEGATIVE: precision buys value with access.** At the witness numbers
screening raises funding value above the pooling value while funding only
half the pool and rejecting good projects with probability `1 / 8`, where
pooling funds everyone. -/
theorem exclusion_NEGATIVE : passProbAt witnessScreening
        witnessScreening.precision = 1 / 2 ∧
    passProbAt witnessScreening witnessScreening.precision < 1 ∧
    goodRejectedProb witnessScreening = 1 / 8 ∧
    0 < goodRejectedProb witnessScreening ∧
    unscreenedValue witnessScreening < screenedGrossAt witnessScreening
        witnessScreening.precision ∧
    conditionalFailAt witnessScreening witnessScreening.precision < 0 ∧
    0 < priorValue witnessScreening := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessScreening, passProbAt,
      goodRejectedProb, unscreenedValue, screenedGrossAt,
      passValueAt, failValueAt, conditionalFailAt,
      failProbAt, priorValue]

#print axioms FinancialScreeningAndMonitoring.exclusion_NEGATIVE

/-- **Headline witness.** The witness problem satisfies every
hypothesis of `financial_screening_and_monitoring`.
Posteriors bracket the prior. Information value is
nonnegative. Perfect screening reaches perfect value.
PARTIAL. OPEN derivation: precision produced by costly
screening technology choice. -/
theorem headline_witness :
    posteriorFailAt witnessScreening witnessScreening.precision
        ≤ witnessScreening.prior ∧
    witnessScreening.prior
      ≤ posteriorPassAt witnessScreening
          witnessScreening.precision ∧
    0 ≤ grossValueOfInformation witnessScreening ∧
    screenedGrossAt witnessScreening 1
      = perfectValue witnessScreening := by
  have h := financial_screening_and_monitoring
    (m := witnessScreening) (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
    (by norm_num [witnessScreening])
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

#print axioms FinancialScreeningAndMonitoring.headline_witness

/-- **NEGATIVE.** Drop `1 / 2 ≤ precision`. With low precision
a pass lowers the posterior below the prior. -/
theorem headline_NEGATIVE :
    ¬ witnessScreening.prior
      ≤ posteriorPassAt
          { witnessScreening with precision := 1 / 4 } (1 / 4) := by
  norm_num [posteriorPassAt, passProbAt, witnessScreening]

#print axioms FinancialScreeningAndMonitoring.headline_NEGATIVE

end FinancialScreeningAndMonitoring
