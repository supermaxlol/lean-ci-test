import GovernanceWelfare

/-! Stage 450 (draft): expected household welfare under uncertainty.

Finitely many outcome states `s` with probabilities `π s ≥ 0`, `Σ π = 1`. In state `s`,
households have prior resources `b s` and a distribution rule pays `d s` with `Σ_i d s i = T s`.
Welfare of household `i` is `u(b s i + d s i)`, `u` concave.

(i) `expected_rule_bound`: expected total welfare under ANY full-payout rule is at most
    `Σ_s π_s · n · u((Σ_i b s i + T s)/n)`; (ii) `expected_equalizing_attains`: a rule that
    equalizes final resources in every state attains it. This is stage 432 in expectation.
(iii) `expected_jensen`: for one household, expected welfare is at most the welfare of the
      expected resources: `Σ π u(c s) ≤ u(Σ π c s)`. Removing a household's risk while keeping
      its mean (full protection at a fair contribution) weakly raises its expected welfare.
(iv) `risk_cost_example`: in the stage-434 economy (states 1/2 each), under pro rata household
     0 receives 10 in both states, household 2 receives 9 (good) or 7 (bad). With log utility
     household 2's expected welfare `(log 9 + log 7)/2` is strictly below `log 8`, the welfare of
     its mean payout; household 0 bears no payout risk.

As in 432, which social welfare function to use is a normative choice; the mathematics gives
bounds and trade-offs, it does not choose. Not proved: welfare over many dates with
discounting along the stochastic run. -/
noncomputable section
open scoped BigOperators

namespace ExpectedWelfare
open GovernanceWelfare

variable {H Sh : Type*} [Fintype H] [Nonempty H] [Fintype Sh]

/-- (i) Expected welfare bound for any full-payout rule. -/
theorem expected_rule_bound (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (π : Sh → ℝ)
    (hπ : ∀ s, 0 ≤ π s) (b d : Sh → H → ℝ) (T : Sh → ℝ) (hd : ∀ s, ∑ i, d s i = T s) :
    ∑ s, π s * ∑ i, u (b s i + d s i)
      ≤ ∑ s, π s * (Fintype.card H * u ((∑ i, b s i + T s) / Fintype.card H)) :=
  Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (rule_bound u hu (b s) (d s) (hd s)) (hπ s)

/-- (ii) Equalizing final resources in every state attains the bound. -/
theorem expected_equalizing_attains (u : ℝ → ℝ) (π : Sh → ℝ) (b d : Sh → H → ℝ) (T : Sh → ℝ)
    (hd : ∀ s, ∑ i, d s i = T s) (m : Sh → ℝ) (heq : ∀ s i, b s i + d s i = m s) :
    ∑ s, π s * ∑ i, u (b s i + d s i)
      = ∑ s, π s * (Fintype.card H * u ((∑ i, b s i + T s) / Fintype.card H)) :=
  Finset.sum_congr rfl fun s _ => by
    rw [equalizing_attains u (b s) (d s) (hd s) (m s) (heq s)]

omit [Fintype H] [Nonempty H] in
/-- (iii) Jensen: expected welfare ≤ welfare of expected resources. -/
theorem expected_jensen (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (π : Sh → ℝ)
    (hπ0 : ∀ s, 0 ≤ π s) (hπ : ∑ s, π s = 1) (c : Sh → ℝ) :
    ∑ s, π s * u (c s) ≤ u (∑ s, π s * c s) := by
  have h := hu.le_map_sum (t := Finset.univ) (w := π) (p := c) (fun s _ => hπ0 s) hπ
    (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul] using h

/-- (iv) Payout risk costs welfare: household 2 of the stage-434 economy. -/
theorem risk_cost_example :
    (1 / 2) * Real.log 9 + (1 / 2) * Real.log 7 < Real.log ((1 / 2) * 9 + (1 / 2) * 7) ∧
      (1 / 2) * Real.log 10 + (1 / 2) * Real.log 10 = Real.log ((1 / 2) * 10 + (1 / 2) * 10) := by
  constructor
  · have : (1 / 2) * Real.log 9 + (1 / 2) * Real.log 7 = (1 / 2) * Real.log 63 := by
      rw [show (63 : ℝ) = 9 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [this, show (1 / 2 : ℝ) * 9 + 1 / 2 * 7 = 8 by norm_num,
      show Real.log 8 = (1 / 2) * Real.log 64 by
        rw [show (64 : ℝ) = 8 * 8 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring]
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 63) (by norm_num : (63 : ℝ) < 64)
    linarith
  · norm_num; ring

end ExpectedWelfare

#print axioms ExpectedWelfare.expected_rule_bound
#print axioms ExpectedWelfare.expected_equalizing_attains
#print axioms ExpectedWelfare.expected_jensen
#print axioms ExpectedWelfare.risk_cost_example
