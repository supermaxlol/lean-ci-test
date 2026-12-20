import ProtectionIncentives

/-! Stage 417: optimal protection coverage for a risk-averse member.

Stage 411 isolated incentives with a risk-neutral member. Here a member faces loss `L > 0`
with probability `p ∈ (0, 1)`. They choose coverage `α`, pay the contribution
`(1 + m) · p · α · L` (loading `m ≥ 0` covers the pool's costs), and rank outcomes by mean
minus `γ/2` times variance, with risk aversion `γ > 0`. Mean–variance is a stand-in for
general concave utility; it makes the optimum exact.

Proved:

(i) `gap`: the member's value at `α* = 1 − m / (γ L (1 − p))` exceeds its value at any `α` by
    exactly `γ/2 · L² p (1 − p) · (α − α*)²`;
(ii) `optimal`, `unique`: `α*` is the unique optimal coverage;
(iii) `full_at_fair`: at a fair contribution (`m = 0`) full coverage is optimal (Mossin);
(iv) `partial_if_loaded`: with any positive loading the member keeps part of the loss, `α* < 1`;
(v) `constrained_optimal`: if coverage must stay at or below a cap `c ≤ α*` (for instance
    the incentive cap `maxCoverage` of stage 411), the cap itself is optimal among allowed
    coverages. So under hidden effort the retained share is set by incentives, not by
    risk preferences, whenever the incentive cap binds;
(vi) example: `p = 1/10`, `L = 10`, `γ = 1/5`, `m = 1/2` gives `α* = 13/18`. Stage 411's
     example cap is `1/2 < 13/18`, so incentives set coverage at 1/2.

Not proved: general concave (non mean–variance) utility, correlated losses across members,
and that the loading `m` is the pool's actual cost. -/
noncomputable section

namespace RiskAverseProtection

/-- Mean minus `γ/2` variance of final wealth (up to a constant) at coverage `α`. -/
def value (p L γ m α : ℝ) : ℝ :=
  -((1 + m) * p * α * L) - p * (1 - α) * L - γ / 2 * ((1 - α) ^ 2 * L ^ 2 * p * (1 - p))

/-- Optimal coverage. -/
def αstar (p L γ m : ℝ) : ℝ := 1 - m / (γ * L * (1 - p))

theorem gap {p L γ m : ℝ} (hL : 0 < L) (hp1 : p < 1) (hγ : 0 < γ) (α : ℝ) :
    value p L γ m (αstar p L γ m) - value p L γ m α =
      γ / 2 * L ^ 2 * p * (1 - p) * (α - αstar p L γ m) ^ 2 := by
  have h1 : (1 - p) ≠ 0 := by linarith
  have h2 : L ≠ 0 := hL.ne'
  have h3 : γ ≠ 0 := hγ.ne'
  unfold value αstar
  field_simp
  ring

theorem curvature_pos {p L γ : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p < 1) (hγ : 0 < γ) :
    0 < γ / 2 * L ^ 2 * p * (1 - p) := by
  have : 0 < 1 - p := by linarith
  positivity

theorem optimal {p L γ m : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p < 1) (hγ : 0 < γ)
    (α : ℝ) : value p L γ m α ≤ value p L γ m (αstar p L γ m) := by
  have := gap (m := m) hL hp1 hγ α
  have := (curvature_pos hL hp0 hp1 hγ).le
  nlinarith [sq_nonneg (α - αstar p L γ m)]

theorem unique {p L γ m : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p < 1) (hγ : 0 < γ)
    {α : ℝ} (h : value p L γ m α = value p L γ m (αstar p L γ m)) :
    α = αstar p L γ m := by
  have hg := gap (m := m) hL hp1 hγ α
  rw [h, sub_self] at hg
  have hc := curvature_pos hL hp0 hp1 hγ
  have : (α - αstar p L γ m) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hg.symm with h' | h'
    · exact absurd h' hc.ne'
    · exact h'
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem full_at_fair (p L γ : ℝ) : αstar p L γ 0 = 1 := by
  simp [αstar]

theorem partial_if_loaded {p L γ m : ℝ} (hL : 0 < L) (hp1 : p < 1) (hγ : 0 < γ)
    (hm : 0 < m) : αstar p L γ m < 1 := by
  have : 0 < γ * L * (1 - p) := by
    have : 0 < 1 - p := by linarith
    positivity
  unfold αstar
  have := div_pos hm this
  linarith

theorem constrained_optimal {p L γ m c : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : 0 < γ) (hc : c ≤ αstar p L γ m) {α : ℝ} (hα : α ≤ c) :
    value p L γ m α ≤ value p L γ m c := by
  have g1 := gap (m := m) hL hp1 hγ α
  have g2 := gap (m := m) hL hp1 hγ c
  have hk := (curvature_pos (L := L) (γ := γ) hL hp0 hp1 hγ).le
  have hsq : (c - αstar p L γ m) ^ 2 ≤ (α - αstar p L γ m) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα) (by linarith : 0 ≤ 2 * αstar p L γ m - α - c)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hk]

/-- Example: the optimum without incentive problems. -/
theorem example_star : αstar (1 / 10) 10 (1 / 5) (1 / 2) = 13 / 18 := by
  norm_num [αstar]

/-- In stage 411's example the incentive cap 1/2 is below 13/18, so it binds. -/
theorem example_cap_binds :
    ProtectionIncentives.maxCoverage ProtectionIncentives.example_risk <
      αstar (1 / 10) 10 (1 / 5) (1 / 2) := by
  rw [ProtectionIncentives.example_max_coverage, example_star]; norm_num


/-- Non-vacuity witness for `optimal` and `constrained_optimal` at
`p = 1 / 10`, `L = 10`, `γ = 1 / 5`, loading `m = 1 / 2`: optimal
coverage is `αstar = 13 / 18`, every coverage is weakly worse, every
coverage up to the stage-411 incentive cap `1 / 2` is weakly worse
than `1 / 2` itself, and that cap binds below `13 / 18`. -/
theorem witness_optimal :
    αstar (1 / 10) 10 (1 / 5) (1 / 2) = 13 / 18 ∧
    (∀ α : ℝ, value (1 / 10) 10 (1 / 5) (1 / 2) α ≤
      value (1 / 10) 10 (1 / 5) (1 / 2) (13 / 18)) ∧
    (∀ α : ℝ, α ≤ 1 / 2 → value (1 / 10) 10 (1 / 5) (1 / 2) α ≤
      value (1 / 10) 10 (1 / 5) (1 / 2) (1 / 2)) ∧
    ProtectionIncentives.maxCoverage ProtectionIncentives.example_risk <
      αstar (1 / 10) 10 (1 / 5) (1 / 2) := by
  refine ⟨example_star, fun α => ?_, fun α hα => ?_, example_cap_binds⟩
  · have h := optimal (p := (1 / 10 : ℝ)) (L := (10 : ℝ)) (γ := (1 / 5 : ℝ))
      (m := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) α
    rwa [example_star] at h
  · exact constrained_optimal (p := (1 / 10 : ℝ)) (L := (10 : ℝ))
      (γ := (1 / 5 : ℝ)) (m := (1 / 2 : ℝ)) (c := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [example_star]; norm_num) hα

/-- NEGATIVE for `constrained_optimal`, dropping the named hypothesis
`hc : c ≤ αstar p L γ m`. Same parameters with cap `c = 1`, above
`αstar = 13 / 18`: coverage `13 / 18 ≤ 1` is strictly better than the
cap `1` itself, by the exact quadratic `gap`, so the constrained
conclusion fails at `c = 1`. -/
theorem constrained_optimal_NEGATIVE :
    ¬ ((1 : ℝ) ≤ αstar (1 / 10) 10 (1 / 5) (1 / 2)) ∧
    (13 / 18 : ℝ) ≤ 1 ∧
    ¬ value (1 / 10) 10 (1 / 5) (1 / 2) (13 / 18) ≤
      value (1 / 10) 10 (1 / 5) (1 / 2) 1 := by
  have hgap := gap (p := (1 / 10 : ℝ)) (L := (10 : ℝ)) (γ := (1 / 5 : ℝ))
    (m := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 1
  rw [example_star] at hgap
  norm_num at hgap
  refine ⟨by rw [example_star]; norm_num, by norm_num, fun hle => ?_⟩
  linarith
end RiskAverseProtection

#print axioms RiskAverseProtection.gap
#print axioms RiskAverseProtection.optimal
#print axioms RiskAverseProtection.unique
#print axioms RiskAverseProtection.full_at_fair
#print axioms RiskAverseProtection.partial_if_loaded
#print axioms RiskAverseProtection.constrained_optimal
#print axioms RiskAverseProtection.example_star
#print axioms RiskAverseProtection.example_cap_binds
#print axioms RiskAverseProtection.witness_optimal
#print axioms RiskAverseProtection.constrained_optimal_NEGATIVE
