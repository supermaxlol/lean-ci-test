import ConvexContribution

/-! Stage 454 (draft): risk-averse contributors.

Extends stage 452. The return per unit contributed is uncertain with mean `θ` and variance
`s ≥ 0`. A contributor keeping fraction `α` of the return bears variance `α² s c²` and has
mean-variance preferences with risk aversion `γ ≥ 0`. With `v = γ s` its payoff is

  `θ α c − κ c²/2 − v α² c²/2`.

(i) `ra_best_response`: the unique best contribution is `c* = θα / (κ + v α²)`; any other
    contribution loses exactly `(κ + vα²)(c − c*)²/2`.
(ii) `risk_lowers`: `c*` is at most the risk-neutral level `θα/κ` (stage 452).
(iii) `ra_mono_of_low_risk`: if `v ≤ κ`, `c*` strictly increases in `α` on `[0, 1]`, so
      the stage-452 conclusion (more pro rata, more contribution) survives.
(iv) `ra_nonmono_example`: with `θ = κ = 1`, `v = 4`, two households: equal split
     (`α = 1/2`) gives `c* = 1/4`, full pro rata (`α = 1`) gives `c* = 1/5`. With high risk
     aversion, giving contributors a larger share of the return also gives them more of its
     risk, and contribution FALLS. Pooling risk through sharing can raise contribution.

Not proved: preferences beyond mean-variance; contributions paying off at later dates. -/
noncomputable section

namespace RiskAverseContribution

def pay (θ κ v α c : ℝ) : ℝ := θ * α * c - κ * c ^ 2 / 2 - v * α ^ 2 * c ^ 2 / 2

def best (θ κ v α : ℝ) : ℝ := θ * α / (κ + v * α ^ 2)

theorem ra_best_response {θ κ v : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) (α c : ℝ) :
    pay θ κ v α (best θ κ v α) - pay θ κ v α c
      = (κ + v * α ^ 2) * (c - best θ κ v α) ^ 2 / 2 := by
  have hd : 0 < κ + v * α ^ 2 := by positivity
  unfold pay best; field_simp; ring

theorem ra_best_unique {θ κ v : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) (α c : ℝ)
    (hc : c ≠ best θ κ v α) : pay θ κ v α c < pay θ κ v α (best θ κ v α) := by
  have h := ra_best_response (θ := θ) hκ hv α c
  have hd : 0 < κ + v * α ^ 2 := by positivity
  have : 0 < (c - best θ κ v α) ^ 2 := by
    have := sub_ne_zero.2 hc; positivity
  have : 0 < (κ + v * α ^ 2) * (c - best θ κ v α) ^ 2 / 2 := by positivity
  linarith

theorem risk_lowers {θ κ v α : ℝ} (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hα : 0 ≤ α) :
    best θ κ v α ≤ θ * α / κ := by
  unfold best
  exact div_le_div_of_nonneg_left (mul_nonneg hθ hα) hκ (by nlinarith [sq_nonneg α])

theorem ra_mono_of_low_risk {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hvκ : v ≤ κ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : best θ κ v a < best θ κ v b := by
  unfold best
  have hda : 0 < κ + v * a ^ 2 := by positivity
  have hdb : 0 < κ + v * b ^ 2 := by positivity
  rw [div_lt_div_iff₀ hda hdb]
  have hab1 : a * b < 1 := by nlinarith
  have key : v * (a * b) < κ := by
    rcases hv.lt_or_eq with hv' | hv'
    · nlinarith
    · rw [← hv']; simpa using hκ
  nlinarith [mul_pos hθ (sub_pos.2 hab)]

theorem ra_nonmono_example :
    best 1 1 4 (ConvexContribution.alpha 0 2) = 1 / 4 ∧
      best 1 1 4 (ConvexContribution.alpha 1 2) = 1 / 5 ∧
      best 1 1 4 (ConvexContribution.alpha 1 2) < best 1 1 4 (ConvexContribution.alpha 0 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [best, ConvexContribution.alpha]

end RiskAverseContribution

#print axioms RiskAverseContribution.ra_best_response
#print axioms RiskAverseContribution.ra_best_unique
#print axioms RiskAverseContribution.risk_lowers
#print axioms RiskAverseContribution.ra_mono_of_low_risk
#print axioms RiskAverseContribution.ra_nonmono_example
