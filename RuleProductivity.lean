import ConvexContribution

/-! Stage 460 (draft): productivity that depends on the distribution rule.

Stage 456 took reinvestment productivity as given. Here the rule changes it through
contribution incentives (stage 452): under pro-rata weight `lam`, each of `n` households keeps
fraction `α = lam + (1−lam)/n` of the return to its contribution and contributes
`c* = θα/κ`. The surplus each contribution creates (output `θ c` minus cost `κ c²/2`) is

  `surplus(α) = θ²α(2−α)/(2κ)`.

(i) `surplus_at_best`: the closed form above.
(ii) `surplus_strictMono`: surplus strictly increases in `α` for `α ≤ 1`, hence (452
     `response_strictMono`) in the pro-rata weight `lam`.
(iii) `pro_rata_efficient`: full pro rata (`lam = 1`) gives `α = 1` and the efficient surplus
      `θ²/(2κ)` (452 `efficient`); every `lam < 1` loses
      `θ²(1−α)²/(2κ) > 0` per household (`loss_formula`).
(iv) `equal_split_example`: `θ = κ = 1`, `n = 2`: equal split yields surplus 3/8 per household
     against 1/2 under pro rata.
With 432/450 (equal split can raise log welfare of a given payout) this is the core trade-off:
pro rata maximises what is produced; equalising maximises welfare of a fixed amount. Neither
dominates; the choice is normative and depends on measured incentive responses.

Not proved: risk-averse responses here (see 454, where the ranking can flip), or the
infinite-horizon welfare combining both effects. -/
noncomputable section

namespace RuleProductivity
open ConvexContribution

def surplus (θ κ α : ℝ) : ℝ := θ * (θ * α / κ) - κ * (θ * α / κ) ^ 2 / 2

theorem surplus_at_best {θ κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    surplus θ κ α = θ ^ 2 * α * (2 - α) / (2 * κ) := by
  unfold surplus; field_simp

theorem surplus_strictMono {θ κ : ℝ} (hθ : θ ≠ 0) (hκ : 0 < κ) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 1) : surplus θ κ a < surplus θ κ b := by
  rw [surplus_at_best hκ, surplus_at_best hκ, div_lt_div_iff_of_pos_right (by positivity)]
  have hθ2 : 0 < θ ^ 2 := by positivity
  have : a * (2 - a) < b * (2 - b) := by nlinarith
  nlinarith

theorem loss_formula {θ κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    surplus θ κ 1 - surplus θ κ α = θ ^ 2 * (1 - α) ^ 2 / (2 * κ) := by
  rw [surplus_at_best hκ, surplus_at_best hκ]; field_simp; ring

theorem pro_rata_efficient {θ κ : ℝ} (hκ : 0 < κ) (n : ℝ) :
    alpha 1 n = 1 ∧ surplus θ κ (alpha 1 n) = θ ^ 2 / (2 * κ) := by
  have : alpha 1 n = 1 := by unfold alpha; ring
  refine ⟨this, ?_⟩
  rw [this, surplus_at_best hκ]; ring

theorem equal_split_example :
    surplus 1 1 (alpha 0 2) = 3 / 8 ∧ surplus 1 1 (alpha 1 2) = 1 / 2 := by
  constructor <;> norm_num [surplus, alpha]

end RuleProductivity

#print axioms RuleProductivity.surplus_at_best
#print axioms RuleProductivity.surplus_strictMono
#print axioms RuleProductivity.loss_formula
#print axioms RuleProductivity.pro_rata_efficient
#print axioms RuleProductivity.equal_split_example
