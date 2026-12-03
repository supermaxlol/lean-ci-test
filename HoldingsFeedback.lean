import RiskAdjustedProductivity

/-! Stage 462 (draft): infinite horizon with feedback from holdings to contributions.

Stages 460–461 had a stationary per-period surplus. Here incentives and holdings feed back on
each other. Output from contributions is paid pro rata to HOLDINGS, so household `i` with share
`x_i = u_i / N` keeps fraction `x_i` of what its own contribution produces and contributes
`c_i = θ x_i / κ`. Contributions buy new units one for one: `u_i' = u_i + c_i`.

(i) `step_eq`, `total_step`: `u_i' = u_i (1 + θ/(κN))`, `N' = N (1 + θ/(κN))`: every holding
    grows by the same factor.
(ii) `share_step`, `iterate`: shares are EXACTLY preserved at every date, forever: the
     incentive effect (bigger owners contribute more) and the dilution effect cancel. Under
     this rule concentration neither grows nor shrinks.
(iii) `surplus_formula`: per-period surplus is `θ²/κ − (θ²/(2κ)) Σ x_i²`; it depends on the
      distribution only through the concentration index `Σ x_i²`.
(iv) `surplus_iterate`, `discounted`: so surplus is the same at every date and the
     infinite-horizon discounted total is `surplus(u₀)/(1−β)`, fixed by initial holdings.
(v) `equal_best`, `equal_attains`: `Σ x² ≥ 1/n` (Cauchy–Schwarz), so the discounted total is
    largest under equal initial holdings, and equal holdings attain the bound.

So under holdings-based payouts initial inequality is permanent and costs output in every
period. All contributions are below the efficient `θ/κ` (each `x_i < 1` when `n ≥ 2`).

Not proved: other feedback rules (e.g. payouts partly to contributions, partly to holdings),
risk aversion in this dynamic, or non-quadratic costs. -/
noncomputable section
open scoped BigOperators

namespace HoldingsFeedback

variable {H : Type*} [Fintype H]

def x (u : H → ℝ) (i : H) : ℝ := u i / ∑ j, u j
def contrib (θ κ : ℝ) (u : H → ℝ) (i : H) : ℝ := θ * x u i / κ
def step (θ κ : ℝ) (u : H → ℝ) (i : H) : ℝ := u i + contrib θ κ u i
def surplus (θ κ : ℝ) (u : H → ℝ) : ℝ :=
  ∑ i, (θ * contrib θ κ u i - κ * contrib θ κ u i ^ 2 / 2)

variable {θ κ : ℝ} {u : H → ℝ}

theorem step_eq (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (i : H) :
    step θ κ u i = u i * (1 + θ / (κ * ∑ j, u j)) := by
  unfold step contrib x; field_simp

theorem total_step (hN : 0 < ∑ j, u j) (hκ : 0 < κ) :
    ∑ i, step θ κ u i = (∑ j, u j) * (1 + θ / (κ * ∑ j, u j)) := by
  simp only [step_eq hN hκ]; rw [← Finset.sum_mul]

theorem total_pos (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hθ : 0 ≤ θ) :
    0 < ∑ i, step θ κ u i := by
  rw [total_step hN hκ]; positivity

theorem share_step (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hθ : 0 ≤ θ) :
    x (step θ κ u) = x u := by
  funext i
  have hc : 0 < 1 + θ / (κ * ∑ j, u j) := by positivity
  show step θ κ u i / ∑ j, step θ κ u j = u i / ∑ j, u j
  rw [total_step hN hκ, step_eq hN hκ]
  exact mul_div_mul_right _ _ hc.ne'

theorem iterate (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hθ : 0 ≤ θ) (t : ℕ) :
    0 < ∑ j, (step θ κ)^[t] u j ∧ x ((step θ κ)^[t] u) = x u := by
  induction t with
  | zero => exact ⟨hN, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨total_pos ih.1 hκ hθ, (share_step ih.1 hκ hθ).trans ih.2⟩

theorem shares_sum (hN : 0 < ∑ j, u j) : ∑ i, x u i = 1 := by
  unfold x; rw [← Finset.sum_div, div_self hN.ne']

theorem surplus_formula (hN : 0 < ∑ j, u j) (hκ : 0 < κ) :
    surplus θ κ u = θ ^ 2 / κ - θ ^ 2 / (2 * κ) * ∑ i, x u i ^ 2 := by
  have e : ∀ i, θ * contrib θ κ u i - κ * contrib θ κ u i ^ 2 / 2
      = θ ^ 2 / κ * x u i - θ ^ 2 / (2 * κ) * x u i ^ 2 := fun i => by
    unfold contrib; field_simp
  unfold surplus
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, shares_sum hN, mul_one]

theorem surplus_iterate (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hθ : 0 ≤ θ) (t : ℕ) :
    surplus θ κ ((step θ κ)^[t] u) = surplus θ κ u := by
  unfold surplus contrib; rw [(iterate hN hκ hθ t).2]

theorem discounted (hN : 0 < ∑ j, u j) (hκ : 0 < κ) (hθ : 0 ≤ θ) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β < 1) :
    ∑' t : ℕ, β ^ t * surplus θ κ ((step θ κ)^[t] u) = surplus θ κ u / (1 - β) := by
  simp only [surplus_iterate hN hκ hθ]
  exact RiskAdjustedProductivity.discounted_total h0 h1 _

theorem equal_best [Nonempty H] (hN : 0 < ∑ j, u j) (hκ : 0 < κ) :
    surplus θ κ u ≤ θ ^ 2 / κ - θ ^ 2 / (2 * κ) * (1 / Fintype.card H) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x u)
  rw [shares_sum hN, Finset.card_univ] at hcs
  have hS : 1 / (Fintype.card H : ℝ) ≤ ∑ i, x u i ^ 2 := by
    rw [div_le_iff₀ hn]; linarith
  rw [surplus_formula hN hκ]
  have : 0 ≤ θ ^ 2 / (2 * κ) := by positivity
  nlinarith

theorem equal_attains [Nonempty H] (hN : 0 < ∑ j, u j) (hκ : 0 < κ)
    (hxe : ∀ i, x u i = 1 / Fintype.card H) :
    surplus θ κ u = θ ^ 2 / κ - θ ^ 2 / (2 * κ) * (1 / Fintype.card H) := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  rw [surplus_formula hN hκ]
  simp only [hxe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end HoldingsFeedback

#print axioms HoldingsFeedback.step_eq
#print axioms HoldingsFeedback.total_step
#print axioms HoldingsFeedback.share_step
#print axioms HoldingsFeedback.iterate
#print axioms HoldingsFeedback.surplus_formula
#print axioms HoldingsFeedback.surplus_iterate
#print axioms HoldingsFeedback.discounted
#print axioms HoldingsFeedback.equal_best
#print axioms HoldingsFeedback.equal_attains
