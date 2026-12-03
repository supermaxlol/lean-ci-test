import HoldingsFeedback

/-! Stage 467 (draft): risk aversion in the holdings-feedback dynamic.

Stage 462's pure pro-rata dynamic (`lam = 0`) with mean-variance contributors (stage 454): a
household with share `x_i` keeps fraction `x_i` of its contribution's risky output, so it
contributes `θx_i/(κ + v x_i²)` (`v ≥ 0` the risk penalty) and its holdings grow by that.

(i) `rstep_eq`: `u_i' = u_i(1 + θ/(N(κ + v x_i²)))`, `N = Σu`.
(ii) `ratio_step`: if `u_i ≤ u_j`, the ratio `u_j/u_i` never rises in one step.
(iii) `ratio_eq_of_v_zero`: with `v = 0` the ratio is exactly preserved (as in 462).
(iv) `order_step`: when `v ≤ κ`, the larger holder stays (weakly) larger.
(v) `ratio_antitone`: when `v ≤ κ`, along the whole dynamic the larger-to-smaller holdings
    ratio never rises.

So risk aversion is an equalising force even under pure pro-rata payout: larger holders bear
more risk per unit of contribution and contribute relatively less. Risk neutrality freezes
holdings ratios.

Not proved: strict decrease and the limit of the ratio; `v > κ`; risk aversion combined with
`lam > 0`. -/
noncomputable section
open scoped BigOperators

namespace RiskAverseFeedback
open HoldingsFeedback

variable {H : Type*} [Fintype H]

def rcontrib (θ κ v : ℝ) (u : H → ℝ) (i : H) : ℝ := θ * x u i / (κ + v * x u i ^ 2)

def rstep (θ κ v : ℝ) (u : H → ℝ) : H → ℝ := fun i => u i + rcontrib θ κ v u i

variable {θ κ v : ℝ}

theorem rstep_eq (u : H → ℝ) (i : H) :
    rstep θ κ v u i = u i * (1 + θ / ((∑ j, u j) * (κ + v * x u i ^ 2))) := by
  unfold rstep rcontrib
  generalize κ + v * x u i ^ 2 = d
  unfold x; ring

theorem x_nonneg {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) : 0 ≤ x u i := by
  unfold x; exact div_nonneg (hpos i).le (Finset.sum_nonneg fun k _ => (hpos k).le)

theorem x_le_one {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) : x u i ≤ 1 := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  unfold x
  exact (div_le_one hN).2 (Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ i))

theorem rstep_pos {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (k : H) : 0 < rstep θ κ v u k := by
  have hx := x_nonneg hpos k
  have hd : 0 < κ + v * x u k ^ 2 := by positivity
  unfold rstep rcontrib
  have : 0 ≤ θ * x u k / (κ + v * x u k ^ 2) := div_nonneg (mul_nonneg hθ hx) hd.le
  linarith [hpos k]

theorem ratio_step {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    {i j : H} (hij : u i ≤ u j) :
    rstep θ κ v u j * u i ≤ rstep θ κ v u i * u j := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  rw [rstep_eq, rstep_eq]
  have hxi := x_nonneg hpos i
  have hxij : x u i ≤ x u j := by unfold x; exact div_le_div_of_nonneg_right hij hN.le
  have hsq : x u i ^ 2 ≤ x u j ^ 2 := pow_le_pow_left₀ hxi hxij 2
  have hdi : 0 < (∑ k, u k) * (κ + v * x u i ^ 2) := by positivity
  have hdle : (∑ k, u k) * (κ + v * x u i ^ 2) ≤ (∑ k, u k) * (κ + v * x u j ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hN.le
  have ha : θ / ((∑ k, u k) * (κ + v * x u j ^ 2)) ≤ θ / ((∑ k, u k) * (κ + v * x u i ^ 2)) :=
    div_le_div_of_nonneg_left hθ hdi hdle
  have := mul_le_mul_of_nonneg_left ha (mul_nonneg (hpos i).le (hpos j).le)
  nlinarith

theorem ratio_eq_of_v_zero (u : H → ℝ) (hv0 : v = 0) (i j : H) :
    rstep θ κ v u j * u i = rstep θ κ v u i * u j := by
  rw [rstep_eq, rstep_eq, hv0]; ring

theorem order_step {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hvk : v ≤ κ) {i j : H} (hij : u i ≤ u j) : rstep θ κ v u i ≤ rstep θ κ v u j := by
  have hN : 0 < ∑ k, u k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hxi := x_nonneg hpos i
  have hxj := x_nonneg hpos j
  have hxi1 := x_le_one hpos i
  have hxj1 := x_le_one hpos j
  have hxij : x u i ≤ x u j := by unfold x; exact div_le_div_of_nonneg_right hij hN.le
  have hprod : x u i * x u j ≤ 1 := by nlinarith [mul_le_mul hxi1 hxj1 hxj zero_le_one]
  have hvx : v * (x u i * x u j) ≤ v := mul_le_of_le_one_right hv hprod
  have h1 : 0 ≤ (x u j - x u i) * (κ - v * (x u i * x u j)) :=
    mul_nonneg (by linarith) (by linarith)
  have hdi : 0 < κ + v * x u i ^ 2 := by positivity
  have hdj : 0 < κ + v * x u j ^ 2 := by positivity
  have hc : θ * x u i / (κ + v * x u i ^ 2) ≤ θ * x u j / (κ + v * x u j ^ 2) := by
    rw [div_le_div_iff₀ hdi hdj]; nlinarith [mul_nonneg hθ h1]
  unfold rstep rcontrib
  exact add_le_add hij hc

theorem pos_iter {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (t : ℕ) : ∀ k, 0 < (rstep θ κ v)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact rstep_pos ih hθ hκ hv

theorem order_iter {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hvk : v ≤ κ) {i j : H} (hij : u i ≤ u j) (t : ℕ) :
    (rstep θ κ v)^[t] u i ≤ (rstep θ κ v)^[t] u j := by
  induction t with
  | zero => exact hij
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact order_step (pos_iter hpos hθ hκ hv t) hθ hκ hv hvk ih

theorem ratio_antitone {u : H → ℝ} (hpos : ∀ k, 0 < u k) (hθ : 0 ≤ θ) (hκ : 0 < κ)
    (hv : 0 ≤ v) (hvk : v ≤ κ) {i j : H} (hij : u i ≤ u j) (t : ℕ) :
    (rstep θ κ v)^[t + 1] u j / (rstep θ κ v)^[t + 1] u i
      ≤ (rstep θ κ v)^[t] u j / (rstep θ κ v)^[t] u i := by
  have hp := pos_iter hpos hθ hκ hv t
  have hp1 := pos_iter hpos hθ hκ hv (t + 1)
  rw [div_le_div_iff₀ (hp1 i) (hp i)]
  have := ratio_step hp hθ hκ hv (order_iter hpos hθ hκ hv hvk hij t)
  rw [Function.iterate_succ_apply']
  linarith

end RiskAverseFeedback

#print axioms RiskAverseFeedback.rstep_eq
#print axioms RiskAverseFeedback.x_le_one
#print axioms RiskAverseFeedback.rstep_pos
#print axioms RiskAverseFeedback.ratio_step
#print axioms RiskAverseFeedback.ratio_eq_of_v_zero
#print axioms RiskAverseFeedback.order_step
#print axioms RiskAverseFeedback.pos_iter
#print axioms RiskAverseFeedback.order_iter
#print axioms RiskAverseFeedback.ratio_antitone
