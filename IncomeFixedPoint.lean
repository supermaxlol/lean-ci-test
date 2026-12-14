import ChosenContributions

/-! Stage 827 : chosen contributions when members have other income later.

819 assumes no income on the second date besides the fund, so the chosen contribution does not depend on the fund's
return. Here household `h` also receives `y_h > 0` on the second date: utility `log (w_h − τ) + δ_h log (y_h + R τ)`.

(i)   `optimal_y`: the best contribution at return `R > 0` is
      `τ_h(R) = max 0 ((δ_h w_h R − y_h) / (R (1 + δ_h)))`; it is at least as good as every `τ ∈ [0, w_h)`
      (the corner `0` when `δ_h w_h R ≤ y_h`).
(ii)  `tau_mono`: `τ_h(R)` rises with `R`.
(iii) `fixed_point`: with expected net productive inflow `n ≥ 0` and some member contributing at `R = 1`
      (`S(1) > 0`), there is a return `R* ∈ [1, 1 + n / S(1)]` with `(R* − 1) S(R*) = n`. That is, `R* = 1 + n / S(R*)`:
      the return members expect, given which they choose `τ_h(R*)`, is the return the fund pays under fair shares
      (802). This is a rational-expectations equilibrium of the contribution stage.

Not claimed: uniqueness of `R*`; dynamics of how `R` is learned. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace IncomeFixedPoint

/-- Utility with second-date income `y`. -/
def U (δ w y R τ : ℝ) : ℝ := Real.log (w - τ) + δ * Real.log (y + R * τ)

/-- The chosen contribution. -/
def ts (δ w y R : ℝ) : ℝ := max 0 ((δ * w * R - y) / (R * (1 + δ)))

private theorem bound {δ w y R τ t : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hy : 0 < y) (hτ0 : 0 ≤ τ) (hτw : τ < w)
    (ht0 : 0 ≤ t) (htw : t < w) :
    U δ w y R τ - U δ w y R t ≤ (τ - t) * (δ * R / (y + R * t) - 1 / (w - t)) := by
  have hA : 0 < w - t := by linarith
  have hB : 0 < y + R * t := by nlinarith
  have hA' : 0 < w - τ := by linarith
  have hB' : 0 < y + R * τ := by nlinarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hA' hA)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hB' hB)
  rw [Real.log_div hA'.ne' hA.ne'] at h1
  rw [Real.log_div hB'.ne' hB.ne'] at h2
  unfold U
  have e1 : (w - τ) / (w - t) - 1 = (t - τ) / (w - t) := by field_simp; ring
  have e2 : (y + R * τ) / (y + R * t) - 1 = R * (τ - t) / (y + R * t) := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
  have e3 : (τ - t) * (δ * R / (y + R * t) - 1 / (w - t))
      = δ * (R * (τ - t) / (y + R * t)) + (t - τ) / (w - t) := by field_simp; ring
  rw [e3]
  linarith

theorem ts_mem {δ w y R : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hR : 0 < R) (hy : 0 < y) :
    0 ≤ ts δ w y R ∧ ts δ w y R < w := by
  refine ⟨le_max_left _ _, max_lt hw ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hR hw]

/-- (i) The chosen contribution is optimal. -/
theorem optimal_y {δ w y R τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hR : 0 < R) (hy : 0 < y) (hτ0 : 0 ≤ τ)
    (hτw : τ < w) : U δ w y R τ ≤ U δ w y R (ts δ w y R) := by
  obtain ⟨ht0, htw⟩ := ts_mem hδ hw hR hy
  have hb := bound hδ hR hy hτ0 hτw ht0 htw
  have hq : 0 < R * (1 + δ) := by positivity
  rcases le_total (δ * w * R - y) 0 with h | h
  · -- corner
    have hz : ts δ w y R = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg h hq.le)
    rw [hz] at hb ⊢
    have hbr : δ * R / (y + R * 0) - 1 / (w - 0) ≤ 0 := by
      rw [mul_zero, add_zero, sub_zero, div_sub_div _ _ hy.ne' hw.ne', div_nonpos_iff]
      right; exact ⟨by nlinarith, by positivity⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ0 hbr]
  · -- interior
    have hi : ts δ w y R = (δ * w * R - y) / (R * (1 + δ)) := max_eq_right (div_nonneg h hq.le)
    have hbr : δ * R / (y + R * ts δ w y R) - 1 / (w - ts δ w y R) = 0 := by
      rw [hi]
      have hA : w - (δ * w * R - y) / (R * (1 + δ)) = (R * w + y) / (R * (1 + δ)) := by field_simp; ring
      have hB : y + R * ((δ * w * R - y) / (R * (1 + δ))) = δ * (R * w + y) / (1 + δ) := by field_simp; ring
      have hRw : 0 < R * w + y := by nlinarith [mul_pos hR hw]
      rw [hA, hB]
      field_simp
      ring
    rw [hbr, mul_zero] at hb
    linarith

/-- (ii) The chosen contribution rises with the return. -/
theorem tau_mono {δ w y R R' : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hy : 0 < y) (hRR : R ≤ R') :
    ts δ w y R ≤ ts δ w y R' := by
  unfold ts
  apply max_le_max le_rfl
  have hR' : 0 < R' := hR.trans_le hRR
  have e : ∀ r, 0 < r → (δ * w * r - y) / (r * (1 + δ)) = δ * w / (1 + δ) - y / (1 + δ) / r := by
    intro r hr; field_simp
  rw [e R hR, e R' hR']
  have : y / (1 + δ) / R' ≤ y / (1 + δ) / R :=
    div_le_div_of_nonneg_left (by positivity) hR hRR
  linarith

variable {H : Type*} [Fintype H]

/-- Total contributions at return `R`. -/
def S (δ w y : H → ℝ) (R : ℝ) : ℝ := ∑ h, ts (δ h) (w h) (y h) R

theorem S_mono {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < y h) {R R' : ℝ} (hR : 0 < R)
    (hRR : R ≤ R') : S δ w y R ≤ S δ w y R' :=
  sum_le_sum (fun h _ => tau_mono (hδ h) hR (hy h) hRR)

theorem S_cont {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (S δ w y) (Icc a b) := by
  unfold S
  apply continuousOn_finsetSum
  intro h _
  have hg : ContinuousOn (fun R => (δ h * w h * R - y h) / (R * (1 + δ h))) (Icc a b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro R hR
    have : 0 < R := ha.trans_le hR.1
    have := hδ h
    positivity
  exact (continuous_const.max continuous_id).comp_continuousOn hg

/-- (iii) A return at which expectations are fulfilled exists. -/
theorem fixed_point {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < y h) {n : ℝ} (hn : 0 ≤ n)
    (hS1 : 0 < S δ w y 1) :
    ∃ R ∈ Icc 1 (1 + n / S δ w y 1), (R - 1) * S δ w y R = n := by
  set Rb := 1 + n / S δ w y 1
  have hRb : 1 ≤ Rb := by have := div_nonneg hn hS1.le; linarith
  have hc : ContinuousOn (fun R => (R - 1) * S δ w y R) (Icc 1 Rb) :=
    (continuousOn_id.sub continuousOn_const).mul (S_cont hδ one_pos)
  have hlo : (fun R => (R - 1) * S δ w y R) 1 ≤ n := by simp [hn]
  have hhi : n ≤ (fun R => (R - 1) * S δ w y R) Rb := by
    show n ≤ (Rb - 1) * S δ w y Rb
    have hm := S_mono (w := w) hδ hy one_pos hRb
    have e : (Rb - 1) * S δ w y 1 = n := by
      show (1 + n / S δ w y 1 - 1) * S δ w y 1 = n
      field_simp; ring
    have := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ Rb - 1)
    linarith
  obtain ⟨R, hR, hRe⟩ := intermediate_value_Icc hRb hc ⟨hlo, hhi⟩
  exact ⟨R, hR, hRe⟩

#print axioms IncomeFixedPoint.ts_mem
#print axioms IncomeFixedPoint.optimal_y
#print axioms IncomeFixedPoint.tau_mono
#print axioms IncomeFixedPoint.S_mono
#print axioms IncomeFixedPoint.S_cont
#print axioms IncomeFixedPoint.fixed_point

end IncomeFixedPoint
