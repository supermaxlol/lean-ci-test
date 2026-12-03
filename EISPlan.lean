import Mathlib

/-! Stage 669 (draft): consumption and saving with ANY elasticity of intertemporal substitution (517's limit
"the elasticity of substitution between consumption now and wealth later is one").

Stage 517 valued consumption now and wealth later by `log c + γ log CE`. Here the felicity is the power function
`U ρ c = c^ρ / ρ`, `ρ = 1 − 1/ψ`, for any elasticity `ψ > 0`, `ψ ≠ 1` (so `ρ < 1`, `ρ ≠ 0`); the log case is the limit
`ρ → 0`, already stage 517. Wealth later is the certainty equivalent `M z` of the portfolio `z ≥ 0`, any `M` that is
homogeneous of degree one (CRRA of any risk aversion, 516/660; risk neutral, 659; mixed, 661/668).

Let `m > 0` be the best certainty equivalent per unit spent at prices `q` (`M z ≤ m · q·z`, attained by `z*` with
`q·z* = 1`, `M z* = m`; its existence is 660 `opt_exists` / 668).

(i)   `tangent`, `tangent_strict`: `U ρ c ≤ U ρ a + a^(ρ−1)(c − a)`, strictly if `c ≠ a` (Bernoulli for `0 < ρ < 1`,
      `exp ≥ 1 + ·` and `log ≤ · − 1` for `ρ < 0`).
(ii)  `plan_optimal`: if `c₀ ∈ (0, y)` satisfies the first-order condition
      `c₀^(ρ−1) = γ m (m (y − c₀))^(ρ−1)`, then consuming `c₀` and holding `(y − c₀) z*` is the best affordable plan:
      every affordable plan `(c, z)` with `c > 0`, `M z > 0` has value at most `U c₀ + γ U (m (y − c₀))`
      (separation: by homogeneity only `m` matters for the portfolio).
(iii) `consumption_unique`: an equally good affordable plan has the same consumption `c₀` and certainty equivalent.
(iv)  `foc_solution`: `c₀ = y / (1 + (γ m^ρ)^ψ)`, `ψ = 1/(1 − ρ)`, solves the first-order condition, `0 < c₀ < y`.
(v)   `attained`: the plan `(c₀, (y − c₀) z*)` is affordable and reaches the bound.

So every household's plan exists, is explicit and its consumption is unique, for every elasticity and every
homogeneous certainty equivalent. Unlike the log case the saving rate depends on prices through `m`; existence of the
market step with price-dependent budgets is NOT claimed here (OPEN).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace EISPlan

/-- Power felicity, `ρ = 1 − 1/ψ`. -/
def U (ρ c : ℝ) : ℝ := c ^ ρ / ρ

lemma tan_strict {ρ : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    x ^ ρ / ρ < 1 / ρ + (x - 1) := by
  rcases lt_or_gt_of_ne hρ0 with hneg | hpos
  · have hl : Real.log x ≠ 0 := fun h => hx1 (Real.eq_one_of_pos_of_log_eq_zero hx h)
    have h1 : Real.log x * ρ + 1 < x ^ ρ := by
      rw [Real.rpow_def_of_pos hx]
      exact Real.add_one_lt_exp (mul_ne_zero hl hρ0)
    have h2 := Real.log_le_sub_one_of_pos hx
    have h3 : 1 + ρ * (x - 1) < x ^ ρ := by nlinarith
    rw [div_lt_iff_of_neg hneg]
    have : (1 / ρ + (x - 1)) * ρ = 1 + ρ * (x - 1) := by field_simp; ring
    rw [this]; exact h3
  · have h1 := Real.rpow_one_add_lt_one_add_mul_self (show (-1 : ℝ) ≤ x - 1 by linarith)
      (sub_ne_zero.2 hx1) hpos hρ1
    rw [show 1 + (x - 1) = x by ring] at h1
    rw [div_lt_iff₀ hpos]
    have : (1 / ρ + (x - 1)) * ρ = 1 + ρ * (x - 1) := by field_simp; ring
    rw [this]; exact h1

lemma tan_le {ρ : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) {x : ℝ} (hx : 0 < x) :
    x ^ ρ / ρ ≤ 1 / ρ + (x - 1) := by
  by_cases hx1 : x = 1
  · subst hx1; simp [Real.one_rpow]
  · exact (tan_strict hρ1 hρ0 hx hx1).le

lemma rescale {ρ a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    U ρ c = a ^ ρ * ((c / a) ^ ρ / ρ) ∧ U ρ a + a ^ (ρ - 1) * (c - a) = a ^ ρ * (1 / ρ + (c / a - 1)) := by
  have hx : 0 < c / a := div_pos hc ha
  have hcx : a * (c / a) = c := by field_simp
  constructor
  · unfold U
    rw [← hcx, Real.mul_rpow ha.le hx.le, hcx]
    ring
  · unfold U
    rw [Real.rpow_sub_one ha.ne']
    field_simp
    ring

/-- (i) Tangent line. -/
theorem tangent {ρ : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    U ρ c ≤ U ρ a + a ^ (ρ - 1) * (c - a) := by
  obtain ⟨e1, e2⟩ := rescale (ρ := ρ) ha hc
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (tan_le hρ1 hρ0 (div_pos hc ha)) (Real.rpow_pos_of_pos ha ρ).le

/-- (i) Strict tangent line. -/
theorem tangent_strict {ρ : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) : U ρ c < U ρ a + a ^ (ρ - 1) * (c - a) := by
  obtain ⟨e1, e2⟩ := rescale (ρ := ρ) ha hc
  rw [e1, e2]
  refine mul_lt_mul_of_pos_left (tan_strict hρ1 hρ0 (div_pos hc ha) fun h => hne ?_)
    (Real.rpow_pos_of_pos ha ρ)
  field_simp at h; linarith

/-- `U` is increasing. -/
lemma U_mono {ρ : ℝ} (hρ0 : ρ ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : U ρ a ≤ U ρ b := by
  unfold U
  rcases lt_or_gt_of_ne hρ0 with hneg | hpos
  · have h := Real.rpow_le_rpow_of_nonpos ha hab hneg.le
    rw [div_le_div_iff_of_neg hneg hneg]
    nlinarith
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ha.le hab hpos.le) hpos.le

variable {J : Type*} [Fintype J]

/-- (ii) The first-order plan is optimal. -/
theorem plan_optimal {ρ γ y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hγ : 0 < γ) (hm : 0 < m)
    {M : (J → ℝ) → ℝ} {q : J → ℝ} (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → M z ≤ m * ∑ j, q j * z j)
    {c₀ : ℝ} (hc0 : 0 < c₀) (hc0y : c₀ < y) (hfoc : c₀ ^ (ρ - 1) = γ * m * (m * (y - c₀)) ^ (ρ - 1))
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y) (hMz : 0 < M z) :
    U ρ c + γ * U ρ (M z) ≤ U ρ c₀ + γ * U ρ (m * (y - c₀)) := by
  have hb := hbound z hz
  have hs : 0 < ∑ j, q j * z j := by
    by_contra h; push_neg at h; nlinarith
  have hcy : 0 < y - c := by linarith
  have h1 : U ρ (M z) ≤ U ρ (m * (y - c)) := U_mono hρ0 hMz (by nlinarith)
  have t1 := tangent hρ1 hρ0 hc0 hc
  have t2 := tangent hρ1 hρ0 (mul_pos hm (sub_pos.2 hc0y)) (mul_pos hm hcy)
  have key : c₀ ^ (ρ - 1) * (c - c₀) +
      γ * ((m * (y - c₀)) ^ (ρ - 1) * (m * (y - c) - m * (y - c₀))) = 0 := by
    rw [hfoc]; ring
  have t2' := mul_le_mul_of_nonneg_left t2 hγ.le
  have h1' := mul_le_mul_of_nonneg_left h1 hγ.le
  linarith

/-- (iii) Consumption is unique among optimal plans. -/
theorem consumption_unique {ρ γ y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hγ : 0 < γ) (hm : 0 < m)
    {M : (J → ℝ) → ℝ} {q : J → ℝ} (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → M z ≤ m * ∑ j, q j * z j)
    {c₀ : ℝ} (hc0 : 0 < c₀) (hc0y : c₀ < y) (hfoc : c₀ ^ (ρ - 1) = γ * m * (m * (y - c₀)) ^ (ρ - 1))
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y) (hMz : 0 < M z)
    (heq : U ρ c + γ * U ρ (M z) = U ρ c₀ + γ * U ρ (m * (y - c₀))) : c = c₀ := by
  by_contra hne
  have hb := hbound z hz
  have hs : 0 < ∑ j, q j * z j := by
    by_contra h; push_neg at h; nlinarith
  have hcy : 0 < y - c := by linarith
  have h1 : U ρ (M z) ≤ U ρ (m * (y - c)) := U_mono hρ0 hMz (by nlinarith)
  have t1 := tangent_strict hρ1 hρ0 hc0 hc hne
  have t2 := tangent hρ1 hρ0 (mul_pos hm (sub_pos.2 hc0y)) (mul_pos hm hcy)
  have key : c₀ ^ (ρ - 1) * (c - c₀) +
      γ * ((m * (y - c₀)) ^ (ρ - 1) * (m * (y - c) - m * (y - c₀))) = 0 := by
    rw [hfoc]; ring
  have t2' := mul_le_mul_of_nonneg_left t2 hγ.le
  have h1' := mul_le_mul_of_nonneg_left h1 hγ.le
  linarith

/-- (iv) The explicit solution of the first-order condition. -/
theorem foc_solution {ρ γ y m : ℝ} (hρ1 : ρ < 1) (hγ : 0 < γ) (hy : 0 < y) (hm : 0 < m) :
    let k := (γ * m ^ ρ) ^ (1 / (1 - ρ))
    let c₀ := y / (1 + k)
    0 < c₀ ∧ c₀ < y ∧ c₀ ^ (ρ - 1) = γ * m * (m * (y - c₀)) ^ (ρ - 1) := by
  intro k c₀
  have hA : 0 < γ * m ^ ρ := mul_pos hγ (Real.rpow_pos_of_pos hm ρ)
  have hk : 0 < k := Real.rpow_pos_of_pos hA _
  have hc0 : 0 < c₀ := div_pos hy (by linarith)
  have hc0y : c₀ < y := by
    show y / (1 + k) < y
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hyc : y - c₀ = k * c₀ := by
    show y - y / (1 + k) = k * (y / (1 + k))
    field_simp; ring
  have hkpow : k ^ (ρ - 1) = (γ * m ^ ρ)⁻¹ := by
    show ((γ * m ^ ρ) ^ (1 / (1 - ρ))) ^ (ρ - 1) = _
    rw [← Real.rpow_mul hA.le, show 1 / (1 - ρ) * (ρ - 1) = -1 by
      field_simp [show (1 : ℝ) - ρ ≠ 0 by linarith]; ring, Real.rpow_neg_one]
  refine ⟨hc0, hc0y, ?_⟩
  rw [hyc, Real.mul_rpow hm.le (mul_pos hk hc0).le, Real.mul_rpow hk.le hc0.le, hkpow,
    Real.rpow_sub_one hm.ne']
  have hmr : 0 < m ^ ρ := Real.rpow_pos_of_pos hm ρ
  field_simp

/-- (v) The plan `(c₀, (y − c₀) z*)` is affordable and reaches the bound. -/
theorem attained {ρ γ y m : ℝ} {M : (J → ℝ) → ℝ} {q : J → ℝ}
    (hhom : ∀ (z : J → ℝ) (t : ℝ), (∀ j, 0 ≤ z j) → 0 < t → M (t • z) = t * M z)
    {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1) (hMs : M zs = m)
    {c₀ : ℝ} (hc0y : c₀ < y) :
    c₀ + ∑ j, q j * ((y - c₀) • zs) j = y ∧
      U ρ c₀ + γ * U ρ (M ((y - c₀) • zs)) = U ρ c₀ + γ * U ρ (m * (y - c₀)) := by
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j, q j * ((y - c₀) * zs j) = (y - c₀) * ∑ j, q j * zs j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, hq]
    ring
  · rw [hhom zs (y - c₀) hzs (sub_pos.2 hc0y), hMs, mul_comm (y - c₀) m]

end EISPlan

end

#print axioms EISPlan.plan_optimal
#print axioms EISPlan.consumption_unique
#print axioms EISPlan.foc_solution
