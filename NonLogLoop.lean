import EISBox

/-! Stage 696 (draft): non-log households inside the loop, as a within-period fixed point (open item).

With log utility the savings rate is `β/(1+β)`, the same at every price, so the loop's step is explicit. With
CRRA/Epstein–Zin felicity `c^ρ/ρ` (`ρ < 1`, `ρ ≠ 0`) the one-period-ahead savings rate is
  `sr ρ γ m = kap γ ρ m / (1 + kap γ ρ m)`,
(1 − the consumption share `1/(1+kap)` of 676), where `m` is the best certainty-equivalent return per unit saved.
That return depends on prices, and prices depend on how much is saved. So aggregate saving must solve
  `S = Σ_h sr ρ (γ h) (m S) · W h`.
The model here is reduced form: `m` is any function of aggregate saving that is continuous and positive on
`[0, ΣW]`. This is the loop's price map composed with 693's best portfolio.

(i)   `loop_exists`: a fixed point `S ∈ [0, ΣW]` exists (intermediate value theorem; 0 < sr < 1).
(ii)  `loop_unique`: if `0 < ρ < 1` (elasticity of intertemporal substitution above 1) and the return `m` does
      not rise with aggregate saving, the fixed point is unique. The savings rate then rises with `m` and so does
      not rise with `S`, while `S` itself rises strictly.
(iii) `sr_mono` / `sr_anti`: the savings rate rises with the return when `ρ > 0` and falls with it when `ρ < 0`.
      So for `ρ < 0` (EIS below 1) a falling return pushes saving UP. The fixed-point map can then be increasing,
      and uniqueness is NOT implied.

OPEN: (a) uniqueness for `ρ < 0`. No counterexample is constructed, and no general uniqueness proof is given.
(b) Wiring this into the full loop's step (507's `hinj` solve with `m` from the loop's prices). The reduced-form
continuity of `m` is assumed here, not derived from the loop's primitives.
Status: PROVED ON PAPER (reduced form), Lean draft not yet compiled. -/
noncomputable section
open Finset Set

namespace NonLogLoop
open EISBox

variable {H : Type*} [Fintype H]

/-- The savings rate at return `m`. -/
def sr (ρ γ m : ℝ) : ℝ := kap γ ρ m / (1 + kap γ ρ m)

/-- Aggregate saving when the return is `m S`. -/
def agg (ρ : ℝ) (γ W : H → ℝ) (m : ℝ → ℝ) (S : ℝ) : ℝ := ∑ h, sr ρ (γ h) (m S) * W h

lemma sr_bounds {ρ γ m : ℝ} (hγ : 0 < γ) (hm : 0 < m) : 0 < sr ρ γ m ∧ sr ρ γ m < 1 := by
  have hk := kap_pos (ρ := ρ) hγ hm
  unfold sr
  exact ⟨div_pos hk (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma sr_eq {ρ γ m : ℝ} (hγ : 0 < γ) (hm : 0 < m) : sr ρ γ m = 1 - 1 / (1 + kap γ ρ m) := by
  have hk := kap_pos (ρ := ρ) hγ hm
  unfold sr; field_simp; ring

lemma kap_cont {ρ γ : ℝ} (hγ : 0 < γ) {m : ℝ → ℝ} {s : Set ℝ} (hm : ContinuousOn m s)
    (hpos : ∀ x ∈ s, 0 < m x) : ContinuousOn (fun x => kap γ ρ (m x)) s := by
  unfold kap
  have h1 : ContinuousOn (fun x => γ * m x ^ ρ) s :=
    continuousOn_const.mul (hm.rpow_const fun x hx => Or.inl (hpos x hx).ne')
  exact h1.rpow_const fun x hx => Or.inl (mul_pos hγ (Real.rpow_pos_of_pos (hpos x hx) _)).ne'

/-- (i) A within-period fixed point exists. -/
theorem loop_exists {ρ : ℝ} {γ W : H → ℝ} {m : ℝ → ℝ} (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    (hm : ContinuousOn m (Icc 0 (∑ h, W h))) (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x) :
    ∃ S ∈ Icc 0 (∑ h, W h), agg ρ γ W m S = S := by
  set Wt := ∑ h, W h
  have hWt : 0 ≤ Wt := sum_nonneg fun h _ => hW h
  have hc : ContinuousOn (fun S => agg ρ γ W m S - S) (Icc 0 Wt) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    unfold agg
    refine continuousOn_finset_sum _ fun h _ => ContinuousOn.mul ?_ continuousOn_const
    unfold sr
    have hk := kap_cont (ρ := ρ) (hγ h) hm hpos
    exact hk.div (continuousOn_const.add hk) fun x hx =>
      (by linarith [kap_pos (ρ := ρ) (hγ h) (hpos x hx)] : (1 : ℝ) + _ ≠ 0)
  have h0 : 0 ≤ agg ρ γ W m 0 - 0 := by
    rw [sub_zero]; unfold agg
    exact sum_nonneg fun h _ =>
      mul_nonneg (sr_bounds (hγ h) (hpos 0 ⟨le_rfl, hWt⟩)).1.le (hW h)
  have h1 : agg ρ γ W m Wt - Wt ≤ 0 := by
    rw [sub_nonpos]; unfold agg
    exact sum_le_sum fun h _ => by
      have := (sr_bounds (ρ := ρ) (hγ h) (hpos Wt ⟨hWt, le_rfl⟩)).2
      nlinarith [hW h]
  obtain ⟨S, hS, hfS⟩ := intermediate_value_Icc' hWt hc ⟨h1, h0⟩
  exact ⟨S, hS, by linarith [hfS]⟩

/-- (iii) With `0 < ρ < 1` the savings rate rises with the return. -/
lemma sr_mono {ρ γ m1 m2 : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 < γ) (hm1 : 0 < m1)
    (h12 : m1 ≤ m2) : sr ρ γ m1 ≤ sr ρ γ m2 := by
  have hm2 : 0 < m2 := lt_of_lt_of_le hm1 h12
  have hk : kap γ ρ m1 ≤ kap γ ρ m2 := by
    unfold kap
    refine Real.rpow_le_rpow (mul_pos hγ (Real.rpow_pos_of_pos hm1 _)).le ?_
      (one_div_pos.2 (by linarith)).le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm1.le h12 hρ0.le) hγ.le
  rw [sr_eq hγ hm1, sr_eq hγ hm2]
  have hk1 := kap_pos (ρ := ρ) hγ hm1
  have : 1 / (1 + kap γ ρ m2) ≤ 1 / (1 + kap γ ρ m1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- (iii) With `ρ < 0` the savings rate falls with the return. -/
lemma sr_anti {ρ γ m1 m2 : ℝ} (hρ0 : ρ < 0) (hγ : 0 < γ) (hm1 : 0 < m1)
    (h12 : m1 ≤ m2) : sr ρ γ m2 ≤ sr ρ γ m1 := by
  have hm2 : 0 < m2 := lt_of_lt_of_le hm1 h12
  have hk : kap γ ρ m2 ≤ kap γ ρ m1 := by
    unfold kap
    refine Real.rpow_le_rpow (mul_pos hγ (Real.rpow_pos_of_pos hm2 _)).le ?_
      (one_div_pos.2 (by linarith)).le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm1 h12 hρ0.le) hγ.le
  rw [sr_eq hγ hm1, sr_eq hγ hm2]
  have hk2 := kap_pos (ρ := ρ) hγ hm2
  have : 1 / (1 + kap γ ρ m1) ≤ 1 / (1 + kap γ ρ m2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- (ii) Uniqueness when the EIS exceeds one and the return does not rise with saving. -/
theorem loop_unique {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {γ W : H → ℝ} {m : ℝ → ℝ}
    (hγ : ∀ h, 0 < γ h) (hW : ∀ h, 0 ≤ W h)
    (hpos : ∀ x ∈ Icc 0 (∑ h, W h), 0 < m x)
    (hanti : ∀ x ∈ Icc 0 (∑ h, W h), ∀ y ∈ Icc 0 (∑ h, W h), x ≤ y → m y ≤ m x)
    {S1 S2 : ℝ} (h1 : S1 ∈ Icc 0 (∑ h, W h)) (h2 : S2 ∈ Icc 0 (∑ h, W h))
    (hf1 : agg ρ γ W m S1 = S1) (hf2 : agg ρ γ W m S2 = S2) : S1 = S2 := by
  have key : ∀ {x y}, x ∈ Icc 0 (∑ h, W h) → y ∈ Icc 0 (∑ h, W h) → x ≤ y →
      agg ρ γ W m y ≤ agg ρ γ W m x := fun hx hy hxy =>
    sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
      (sr_mono hρ0 hρ1 (hγ h) (hpos _ hy) (hanti _ hx _ hy hxy)) (hW h)
  rcases le_total S1 S2 with h | h
  · have := key h1 h2 h; linarith
  · have := key h2 h1 h; linarith

end NonLogLoop

end

#print axioms NonLogLoop.loop_exists
#print axioms NonLogLoop.loop_unique
