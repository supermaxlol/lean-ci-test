import Mathlib

/-!
Stage 270: with strictly concave homothetic utility the ownership bundle is the unique
optimum, and a fixed claim layered on it is strictly costly.

Setting of stage 268 with the supergradient inequality strict off the diagonal
(`u a < u b + m b * (a - b)` for `a ≠ b`).

* `share_strictly_optimal` — any affordable bundle that differs from the share bundle in
  some state gives strictly lower expected utility;
* `fixed_claim_strictly_worse` — a bundle `a * Y s - b` with `b ≠ 0` (a share of output
  plus or minus a fixed amount), when output varies across two states, is strictly worse
  than the share bundle of the same cost;
* `log_strict_supergradient` — log utility satisfies the strict hypothesis.
-/

noncomputable section

open Finset BigOperators

namespace HomotheticFixedClaim

variable {S : Type*} [Fintype S]

theorem share_strictly_optimal (π Y x : S → ℝ) (u m h : ℝ → ℝ) (w : ℝ)
    (hπ : ∀ s, 0 < π s) (hY : ∀ s, 0 < Y s) (hw : 0 < w)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → u a < u b + m b * (a - b))
    (hhom : ∀ y : ℝ, 0 < y → m (w * y) = h w * m y) (hh : 0 ≤ h w)
    (hx : ∀ s, 0 < x s)
    (hbud : ∑ s, π s * m (Y s) * x s ≤ w * ∑ s, π s * m (Y s) * Y s)
    (s0 : S) (hne : x s0 ≠ w * Y s0) :
    ∑ s, π s * u (x s) < ∑ s, π s * u (w * Y s) := by
  have hstrict : ∀ s, x s ≠ w * Y s → π s * u (x s) < π s * u (w * Y s)
      + h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) := by
    intro s hs
    have h1 := hsg (x s) (w * Y s) (hx s) (mul_pos hw (hY s)) hs
    rw [hhom (Y s) (hY s)] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (hπ s)
    have e : π s * (u (w * Y s) + h w * m (Y s) * (x s - w * Y s))
        = π s * u (w * Y s) + h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) := by
      ring
    linarith
  have hweak : ∀ s, π s * u (x s) ≤ π s * u (w * Y s)
      + h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) := by
    intro s
    by_cases hs : x s = w * Y s
    · have e : h w * (π s * m (Y s) * x s - w * (π s * m (Y s) * Y s)) = 0 := by
        rw [hs]; ring
      rw [e, hs, add_zero]
    · exact (hstrict s hs).le
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) => hweak s)
    ⟨s0, Finset.mem_univ s0, hstrict s0 hne⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  have := mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.2 hbud)
  linarith

/-- **A fixed claim on top of ownership is strictly costly.** -/
theorem fixed_claim_strictly_worse (π Y : S → ℝ) (u m h : ℝ → ℝ) (w : ℝ)
    (hπ : ∀ s, 0 < π s) (hY : ∀ s, 0 < Y s) (hw : 0 < w)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → u a < u b + m b * (a - b))
    (hhom : ∀ y : ℝ, 0 < y → m (w * y) = h w * m y) (hh : 0 ≤ h w)
    (a b : ℝ) (hb : b ≠ 0) (s1 s2 : S) (hvar : Y s1 ≠ Y s2)
    (hpos : ∀ s, 0 < a * Y s - b)
    (hbud : ∑ s, π s * m (Y s) * (a * Y s - b) ≤ w * ∑ s, π s * m (Y s) * Y s) :
    ∑ s, π s * u (a * Y s - b) < ∑ s, π s * u (w * Y s) := by
  have hex : ∃ s0, a * Y s0 - b ≠ w * Y s0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon s1
    have h2 := hcon s2
    have h3 : (a - w) * (Y s1 - Y s2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with hz | hz
    · apply hb
      have haw : a = w := by linarith
      rw [haw] at h1
      linarith
    · exact hvar (by linarith)
  obtain ⟨s0, hs0⟩ := hex
  exact share_strictly_optimal π Y (fun s => a * Y s - b) u m h w hπ hY hw hsg hhom hh
    hpos hbud s0 hs0

theorem log_strict_supergradient (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log a < Real.log b + 1 / b * (a - b) := by
  have h1 : a / b ≠ 1 := fun hc => hab ((div_eq_one_iff_eq hb.ne').1 hc)
  have h2 := Real.log_lt_sub_one_of_pos (div_pos ha hb) h1
  rw [Real.log_div ha.ne' hb.ne'] at h2
  have e : 1 / b * (a - b) = a / b - 1 := by field_simp
  linarith

end HomotheticFixedClaim

end


/-!
Stage 273: at the ownership state prices every optimal bundle is a share of output.

With the strict supergradient hypothesis of stage 270: if a strictly positive bundle `x`
is optimal in the budget set of an endowment `ω` at state prices `π s * m (Y s)`, then
`x s = w * Y s` in every state, where `w` is the value of `ω` relative to the value of
output.  So at these prices the equilibrium allocation is unique and is a division of
ownership.
-/

noncomputable section

open Finset BigOperators

namespace OwnershipUnique

variable {S : Type*} [Fintype S]

/-- **Any optimal bundle at the ownership prices is a share of output.** -/
theorem optimal_is_share (π Y x ω : S → ℝ) (u m h : ℝ → ℝ) (w : ℝ)
    (hπ : ∀ s, 0 < π s) (hY : ∀ s, 0 < Y s) (hw : 0 < w)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → u a < u b + m b * (a - b))
    (hhom : ∀ y : ℝ, 0 < y → m (w * y) = h w * m y) (hh : 0 ≤ h w)
    (hx : ∀ s, 0 < x s)
    (hwdef : ∑ s, π s * m (Y s) * ω s = w * ∑ s, π s * m (Y s) * Y s)
    (hbud : ∑ s, π s * m (Y s) * x s ≤ ∑ s, π s * m (Y s) * ω s)
    (hopt : ∀ x' : S → ℝ, (∀ s, 0 < x' s) →
      ∑ s, π s * m (Y s) * x' s ≤ ∑ s, π s * m (Y s) * ω s →
      ∑ s, π s * u (x' s) ≤ ∑ s, π s * u (x s)) :
    ∀ s, x s = w * Y s := by
  intro s0
  by_contra hne
  have hb : ∑ s, π s * m (Y s) * x s ≤ w * ∑ s, π s * m (Y s) * Y s := by
    rw [← hwdef]; exact hbud
  have h1 := HomotheticFixedClaim.share_strictly_optimal π Y x u m h w hπ hY hw hsg hhom
    hh hx hb s0 hne
  have h2 := hopt (fun s => w * Y s) (fun s => mul_pos hw (hY s)) (by
    rw [hwdef, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun s _ => by ring)))
  linarith

/-- Witness for `optimal_is_share`: log utility, probabilities `1/2, 1/2`,
output `2, 4`, share `w = 1/2`, bundle and endowment `![1, 2]`. Every
hypothesis is proved for these concrete objects, then the headline is
applied. -/
theorem witness_optimal_is_share :
    (∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s) ∧ (0 : ℝ) < 1 / 2 ∧
    (∀ a b : ℝ, 0 < a → 0 < b → a ≠ b →
      Real.log a < Real.log b + 1 / b * (a - b)) ∧
    (∀ y : ℝ, 0 < y → 1 / (1 / 2 * y) = 1 / (1 / 2 : ℝ) * (1 / y)) ∧
    (0 : ℝ) ≤ 1 / (1 / 2 : ℝ) ∧
    (∀ s, 0 < (![1, 2] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
        * (![1, 2] : Fin 2 → ℝ) s
      = 1 / 2 * ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * (1 / (![2, 4] : Fin 2 → ℝ) s) * (![2, 4] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
        * (![1, 2] : Fin 2 → ℝ) s
      ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
        * (![1, 2] : Fin 2 → ℝ) s) ∧
    (∀ x' : Fin 2 → ℝ, (∀ s, 0 < x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s) * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
          * (![1, 2] : Fin 2 → ℝ) s →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * Real.log (x' s)
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * Real.log ((![1, 2] : Fin 2 → ℝ) s)) ∧
    ∀ s, (![1, 2] : Fin 2 → ℝ) s = 1 / 2 * (![2, 4] : Fin 2 → ℝ) s := by
  have hπ : ∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hY : ∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b →
      Real.log a < Real.log b + 1 / b * (a - b) :=
    fun a b ha hb hab => HomotheticFixedClaim.log_strict_supergradient a b ha hb hab
  have hhom : ∀ y : ℝ, 0 < y → 1 / (1 / 2 * y) = 1 / (1 / 2 : ℝ) * (1 / y) := by
    intro y hy; field_simp
  have hx : ∀ s, 0 < (![1, 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hwdef : ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
        * (![1, 2] : Fin 2 → ℝ) s
      = 1 / 2 * ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * (1 / (![2, 4] : Fin 2 → ℝ) s) * (![2, 4] : Fin 2 → ℝ) s := by
    norm_num [Fin.sum_univ_two]
  have hopt : ∀ x' : Fin 2 → ℝ, (∀ s, 0 < x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s) * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (1 / (![2, 4] : Fin 2 → ℝ) s)
          * (![1, 2] : Fin 2 → ℝ) s →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * Real.log (x' s)
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
          * Real.log ((![1, 2] : Fin 2 → ℝ) s) := by
    intro x' hx' hbud'
    have h1 : Real.log (x' 0) ≤ Real.log 1 + 1 / (1 : ℝ) * (x' 0 - 1) := by
      by_cases h : x' 0 = 1
      · rw [h]; norm_num
      · exact (hsg (x' 0) 1 (hx' 0) one_pos h).le
    have h2 : Real.log (x' 1) ≤ Real.log 2 + 1 / (2 : ℝ) * (x' 1 - 2) := by
      by_cases h : x' 1 = 2
      · rw [h]; norm_num
      · exact (hsg (x' 1) 2 (hx' 1) (by norm_num) h).le
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hbud' ⊢
    norm_num at hbud' h1 h2 ⊢
    linarith
  exact ⟨hπ, hY, by norm_num, hsg, hhom, by norm_num, hx, hwdef, le_rfl, hopt,
    optimal_is_share _ _ _ _ Real.log (fun y => 1 / y) (fun v => 1 / v) (1 / 2)
      hπ hY (by norm_num) hsg hhom (by norm_num) hx hwdef le_rfl hopt⟩

/-- NEGATIVE for `optimal_is_share`, dropping the named hypothesis `hsg`
(strict supergradient). Same probabilities and output, but linear felicity
`u c = c` with `m = h = 1`, bundle and endowment `![3/2, 1]`, `w = 5/12`.
Every other hypothesis holds, including optimality, but the bundle is not
the share bundle. -/
theorem optimal_is_share_NEGATIVE :
    (∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s) ∧ (0 : ℝ) < 5 / 12 ∧
    ¬ (∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → a < b + 1 * (a - b)) ∧
    (∀ y : ℝ, 0 < y → (1 : ℝ) = 1 * 1) ∧ (0 : ℝ) ≤ 1 ∧
    (∀ s, 0 < (![3 / 2, 1] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1 * (![3 / 2, 1] : Fin 2 → ℝ) s
      = 5 / 12 * ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1
        * (![2, 4] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1 * (![3 / 2, 1] : Fin 2 → ℝ) s
      ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1 * (![3 / 2, 1] : Fin 2 → ℝ) s) ∧
    (∀ x' : Fin 2 → ℝ, (∀ s, 0 < x' s) →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1 * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * 1 * (![3 / 2, 1] : Fin 2 → ℝ) s →
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * x' s
        ≤ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * (![3 / 2, 1] : Fin 2 → ℝ) s) ∧
    ¬ ∀ s, (![3 / 2, 1] : Fin 2 → ℝ) s = 5 / 12 * (![2, 4] : Fin 2 → ℝ) s := by
  refine ⟨fun s => by fin_cases s <;> norm_num,
    fun s => by fin_cases s <;> norm_num, by norm_num, ?_,
    fun y _ => by norm_num, by norm_num,
    fun s => by fin_cases s <;> norm_num,
    by norm_num [Fin.sum_univ_two], le_rfl, ?_, ?_⟩
  · intro hsg
    have h := hsg 2 1 (by norm_num) one_pos (by norm_num)
    norm_num at h
  · intro x' _ hbud'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hbud' ⊢
    linarith
  · intro hcon
    have h := hcon 0
    norm_num at h

end OwnershipUnique

end

#print axioms OwnershipUnique.optimal_is_share
#print axioms OwnershipUnique.witness_optimal_is_share
#print axioms OwnershipUnique.optimal_is_share_NEGATIVE
