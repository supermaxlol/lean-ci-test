import LogInfinite

/-! Stage 771 (draft): shocks up to `R ≥ 2` in 708's price-impact model, by removing dominated rates (partly
closes the "746 for `R ≥ 2`" item; 762 showed the unrestricted model is ill-posed there).

With `z = (1 − κ) W`, next wealth is `ρ · g W κ`, `g = z (2 − z)`, and the reward is `log κ`.
(i)   `dominated`: if `(1 − κ) W > 1` (only possible when `W > 1`), the rate `κ' = 1 − 1/W` is admissible, gives a
      strictly larger reward `log κ' > log κ`, and the largest possible next wealth `g W κ' = 1 ≥ g W κ`. So every
      rate with `z > 1` is dominated, at every wealth and for every shock.
(ii)  `undominated_nonempty`: at every `W > 0` the undominated rates `{κ ∈ (0,1) : (1 − κ) W ≤ 1}` contain the
      interval `(max 0 (1 − 1/W), 1)`.
(iii) `invariant`: on undominated rates, for ANY `R ≥ 1`, wealth in `(0, R]` and shock `0 < ρ ≤ R` give next wealth
      in `(0, R]`; `g > 0`, so the log reward of next wealth is finite (762's breakdown cannot happen).
(iv)  `factor_bounds`: on undominated rates `log(2 − (1 − κ) W) ∈ [0, log 2]` for every `R`. These are the bounds
      746 uses at `R ≤ 1` (stage 766 needed `log(2 − R)` as the lower end, which fails at `R ≥ 2`).
So for `R ≥ 2` the economically relevant problem (undominated rates) has the invariant range and the two log facts
that drive 746. Not claimed: the 746 optimality theorem itself for `R ≥ 2`. It needs 739 with a STATE-DEPENDENT
action set `κ ≥ 1 − 1/W` (the restricted set is not of 739's fixed-interval form), and the dominance step needs
the value to be nondecreasing in wealth. Both are OPEN.
Status: draft. -/
noncomputable section
open Set

namespace UndominatedRates
open LogInfinite (g)

/-- (i) Rates with `(1 − κ) W > 1` are dominated by `1 − 1/W`. -/
theorem dominated {W κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : 1 < (1 - κ) * W) :
    1 < W ∧ 1 - 1 / W ∈ Ioo (0 : ℝ) 1 ∧ κ < 1 - 1 / W ∧
      Real.log κ < Real.log (1 - 1 / W) ∧ g W (1 - 1 / W) = 1 ∧ g W κ ≤ g W (1 - 1 / W) := by
  have hW1 : 1 < W := by nlinarith [hκ.1, hκ.2]
  have hW0 : 0 < W := by linarith
  have hinv : 0 < 1 / W := one_div_pos.2 hW0
  have hinv1 : 1 / W < 1 := (div_lt_one hW0).2 hW1
  have hz' : (1 - (1 - 1 / W)) * W = 1 := by field_simp; ring
  have hlt : κ < 1 - 1 / W := by
    by_contra h
    push Not at h
    have : (1 - κ) * W ≤ (1 - (1 - 1 / W)) * W := mul_le_mul_of_nonneg_right (by linarith) hW0.le
    linarith
  have hg1 : g W (1 - 1 / W) = 1 := by unfold g; rw [hz']; norm_num
  refine ⟨hW1, ⟨by linarith, by linarith⟩, hlt, Real.log_lt_log hκ.1 hlt, hg1, ?_⟩
  rw [hg1]
  unfold g
  nlinarith [sq_nonneg ((1 - κ) * W - 1)]

/-- (ii) The undominated set is nonempty: it contains `(max 0 (1 − 1/W), 1)`. -/
theorem undominated_nonempty {W κ : ℝ} (hW : 0 < W) (hκ : κ ∈ Ioo (max 0 (1 - 1 / W)) 1) :
    κ ∈ Ioo (0 : ℝ) 1 ∧ (1 - κ) * W ≤ 1 := by
  have h0 : 0 < κ := lt_of_le_of_lt (le_max_left _ _) hκ.1
  have h1 : 1 - 1 / W < κ := lt_of_le_of_lt (le_max_right _ _) hκ.1
  refine ⟨⟨h0, hκ.2⟩, ?_⟩
  have : (1 - κ) * W ≤ (1 / W) * W := mul_le_mul_of_nonneg_right (by linarith) hW.le
  rwa [one_div_mul_cancel hW.ne'] at this

/-- (iii) On undominated rates the range `(0, R]` is invariant for every `R ≥ 1`. -/
theorem invariant {R W κ ρ : ℝ} (_hR : 1 ≤ R) (hW : W ∈ Ioc (0 : ℝ) R) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hz : (1 - κ) * W ≤ 1) (hρ : ρ ∈ Ioc (0 : ℝ) R) :
    0 < g W κ ∧ ρ * g W κ ∈ Ioc (0 : ℝ) R := by
  have hz0 : 0 < (1 - κ) * W := mul_pos (by linarith [hκ.2]) hW.1
  have hg0 : 0 < g W κ := by unfold g; exact mul_pos hz0 (by linarith)
  have hg1 : g W κ ≤ 1 := by unfold g; nlinarith [sq_nonneg ((1 - κ) * W - 1)]
  refine ⟨hg0, mul_pos hρ.1 hg0, ?_⟩
  calc ρ * g W κ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hg1 hρ.1.le
    _ = ρ := mul_one ρ
    _ ≤ R := hρ.2

/-- (iv) The log factor lies in `[0, log 2]` on undominated rates. -/
theorem factor_bounds {W κ : ℝ} (hW : 0 < W) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hz : (1 - κ) * W ≤ 1) :
    0 ≤ Real.log (2 - (1 - κ) * W) ∧ Real.log (2 - (1 - κ) * W) ≤ Real.log 2 := by
  have hz0 : 0 < (1 - κ) * W := mul_pos (by linarith [hκ.2]) hW
  exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by linarith)⟩

end UndominatedRates

end

#print axioms UndominatedRates.dominated
#print axioms UndominatedRates.undominated_nonempty
#print axioms UndominatedRates.invariant
#print axioms UndominatedRates.factor_bounds
