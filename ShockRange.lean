import LogInfinite

/-! Stage 762 (draft): shocks with ρ > 1 in 708's price-impact model (746's open item; CLOSE_PLAN_2 T8).

746 needs `0 < ρ(s) ≤ 1` so that wealth stays in `(0,1]`. Here the shock bound is `R` with `1 < R`.

(i)   `g_le_one`, `g_pos`: `g W κ = z(2 − z) ≤ 1` always, and `> 0` when `0 < z < 2`, with `z = (1 − κ)W`.
(ii)  `range_invariant`: for `R < 2`, wealth in `(0, R]`, any `κ ∈ (0,1)` and any shock `0 < ρ ≤ R`, next wealth
      `ρ · g W κ` is again in `(0, R]`. The state space `(0, R]` is invariant.
(iii) `log_split`, `factor_bounds`: on `(0, R]` the log of next wealth splits as in 740,
      `log g = log(1 − κ) + log W + log(2 − (1 − κ)W)`, and the last factor lies in `[log(2 − R), log 2]`. These are the
      two facts 740/746 use to cancel the log-wealth terms and bound the transformed reward.
(iv)  `ill_posed` (NEGATIVE): for `R ≥ 2` the model breaks. At any wealth `W > 2` the admissible rate
      `κ = 1 − 2/W ∈ (0,1)` gives `g = 0` (next wealth zero, log reward −∞). `reach`: from `W > 1`, `κ = 1 − 1/W`
      gives `g = 1`, so a shock `ρ > 2` takes wealth above 2.

So `ρ > 1` is fine up to `R < 2` (the invariant range and the two log facts hold), and `R ≥ 2` is outside the model:
the linear price-impact law itself gives nonpositive wealth. Not claimed: the full 746 optimality theorem restated
on `(0, R]` in Lean (the 736 machinery would be re-instantiated on `(0, R]`); continuous shock distributions.
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section

namespace ShockRange
open LogInfinite

theorem g_le_one (W κ : ℝ) : g W κ ≤ 1 := by
  unfold g; nlinarith [sq_nonneg ((1 - κ) * W - 1)]

theorem g_pos {W κ : ℝ} (h0 : 0 < (1 - κ) * W) (h2 : (1 - κ) * W < 2) : 0 < g W κ := by
  unfold g; exact mul_pos h0 (by linarith)

/-- (ii) `(0, R]` is invariant for `R < 2`. -/
theorem range_invariant {R W κ ρ : ℝ} (hR : R < 2) (hW0 : 0 < W) (hWR : W ≤ R) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hρ0 : 0 < ρ) (hρR : ρ ≤ R) : 0 < ρ * g W κ ∧ ρ * g W κ ≤ R := by
  have hz0 : 0 < (1 - κ) * W := mul_pos (by linarith) hW0
  have hz2 : (1 - κ) * W < 2 := by nlinarith
  have hg := g_pos hz0 hz2
  refine ⟨mul_pos hρ0 hg, ?_⟩
  calc ρ * g W κ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (g_le_one W κ) hρ0.le
    _ = ρ := mul_one ρ
    _ ≤ R := hρR

/-- (iii) The log split of 740 holds on `(0, R]`. -/
theorem log_split {R W κ : ℝ} (hR : R < 2) (hW0 : 0 < W) (hWR : W ≤ R) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Real.log (g W κ) = Real.log (1 - κ) + Real.log W + Real.log (2 - (1 - κ) * W) := by
  have h1 : 0 < 1 - κ := by linarith
  have h2 : 0 < 2 - (1 - κ) * W := by nlinarith
  unfold g
  rw [Real.log_mul (mul_pos h1 hW0).ne' h2.ne', Real.log_mul h1.ne' hW0.ne']

/-- (iii) The extra factor is bounded on `(0, R]`. -/
theorem factor_bounds {R W κ : ℝ} (hR : R < 2) (hW0 : 0 < W) (hWR : W ≤ R) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Real.log (2 - R) ≤ Real.log (2 - (1 - κ) * W) ∧ Real.log (2 - (1 - κ) * W) ≤ Real.log 2 := by
  have hz0 : 0 < (1 - κ) * W := mul_pos (by linarith) hW0
  have hzR : (1 - κ) * W ≤ R := by nlinarith
  constructor
  · exact Real.log_le_log (by linarith) (by linarith)
  · exact Real.log_le_log (by linarith) (by linarith)

/-- (iv) NEGATIVE: above wealth 2 an admissible rate sends next wealth to zero. -/
theorem ill_posed {W : ℝ} (hW : 2 < W) :
    0 < 1 - 2 / W ∧ 1 - 2 / W < 1 ∧ g W (1 - 2 / W) = 0 := by
  have hW0 : 0 < W := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one hW0]; exact hW
  · have : 0 < 2 / W := div_pos two_pos hW0
    linarith
  · unfold g
    have : (1 - (1 - 2 / W)) * W = 2 := by field_simp; ring
    rw [this]; ring

/-- (iv) From wealth above 1 the rate `1 − 1/W` gives `g = 1`, so a shock `ρ > 2` takes wealth above 2. -/
theorem reach {W ρ : ℝ} (hW : 1 < W) (hρ : 2 < ρ) :
    0 < 1 - 1 / W ∧ 1 - 1 / W < 1 ∧ g W (1 - 1 / W) = 1 ∧ 2 < ρ * g W (1 - 1 / W) := by
  have hW0 : 0 < W := by linarith
  have hg : g W (1 - 1 / W) = 1 := by
    unfold g
    have : (1 - (1 - 1 / W)) * W = 1 := by field_simp; ring
    rw [this]; ring
  refine ⟨?_, ?_, hg, by rw [hg, mul_one]; exact hρ⟩
  · rw [sub_pos, div_lt_one hW0]; exact hW
  · have : 0 < 1 / W := div_pos one_pos hW0
    linarith

end ShockRange

end

#print axioms ShockRange.g_le_one
#print axioms ShockRange.range_invariant
#print axioms ShockRange.log_split
#print axioms ShockRange.factor_bounds
#print axioms ShockRange.ill_posed
#print axioms ShockRange.reach
