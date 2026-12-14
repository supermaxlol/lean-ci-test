import Mathlib

/-! Stage 708 (draft): large households, whose own size moves the environment (695's open item).

695 proved that the optimal consumption rate and portfolio shares do not depend on wealth when the environment
reacts only to scale-free choices. Here the environment reacts to the SIZE of the household's position: a large
saver depresses its own return (price impact). The question was whether homotheticity survives. It does not.

Setup (log utility, discount `β = 1`, one saving period): wealth `W`, consumption `κW`, investment `(1−κ)W`
earning the gross return `2 − (1−κ)W` (linear price impact, positive for `W ≤ 1`). Utility is
`log(κW) + log((2 − (1−κ)W)(1−κ)W) = log (obj W κ)`, so maximising utility is maximising `obj W κ`.

(i)   `obj_one`, `obj_tenth`: closed forms `obj 1 κ = κ − κ³`, `obj (1/10) κ = κ(1−κ)(19+κ)/1000`.
(ii)  `no_wealth_free_rate`: NO consumption rate `κ ∈ [0,1]` is optimal at both `W = 1` and `W = 1/10`.
      The optimum at `W = 1` lies above `0.55` (near `1/√3`), the optimum at `W = 1/10` lies below `0.55`
      (near `1/2`, the price-taking rate). The large household saves a smaller share when it is larger, because
      its saving lowers its own return.

So 695's homotheticity is sharp: once the environment reacts to size, the optimal rate depends on wealth, and no
`C(n,e)·U(W)` form holds. Not claimed: existence of an optimal policy for general size-reactive environments
(finite-horizon, compact-action existence is standard but not formalised here); a bound on how far the rate moves
when price impact is small.
Status: PROVED (REPL-checked 2026-12-01, no sorry). -/
noncomputable section
open Set

namespace LargeHousehold

/-- Consumption times terminal wealth under linear price impact. -/
def obj (W κ : ℝ) : ℝ := (κ * W) * ((2 - (1 - κ) * W) * ((1 - κ) * W))

lemma obj_one (κ : ℝ) : obj 1 κ = κ - κ ^ 3 := by unfold obj; ring

lemma obj_tenth (κ : ℝ) : obj (1 / 10) κ = κ * (1 - κ) * (19 + κ) / 1000 := by unfold obj; ring

/-- The investment return stays positive. -/
lemma ret_pos {W κ : ℝ} (hW : W ≤ 1) (_hW0 : 0 ≤ W) (hκ : κ ∈ Icc (0 : ℝ) 1) : 0 < 2 - (1 - κ) * W := by
  have : (1 - κ) * W ≤ 1 := by nlinarith [hκ.1, hκ.2]
  linarith

/-- (ii) No wealth-free optimal consumption rate under price impact. -/
theorem no_wealth_free_rate :
    ¬ ∃ κ ∈ Icc (0 : ℝ) 1, (∀ κ' ∈ Icc (0 : ℝ) 1, obj 1 κ' ≤ obj 1 κ) ∧
      (∀ κ' ∈ Icc (0 : ℝ) 1, obj (1 / 10) κ' ≤ obj (1 / 10) κ) := by
  rintro ⟨κ, ⟨h0, h1⟩, hA, hB⟩
  have a := hA (29 / 50) ⟨by norm_num, by norm_num⟩
  have b := hB (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [obj_one, obj_one] at a
  rw [obj_tenth, obj_tenth] at b
  norm_num at a b
  rcases le_total κ (11 / 20) with hk | hk
  · have hf : 0 ≤ 1 - (κ ^ 2 + 11 / 20 * κ + 121 / 400) := by nlinarith
    have := mul_nonneg (sub_nonneg.2 hk) hf
    nlinarith
  · have hf : 0 ≤ (κ ^ 2 + 11 / 20 * κ + 121 / 400) + 18 * (κ + 11 / 20) - 19 := by nlinarith
    have := mul_nonneg (sub_nonneg.2 hk) hf
    nlinarith

end LargeHousehold

end

#print axioms LargeHousehold.no_wealth_free_rate
