/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ObsolescenceGap
import ObsolescenceReserve

/-!
# Capacity, replacement and obsolescence (Stage 1073)

Capacity wears out at rate `δ` and receives gross investment `I` each period:
`K (t+1) = (1 - δ) K t + I`.

* `replacement_holds`: investing exactly `δ K0` keeps capacity at `K0` forever.
* `gap_closed`: the distance to the steady state `I / δ` shrinks by `(1 - δ)` each period.
* `converges`: for `0 < δ ≤ 1` capacity converges to `I / δ` from any start.
* `no_replacement_decays` (NEGATIVE): with no investment and `0 < δ`, positive capacity falls
  strictly every period.

**Built on earlier stages.** Owner-financed capacity never opens a gap between asset value and
claims (Stage 811, `no_gap_811`), while debt that amortises slower than obsolescence opens one
(`gap_opens_811`). An ownership reserve at rate `r` with `δ ≤ r y` keeps capacity from falling
(Stage 812, `own_floor_812`), the bound is sharp (`own_sharp_812`), and debt service beyond net
yield exhausts the asset (`debt_spiral_812`). The steady-state algebra is new here.

**Not claimed here.** One capital good, a constant wear rate, investment taken as given.
-/

noncomputable section
open Filter Topology

namespace CapacityReplacement

/-- Capacity path. -/
def K (δ I K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ) * K δ I K0 t + I

theorem replacement_holds (δ K0 : ℝ) (t : ℕ) : K δ (δ * K0) K0 t = K0 := by
  induction t with
  | zero => rfl
  | succ n ih => rw [K, ih]; ring

theorem gap_closed {δ : ℝ} (hδ : δ ≠ 0) (I K0 : ℝ) (t : ℕ) :
    K δ I K0 t - I / δ = (1 - δ) ^ t * (K0 - I / δ) := by
  induction t with
  | zero => simp [K]
  | succ n ih =>
    rw [K, pow_succ]
    have : (1 - δ) * K δ I K0 n + I - I / δ = (1 - δ) * (K δ I K0 n - I / δ) := by
      field_simp; ring
    rw [this, ih]; ring

theorem converges {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (I K0 : ℝ) :
    Tendsto (fun t => K δ I K0 t) atTop (𝓝 (I / δ)) := by
  have hp : Tendsto (fun t : ℕ => (1 - δ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h2 : Tendsto (fun t : ℕ => (1 - δ) ^ t * (K0 - I / δ) + I / δ) atTop
      (𝓝 (0 * (K0 - I / δ) + I / δ)) := (hp.mul_const _).add_const _
  rw [zero_mul, zero_add] at h2
  refine h2.congr fun t => ?_
  have := gap_closed hδ0.ne' I K0 t
  linarith

/-- **NEGATIVE.** Without replacement, positive capacity falls every period. -/
theorem no_replacement_decays {δ K0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK0 : 0 < K0) (t : ℕ) :
    K δ 0 K0 (t + 1) < K δ 0 K0 t := by
  have hK : ∀ n, K δ 0 K0 n = (1 - δ) ^ n * K0 := fun n => by
    induction n with
    | zero => simp [K]
    | succ m ih => rw [K, ih, pow_succ]; ring
  rw [hK, hK, pow_succ]
  have : 0 < (1 - δ) ^ t * K0 := mul_pos (pow_pos (by linarith) t) hK0
  nlinarith

alias no_gap_811 := ObsolescenceGap.own_no_gap
alias gap_opens_811 := ObsolescenceGap.gap_opens
alias gap_never_811 := ObsolescenceGap.gap_never
alias own_floor_812 := ObsolescenceReserve.own_floor
alias own_sharp_812 := ObsolescenceReserve.own_sharp
alias debt_spiral_812 := ObsolescenceReserve.debt_spiral

/-- Connect witness (Stage 1073): `replacement_holds` at `δ = 1 / 2`,
`K0 = 10`, investment `5 = δ * K0`: capital is still `10` at date 3. -/
theorem witness_replacement_holds : K (1 / 2) 5 10 3 = 10 := by
  have h := replacement_holds (1 / 2) 10 3
  norm_num at h ⊢
  exact h

/-- Connect NEGATIVE (Stage 1073): dropping the named replacement condition
`I = δ * K0` in the same model breaks `replacement_holds`: with no
investment capital falls to `5` after one date, not `10`. -/
theorem replacement_holds_NEGATIVE : ¬ K (1 / 2) 0 10 1 = 10 := by
  norm_num [K]

end CapacityReplacement

#print axioms CapacityReplacement.replacement_holds
#print axioms CapacityReplacement.gap_closed
#print axioms CapacityReplacement.converges
#print axioms CapacityReplacement.no_replacement_decays
#print axioms CapacityReplacement.witness_replacement_holds
#print axioms CapacityReplacement.replacement_holds_NEGATIVE
