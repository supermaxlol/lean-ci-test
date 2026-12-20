/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HolderFixedPoint
import HolderLabour
import WageGrant

/-!
# Labour, wages and capital at the stationary state, solved together (Stage 966)

Output is `Y = A K^α L^(1-α)`. Write `k = K / L` for capital per unit of labour.

* `scale`: `A (k L)^α L^(1-α) = L · A k^α`. Output per unit of labour depends only on `k`.
* `exhaust`: output is paid out as `mpk(k) · K + wage(k) · L`. Capital income plus wages is all of
  output.
* `stationary`: at the stationary ratio `k* = K*_δ` of Stage 922, with `w = wage(k*)` and
  `ρ = (R - 1) k*`, the wage and `ρ` are positive and `β R = 1`.
* `joint`: total labour `L*` from Stage 965 is positive and solves the holder's feedback equation,
  and capital `K* = k* L*` is positive and pays out all of output.

So at the stationary state the capital ratio fixes the wage and the capital income per unit of
labour. These fix total labour and the holder's hours, which fix capital and output.

**Not claimed here.** The same loop off the stationary state, along a transition path.
-/

noncomputable section

namespace LabourCapitalCRS
open ModifiedGoldenRule WageGrant DepreciationGolden HolderFixedPoint LabourChoice

def out (α A K L : ℝ) : ℝ := A * K ^ α * L ^ (1 - α)

theorem scale (α A k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    out α A (k * L) L = L * (A * k ^ α) := by
  unfold out
  rw [Real.mul_rpow hk.le hL.le]
  have e : L ^ α * L ^ (1 - α) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  calc A * (k ^ α * L ^ α) * L ^ (1 - α) = A * k ^ α * (L ^ α * L ^ (1 - α)) := by ring
    _ = L * (A * k ^ α) := by rw [e]; ring

theorem exhaust (α A k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    out α A (k * L) L = mpk α A k * (k * L) + wage α A k * L := by
  rw [scale α A k L hk hL, ← euler_exhaust α A k hk]
  ring

theorem stationary (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    0 < wage α A (kstar_d α A β δ) ∧
      0 < (rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ ∧
      β * rgross α A δ (kstar_d α A β δ) = 1 := by
  have hK := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  refine ⟨?_, HolderLabour.holder_income_pos α A β δ hα hα1 hA hβ hβ1 hδ0,
    golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0⟩
  unfold wage
  have := Real.rpow_pos_of_pos hK α
  have : 0 < 1 - α := by linarith
  positivity

theorem joint (α A β δ φ Lw : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hLw : 0 < Lw) :
    let k := kstar_d α A β δ
    let w := wage α A k
    let ρ := (rgross α A δ k - 1) * k
    let L := Lstar w ρ φ Lw
    0 < L ∧ L = Lw + lstar w (ρ * L) φ ∧ 0 < k * L ∧
      out α A (k * L) L = mpk α A k * (k * L) + w * L := by
  intro k w ρ L
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hk : 0 < k := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have hL : 0 < L := by
    show 0 < w * ((1 + φ) * Lw + 1) / ((1 + φ) * w + φ * ρ)
    have := den_pos hw hρ.le hφ
    positivity
  exact ⟨hL, fixed hw hρ.le hφ, mul_pos hk hL, exhaust α A k L hk hL⟩

/-- Connect witness (Stage 966): `exhaust` and `stationary` at `α = β = 1 / 2`,
`A = 1`, `δ = 0`, `k = L = 1`: output is paid out as capital income plus
wages, and at the stationary ratio the wage is positive with `β * R = 1`. -/
theorem witness_exhaust_stationary :
    out (1 / 2) 1 (1 * 1) 1 = mpk (1 / 2) 1 1 * (1 * 1) + wage (1 / 2) 1 1 * 1 ∧
      0 < wage (1 / 2) 1 (kstar_d (1 / 2) 1 (1 / 2) 0) ∧
      (1 / 2) * rgross (1 / 2) 1 0 (kstar_d (1 / 2) 1 (1 / 2) 0) = 1 := by
  obtain ⟨hw, -, hβR⟩ := stationary (1 / 2) 1 (1 / 2) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨exhaust _ _ _ _ (by norm_num) (by norm_num), hw, hβR⟩

/-- Connect NEGATIVE (Stage 966): dropping the named hypothesis `hα1`
(`α < 1`) in the same parameter shape breaks the wage positivity in
`stationary`: at `α = 2` the stationary ratio is `1 / 2` and the wage there
is `-1 / 4`. -/
theorem stationary_NEGATIVE :
    ¬ (0 : ℝ) < wage 2 1 (kstar_d 2 1 (1 / 2) 0) := by
  have hk : kstar_d 2 1 (1 / 2) 0 = 1 / 2 := by
    norm_num [DepreciationGolden.kstar_d]
  rw [hk]
  norm_num [WageGrant.wage]

end LabourCapitalCRS

#print axioms LabourCapitalCRS.scale
#print axioms LabourCapitalCRS.exhaust
#print axioms LabourCapitalCRS.stationary
#print axioms LabourCapitalCRS.joint
#print axioms LabourCapitalCRS.witness_exhaust_stationary
#print axioms LabourCapitalCRS.stationary_NEGATIVE
