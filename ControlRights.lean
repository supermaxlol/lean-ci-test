/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import OwnerControl

/-!
# Control rights versus financial rights (Stage 1080)

A controller holds a cash-flow share `s ∈ [0, 1]` of an enterprise and decides whether to take an
action that changes enterprise value by `dV` and gives the controller a private benefit `b ≥ 0`.
The controller takes it when `gain s dV b = b + s dV > 0`.

* `aligned_iff`: with no private benefit and `s > 0`, the controller acts exactly when the action
  raises value. One share, one vote, and control follows cash flow.
* `wedge_destroys` (NEGATIVE): when control is separated from cash flow so that `s (-dV) < b`,
  a value-destroying action is taken.
* `outside_loss`: in that case outside holders lose `(1 - s) (-dV)`.
* `no_stake_follows_benefit`: a controller with no cash-flow share acts on private benefit alone.

**Built on earlier stages.** Stage 496 shows that votes go with stakes (`share_vote_496`), that
no stake means no vote (`no_stake_496`), and that a majority of units controls the design
(`majority_496`).

**Not claimed here.** One action and one controller; no contracting on the private benefit.
-/

noncomputable section

namespace ControlRights

/-- The controller's gain. -/
def gain (s dV b : ℝ) : ℝ := b + s * dV

theorem aligned_iff {s dV : ℝ} (hs : 0 < s) : 0 < gain s dV 0 ↔ 0 < dV := by
  unfold gain; rw [zero_add]; exact ⟨fun h => pos_of_mul_pos_right h hs.le, fun h => mul_pos hs h⟩

/-- **NEGATIVE.** -/
theorem wedge_destroys {s dV b : ℝ} (h : s * (-dV) < b) : 0 < gain s dV b := by
  unfold gain; linarith

theorem outside_loss {s dV V : ℝ} : (1 - s) * (V + dV) - (1 - s) * V = - ((1 - s) * (-dV)) := by
  ring

theorem no_stake_follows_benefit (dV b : ℝ) : 0 < gain 0 dV b ↔ 0 < b := by
  unfold gain; simp

alias share_vote_496 := OwnerControl.share_vote
alias no_stake_496 := OwnerControl.no_stake_no_vote
alias majority_496 := OwnerControl.majority_controls

/-- Connect witness (Stage 1080): `aligned_iff` at cash-flow share `1 / 2`,
value change `4`, no private benefit: the controller's gain is positive. -/
theorem witness_aligned_iff : 0 < gain (1 / 2) 4 0 := by
  exact (aligned_iff (by norm_num)).2 (by norm_num)

/-- Connect NEGATIVE (Stage 1080): dropping the named hypothesis `hs`
(`0 < s`, a positive cash-flow share) in the same model breaks
`aligned_iff`: at `s = 0` the gain is `0` although the action raises value
by `4`. -/
theorem aligned_iff_NEGATIVE : ¬ (0 < gain 0 4 0 ↔ (0 : ℝ) < 4) := by
  norm_num [gain]

end ControlRights

#print axioms ControlRights.aligned_iff
#print axioms ControlRights.wedge_destroys
#print axioms ControlRights.outside_loss
#print axioms ControlRights.no_stake_follows_benefit
#print axioms ControlRights.witness_aligned_iff
#print axioms ControlRights.aligned_iff_NEGATIVE
