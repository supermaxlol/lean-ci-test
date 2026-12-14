/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NashBargaining
import OwnershipFundCore
import EquilibriumCore

/-!
# Coalitions and bargaining (Stage 1082)

Two parties share a surplus `S` with disagreement payoffs `d1, d2`. The Nash product of a split
`x` (party 1 gets `x`, party 2 gets `S - x`) is `(x - d1) (S - x - d2)`.

* `nash_split_best`: the split `x* = d1 + (S - d1 - d2) / 2` gives the largest Nash product.
* `nash_split_unique`: no other split gives as much.
* `nash_split_ir`: if `d1 + d2 ≤ S`, each party gets at least its disagreement payoff.
* `outside_option_helps`: a better outside option raises a party's share by half the improvement.

**Built on earlier stages.** Existence and uniqueness of the Nash solution on a compact convex set
is Stage 247 (`nash_247`). Core allocations are efficient and coalitionally rational (Stage 863,
`core_efficient_863`, `core_rational_863`); competitive equilibria are not blocked
(Stage 265, `not_blocked_265`).

**Not claimed here.** Two parties only; coalitions of more than two are covered by the core results
cited, not by new bargaining results.
-/

noncomputable section

namespace CoalitionBargaining

def nash (S d1 d2 x : ℝ) : ℝ := (x - d1) * (S - x - d2)

def split (S d1 d2 : ℝ) : ℝ := d1 + (S - d1 - d2) / 2

theorem nash_split_best (S d1 d2 x : ℝ) : nash S d1 d2 x ≤ nash S d1 d2 (split S d1 d2) := by
  unfold nash split; nlinarith [sq_nonneg (x - d1 - (S - d1 - d2) / 2)]

theorem nash_split_unique {S d1 d2 x : ℝ} (h : nash S d1 d2 (split S d1 d2) ≤ nash S d1 d2 x) :
    x = split S d1 d2 := by
  unfold nash split at *
  have : (x - d1 - (S - d1 - d2) / 2) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  linarith

theorem nash_split_ir {S d1 d2 : ℝ} (h : d1 + d2 ≤ S) :
    d1 ≤ split S d1 d2 ∧ d2 ≤ S - split S d1 d2 := by
  unfold split; constructor <;> linarith

theorem outside_option_helps (S d2 d1 d1' : ℝ) :
    split S d1' d2 - split S d1 d2 = (d1' - d1) / 2 := by
  unfold split; ring

alias nash_247 := NashBargaining.nash_bargaining_solution
alias core_efficient_863 := OwnershipFundCore.IsInCore.isEfficient
alias core_rational_863 := OwnershipFundCore.IsInCore.isCoalitionallyRational
alias not_blocked_265 := EquilibriumCore.not_blocked

end CoalitionBargaining

#print axioms CoalitionBargaining.nash_split_best
#print axioms CoalitionBargaining.nash_split_unique
#print axioms CoalitionBargaining.nash_split_ir
#print axioms CoalitionBargaining.outside_option_helps
