/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import UnequalSaveClosed

/-!
# Under pro-rata issuance the most frugal saver takes everything (Stage 956)

Continuing Stage 955 (`λ = 1`, fixed saving fractions `κ i > 0`). Let household `i0` save the
strictly largest fraction and start with a positive share.

* `bound`: `s_{t,j} ≤ (κ_j / κ_{i0})^t · s_{0,j} / s_{0,i0}`.
* `others_vanish`: every other share goes to zero.
* `top_takes_all`: the share of `i0` goes to one.

So with purely pro-rata issuance the tie split is selected by saving fractions: the household that
saves the largest fraction ends up owning everything. Together with Stage 940 (equal fractions plus
an equal part of issuance give equal shares) and Stage 942 (equal fractions, pro rata: the start
persists), this answers which split is reached in these three cases.

**Not claimed here.** Unequal fractions with an equal part of issuance (`λ < 1`). The issuance floor of
Stage 909 still applies there, so no one is driven to zero, but the limit is open.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace UnequalSaveTakeover
open VotedOwnership ConstrainedShares UnequalSaveClosed

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem bound (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i) (hs0 : Simplex s0)
    (i0 : I) (hi0 : 0 < s0 i0) (t : ℕ) (j : I) :
    pathK γ 1 (fun _ => κ) s0 t j ≤ (κ j / κ i0) ^ t * (s0 j / s0 i0) := by
  rw [closed_form γ κ s0 hγ hκ hs0 i0 hi0 t]
  have hD := pos_mass κ s0 hκ hs0 i0 hi0 t
  have hp : 0 < κ i0 ^ t * s0 i0 := mul_pos (pow_pos (hκ i0) _) hi0
  have hle : κ i0 ^ t * s0 i0 ≤ ∑ k, κ k ^ t * s0 k :=
    single_le_sum (f := fun k => κ k ^ t * s0 k)
      (fun k _ => mul_nonneg (pow_nonneg (hκ k).le _) (hs0.1 k)) (mem_univ i0)
  have hn : 0 ≤ κ j ^ t * s0 j := mul_nonneg (pow_nonneg (hκ j).le _) (hs0.1 j)
  calc κ j ^ t * s0 j / ∑ k, κ k ^ t * s0 k ≤ κ j ^ t * s0 j / (κ i0 ^ t * s0 i0) :=
        div_le_div_of_nonneg_left hn hp hle
    _ = (κ j / κ i0) ^ t * (s0 j / s0 i0) := by
        rw [div_pow]
        have := (pow_pos (hκ i0) t).ne'
        field_simp

omit [DecidableEq I] in
theorem others_vanish (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs0 : Simplex s0) (i0 : I) (hi0 : 0 < s0 i0) (j : I) (hj : κ j < κ i0) :
    Tendsto (fun t => pathK γ 1 (fun _ => κ) s0 t j) atTop (𝓝 0) := by
  have hr0 : 0 ≤ κ j / κ i0 := div_nonneg (hκ j).le (hκ i0).le
  have hr1 : κ j / κ i0 < 1 := (div_lt_one (hκ i0)).2 hj
  have hup : Tendsto (fun t : ℕ => (κ j / κ i0) ^ t * (s0 j / s0 i0)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (s0 j / s0 i0)
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun t => ?_)
    (fun t => bound γ κ s0 hγ hκ hs0 i0 hi0 t j)
  rw [closed_form γ κ s0 hγ hκ hs0 i0 hi0 t]
  exact div_nonneg (mul_nonneg (pow_nonneg (hκ j).le _) (hs0.1 j))
    (pos_mass κ s0 hκ hs0 i0 hi0 t).le

theorem top_takes_all (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs0 : Simplex s0) (i0 : I) (hi0 : 0 < s0 i0) (htop : ∀ j, j ≠ i0 → κ j < κ i0) :
    Tendsto (fun t => pathK γ 1 (fun _ => κ) s0 t i0) atTop (𝓝 1) := by
  have hsum : ∀ t, ∑ j, pathK γ 1 (fun _ => κ) s0 t j = 1 := fun t => by
    rw [closed_form γ κ s0 hγ hκ hs0 i0 hi0 t, ← sum_div,
      div_self (pos_mass κ s0 hκ hs0 i0 hi0 t).ne']
  have hrest : Tendsto (fun t => ∑ j ∈ univ.erase i0, pathK γ 1 (fun _ => κ) s0 t j) atTop
      (𝓝 (∑ j ∈ univ.erase i0, (0 : ℝ))) :=
    tendsto_finsetSum _ (fun j hj => others_vanish γ κ s0 hγ hκ hs0 i0 hi0 j
      (htop j (ne_of_mem_erase hj)))
  rw [sum_const_zero] at hrest
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hrest
  rw [sub_zero] at h
  refine h.congr (fun t => ?_)
  have e := add_sum_erase univ (fun j => pathK γ 1 (fun _ => κ) s0 t j) (mem_univ i0)
  rw [hsum t] at e
  linarith

end UnequalSaveTakeover

#print axioms UnequalSaveTakeover.bound
#print axioms UnequalSaveTakeover.others_vanish
#print axioms UnequalSaveTakeover.top_takes_all
