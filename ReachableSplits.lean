/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TieContinuum
import ManySaverConverge
import ManySaverUnequal

/-!
# Possible, reachable and resting ownership splits (Stage 994)

Three sets of ownership splits are easy to confuse. A split is *possible* if it lies on the
simplex and gives every household at least the floor `f = (1 - λ)γ/n/(1 + γ)`. It is *reachable
in one step* if some saving fractions take some split there in one date. It is a *resting* split
if some saving fractions keep it where it is. With fixed positive fractions, the split that a path
*reaches in the long run* is a fourth object.

Assume `γ ≥ 0`, `0 ≤ λ ≤ 1` (strict where stated).

* `issue_possible`: issuance applied to any distribution gives a possible split.
* `possible_issue`: every possible split is issuance applied to some distribution.
* `one_step_possible`: every split reached in one step, from any start and with any
  nonnegative saving fractions, is possible.
* `rest_possible`: every resting split is possible.
* `possible_rest`: with `γ > 0` and `λ < 1`, every possible split is a resting split for some
  nonnegative saving fractions (from Stage 930).
* `possible_not_single`: with two or more households there is more than one possible split.
* `reached_uniform_iff`: with fixed positive fractions, the split that every path reaches
  (Stage 988) is the equal split exactly when all households save the same fraction.

So possible splits, splits reachable in one step and resting splits are the same set: the
simplex above the floor. The model does not pin down one of them until saving fractions are
fixed. Once they are fixed and positive, exactly one split is reached from every start
(Stage 988), and it is the equal split only when all households save alike.

**Not claimed here.** Which possible split is best by any welfare criterion. Saving fractions
derived from one price path for all starting splits.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ReachableSplits
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverInvariant ManySaverConverge

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A split on the simplex with every share at least the floor. -/
def Possible (γ lam : ℝ) (s : I → ℝ) : Prop :=
  Simplex s ∧ ∀ i, cc I γ lam / (1 + γ) ≤ s i

theorem issue_possible (γ lam : ℝ) (θ : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hθ : Simplex θ) : Possible γ lam (issue γ lam θ) :=
  ⟨issue_simplex γ lam θ hγ hl0 hl1 hθ, fun i => equal_part_floor γ lam θ hγ hl0 hθ.1 i⟩

theorem possible_issue (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hs : Possible γ lam s) : ∃ θ : I → ℝ, Simplex θ ∧ issue γ lam θ = s := by
  have hn := card_pos_real (I := I)
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ha : (0 : ℝ) < 1 + lam * γ := by nlinarith [mul_nonneg hl0 hγ]
  have hth : (0 : ℝ) < (1 + lam * γ) / (1 + γ) := div_pos ha hb
  have hn' := hn.ne'
  have hb' := hb.ne'
  have ha' := ha.ne'
  refine ⟨fun i => (s i - cc I γ lam / (1 + γ)) / ((1 + lam * γ) / (1 + γ)), ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact div_nonneg (sub_nonneg.2 (hs.2 i)) hth.le
  · rw [← sum_div, sum_sub_distrib, hs.1.2, sum_const, card_univ, nsmul_eq_mul,
      div_eq_one_iff_eq hth.ne']
    unfold cc
    field_simp
    ring
  · funext i
    unfold issue cc
    field_simp
    ring

theorem one_step_possible (γ lam : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hκ : ∀ i, 0 ≤ κ i) (hs0 : ∀ i, 0 ≤ s0 i) (hpos : 0 < ∑ j, κ j * s0 j) :
    Possible γ lam (stepK γ lam κ s0) :=
  issue_possible γ lam _ hγ hl0 hl1 (saveStep_simplex κ s0 hκ hs0 hpos)

theorem rest_possible (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 ≤ κ i) (hs : Simplex s) (hf : stepK γ lam κ s = s) : Possible γ lam s := by
  refine ⟨hs, fun i => ?_⟩
  rw [← hf]
  exact equal_part_floor γ lam _ hγ hl0 (saveStep_nonneg κ s hκ hs.1) i

theorem possible_rest (γ lam : ℝ) (s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hs : Possible γ lam s) : ∃ κ : I → ℝ, (∀ i, 0 ≤ κ i) ∧ stepK γ lam κ s = s := by
  obtain ⟨θ, hθ, he⟩ := possible_issue γ lam s hγ.le hl0 hs
  obtain ⟨h1, _, _, h4⟩ := TieContinuum.tie_rest γ lam θ hγ hl0 hl1 hθ
  subst he
  exact ⟨_, h1, h4⟩

theorem possible_not_single [DecidableEq I] (γ lam : ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (i j : I) (hij : i ≠ j) :
    ∃ s s' : I → ℝ, Possible γ lam s ∧ Possible γ lam s' ∧ s ≠ s' := by
  have hv : ∀ k : I, Simplex (fun m => if m = k then (1 : ℝ) else 0) := fun k =>
    ⟨fun m => by by_cases h : m = k <;> simp [h], by simp⟩
  refine ⟨issue γ lam (fun m => if m = i then 1 else 0),
    issue γ lam (fun m => if m = j then 1 else 0),
    issue_possible γ lam _ hγ.le hl0 hl1 (hv i), issue_possible γ lam _ hγ.le hl0 hl1 (hv j),
    fun h => ?_⟩
  have := congrFun (TieContinuum.tie_distinct γ lam _ _ hγ hl0 h) i
  simp [hij] at this

theorem reached_uniform_iff (γ lam : ℝ) (κ ss : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss) :
    (∀ i, ss i = 1 / (Fintype.card I : ℝ)) ↔ ∀ i j, κ i = κ j := by
  constructor
  · intro hu i j
    rcases lt_trichotomy (κ i) (κ j) with h | h | h
    · have := ManySaverOrder.order γ lam κ ss hγ hl0 hl1 hκ hss hf i j h
      rw [hu i, hu j] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := ManySaverOrder.order γ lam κ ss hγ hl0 hl1 hκ hss hf j i h
      rw [hu i, hu j] at this
      exact absurd this (lt_irrefl _)
  · intro hc i
    exact ManySaverUnequal.uniform γ lam κ ss hγ hl0 hl1 hκ hss hf hc i

end ReachableSplits

#print axioms ReachableSplits.issue_possible
#print axioms ReachableSplits.possible_issue
#print axioms ReachableSplits.one_step_possible
#print axioms ReachableSplits.rest_possible
#print axioms ReachableSplits.possible_rest
#print axioms ReachableSplits.possible_not_single
#print axioms ReachableSplits.reached_uniform_iff
