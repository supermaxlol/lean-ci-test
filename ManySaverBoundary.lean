/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverConverge

/-!
# Many savers: where convergence to one split fails (Stage 989)

Stage 988 needs new issuance (`γ > 0`) and an equal part of it (`λ < 1`). Here is what fails
without them. Write `e_k` for the split where household `k` owns everything.

* `vertex_fixed`: if `γ = 0` or `λ = 1`, every `e_k` with `κ_k > 0` is stationary, whatever the
  other saving fractions. A household that starts with everything keeps it.
* `equal_all_fixed`: if `γ = 0` or `λ = 1` and every household saves the same fraction, every split
  on the simplex is stationary. The path never moves.
* `not_unique`: so with two or more households, `γ = 0` or `λ = 1` gives more than one stationary
  split, and the share path cannot converge to a single split from every start.
* `no_zero_share`: by contrast, if `γ > 0` and `λ < 1`, no stationary split gives any household a
  zero share (it holds at least the floor of Stage 985), and no `e_k` is stationary when there are
  at least two households.

So both hypotheses of Stage 988 are needed for a single split reached from every start.
Stages 955 and 956 already show that under purely pro-rata issuance (`λ = 1`) and unequal saving
the most frugal saver takes everything.

**Not claimed here.** Behaviour when some household saves nothing (`κ_i = 0`), and paths with
changing saving fractions.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverBoundary
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverInvariant

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The split where household `k` owns everything. -/
def vertex (k : I) : I → ℝ := fun i => if i = k then 1 else 0

theorem vertex_simplex (k : I) : Simplex (vertex k) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold vertex; split_ifs <;> norm_num
  · unfold vertex; simp

theorem save_vertex (κ : I → ℝ) (k : I) (hk : 0 < κ k) : saveStep κ (vertex k) = vertex k := by
  have hsum : ∑ j, κ j * vertex k j = κ k := by
    unfold vertex; simp
  funext i
  unfold saveStep
  rw [hsum]
  unfold vertex
  split_ifs with h
  · subst h; field_simp
  · simp

omit [DecidableEq I] in
theorem issue_id (γ lam : ℝ) (s : I → ℝ) (hb : 1 + γ ≠ 0) (h : γ = 0 ∨ lam = 1) :
    issue γ lam s = s := by
  funext i
  unfold issue
  rcases h with h | h
  · subst h; simp
  · subst h; field_simp; ring

theorem vertex_fixed (γ lam : ℝ) (κ : I → ℝ) (k : I) (hk : 0 < κ k) (hb : 1 + γ ≠ 0)
    (h : γ = 0 ∨ lam = 1) : stepK γ lam κ (vertex k) = vertex k := by
  unfold stepK
  rw [save_vertex κ k hk, issue_id γ lam _ hb h]

omit [DecidableEq I] in
theorem equal_all_fixed (γ lam c : ℝ) (hc : 0 < c) (s : I → ℝ) (hs : Simplex s)
    (hb : 1 + γ ≠ 0) (h : γ = 0 ∨ lam = 1) : stepK γ lam (fun _ => c) s = s := by
  unfold stepK
  rw [issue_id γ lam _ hb h]
  funext i
  unfold saveStep
  have hsum : ∑ j, c * s j = c := by rw [← mul_sum, hs.2, mul_one]
  rw [hsum]
  field_simp

theorem not_unique (γ lam : ℝ) (κ : I → ℝ) (hκ : ∀ i, 0 < κ i) (hb : 1 + γ ≠ 0)
    (h : γ = 0 ∨ lam = 1) (k l : I) (hkl : k ≠ l) :
    ∃ s s' : I → ℝ, Simplex s ∧ Simplex s' ∧ stepK γ lam κ s = s ∧ stepK γ lam κ s' = s' ∧
      s ≠ s' := by
  refine ⟨vertex k, vertex l, vertex_simplex k, vertex_simplex l,
    vertex_fixed γ lam κ k (hκ k) hb h, vertex_fixed γ lam κ l (hκ l) hb h, ?_⟩
  intro he
  have := congrFun he k
  unfold vertex at this
  simp [hkl] at this

omit [DecidableEq I] in
theorem no_zero_share [Nonempty I] (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hf : stepK γ lam κ s = s) (i : I) :
    0 < s i :=
  lt_of_lt_of_le (div_pos (cc_pos γ lam hγ hl1) (by linarith))
    (fixed_floor γ lam κ s hγ.le hl0 hκ hs hf i)

theorem vertex_not_fixed [Nonempty I] (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (k l : I) (hkl : k ≠ l) :
    stepK γ lam κ (vertex k) ≠ vertex k := by
  intro hf
  have := no_zero_share γ lam κ (vertex k) hγ hl0 hl1 hκ (vertex_simplex k) hf l
  unfold vertex at this
  simp [Ne.symm hkl] at this

end ManySaverBoundary

#print axioms ManySaverBoundary.vertex_simplex
#print axioms ManySaverBoundary.save_vertex
#print axioms ManySaverBoundary.issue_id
#print axioms ManySaverBoundary.vertex_fixed
#print axioms ManySaverBoundary.equal_all_fixed
#print axioms ManySaverBoundary.not_unique
#print axioms ManySaverBoundary.no_zero_share
#print axioms ManySaverBoundary.vertex_not_fixed
