/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TieConvergence

/-!
# Where tied savers end up (Stage 941)

On Stage 940's path, with `S` nonempty, `γ > 0` and `λ < 1`:

* `share_identity`: each saver's share is the average saver share plus its average gap to the
  others, `s_i = (M + Σ_{j ∈ S} (s_i - s_j)) / k`.
* `share_limit`: every saver's share tends to `M / k = ((1 + λ γ) + k c) / ((1 + γ) k)`.
* `floor_after_one`: every non-saver holds the floor `c / (1 + γ)` from date one on.

So the path settles: the tied savers end with equal shares, and everyone else with the floor.
Which of Stage 930's continuum of rest points is reached is the equal one, for this class of
paths.

**Not claimed here.** The limit when the tied savers save unequal fractions.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TieLimitShares
open VotedOwnership ConstrainedShares TieEqualStep TieConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem share_identity (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (i : I)
    (hi : i ∈ S) (t : ℕ) :
    pathK γ lam (fun _ => kS S q) s0 (t + 1) i =
      (((1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) / (1 + γ) +
        ∑ j ∈ S, (pathK γ lam (fun _ => kS S q) s0 (t + 1) i -
          pathK γ lam (fun _ => kS S q) s0 (t + 1) j)) / (S.card : ℝ) := by
  have hk : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mass_val γ lam S q s0 hγ hl0 hl1 hq h0 t]
  field_simp
  ring

theorem share_limit (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hq : 0 < q) (h0 : 0 < ∑ j ∈ S, s0 j) (i : I)
    (hi : i ∈ S) :
    Tendsto (fun t : ℕ => pathK γ lam (fun _ => kS S q) s0 (t + 1) i) atTop
      (𝓝 (((1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) /
        (1 + γ) / (S.card : ℝ))) := by
  have hsum : Tendsto (fun t : ℕ => ∑ j ∈ S, (pathK γ lam (fun _ => kS S q) s0 (t + 1) i -
      pathK γ lam (fun _ => kS S q) s0 (t + 1) j)) atTop (𝓝 (∑ j ∈ S, (0 : ℝ))) :=
    tendsto_finset_sum S (fun j hj => gap_vanishes γ lam S q s0 hγ hl0 hl1 hq h0 i j hi hj)
  rw [sum_const_zero] at hsum
  have h := (tendsto_const_nhds (x := ((1 + lam * γ) + (S.card : ℝ) *
    ((1 - lam) * γ / (Fintype.card I : ℝ))) / (1 + γ))).add hsum
  rw [add_zero] at h
  exact (h.div_const (S.card : ℝ)).congr (fun t =>
    (share_identity γ lam S q s0 hγ.le hl0 hl1.le hq h0 i hi t).symm)

theorem floor_after_one (γ lam : ℝ) (S : Finset I) (q : ℝ) (s0 : I → ℝ) (i : I) (hi : i ∉ S)
    (t : ℕ) :
    pathK γ lam (fun _ => kS S q) s0 (t + 1) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
  step_out γ lam S q _ i hi

end TieLimitShares

#print axioms TieLimitShares.share_identity
#print axioms TieLimitShares.share_limit
#print axioms TieLimitShares.floor_after_one
