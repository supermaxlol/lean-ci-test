/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!
# Without the grant, the less patient vanish (Stage 903)

This is the benchmark the equal grant is measured against. Set `λ = 1`, so all new units go pro
rata and there is no equal grant. Then the joint path is pure saving.

* `jointStep_noGrant`: with `λ = 1` a date is just the saving step.
* `ratio_identity`: `s_t(j) β_i^t s₀(i) = s_t(i) β_j^t s₀(j)`. The ratio of two shares grows by
  `β_j / β_i` every date.
* `less_patient_vanishes`: if `β_i < β_j` and `s₀(j) > 0`, household `i`'s share goes to zero,
  at least as fast as `(β_i/β_j)^t`.

Stage 904 shows the equal grant stops this.

**Not claimed.** That patience differences are fair or unfair; the model only shows the mechanics.
-/

noncomputable section

open scoped BigOperators
open Finset Filter Topology

namespace NoGrantConcentration

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem jointStep_noGrant (γ : ℝ) (hγ : 0 ≤ γ) (β s : I → ℝ) :
    jointStep γ 1 β s = patienceStep β s := by
  unfold jointStep
  exact issue_one γ _ hγ

theorem ratio_identity (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ) (i j : I) (t : ℕ) :
    jointPath γ 1 β s0 t j * (β i ^ t * s0 i) = jointPath γ 1 β s0 t i * (β j ^ t * s0 j) := by
  induction t with
  | zero => simp only [jointPath, pow_zero, one_mul]; ring
  | succ t ih =>
    show jointStep γ 1 β (jointPath γ 1 β s0 t) j * _ = jointStep γ 1 β (jointPath γ 1 β s0 t) i * _
    rw [jointStep_noGrant γ hγ, jointStep_noGrant γ hγ]
    unfold patienceStep
    rw [pow_succ, pow_succ]
    linear_combination (β j * β i / (∑ k, β k * jointPath γ 1 β s0 t k)) * ih

theorem le_one_of_simplex {s : I → ℝ} (hs : Simplex s) (j : I) : s j ≤ 1 := by
  have := single_le_sum (f := s) (fun k _ => hs.1 k) (mem_univ j)
  rwa [hs.2] at this

theorem share_bound [Nonempty I] (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ) (hβ : ∀ k, 0 < β k)
    (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j) (t : ℕ) :
    jointPath γ 1 β s0 t i ≤ (β i / β j) ^ t * (s0 i / s0 j) := by
  have hpos : 0 < β j ^ t * s0 j := mul_pos (pow_pos (hβ j) t) hj
  have hs := jointPath_simplex γ 1 β s0 hγ zero_le_one le_rfl hβ hs0 t
  rw [div_pow, div_mul_div_comm, le_div_iff₀ hpos, ← ratio_identity γ hγ β s0 i j t]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg (hβ i).le t) (hs0.1 i))
    (le_one_of_simplex hs j)

/-- **Without the grant, a less patient household's share goes to zero.** -/
theorem less_patient_vanishes [Nonempty I] (γ : ℝ) (hγ : 0 ≤ γ) (β s0 : I → ℝ)
    (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j) (hb : β i < β j) :
    Tendsto (fun t => jointPath γ 1 β s0 t i) atTop (𝓝 0) := by
  have hq0 : 0 ≤ β i / β j := div_nonneg (hβ i).le (hβ j).le
  have hq1 : β i / β j < 1 := (div_lt_one (hβ j)).2 hb
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (s0 i / s0 j)
  rw [zero_mul] at h
  exact squeeze_zero (fun t => (jointPath_simplex γ 1 β s0 hγ zero_le_one le_rfl hβ hs0 t).1 i)
    (fun t => share_bound γ hγ β s0 hβ hs0 i j hj t) h

end NoGrantConcentration

end

#print axioms NoGrantConcentration.jointStep_noGrant
#print axioms NoGrantConcentration.ratio_identity
#print axioms NoGrantConcentration.le_one_of_simplex
#print axioms NoGrantConcentration.share_bound
#print axioms NoGrantConcentration.less_patient_vanishes
