/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotedOwnership
import GrantSaving

/-!
# The share path when saving rates are chosen under the no-borrowing limit (Stage 909)

Stages 885, 888 and 893 used the unconstrained patience step: household `i` carries the
fraction `β_i` of its wealth into the next date. Stage 885 also showed that this step can
require borrowing. This stage replaces `β` by any saving fractions `κ_t ≥ 0`. Under the
no-borrowing limit a household may save nothing (`κ_i = 0`), as Stage 908's impatient
households do.

* `saveStep`, `stepK`, `pathK`: carry the fraction `κ_t i` of each holding, renormalise, then
  issue with rule `λ`.
* `unconstrained_is_special`: with `κ_t = β` this is exactly the joint path of Stage 885.
* `pathK_nonneg`, `floor_any_saving`: from date one on every household holds at least the
  equal-grant floor `(1 - λ) γ / n / (1 + γ)`, whatever the saving fractions. So the floor of
  Stages 885 and 893 does not depend on the unconstrained step.
* `pathK_simplex`: if one household always saves a positive fraction and starts with a
  positive share, shares stay a distribution.
* `hand_to_mouth_exact`: a household that saves nothing holds exactly the floor after issuance.
* `single_saver_step`, `single_saver_path`, `single_saver_stationary`: if only household `i0`
  saves (Stage 908's stationary state), the share path reaches its stationary point at date one
  and stays there. Household `i0` holds `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` and every other
  household holds the floor. This holds for any number of households and any patience levels.

**Not claimed.** That the saving fractions `κ` come from one general-equilibrium price path for
all starting shares. Stage 908 derives them in the stationary state only.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ConstrainedShares
open VotedOwnership

variable {I : Type*} [Fintype I]

/-- Shares carried into the next date when household `i` saves the fraction `κ i`. -/
def saveStep (κ s : I → ℝ) : I → ℝ := fun i => κ i * s i / ∑ j, κ j * s j

/-- Saving, then issuance. -/
def stepK (γ lam : ℝ) (κ s : I → ℝ) : I → ℝ := issue γ lam (saveStep κ s)

def pathK (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => stepK γ lam (κ t) (pathK γ lam κ s0 t)

theorem pathK_succ (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (t : ℕ) :
    pathK γ lam κ s0 (t + 1) = issue γ lam (saveStep (κ t) (pathK γ lam κ s0 t)) := rfl

theorem unconstrained_is_special (γ lam : ℝ) (β s0 : I → ℝ) (t : ℕ) :
    pathK γ lam (fun _ => β) s0 t = GrantSaving.jointPath γ lam β s0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pathK_succ, ih]
    rfl

theorem saveStep_nonneg (κ s : I → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hs : ∀ i, 0 ≤ s i) (i : I) :
    0 ≤ saveStep κ s i :=
  div_nonneg (mul_nonneg (hκ i) (hs i)) (sum_nonneg fun j _ => mul_nonneg (hκ j) (hs j))

theorem saveStep_simplex (κ s : I → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hs : ∀ i, 0 ≤ s i)
    (hpos : 0 < ∑ j, κ j * s j) : Simplex (saveStep κ s) := by
  refine ⟨saveStep_nonneg κ s hκ hs, ?_⟩
  unfold saveStep
  rw [← sum_div, div_self hpos.ne']

theorem floor_nonneg [Nonempty I] (γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) := by
  have hn := card_pos_real (I := I)
  exact div_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 hl1) hγ) hn.le) (by linarith)

theorem pathK_nonneg [Nonempty I] (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ t i, 0 ≤ κ t i) (hs0 : ∀ i, 0 ≤ s0 i) :
    ∀ t i, 0 ≤ pathK γ lam κ s0 t i := by
  intro t
  induction t with
  | zero => exact hs0
  | succ t ih =>
    intro i
    rw [pathK_succ]
    exact (floor_nonneg γ lam hγ hl1).trans
      (equal_part_floor γ lam _ hγ hl0 (saveStep_nonneg _ _ (hκ t) ih) i)

/-- **The equal-grant floor holds whatever the saving fractions.** -/
theorem floor_any_saving [Nonempty I] (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ t i, 0 ≤ κ t i) (hs0 : ∀ i, 0 ≤ s0 i)
    (t : ℕ) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ pathK γ lam κ s0 (t + 1) i := by
  rw [pathK_succ]
  exact equal_part_floor γ lam _ hγ hl0
    (saveStep_nonneg _ _ (hκ t) (pathK_nonneg γ lam κ s0 hγ hl0 hl1 hκ hs0 t)) i

theorem pathK_simplex [Nonempty I] (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (i0 : I)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ t i, 0 ≤ κ t i)
    (hsave : ∀ t, 0 < κ t i0) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    ∀ t, Simplex (pathK γ lam κ s0 t) ∧ 0 < pathK γ lam κ s0 t i0 := by
  have hn := card_pos_real (I := I)
  intro t
  induction t with
  | zero => exact ⟨hs0, hi0⟩
  | succ t ih =>
    obtain ⟨hs, hp⟩ := ih
    have hpos : 0 < ∑ j, κ t j * pathK γ lam κ s0 t j :=
      lt_of_lt_of_le (mul_pos (hsave t) hp)
        (single_le_sum (fun j _ => mul_nonneg (hκ t j) (hs.1 j)) (mem_univ i0))
    rw [pathK_succ]
    refine ⟨issue_simplex γ lam _ hγ hl0 hl1 (saveStep_simplex _ _ (hκ t) hs.1 hpos), ?_⟩
    have hx : 0 < saveStep (κ t) (pathK γ lam κ s0 t) i0 :=
      div_pos (mul_pos (hsave t) hp) hpos
    have hf : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
      div_nonneg (mul_nonneg (sub_nonneg.2 hl1) hγ) hn.le
    have h1 : 0 < 1 + lam * γ := by nlinarith
    unfold issue
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos h1 hx) hf) (by linarith)

/-- **A household that saves nothing holds exactly the floor after issuance.** -/
theorem hand_to_mouth_exact (γ lam : ℝ) (κ s : I → ℝ) (i : I) (hκ : κ i = 0) :
    stepK γ lam κ s i = (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) := by
  unfold stepK issue saveStep
  rw [hκ]
  ring

theorem single_saver_step [DecidableEq I] (κ s : I → ℝ) (i0 : I)
    (hκ0 : ∀ i, i ≠ i0 → κ i = 0) (hpos : 0 < κ i0 * s i0) :
    saveStep κ s = fun i => if i = i0 then 1 else 0 := by
  have hsum : ∑ j, κ j * s j = κ i0 * s i0 :=
    sum_eq_single i0 (fun j _ hj => by rw [hκ0 j hj, zero_mul])
      (fun h => absurd (mem_univ i0) h)
  funext i
  unfold saveStep
  rw [hsum]
  by_cases h : i = i0
  · subst h
    simp [hpos.ne']
  · rw [hκ0 i h]
    simp [h]

/-- **One saver: the share path is stationary from date one.** -/
theorem single_saver_path [Nonempty I] [DecidableEq I] (γ lam : ℝ) (κ s0 : I → ℝ) (i0 : I)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 ≤ κ i) (hsave : 0 < κ i0)
    (hκ0 : ∀ i, i ≠ i0 → κ i = 0) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) (t : ℕ) :
    pathK γ lam (fun _ => κ) s0 (t + 1) = issue γ lam (fun i => if i = i0 then 1 else 0) := by
  have h := pathK_simplex γ lam (fun _ => κ) s0 i0 hγ hl0 hl1 (fun _ => hκ) (fun _ => hsave)
    hs0 hi0 t
  rw [pathK_succ, single_saver_step κ _ i0 hκ0 (mul_pos hsave h.2)]

theorem single_saver_stationary [Nonempty I] [DecidableEq I] (γ lam : ℝ) (κ : I → ℝ) (i0 : I)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hsave : 0 < κ i0)
    (hκ0 : ∀ i, i ≠ i0 → κ i = 0) :
    stepK γ lam κ (issue γ lam (fun i => if i = i0 then 1 else 0)) =
      issue γ lam (fun i => if i = i0 then 1 else 0) := by
  have hn := card_pos_real (I := I)
  have hf : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hl1) hγ) hn.le
  have h1 : 0 < 1 + lam * γ := by nlinarith
  have hp : 0 < issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 := by
    unfold issue
    simp only [ite_true]
    exact div_pos (add_pos_of_pos_of_nonneg (by simpa using h1) hf) (by linarith)
  unfold stepK
  rw [single_saver_step κ _ i0 hκ0 (mul_pos hsave hp)]

theorem saver_share [DecidableEq I] (γ lam : ℝ) (i0 : I) :
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) := by
  simp [issue]

theorem other_share [DecidableEq I] (γ lam : ℝ) (i0 i : I) (h : i ≠ i0) :
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) := by
  simp [issue, h]

/-- Connect witness (Stage 909): `floor_any_saving` at two households, `γ = 1`,
`λ = 0`, saving fractions `![1, 0]`, equal starting shares: household 1 holds at
least the floor `1 / 4` after one date. -/
theorem witness_floor_any_saving :
    (1 / 4 : ℝ) ≤ pathK 1 0 (fun _ => ![1, 0]) ![1 / 2, 1 / 2] 1 1 := by
  have h := floor_any_saving (I := Fin 2) 1 0 (fun _ => ![1, 0]) ![1 / 2, 1 / 2]
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) 0 1
  norm_num at h ⊢
  exact h

/-- Connect NEGATIVE (Stage 909): dropping the named hypothesis `hκ`
(saving fractions nonnegative) in the same two-household model breaks the
floor: with `κ = ![-2, 1]` household 1's carried share is negative and it
holds `-1 / 4`, below the floor `1 / 4`. -/
theorem floor_any_saving_NEGATIVE :
    ¬ ((1 / 4 : ℝ) ≤ pathK 1 0 (fun _ => ![-2, 1]) ![1 / 2, 1 / 2] 1 1) := by
  norm_num [pathK, stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]

end ConstrainedShares

#print axioms ConstrainedShares.pathK_succ
#print axioms ConstrainedShares.unconstrained_is_special
#print axioms ConstrainedShares.saveStep_nonneg
#print axioms ConstrainedShares.saveStep_simplex
#print axioms ConstrainedShares.floor_nonneg
#print axioms ConstrainedShares.pathK_nonneg
#print axioms ConstrainedShares.floor_any_saving
#print axioms ConstrainedShares.pathK_simplex
#print axioms ConstrainedShares.hand_to_mouth_exact
#print axioms ConstrainedShares.single_saver_step
#print axioms ConstrainedShares.single_saver_path
#print axioms ConstrainedShares.single_saver_stationary
#print axioms ConstrainedShares.saver_share
#print axioms ConstrainedShares.other_share
#print axioms ConstrainedShares.witness_floor_any_saving
#print axioms ConstrainedShares.floor_any_saving_NEGATIVE
