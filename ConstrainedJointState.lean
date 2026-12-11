/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder
import ConstrainedShares

/-!
# The constrained joint state, derived from household choices (Stage 910)

This stage puts Stages 908 and 909 on one statement. The saving fractions are not assumed.
They are read off the plans that Stage 908 proves optimal under the no-borrowing limit:
household `i0` (with `β_{i0} R = 1`) carries `K` out of wealth `R K + y_{i0}`, so its saving
fraction is `K / (R K + y_{i0})`; every other household carries nothing.

`constrained_joint_state`: with `K > 0`,
* each household's plan is optimal among its no-borrowing plans (Stage 908);
* the plans hold the capital: savings add up to `K`;
* the share path built from these saving fractions (Stage 909) is stationary from date one,
  from any starting distribution in which `i0` holds a positive share;
* in it household `i0` holds `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` and every other household
  holds the floor `(1 - λ) γ / n / (1 + γ)`.

**Reading.** Under the no-borrowing limit, the long-run share pattern is set by patience and by
the issuance rule, not by starting wealth. Issuance with `λ < 1` and `γ > 0` is the only source
of holdings for the less patient households.

**Not claimed.** `R` and the grants are taken as stationary prices; clearing them against
production along the path, ties at the top patience, and the transition from wealth above the
grant are open.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ConstrainedJointState
open ConstrainedEuler StationaryHolder ConstrainedShares VotedOwnership

/-- Saving fractions read off the optimal plans of Stage 908. -/
def kappa {I : Type*} [DecidableEq I] (R K : ℝ) (y : I → ℝ) (i0 : I) : I → ℝ :=
  fun i => if i = i0 then K / (R * K + y i0) else 0

theorem constrained_joint_state {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (β : I → ℝ) (R : ℝ) (y : I → ℝ) (i0 : I) (K γ lam : ℝ) (s0 : I → ℝ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (h0 : β i0 * R = 1) (hle : ∀ i, β i * R ≤ 1)
    (hy : ∀ i, 0 < y i) (hK : 0 < K) (hc : 0 < (R - 1) * K + y i0)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    -- optimality of every household's plan and capital held
    ((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- the share path from these choices
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) ∧
    (∀ i, i ≠ i0 → issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)) := by
  have hW : 0 < R * K + y i0 := by
    have e : R * K + y i0 = (R - 1) * K + y i0 + K := by ring
    rw [e]; linarith
  have hk0 : 0 < kappa R K y i0 i0 := by
    unfold kappa
    simp only [ite_true]
    exact div_pos hK hW
  have hknn : ∀ i, 0 ≤ kappa R K y i0 i := fun i => by
    unfold kappa
    split_ifs
    · exact (div_pos hK hW).le
    · exact le_refl 0
  have hkz : ∀ i, i ≠ i0 → kappa R K y i0 i = 0 := fun i h => by
    unfold kappa
    simp [h]
  refine ⟨stationary_ownership β R y i0 K hβ hβ1 h0 hle hy hK.le hc,
    fun t => single_saver_path γ lam _ s0 i0 hγ hl0 hl1 hknn hk0 hkz hs0 hi0 t,
    saver_share γ lam i0, fun i h => other_share γ lam i0 i h⟩

end ConstrainedJointState

#print axioms ConstrainedJointState.constrained_joint_state
