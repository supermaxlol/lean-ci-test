/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Under a tie, resting ownership is not pinned down (Stage 930)

Stage 919 showed that when several households tie at the top patience, any split of the capital
among them is optimal. This stage shows the matching fact for ownership shares. Take the issuance
rule of Stage 909 with `γ > 0` and `λ < 1`.

* `tie_rest`: for every distribution `θ` on the simplex, the shares `s = issue θ` are a rest
  point of saving then issuance, for the saving fractions `κ_i = θ_i / s_i`. These fractions are
  zero exactly where `θ` is zero, so `θ` can be put on any tied set.
* `tie_distinct`: different `θ` give different rest points.

So with a tie there is a continuum of resting ownership distributions, one for each way the
tied households divide their saving. The model does not say which one is reached.

**Not claimed here.** That a given split of the capital in Stage 919 produces a given `θ`;
which rest point a path reaches.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace TieContinuum
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I] [Nonempty I]

theorem issue_pos (γ lam : ℝ) (θ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hθ : Simplex θ) (i : I) : 0 < issue γ lam θ i := by
  have hn := card_pos_real (I := I)
  have h1 : 0 ≤ 1 + lam * γ := by nlinarith
  unfold issue
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg h1 (hθ.1 i))
    (div_pos (mul_pos (by linarith) hγ) hn)) (by linarith)

/-- **Every distribution is a rest point for some saving fractions.** -/
theorem tie_rest (γ lam : ℝ) (θ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hθ : Simplex θ) :
    let s := issue γ lam θ
    let κ : I → ℝ := fun i => θ i / s i
    (∀ i, 0 ≤ κ i) ∧ (∀ i, κ i = 0 ↔ θ i = 0) ∧ saveStep κ s = θ ∧ stepK γ lam κ s = s := by
  intro s κ
  have hs : ∀ i, 0 < s i := issue_pos γ lam θ hγ hl0 hl1 hθ
  have hk : ∀ i, κ i * s i = θ i := fun i => div_mul_cancel₀ (θ i) (hs i).ne'
  have hstep : saveStep κ s = θ := by
    funext i
    unfold saveStep
    rw [hk i]
    simp only [hk, hθ.2, div_one]
  refine ⟨fun i => div_nonneg (hθ.1 i) (hs i).le, fun i => ?_, hstep, ?_⟩
  · constructor
    · intro h
      have := hk i
      rw [h, zero_mul] at this
      exact this.symm
    · intro h
      show θ i / s i = 0
      rw [h, zero_div]
  · unfold stepK
    rw [hstep]

omit [Nonempty I] in
/-- **Different distributions give different rest points.** -/
theorem tie_distinct (γ lam : ℝ) (θ θ' : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (h : issue γ lam θ = issue γ lam θ') : θ = θ' := by
  have h1 : (1 + lam * γ) ≠ 0 := ne_of_gt (by nlinarith)
  funext i
  have hi := congrFun h i
  simp only [issue] at hi
  rw [div_left_inj' (by linarith : (1 + γ) ≠ 0), add_left_inj] at hi
  exact mul_left_cancel₀ h1 hi

end TieContinuum

#print axioms TieContinuum.issue_pos
#print axioms TieContinuum.tie_rest
#print axioms TieContinuum.tie_distinct
