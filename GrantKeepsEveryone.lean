/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NoGrantConcentration

/-!
# The equal grant keeps every household in (Stage 904)

Stage 903 showed that without the grant (`λ = 1`) a less patient household's share goes to zero.
Here any grant at all (`λ < 1`, `γ > 0`) stops that, whatever the patience weights.

* `floor_pos`: the Stage 885 floor `(1 - λ)γ / n / (1 + γ)` is strictly positive.
* `not_vanish`: no household's share converges to zero.
* `grant_contrast`: for the same patience weights and start, `λ = 1` sends the less patient
  share to zero, while every `λ < 1` keeps it above the floor from date 1 on.

**Not claimed.** Where the shares settle with unequal patience and three or more households.
-/

noncomputable section

open Filter Topology

namespace GrantKeepsEveryone

open VotedOwnership GrantSaving NoGrantConcentration

variable {I : Type*} [Fintype I]

theorem floor_pos [Nonempty I] (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) :
    0 < (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
  div_pos (div_pos (mul_pos (sub_pos.2 hl1) hγ) card_pos_real) (by linarith)

theorem not_vanish [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0) (i : I) :
    ¬ Tendsto (fun t => jointPath γ lam β s0 t i) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (floor_pos (I := I) γ lam hγ hl1)))
  have h1 := hN (N + 1) (by omega)
  have h2 := joint_floor γ lam β s0 hγ.le hl0 hl1.le hβ hs0 N i
  linarith

/-- **With the grant nobody vanishes; without it the less patient do.** -/
theorem grant_contrast [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) (i j : I) (hj : 0 < s0 j)
    (hb : β i < β j) :
    Tendsto (fun t => jointPath γ 1 β s0 t i) atTop (𝓝 0)
      ∧ ¬ Tendsto (fun t => jointPath γ lam β s0 t i) atTop (𝓝 0) :=
  ⟨less_patient_vanishes γ hγ.le β s0 hβ hs0 i j hj hb,
    not_vanish γ lam β s0 hγ hl0 hl1 hβ hs0 i⟩

end GrantKeepsEveryone

end

#print axioms GrantKeepsEveryone.floor_pos
#print axioms GrantKeepsEveryone.not_vanish
#print axioms GrantKeepsEveryone.grant_contrast
