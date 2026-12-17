/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilitySamePath

/-!
# One-path capstone (Stage 1790)

Status: PARTIAL, closed-conditional NOT earned.
One dated path carries: FOC kappa household log optimum,
corrected successor, firm labour optimum, wage/dividend/ph
price legs, ballot/retained/floor/ESC governance legs,
positive viability. Same z, no supplied outcomes.
Survivors: sector sum/canonical 22-field identification,
binding compute price on this path, voting menu selection,
full viability kernel/TVC, stochastic/entry/stability,
canonical Strong existence general. Counts remain
0 closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL
until re-audit earns change; this stage does not fake it.
-/

namespace OnePathCapstone

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- **Headline PARTIAL.** One same path, all derived legs. -/
theorem one_path_capstone_PARTIAL (par : Primitives I κ J)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, CorrectedSuccessorLeg par (z t)) ∧
      (∀ t i, (z t).kappa i = par.β i / (1 + par.β i)) ∧
      (∀ t L, 0 ≤ L →
        (par.A * (z t).K) * (L / par.Lbar) ^ (1 - par.α)
            - (z t).w * L ≤ par.α * (par.A * (z t).K)) ∧
      (∀ t, (z t).ballot = (z t).x ∧
        (∑ i, (z t).esc i) = (z t).retained ∧
        0 < (z t).K ∧ (z t).ph = dividendPool par (z t).K) := by
  obtain ⟨z, hz, hcorr, -⟩ :=
    HouseholdOptimalityDerived.household_optimality_same_path_PARTIAL
      par hbeta hA hα hα1 hδ hK0 hx0 hx0sum hLbar
  refine ⟨z, hz, hcorr, fun t i => ?_, fun t L hL => ?_,
    fun t => ?_⟩
  · rw [(hz.1 t).2.2.2.2.1]; rfl
  · have hlegs := hz.1 t
    rw [hlegs.2.2.2.2.2.2.2.1]
    exact FirmPriceSamePath.firm_labour_optimum
      (mul_pos hA hlegs.1) hα hα1 hLbar hL
  · have hg := GovernanceSamePath.governance_legs par hz t
    have hv := ViabilitySamePath.viability_legs par hz t
    exact ⟨hg.1, hg.2.2.2.2.1, hv.1,
      (hz.1 t).2.2.2.2.2.2.2.2.2.1⟩

/-- **Witness.** Headline applied; kappa 1/3, ballot 1. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (z 0).kappa 0 = 1 / 3 ∧ (z 0).ballot 0 = 1 := by
  obtain ⟨z, hz, -, hkap, -, h⟩ := one_path_capstone_PARTIAL
    witnessPar (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hkap 0 0]; norm_num [witnessPar]
  · rw [(h 0).1, hz.2.2.2.2]; rfl

/-- **NEGATIVE.** Sector obstruction remains: witness sector
sum is capacity 1/4, not capital 1. Capstone not closed. -/
theorem sector_survivor_NEGATIVE :
    ¬ (∑ j, (toCanonical witnessPar (fun _ => 0) (fun _ => 1)
          (stateOf witnessPar (1, fun _ => 1))).sector j
        = (toCanonical witnessPar (fun _ => 0) (fun _ => 1)
          (stateOf witnessPar (1, fun _ => 1))).K) :=
  canonical_sector_sum_NEGATIVE

end OnePathCapstone

#print axioms OnePathCapstone.one_path_capstone_PARTIAL
#print axioms OnePathCapstone.witness_concrete
#print axioms OnePathCapstone.sector_survivor_NEGATIVE
