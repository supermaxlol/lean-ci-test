/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilityKernelTVC1796

/-!
# One-path identification capstone, round 1791-1796 (Stage 1797)

Status: PARTIAL, closed-conditional NOT earned. One dated
path now carries derived sector allocation summing to capital,
corrected 22-field translation legs, factor clearing price
regime at each date capital, governance menu payoff from tuple
incomes, viability kernel membership and conditional TVC.
Exact survivors: remaining canonical legs after heterogeneous kappa correction,
production/profit/goods/issuance/floor/contestability/entry/
successor-mixing legs, dated price/wage/compute coordinate
restatement in binding regime, retained-rate menu selection
return derivation, stochastic/entry/stability, canonical
Strong general existence. Counts remain 0 closed-conditional,
2 NEGATIVE-bounded, 10 PARTIAL until re-audit earns change.
-/

namespace OnePathIdentification1797

open DatedJointExistence SectorAllocationDerived
  CanonicalIdentification1793 GovernanceMenuDerived1795
  ViabilityKernelTVC1796 Filter Topology

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Nonempty I] [Nonempty κ]

/-- **Headline PARTIAL.** One same path, all round legs. -/
theorem one_path_identification_PARTIAL
    (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (hbeta : ∀ i, 0 < par.β i) (hbeta1 : ∀ i, par.β i ≤ 1)
    (hA : 0 < par.A) (hα : 0 < par.α) (hα1 : par.α < 1)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1)
    (hLbar : 0 < par.Lbar) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, (∑ j, sectorAlloc par (z t).K j) = (z t).K) ∧
      (∀ t, let c := toCanonicalCorrected par entryCost sectorTech (z t)
        c.ballot = c.x ∧ (∑ j, c.sector j) = c.K ∧
        (∑ g, c.p g) = 1 ∧ c.escLiabilities = c.K + c.Kc) ∧
      (∀ t, ∃ w r p C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
        EndogenousFactorPriceClearing.FactorPriceClearing
          par.A par.α par.γ (z t).K par.Lbar par.q par.a par.cap
          w r p C cons invG Mh alloc ∧
        ((p = JointComputeFactorChoice.unitCost par.q par.a ∧
            C ≤ ∑ j, par.cap j) ∨
          (JointComputeFactorChoice.unitCost par.q par.a < p ∧
            C = ∑ j, par.cap j ∧ (∀ j, alloc j = par.cap j)))) ∧
      (∀ t r, 0 ≤ r → r ≤ 1 →
        (∑ i, (z t).ballot i * menuPayoff par (z t) r i)
          ≤ ∑ i, (z t).ballot i * menuPayoff par (z t) 0 i) ∧
      (par.K0, par.x0) ∈ Kernel par := by
  obtain ⟨z, hz, -, hsec⟩ :=
    sector_allocation_same_path_PARTIAL par hbeta hA hα hα1 hδ
      hK0 hx0 hx0sum hLbar hcap hcapsum
  refine ⟨z, hz, fun t => (hsec t).1, fun t => ?_, fun t => ?_,
    fun t r hr0 _hr1 => ?_,
    endowment_mem_kernel par hbeta hA hα hδ hK0 hx0 hx0sum⟩
  · have hsurv := canonical_surviving_legs par entryCost sectorTech
      (hz.1 t)
    have hcard : (0 : ℝ) < Fintype.card κ := by
      exact_mod_cast Fintype.card_pos
    refine ⟨hsurv.1, (hsec t).1, ?_, ?_⟩
    · show (∑ _g : κ, 1 / (Fintype.card κ : ℝ)) = 1
      simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']
    · rfl
  · obtain ⟨w, r, p, C, cons, invG, Mh, alloc, hclear, -, hreg⟩ :=
      EndogenousFactorPriceClearing.endogenous_clearing_exists
        par.A par.α par.γ (z t).K par.Lbar par.q par.a par.cap
        hA (hz.1 t).1 hLbar hγ hγ1 huc hcap hcapsum
    refine ⟨w, r, p, C, cons, invG, Mh, alloc, hclear, ?_⟩
    rcases hreg with ⟨hp, hCle, -⟩ | ⟨hp, hCeq, halloc, -⟩
    · exact Or.inl ⟨hp, hCle⟩
    · exact Or.inr ⟨hp, hCeq, halloc⟩
  · have hlegs := hz.1 t
    have hm : ∀ i, 0 ≤ (z t).m i := by
      intro i
      rw [hlegs.2.2.2.2.2.2.1 i]
      unfold dividendPool
      exact mul_nonneg (hlegs.2.1 i).le
        (mul_nonneg hα.le (mul_pos hA hlegs.1).le)
    exact ballot_payoff_antitone par hlegs hbeta1 hm hr0

/-- **Witness.** Headline applied at witness primitives. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (∑ j, sectorAlloc witnessPar (z 0).K j) = (z 0).K ∧
      (witnessPar.K0, witnessPar.x0) ∈ Kernel witnessPar := by
  obtain ⟨z, hz, hsec, -, -, -, hkernel⟩ :=
    one_path_identification_PARTIAL witnessPar (fun _ => 0)
      (fun _ => 1)
      (fun _ => by norm_num [witnessPar])
      (fun _ => by norm_num [witnessPar])
      (by norm_num [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [witnessPar])
      (fun _ => by norm_num [witnessPar])
      (by simp [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [witnessPar]) (by norm_num [witnessPar])
      (by norm_num [JointComputeFactorChoice.unitCost, witnessPar])
      (fun _ => by norm_num [witnessPar])
      (by norm_num [witnessPar])
  exact ⟨z, hz, hsec 0, hkernel⟩

/-- **NEGATIVE survivor.** Old heterogeneous kappa formulation
remains impossible; corrected FOC adopted (Stage 1791). -/
theorem heterogeneous_survivor_NEGATIVE
    {kappaS : Fin 2 → ℝ}
    (hold : KappaCompatibilityAudit.OldKappaLegs ![1 / 2, 1] kappaS)
    (hfoc : ∀ i, kappaS i
      = ![1 / 2, 1] i / (1 + ![1 / 2, 1] i)) : False :=
  heterogeneous_kappa_NEGATIVE hold hfoc

end OnePathIdentification1797

#print axioms OnePathIdentification1797.one_path_identification_PARTIAL
#print axioms OnePathIdentification1797.witness_concrete
#print axioms OnePathIdentification1797.heterogeneous_survivor_NEGATIVE
