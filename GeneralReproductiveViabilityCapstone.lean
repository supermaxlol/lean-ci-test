/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousReproducingEconomy

/-!
# GeneralReproductiveViabilityCapstone (Stage 1596)

TEER roadmap 1517--1616, Stage 1596: `GeneralReproductiveViabilityCapstone`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `general_reproductive_viability_bridge_PARTIAL` is wired directly to the audit-named existing
theorem `EndogenousReproducingEconomy.endogenous_reproduction` (imported from `EndogenousReproducingEconomy`): it applies that theorem to
the same objects and derives the full imported conclusion, with no conjunct dropped. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: the worked-example parameters (two household types, `A = 4`, `α = 1 / 2`, `γ = 1 / 4`, `β = 2 / 3`) run through the headline, giving stocks `K = 8`, `C = 4`, `Kc = 4` and exporting the full headline legs at that concrete economy, funding, resource, factor-income, shortfall and portfolio legs included, Wealth and wedge are supplied structure data and are not returned as headline conclusions. The NEGATIVE drops KKT complementarity (wealth and wedge both one), so no reproducing economy can carry that wealth and wedge pair. The scalar margin layer and the capital projection are removed: no scalar conjunction and no projection theorem is kept beside the full conclusion.

**Results.** `general_reproductive_viability_bridge_PARTIAL`, `witness_concrete`, `kkt_complementarity_dropped_NEGATIVE`.

**Supplied:** the hypotheses of `EndogenousReproducingEconomy.endogenous_reproduction` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `EndogenousReproducingEconomy`: `EndogenousReproducingEconomy.endogenous_reproduction`, applied in `general_reproductive_viability_bridge_PARTIAL`.

**Status: PARTIAL, with OPEN items.** The full-conclusion bridge,
the worked-example witness and the KKT NEGATIVE are complete as
stated. OPEN: derivation of the stage quantities from the canonical
economy, the full roadmap dynamics, and empirical measurement. No
viability predicate beyond Stage 1186 is proved.

**Not claimed.** No new proof of `EndogenousReproducingEconomy.endogenous_reproduction`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace GeneralReproductiveViabilityCapstone

/-- Headline bridge/interface corollary: applies
`EndogenousReproducingEconomy.endogenous_reproduction` to the
same objects and derives the full imported conclusion, with no
conjunct dropped. -/
theorem general_reproductive_viability_bridge_PARTIAL {I : Type*} {κ : Type*} [inst : Fintype I] [inst_1 : Fintype κ] [inst2 : Nonempty I] (A α γ uc β δ δc lam ph p σ θ : ℝ) (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) (wealth wedge : I → ℝ) (h1 : 0 < A) (h2 : 0 < α) (h3 : 0 < γ) (h4 : γ < 1) (h5 : α + γ < 1) (h6 : 0 < β) (h7 : β < 1) (h8 : 0 < δ) (h9 : δ < 1) (h10 : 0 < uc) (h11 : 0 < δc) (h12 : δc < 1) (h13 : 0 < lam) (h14 : 0 < ph) (h15 : JointComputeFactorChoice.unitCost q a = uc) (h16 : δ * StationaryPartialDepreciationComputeGE.kappa α β δ < 1 - γ) (h17 : (∀ (i : I), 0 < μ i)) (h18 : (∀ (i : I), 0 < φ i)) (h19 : (∀ (i : I), 0 ≤ m i)) (h20 : (∀ (i : I), ℓ i = LabourAllTypes.lopt (ComputeAugmentedProduction.wageC A α γ (StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ) 1 (StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ)) (m i) (φ i))) (h21 : ∑ i, μ i * ℓ i = 1) (h22 : VotedOwnership.Simplex x) (h23 : UnequalPatienceComputeGE.aggPatience βi x = β) (h24 : HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph = 1 / β) (h25 : 0 < σ) (h26 : σ ≠ 1) (h27 : 0 < θ) (h28 : θ < 1) (h29 : (∀ (i : I), 0 ≤ wealth i)) (h30 : (∀ (i : I), 0 ≤ wedge i)) (h31 : (∀ (i : I), wedge i * wealth i = 0)) :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a,
      econ.eq.K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧
      econ.eq.C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ ∧
      econ.eq.Kc = StationaryPartialDepreciationComputeGE.Kcstar A α γ uc β δ lam ph δc ∧
      δ * econ.eq.K + ph * δc * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      econ.eq.cons + δ * econ.eq.K + uc * econ.eq.C
        = ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - γ) * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => lam * (γ * ComputeAugmentedProduction.Y A α γ econ.eq.K 1 econ.eq.C) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      ∃ x0 : ℝ, 0 < x0 ∧ x0 < econ.eq.savings + econ.eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ econ.eq.savings + econ.eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) x0 :=
  @EndogenousReproducingEconomy.endogenous_reproduction I κ inst inst_1 inst2 A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a wealth wedge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
/-- Non-vacuity witness: `general_reproductive_viability_bridge_PARTIAL` applied at
the Stage 1186 worked-example parameters (two household types,
`A = 4`, `α = 1 / 2`, `γ = 1 / 4`, `β = 2 / 3`, `uc = 1`,
`δ = δc = 1 / 2`, `lam = 1 / 2`, `ph = p = 1`, `σ = 2`, `θ = 1 / 4`).
The hypothesis proofs are those of the worked example; the stationary
values `K = 8`, `C = 4`, `Kc = 4` are read off
`EndogenousReproducingEconomy.worked_example_wave4`. The full headline
legs are exported at that concrete economy: funding, resource,
factor-income, shortfall and portfolio legs included. -/
theorem witness_concrete :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
      (1 / 2 : ℝ) * econ.eq.K + 1 * (1 / 2) * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      econ.eq.cons + (1 / 2 : ℝ) * econ.eq.K + 1 * econ.eq.C
        = ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4) econ.eq.K 1
            econ.eq.C ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - (1 / 4 : ℝ))
          * ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4) econ.eq.K 1
              econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => (1 / 2 : ℝ)
          * ((1 / 4) * ComputeAugmentedProduction.Y 4 (1 / 2) (1 / 4)
              econ.eq.K 1 econ.eq.C) / 1)
        (fun _ => (1 / 2 : ℝ)) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      ∃ x0 : ℝ, 0 < x0 ∧ x0 < econ.eq.savings + econ.eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ econ.eq.savings + econ.eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
                (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn
                (1 / 2) 1 1)
              (econ.eq.savings + econ.eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn 4 (1 / 2)
                (1 / 4) (1 / 2) econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn
                (1 / 2) 1 1)
              (econ.eq.savings + econ.eq.retained) x0 := by
  have hk : StationaryPartialDepreciationComputeGE.kappa (1 / 2)
      (2 / 3) (1 / 2) = 1 / 2 := by
    unfold StationaryPartialDepreciationComputeGE.kappa
      LabourConverge.sstar
    norm_num
  obtain ⟨-, -, hKstar, hCstar, -, hKcstar, -⟩ :=
    EndogenousReproducingEconomy.worked_example_wave4
  have hprod : (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4)
      = 4 := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h8, h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((3 : ℝ) / 2 + 1 / 2) = 2 by norm_num,
      show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hwage : ComputeAugmentedProduction.wageC 4 (1 / 2) (1 / 4) 8 1 4
      = 4 := by
    unfold ComputeAugmentedProduction.wageC
    rw [Real.one_rpow,
      show (1 - 1 / 2 - 1 / 4 : ℝ) * 4 * (8 : ℝ) ^ ((1 : ℝ) / 2) * 1
          * (4 : ℝ) ^ ((1 : ℝ) / 4)
        = (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4) by ring]
    exact hprod
  obtain ⟨econ, hK, hC, hKc, hfund, hres, hfactor,
    hshort, hport⟩ :=
    general_reproductive_viability_bridge_PARTIAL (I := Bool) (κ := Fin 1)
      4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
      (1 / 4) (fun _ => 1) (fun _ => 1)
      (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1 / 2) (fun _ => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (fun b : Bool => if b then 1 else 0)
      (fun b : Bool => if b then 0 else 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by simp [JointComputeFactorChoice.unitCost])
      (by rw [hk]; norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun i => by
        rw [hKstar, hCstar, hwage]
        show (1 / 2 : ℝ) = LabourAllTypes.lopt 4 0 1
        norm_num [LabourAllTypes.lopt, LabourChoice.lstar])
      (by rw [Fintype.sum_bool]; norm_num)
      ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      (by
        simp only [UnequalPatienceComputeGE.aggPatience,
          Fintype.sum_bool, ite_true]
        norm_num)
      (by
        unfold HouseholdPortfolioComputeEquilibrium.computeReturn
        norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun b => by cases b <;> simp)
      (fun b => by cases b <;> simp)
      (fun b => by cases b <;> simp)
  rw [hKstar] at hK
  rw [hCstar] at hC
  rw [hKcstar] at hKc
  exact ⟨econ, hK, hC, hKc, hfund, hres, hfactor,
    hshort, hport⟩

/-- NEGATIVE: dropping KKT complementarity, wealth and wedge
both identically one cannot be carried by any reproducing
economy at the witness parameters, so that supplied pair cannot be carried; this is a structure boundary, not a headline conclusion failure. -/
theorem kkt_complementarity_dropped_NEGATIVE :
    ∀ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      ¬ (econ.wealth = (fun _ : Bool => (1 : ℝ)) ∧
        econ.wedge = (fun _ : Bool => (1 : ℝ))) := by
  intro econ ⟨hwealth, hwedge⟩
  have hcompl := econ.kkt_compl false
  rw [hwealth, hwedge] at hcompl
  norm_num at hcompl

end GeneralReproductiveViabilityCapstone

#print axioms GeneralReproductiveViabilityCapstone.general_reproductive_viability_bridge_PARTIAL
#print axioms GeneralReproductiveViabilityCapstone.witness_concrete
#print axioms GeneralReproductiveViabilityCapstone.kkt_complementarity_dropped_NEGATIVE
