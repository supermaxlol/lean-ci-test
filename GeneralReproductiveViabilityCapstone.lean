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

**Headline.** `general_reproductive_viability_capstone` is wired directly to the audit-named existing
theorem `EndogenousReproducingEconomy.endogenous_reproduction` (imported from `EndogenousReproducingEconomy`): it applies that theorem to
the same objects and derives the full imported conclusion, with no conjunct dropped. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: the worked-example parameters (two household types, `A = 4`, `α = 1 / 2`, `γ = 1 / 4`, `β = 2 / 3`) run through the headline, giving stocks `K = 8`, `C = 4`, `Kc = 4`; the NEGATIVE drops KKT complementarity (wealth and wedge both one), so no reproducing economy can carry that wealth and wedge pair.

**Results.** `general_reproductive_viability_capstone`, `witness_concrete`, `kkt_complementarity_dropped_NEGATIVE`.

**Supplied:** the hypotheses of `EndogenousReproducingEconomy.endogenous_reproduction` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `EndogenousReproducingEconomy`: `EndogenousReproducingEconomy.endogenous_reproduction`, applied in `general_reproductive_viability_capstone`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `EndogenousReproducingEconomy.endogenous_reproduction`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace GeneralReproductiveViabilityCapstone

/-- Headline bridge/interface corollary: applies
`EndogenousReproducingEconomy.endogenous_reproduction` to the
same objects and derives the full imported conclusion, with no
conjunct dropped. -/
theorem general_reproductive_viability_capstone {I : Type*} {κ : Type*} [inst : Fintype I] [inst_1 : Fintype κ] [inst2 : Nonempty I] (A α γ uc β δ δc lam ph p σ θ : ℝ) (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) (wealth wedge : I → ℝ) (h1 : 0 < A) (h2 : 0 < α) (h3 : 0 < γ) (h4 : γ < 1) (h5 : α + γ < 1) (h6 : 0 < β) (h7 : β < 1) (h8 : 0 < δ) (h9 : δ < 1) (h10 : 0 < uc) (h11 : 0 < δc) (h12 : δc < 1) (h13 : 0 < lam) (h14 : 0 < ph) (h15 : JointComputeFactorChoice.unitCost q a = uc) (h16 : δ * StationaryPartialDepreciationComputeGE.kappa α β δ < 1 - γ) (h17 : (∀ (i : I), 0 < μ i)) (h18 : (∀ (i : I), 0 < φ i)) (h19 : (∀ (i : I), 0 ≤ m i)) (h20 : (∀ (i : I), ℓ i = LabourAllTypes.lopt (ComputeAugmentedProduction.wageC A α γ (StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ) 1 (StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ)) (m i) (φ i))) (h21 : ∑ i, μ i * ℓ i = 1) (h22 : VotedOwnership.Simplex x) (h23 : UnequalPatienceComputeGE.aggPatience βi x = β) (h24 : HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph = 1 / β) (h25 : 0 < σ) (h26 : σ ≠ 1) (h27 : 0 < θ) (h28 : θ < 1) (h29 : (∀ (i : I), 0 ≤ wealth i)) (h30 : (∀ (i : I), 0 ≤ wedge i)) (h31 : (∀ (i : I), wedge i * wealth i = 0)) :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a,
      econ.eq.K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧
      econ.eq.C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ ∧
      econ.eq.Kc = StationaryPartialDepreciationComputeGE.Kcstar A α γ uc β δ lam ph δc ∧
      econ.wealth = wealth ∧ econ.wedge = wedge ∧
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
theorem witness_concrete :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
        econ.wealth false = 0 ∧ econ.wedge false = 1 / 4 ∧
        econ.wealth true = 1 ∧ econ.wedge true = 0 := by
  obtain ⟨hk, -, hKstar, hCstar, -, hKcstar, -⟩ :=
    EndogenousReproducingEconomy.worked_example_wave4
  obtain ⟨econ, hK, hC, hKc, hwealth, hwedge, -⟩ :=
    general_reproductive_viability_capstone (I := Bool) (κ := Fin 1)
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
        rw [hKstar, hCstar]
        show (1 / 2 : ℝ) = LabourAllTypes.lopt
          (ComputeAugmentedProduction.wageC 4 (1 / 2) (1 / 4) 8 1 4)
          0 1
        have hw : ComputeAugmentedProduction.wageC
            4 (1 / 2) (1 / 4) 8 1 4 ≠ 0 := by
          unfold ComputeAugmentedProduction.wageC
          positivity
        have hdiv : ComputeAugmentedProduction.wageC
              4 (1 / 2) (1 / 4) 8 1 4 /
            ((1 + 1) * ComputeAugmentedProduction.wageC
              4 (1 / 2) (1 / 4) 8 1 4) = 1 / 2 := by
          rw [show (1 + (1 : ℝ)) = 2 by norm_num,
            mul_comm (2 : ℝ), ← div_div, div_self hw]
        unfold LabourAllTypes.lopt LabourChoice.lstar
        simp only [mul_zero, sub_zero]
        rw [hdiv]
        norm_num)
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
  refine ⟨econ, hK, hC, hKc, ?_, ?_, ?_, ?_⟩ <;> simp [hwealth, hwedge]
/-- NEGATIVE: dropping KKT complementarity, wealth and wedge
both identically one cannot be carried by any reproducing
economy at the witness parameters, so the wealth and wedge
identification in the headline conclusion fails. -/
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

#print axioms GeneralReproductiveViabilityCapstone.general_reproductive_viability_capstone
#print axioms GeneralReproductiveViabilityCapstone.witness_concrete
#print axioms GeneralReproductiveViabilityCapstone.kkt_complementarity_dropped_NEGATIVE
