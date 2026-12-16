/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL projection. Headline exports capital conjuncts of Stage 1186 and drops other legs. Scalar margin is disconnected arithmetic. No viability predicate is proved.

-/
import EndogenousReproducingEconomy

/-!
# GeneralReproductiveViabilityCapstone (Stage 1596)

TEER roadmap 1517--1616, Stage 1596: `GeneralReproductiveViabilityCapstone`. Integrated in v2.33. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `endogenous_reproduction_capital_projection` is a projection of the existing
theorem `EndogenousReproducingEconomy.endogenous_reproduction` (imported from `EndogenousReproducingEconomy`): it applies that theorem to
the same objects. It exports only capital-stock conjuncts. It drops wealth, wedge, funding, resource, shortfall and portfolio legs. No viability predicate is proved.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE and `witness_concrete` are scalar margin arithmetic only. They are not a headline witness or a headline hypothesis-drop NEGATIVE. Headline witness status is OPEN in this module. Stage 1186 worked example applies the underlying theorem.

**Results.** `capstoneMargin`, `capstoneMargin_nonneg_iff`, `capstoneMargin_mono_available`, `capstoneMargin_below_required_NEGATIVE`, `endogenous_reproduction_capital_projection`, `witness_concrete`.

**Supplied:** the hypotheses of `EndogenousReproducingEconomy.endogenous_reproduction` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `EndogenousReproducingEconomy`: `EndogenousReproducingEconomy.endogenous_reproduction`, applied in `endogenous_reproduction_capital_projection`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `EndogenousReproducingEconomy.endogenous_reproduction`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace GeneralReproductiveViabilityCapstone

/-- Stage margin: joint capacity available over capacity required. -/
def capstoneMargin (available required : ℝ) : ℝ := available - required

theorem capstoneMargin_nonneg_iff (available required : ℝ) :
    0 ≤ capstoneMargin available required ↔ required ≤ available := by
  unfold capstoneMargin
  constructor <;> intro h <;> linarith

theorem capstoneMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    capstoneMargin a₁ required ≤ capstoneMargin a₂ required := by
  unfold capstoneMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem capstoneMargin_below_required_NEGATIVE :
    capstoneMargin 3 10 = -7 ∧ capstoneMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ capstoneMargin 3 10 := by
  unfold capstoneMargin
  norm_num

/-- Headline bridge/interface corollary: applies `EndogenousReproducingEconomy.endogenous_reproduction` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem endogenous_reproduction_capital_projection {I : Type*} {κ : Type*} [inst : Fintype I] [inst_1 : Fintype κ] [inst2 : Nonempty I] (A α γ uc β δ δc lam ph p σ θ : ℝ) (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) (wealth wedge : I → ℝ) (h1 : 0 < A) (h2 : 0 < α) (h3 : 0 < γ) (h4 : γ < 1) (h5 : α + γ < 1) (h6 : 0 < β) (h7 : β < 1) (h8 : 0 < δ) (h9 : δ < 1) (h10 : 0 < uc) (h11 : 0 < δc) (h12 : δc < 1) (h13 : 0 < lam) (h14 : 0 < ph) (h15 : JointComputeFactorChoice.unitCost q a = uc) (h16 : δ * StationaryPartialDepreciationComputeGE.kappa α β δ < 1 - γ) (h17 : (∀ (i : I), 0 < μ i)) (h18 : (∀ (i : I), 0 < φ i)) (h19 : (∀ (i : I), 0 ≤ m i)) (h20 : (∀ (i : I), ℓ i = LabourAllTypes.lopt (ComputeAugmentedProduction.wageC A α γ (StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ) 1 (StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ)) (m i) (φ i))) (h21 : ∑ i, μ i * ℓ i = 1) (h22 : VotedOwnership.Simplex x) (h23 : UnequalPatienceComputeGE.aggPatience βi x = β) (h24 : HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph = 1 / β) (h25 : 0 < σ) (h26 : σ ≠ 1) (h27 : 0 < θ) (h28 : θ < 1) (h29 : (∀ (i : I), 0 ≤ wealth i)) (h30 : (∀ (i : I), 0 ≤ wedge i)) (h31 : (∀ (i : I), wedge i * wealth i = 0)) :
    ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a, econ.eq.K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧ econ.eq.C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ ∧ econ.eq.Kc = StationaryPartialDepreciationComputeGE.Kcstar A α γ uc β δ lam ph δc := by
  obtain ⟨econ, hK, hC, hKc, _rest⟩ := @EndogenousReproducingEconomy.endogenous_reproduction I κ inst inst_1 inst2 A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a wealth wedge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  exact ⟨econ, hK, hC, hKc⟩
theorem witness_concrete :
    capstoneMargin 12 5 = 7 ∧ 0 ≤ capstoneMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold capstoneMargin
  norm_num

end GeneralReproductiveViabilityCapstone

#print axioms GeneralReproductiveViabilityCapstone.capstoneMargin
#print axioms GeneralReproductiveViabilityCapstone.capstoneMargin_nonneg_iff
#print axioms GeneralReproductiveViabilityCapstone.capstoneMargin_mono_available
#print axioms GeneralReproductiveViabilityCapstone.capstoneMargin_below_required_NEGATIVE
#print axioms GeneralReproductiveViabilityCapstone.endogenous_reproduction_capital_projection
#print axioms GeneralReproductiveViabilityCapstone.witness_concrete
