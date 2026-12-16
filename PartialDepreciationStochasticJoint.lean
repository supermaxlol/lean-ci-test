/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Partial-depreciation stochastic joint (Stage 1699)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `partial_depreciation_stochastic_PARTIAL` composes Stage 1193 `clearing_every_history` (factor exhaustion at every history) with `saving_share_state_contingent` (full-depreciation regression of the state-contingent share). The stochastic tuple is not identified with the 1656 tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1193 `ownership_does_not_insure_wage_risk` unchanged.

**Non-vacuity.** Concrete `α = β = δ = 1/2`.

**Status: PARTIAL (COMPOSE). Stochastic partial-depreciation legs joined; identification with 1656 and derivation of supplied coordinates remain open.**
-/

namespace PartialDepreciationStochasticJoint

/-- **Headline (COMPOSE, PARTIAL).** Factor exhaustion at every
history/date, and the state-contingent saving share regresses to
`αβ` at full depreciation. -/
theorem partial_depreciation_stochastic_PARTIAL
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) ∧
    ∀ h t, 0 < E.K h t → E.δ = 1 →
      (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        = E.α * E.β :=
  ⟨fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2,
   fun h t hKt hδ =>
     (StochasticWorkerOwnerGEPartialDepreciation.saving_share_state_contingent
       E h t hKt).1.2.2 hδ⟩

theorem ownership_does_not_insure_NEGATIVE
    (β w Hh : ℝ) (hbelow : β * w < (1 - β) * Hh) :
    β * w - (1 - β) * Hh < 0 ∧ 0 < (1 - β) * Hh - β * w := by
  constructor <;> linarith

theorem witness_concrete :
    ∃ α β δ : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ δ < 1 ∧
      α * β = 1 / 4 := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end PartialDepreciationStochasticJoint

#print axioms PartialDepreciationStochasticJoint.partial_depreciation_stochastic_PARTIAL
#print axioms PartialDepreciationStochasticJoint.ownership_does_not_insure_NEGATIVE
#print axioms PartialDepreciationStochasticJoint.witness_concrete
