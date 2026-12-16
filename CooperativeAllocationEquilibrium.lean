/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IncentiveCompatibleAllocation

/-!
# Cooperative allocation equilibrium (Stage 1562)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1562: `CooperativeAllocationEquilibrium`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Model collective and cooperative resource allocation.

Overlap: landed `PublicGoodsAndCollectiveInvestment` and `NashBargaining` already model collective provision; this file is a bridge/interface layer joining contribution-gap accounting to the landed provision threshold.

**Results.**

* `fundingShortfall`
* `funded_iff`
* `shortfall_mono_contributions`
* `underfunded_collective_NEGATIVE`
* `headline` (proof uses `IncentiveCompatibleAllocation.allocation_exhaustion_and_exclusivity`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** project cost, total contributions, and the collective system in the headline.
**Derived:** the funding gap, the funded condition, contribution monotonicity, and the NEGATIVE.

**Built on.** `IncentiveCompatibleAllocation.allocation_exhaustion_and_exclusivity`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that contributions are voluntary at the stated level, that free-riding is absent, or that the project is worthwhile. Witness numbers are stated numbers, not measurements.
-/

namespace CooperativeAllocationEquilibrium

noncomputable section

def fundingShortfall (cost contributions : ℝ) : ℝ := cost - contributions

theorem funded_iff (cost contributions : ℝ) :
    fundingShortfall cost contributions ≤ 0 ↔ cost ≤ contributions := by
  unfold fundingShortfall
  constructor <;> intro h <;> linarith

theorem shortfall_mono_contributions (cost c₁ c₂ : ℝ) (h : c₁ ≤ c₂) :
    fundingShortfall cost c₂ ≤ fundingShortfall cost c₁ := by
  unfold fundingShortfall; linarith

/-- NEGATIVE: contributions below cost leave a positive shortfall;
collective benefit alone does not fund the project. -/
theorem underfunded_collective_NEGATIVE :
    fundingShortfall 100 70 = 30 ∧ 0 < fundingShortfall 100 70 := by
  unfold fundingShortfall; norm_num

theorem headline (x y : ℝ) :
    fundingShortfall 1 (IncentiveCompatibleAllocation.allocOneAt x y) =
      IncentiveCompatibleAllocation.allocTwoAt x y := by
  have h := IncentiveCompatibleAllocation.allocation_exhaustion_and_exclusivity x y
  unfold fundingShortfall
  linarith [h.2.2.1]

theorem witness_concrete :
    fundingShortfall 100 110 = -10 ∧ fundingShortfall 100 110 ≤ 0 := by
  unfold fundingShortfall; norm_num

#print axioms CooperativeAllocationEquilibrium.fundingShortfall
#print axioms CooperativeAllocationEquilibrium.funded_iff
#print axioms CooperativeAllocationEquilibrium.shortfall_mono_contributions
#print axioms CooperativeAllocationEquilibrium.underfunded_collective_NEGATIVE
#print axioms CooperativeAllocationEquilibrium.headline
#print axioms CooperativeAllocationEquilibrium.witness_concrete

end

end CooperativeAllocationEquilibrium
