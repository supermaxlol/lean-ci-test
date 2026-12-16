/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution

/-!
# Multi-sector market clearing (Stage 1563)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1563: `MultiSectorMarketClearing`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Establish simultaneous clearing of goods, inputs, labour and productive services.

Overlap: landed `ComputeMarketClearingMap`, `GeneralProductionEquilibrium` and `OwnershipDistribution` already treat clearing and aggregate wealth; this file is a bridge/interface layer joining two-sector excess accounting to the landed total-wealth identity.

**Results.**

* `sectorExcess`
* `both_sectors_clear_iff`
* `aggregate_excess`
* `aggregate_balance_masks_sectors_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** sector demands and supplies, and household labour incomes, ownership shares and profit in the cited leg.
**Derived:** sector excesses, simultaneous clearing, and the NEGATIVE.

**Built on.** `OwnershipDistribution`: `OwnershipDistribution.total_wealth`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that clearing prices exist for arbitrary sectors, that labour markets clear, or that aggregate balance implies sector balance. Witness numbers are stated numbers, not measurements.
-/

namespace MultiSectorMarketClearing

noncomputable section

def sectorExcess (demand supply : ℝ) : ℝ := demand - supply

theorem both_sectors_clear_iff (d₁ s₁ d₂ s₂ : ℝ) :
    sectorExcess d₁ s₁ = 0 ∧ sectorExcess d₂ s₂ = 0 ↔
      d₁ = s₁ ∧ d₂ = s₂ := by
  unfold sectorExcess
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

theorem aggregate_excess (d₁ s₁ d₂ s₂ : ℝ) :
    sectorExcess d₁ s₁ + sectorExcess d₂ s₂ =
      (d₁ + d₂) - (s₁ + s₂) := by
  unfold sectorExcess; ring

/-- NEGATIVE: aggregate excess can be zero while each sector is out of
balance in opposite directions; aggregation hides misallocation. -/
theorem aggregate_balance_masks_sectors_NEGATIVE :
    sectorExcess 110 100 + sectorExcess 90 100 = 0 ∧
    sectorExcess 110 100 = 10 ∧ sectorExcess 90 100 = -10 := by
  unfold sectorExcess; norm_num

/-- Cited landed leg: total household wealth is total labour income plus
profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`), cited whole. -/
theorem cited_leg {H : Type*} [Fintype H] (L θ : H → ℝ) (π : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π :=
  OwnershipDistribution.total_wealth L θ π hθ

theorem headline {H : Type*} [Fintype H] (L θ : H → ℝ) (π : ℝ)
    (hθ : ∑ h, θ h = 1) (d₁ s₁ d₂ s₂ : ℝ) :
    (sectorExcess d₁ s₁ = 0 ∧ sectorExcess d₂ s₂ = 0 ↔
      d₁ = s₁ ∧ d₂ = s₂) ∧
    ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π :=
  ⟨both_sectors_clear_iff d₁ s₁ d₂ s₂, cited_leg L θ π hθ⟩

theorem witness_concrete :
    sectorExcess 100 100 = 0 ∧ sectorExcess 50 50 = 0 ∧
    sectorExcess 100 100 + sectorExcess 50 50 = 0 := by
  unfold sectorExcess; norm_num

#print axioms MultiSectorMarketClearing.sectorExcess
#print axioms MultiSectorMarketClearing.both_sectors_clear_iff
#print axioms MultiSectorMarketClearing.aggregate_excess
#print axioms MultiSectorMarketClearing.aggregate_balance_masks_sectors_NEGATIVE
#print axioms MultiSectorMarketClearing.cited_leg
#print axioms MultiSectorMarketClearing.headline
#print axioms MultiSectorMarketClearing.witness_concrete

end

end MultiSectorMarketClearing
