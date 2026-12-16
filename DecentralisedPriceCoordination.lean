/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DecentralisedEquilibriumImplementation

/-!
# Decentralised price coordination (Stage 1560)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1560: `DecentralisedPriceCoordination`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Characterise price-based coordination of independent economic agents.

Overlap: landed `DecentralisedEquilibriumImplementation`, `EndogenousPriceDiscovery` and `FisherPrices` already characterise price coordination; this file is a bridge/interface layer joining excess-demand accounting to the landed implementing-price result.

**Results.**

* `excessDemand`
* `clears_iff`
* `excess_mono_demand`
* `excess_demand_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** demand, supply, and the implementation economy and curvature hypothesis in the cited leg.
**Derived:** excess demand, the clearing condition, and the NEGATIVE.

**Built on.** `DecentralisedEquilibriumImplementation`: `DecentralisedEquilibriumImplementation.implementing_price_exists_unique`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that prices adjust to clearing in real time, that agents are price-takers, or that externalities are priced. Witness numbers are stated numbers, not measurements.
-/

namespace DecentralisedPriceCoordination

noncomputable section

def excessDemand (demand supply : ℝ) : ℝ := demand - supply

theorem clears_iff (demand supply : ℝ) :
    excessDemand demand supply = 0 ↔ demand = supply := by
  unfold excessDemand
  constructor <;> intro h <;> linarith

theorem excess_mono_demand (d₁ d₂ supply : ℝ) (h : d₁ ≤ d₂) :
    excessDemand d₁ supply ≤ excessDemand d₂ supply := by
  unfold excessDemand; linarith

/-- NEGATIVE: positive excess demand means the stated price does not
coordinate the two sides; a price existing is not a price clearing. -/
theorem excess_demand_NEGATIVE :
    excessDemand 120 100 = 20 ∧ 0 < excessDemand 120 100 := by
  unfold excessDemand; norm_num

/-- Cited landed leg: the implementing price induces the social
allocation (`DecentralisedEquilibriumImplementation.implementing_price_exists_unique`). -/
theorem cited_leg {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature) :
    DecentralisedEquilibriumImplementation.allocAtPrice m
        (DecentralisedEquilibriumImplementation.pigouvianPrice m) =
      DecentralisedEquilibriumImplementation.socialAlloc m :=
  (DecentralisedEquilibriumImplementation.implementing_price_exists_unique
    ha).1

theorem headline
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature) (demand supply : ℝ) :
    (excessDemand demand supply = 0 ↔ demand = supply) ∧
    DecentralisedEquilibriumImplementation.allocAtPrice m
        (DecentralisedEquilibriumImplementation.pigouvianPrice m) =
      DecentralisedEquilibriumImplementation.socialAlloc m :=
  ⟨clears_iff demand supply, cited_leg ha⟩

theorem witness_concrete :
    excessDemand 100 100 = 0 ∧ excessDemand 90 100 = -10 := by
  unfold excessDemand; norm_num

#print axioms DecentralisedPriceCoordination.excessDemand
#print axioms DecentralisedPriceCoordination.clears_iff
#print axioms DecentralisedPriceCoordination.excess_mono_demand
#print axioms DecentralisedPriceCoordination.excess_demand_NEGATIVE
#print axioms DecentralisedPriceCoordination.cited_leg
#print axioms DecentralisedPriceCoordination.headline
#print axioms DecentralisedPriceCoordination.witness_concrete

end

end DecentralisedPriceCoordination
