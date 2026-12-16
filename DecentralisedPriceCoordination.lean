/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DecentralisedEquilibriumImplementation

/-!
# DecentralisedPriceCoordination (Stage 1560)

TEER roadmap 1517--1616, Stage 1560: `DecentralisedPriceCoordination`. Separate draft, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap`)
* `mispriced_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace DecentralisedPriceCoordination

noncomputable section

theorem headline
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature)
    (hprice : m.price = DecentralisedEquilibriumImplementation.pigouvianPrice m) :
    DecentralisedEquilibriumImplementation.privateAlloc m =
      DecentralisedEquilibriumImplementation.socialAlloc m := by
  have h := DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap ha
  exact h.2.1.mpr hprice

/-- NEGATIVE boundary for the bridge statement. -/
theorem mispriced_NEGATIVE
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature)
    (hprice : m.price < DecentralisedEquilibriumImplementation.pigouvianPrice m) :
    DecentralisedEquilibriumImplementation.socialAlloc m <
      DecentralisedEquilibriumImplementation.privateAlloc m := by
  have h := DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap ha
  exact h.2.2.1 hprice

theorem witness_concrete
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature)
    (hprice : m.price = DecentralisedEquilibriumImplementation.pigouvianPrice m) :
    DecentralisedEquilibriumImplementation.privateAlloc m -
        DecentralisedEquilibriumImplementation.socialAlloc m = 0 := by
  have h := DecentralisedEquilibriumImplementation.price_alignment_iff_and_gap ha
  have hEq := h.2.1.mpr hprice
  rw [hEq]
  ring

#print axioms DecentralisedPriceCoordination.headline
#print axioms DecentralisedPriceCoordination.mispriced_NEGATIVE
#print axioms DecentralisedPriceCoordination.witness_concrete

end

end DecentralisedPriceCoordination
