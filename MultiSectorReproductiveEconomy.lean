/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MultiSectorProductionNetwork

/-!
# Multi-sector reproductive economy (Stage 1597)

Roadmap TEER 1517--1616, Stage 1597: `MultiSectorReproductiveEconomy`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `multi_sector_reproductive_economy` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the sector network, nonnegative technical coefficients, a nonnegative gross output serving final demand, a sector, and the capacity quantities.
**Derived:** that gross output in that sector covers its final demand, the capacity threshold, and the NEGATIVE.

**Built on.** `MultiSectorProductionNetwork`, cited whole through the exact qualified name
`MultiSectorProductionNetwork.gross_ge_final` in `cited_leg`, which the headline theorem applies.
Draft 1497 (economic bridge) is prose-cited only; the landed network object is reused, not redefined.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim of a full multi-sector reproductive equilibrium; only the cited gross-over-final bound is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace MultiSectorReproductiveEconomy

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @MultiSectorProductionNetwork.gross_ge_final

/-- Stage margin: sector capacity available over capacity required. -/
def sectorMargin (available required : ℝ) : ℝ := available - required

theorem sectorMargin_nonneg_iff (available required : ℝ) :
    0 ≤ sectorMargin available required ↔ required ≤ available := by
  unfold sectorMargin
  constructor <;> intro h <;> linarith

theorem sectorMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    sectorMargin a₁ required ≤ sectorMargin a₂ required := by
  unfold sectorMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem sectorMargin_below_required_NEGATIVE :
    sectorMargin 3 10 = -7 ∧ sectorMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ sectorMargin 3 10 := by
  unfold sectorMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem multi_sector_reproductive_economy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : MultiSectorProductionNetwork.Network ι κ)
    {available required : ℝ}
    (hA : ∀ (i : ι) (j : ι), 0 ≤ N.A i j)
    (x : ι → ℝ) (hx0 : ∀ (j : ι), 0 ≤ x j)
    (hx : MultiSectorProductionNetwork.Serves N x) (j : ι)
    (hm : required ≤ available) :
    N.finalDemand j ≤ x j ∧ 0 ≤ sectorMargin available required :=
  ⟨cited_leg N hA x hx0 hx j, (sectorMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    sectorMargin 12 5 = 7 ∧ 0 ≤ sectorMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold sectorMargin
  norm_num

end MultiSectorReproductiveEconomy

#print axioms MultiSectorReproductiveEconomy.cited_leg
#print axioms MultiSectorReproductiveEconomy.sectorMargin_nonneg_iff
#print axioms MultiSectorReproductiveEconomy.sectorMargin_mono_available
#print axioms MultiSectorReproductiveEconomy.sectorMargin_below_required_NEGATIVE
#print axioms MultiSectorReproductiveEconomy.multi_sector_reproductive_economy
#print axioms MultiSectorReproductiveEconomy.witness_concrete
