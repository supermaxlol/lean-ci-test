/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapacityReplacement

/-!
# Firm production and investment choice (Stage 1558)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1558: `FirmProductionAndInvestmentChoice`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive firms' production, factor demand, investment and retained earnings.

Overlap: landed `FirmSupply`, `CapacityReplacement` and `ContractsToProduction` already derive firm supply and replacement; this file is a bridge/interface layer joining retained-profit and replacement-gap accounting to the landed replacement path.

**Results.**

* `retainedProfit`
* `replacementGap`
* `replacement_covered_iff`
* `retained_add_investment`
* `underinvestment_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** profit, investment, depreciation, capital, and the depreciation path quantities in the cited leg.
**Derived:** retained profit, the replacement gap, its threshold form, and the NEGATIVE.

**Built on.** `CapacityReplacement`: `CapacityReplacement.replacement_holds`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the stated investment is profit-maximising, that factor prices clear, or that retained profit is liquid. Witness numbers are stated numbers, not measurements.
-/

namespace FirmProductionAndInvestmentChoice

noncomputable section

def retainedProfit (profit investment : ℝ) : ℝ := profit - investment

def replacementGap (investment depreciation capital : ℝ) : ℝ :=
  investment - depreciation * capital

theorem replacement_covered_iff (investment depreciation capital : ℝ) :
    0 ≤ replacementGap investment depreciation capital ↔
      depreciation * capital ≤ investment := by
  unfold replacementGap
  constructor <;> intro h <;> linarith

theorem retained_add_investment (profit investment : ℝ) :
    retainedProfit profit investment + investment = profit := by
  unfold retainedProfit; ring

/-- NEGATIVE: investment below depreciation leaves a negative
replacement gap even with positive profit; producing is not reproducing. -/
theorem underinvestment_NEGATIVE :
    replacementGap 5 (1 / 10) 100 = -5 ∧
    replacementGap 5 (1 / 10) 100 < 0 ∧ 0 < retainedProfit 50 5 := by
  unfold replacementGap retainedProfit; norm_num

/-- Cited landed leg: investing depreciation times capital holds the
capital stock constant (`CapacityReplacement.replacement_holds`). -/
theorem cited_leg (δ K0 : ℝ) (t : ℕ) :
    CapacityReplacement.K δ (δ * K0) K0 t = K0 :=
  CapacityReplacement.replacement_holds δ K0 t

theorem headline (investment depreciation capital δ K0 : ℝ) (t : ℕ) :
    (0 ≤ replacementGap investment depreciation capital ↔
      depreciation * capital ≤ investment) ∧
    CapacityReplacement.K δ (δ * K0) K0 t = K0 :=
  ⟨replacement_covered_iff investment depreciation capital,
   cited_leg δ K0 t⟩

theorem witness_concrete :
    replacementGap 10 (1 / 10) 100 = 0 ∧ retainedProfit 50 10 = 40 := by
  unfold replacementGap retainedProfit; norm_num

#print axioms FirmProductionAndInvestmentChoice.retainedProfit
#print axioms FirmProductionAndInvestmentChoice.replacementGap
#print axioms FirmProductionAndInvestmentChoice.replacement_covered_iff
#print axioms FirmProductionAndInvestmentChoice.retained_add_investment
#print axioms FirmProductionAndInvestmentChoice.underinvestment_NEGATIVE
#print axioms FirmProductionAndInvestmentChoice.cited_leg
#print axioms FirmProductionAndInvestmentChoice.headline
#print axioms FirmProductionAndInvestmentChoice.witness_concrete

end

end FirmProductionAndInvestmentChoice
