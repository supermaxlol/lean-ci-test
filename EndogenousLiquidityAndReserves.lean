/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousLiquidityDemand

/-!
# EndogenousLiquidityAndReserves (Stage 1570)

TEER roadmap 1517--1616, Stage 1570: `EndogenousLiquidityAndReserves`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `EndogenousLiquidityDemand.optimal_balance` (imported from `EndogenousLiquidityDemand`): it is the optimal-balance bundle: quadratic cost decomposition, optimal cost, optimality and the first-order condition. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: witness economy at need `30`: optimal balance `29`, optimal cost `59`.

**NEGATIVE.** `zero_shortage_penalty_NEGATIVE` is a same-model hypothesis-drop counterexample: zero shortage penalty makes the first-order condition read `0 = 2`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `zero_shortage_penalty_NEGATIVE` above. Composition: the `headline` proof applies `EndogenousLiquidityDemand.optimal_balance`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `zero_shortage_penalty_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `LiquidityPosition`, `liquidityGap`; replaced `reserves_below_need_NEGATIVE` with `zero_shortage_penalty_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `EndogenousLiquidityDemand.optimal_balance` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `EndogenousLiquidityDemand`: `EndogenousLiquidityDemand.optimal_balance`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving liquidity parameters from the canonical economy; this remains a duplicate bridge.

**Not claimed.** No new proof of `EndogenousLiquidityDemand.optimal_balance`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace EndogenousLiquidityAndReserves

/-- Headline bridge/interface corollary: applies
`EndogenousLiquidityDemand.optimal_balance` to the same objects. -/
theorem headline {e : EndogenousLiquidityDemand.LiquidityEconomy} (h1 : 0 < e.shortagePenalty) :
    ∀ (N : ℝ), (∀ (m : ℝ), EndogenousLiquidityDemand.totalCost e N m = e.opportunityCost * N - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) + e.shortagePenalty / 2 * (m - EndogenousLiquidityDemand.optimalBalance e N) ^ 2) ∧ EndogenousLiquidityDemand.optimalCost e N = e.opportunityCost * N - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) ∧ (∀ (m : ℝ), EndogenousLiquidityDemand.optimalCost e N ≤ EndogenousLiquidityDemand.totalCost e N m) ∧ (∀ (m : ℝ), m ≠ EndogenousLiquidityDemand.optimalBalance e N → EndogenousLiquidityDemand.optimalCost e N < EndogenousLiquidityDemand.totalCost e N m) ∧ e.shortagePenalty * (N - EndogenousLiquidityDemand.optimalBalance e N) = e.opportunityCost :=
  (@EndogenousLiquidityDemand.optimal_balance e h1)
/-- NEGATIVE (hypothesis drop): setting the shortage penalty to
`0` in the witness economy breaks the positivity hypothesis, and
the first-order conclusion `penalty * (need - optimal balance) =
opportunity cost` fails as `0 = 2`. -/
theorem zero_shortage_penalty_NEGATIVE :
    (¬ (0 : ℝ) < ({ EndogenousLiquidityDemand.witnessEconomy with
          shortagePenalty := 0 } :
        EndogenousLiquidityDemand.LiquidityEconomy).shortagePenalty) ∧
      ¬ (({ EndogenousLiquidityDemand.witnessEconomy with
            shortagePenalty := 0 } :
          EndogenousLiquidityDemand.LiquidityEconomy).shortagePenalty
          * (30 - EndogenousLiquidityDemand.optimalBalance
              { EndogenousLiquidityDemand.witnessEconomy with
                shortagePenalty := 0 } 30)
        = ({ EndogenousLiquidityDemand.witnessEconomy with
              shortagePenalty := 0 } :
            EndogenousLiquidityDemand.LiquidityEconomy).opportunityCost) := by
  constructor <;>
    norm_num [EndogenousLiquidityDemand.witnessEconomy,
      EndogenousLiquidityDemand.optimalBalance]

/-- Non-vacuity witness: the imported witness economy has shortage
penalty `2` and opportunity cost `2`; at need `30` the headline
bundle holds, the optimal balance is `29` and optimal cost is
`59`. -/
theorem witness_concrete :
    (∀ m : ℝ, EndogenousLiquidityDemand.totalCost
          EndogenousLiquidityDemand.witnessEconomy 30 m
        = EndogenousLiquidityDemand.witnessEconomy.opportunityCost * 30
          - EndogenousLiquidityDemand.witnessEconomy.opportunityCost ^ 2
            / (2 * EndogenousLiquidityDemand.witnessEconomy.shortagePenalty)
          + EndogenousLiquidityDemand.witnessEconomy.shortagePenalty / 2
            * (m - EndogenousLiquidityDemand.optimalBalance
                EndogenousLiquidityDemand.witnessEconomy 30) ^ 2) ∧
      EndogenousLiquidityDemand.optimalCost
          EndogenousLiquidityDemand.witnessEconomy 30 = 59 ∧
      EndogenousLiquidityDemand.optimalBalance
          EndogenousLiquidityDemand.witnessEconomy 30 = 29 := by
  have hpen : 0 < EndogenousLiquidityDemand.witnessEconomy.shortagePenalty :=
    EndogenousLiquidityDemand.witness_concrete.2.2.2.2.2.2.2.1
  have h := headline (e := EndogenousLiquidityDemand.witnessEconomy) hpen 30
  refine ⟨h.1, ?_, by
    norm_num [EndogenousLiquidityDemand.witnessEconomy,
      EndogenousLiquidityDemand.optimalBalance]⟩
  rw [h.2.1]
  norm_num [EndogenousLiquidityDemand.witnessEconomy]

end EndogenousLiquidityAndReserves

#print axioms EndogenousLiquidityAndReserves.headline
#print axioms EndogenousLiquidityAndReserves.zero_shortage_penalty_NEGATIVE
#print axioms EndogenousLiquidityAndReserves.witness_concrete
