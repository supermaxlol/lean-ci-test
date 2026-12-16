/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousMoney
import DynamicSettlement

/-!
# Money / banking / settlement (Stage 1730)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no separate draft. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Money price return is derived, not supplied: `price t / price (t+1) = ret G μ = G / (1 + μ)` (`money_price_return`, composing `EndogenousMoney.price_return`). Settlement waterfall pays exactly `min Pool cs.sum` (`settlement_waterfall_total`, composing `DynamicSettlement.waterfall_total`), stated as a separate leg. Banking intermediation (deposit creation, reserve choice, lender-of-last-resort) has no base module; adding supplied bank balance-sheet fields to join money, settlement and the joint tuple would breach the kill criterion.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Money growth `μ`, population growth `G`, initial stock/balances; settlement pool and claims list | Supplied (base hypotheses/fields) |
| Price return `ret G μ`; waterfall total | Derived in-proof from the named base theorem |
| Banking intermediation equilibrium; identification of settlement pool with money stock or joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `money_growth_dilutes_NEGATIVE`: at `G = 2, μ = 1` the return is `1 ≠ 2` -- money growth dilutes the return below population growth; positive nominal growth is not a free real return.

**Non-vacuity.** `witness_concrete`: `ret 2 1 = 1` and a pool of `5` against claims `[3, 4]` settles `5` in total.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace MoneyBankingSettlement

/-- **Headline (BRIDGE).** Derived money price return,
`EndogenousMoney.price_return` composed in-proof. -/
theorem money_price_return (M0 N0 G μ m : ℝ) (hM : 0 < M0)
    (hN : 0 < N0) (hG : 0 < G) (hμ : -1 < μ) (hm : 0 < m) (t : ℕ) :
    EndogenousMoney.price M0 N0 G μ m t /
        EndogenousMoney.price M0 N0 G μ m (t + 1)
      = EndogenousMoney.ret G μ :=
  EndogenousMoney.price_return M0 N0 G μ m hM hN hG hμ hm t

/-- **Separate settlement leg (not identified with the money
stock).** Waterfall total from `DynamicSettlement.waterfall_total`. -/
theorem settlement_waterfall_total (Pool : ℕ) (cs : List ℕ) :
    (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum :=
  DynamicSettlement.waterfall_total Pool cs

/-- **NEGATIVE.** Money growth dilutes: return at `G = 2, μ = 1`
is `1`, not `2`. -/
theorem money_growth_dilutes_NEGATIVE :
    EndogenousMoney.ret 2 1 = 1 ∧ EndogenousMoney.ret 2 1 ≠ 2 := by
  norm_num [EndogenousMoney.ret]

/-- **Non-vacuity witness.** Return and settlement numbers. -/
theorem witness_concrete :
    EndogenousMoney.ret 2 1 = 1 ∧
      (FinancingClaims.waterfall 5 [3, 4]).sum = 5 := by
  refine ⟨by norm_num [EndogenousMoney.ret], ?_⟩
  rw [settlement_waterfall_total]
  norm_num

end MoneyBankingSettlement

#print axioms MoneyBankingSettlement.money_price_return
#print axioms MoneyBankingSettlement.settlement_waterfall_total
#print axioms MoneyBankingSettlement.money_growth_dilutes_NEGATIVE
#print axioms MoneyBankingSettlement.witness_concrete
