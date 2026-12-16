/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CrossBorderOwnershipAndSettlement

/-!
# Foreign interest arbitrage (Stage 1763)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §4): interest-bearing foreign inflow
against the interest-free regime, composing the exact published
base `CrossBorderOwnershipAndSettlement` (Stage 1404; trade /
exchange-rate / open-economy legs 1402, 1403, 1406 and the 1731
bridge are cited, not reproved). No equilibrium predicate is
redefined and no separate draft is imported.

**Headline.** An extra foreign inflow `extra` (foreign currency)
is not free funding: it raises the overall balance by exactly
`extra` unless offset, and the exact offset is a repatriation
obligation of `extra` foreign currency, i.e. `nominalRate * extra`
at home (`inflow_offset_by_repatriation`, composing
`CrossBorderOwnershipAndSettlement.balance_of_payments` and
`investment_flows`). So an interest-bearing inflow that must be
serviced and repaid enters the interest-free regime only together
with an equal counterpart outflow; the arbitrage has no
balance-of-payments free lunch. The split of that obligation into
principal versus foreign interest is not separated here.

**Kill criterion applied.** The foreign interest rate, the supply
of foreign capital, any capital-flow control, and the
identification of these flows with the Stage 1656/1716 joint
tuple would each be a new supplied field; they are labelled
PARTIAL below and the stage stops there.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Cross-border system fields (flows, rate, reserves) | Supplied (base structure) |
| Extra inflow `extra`, positivity of `nominalRate` | Supplied hypotheses |
| Exact counterpart obligation `nominalRate * extra` | Derived in-proof from the named base theorems |
| Foreign interest rate / inflow supply / sudden-stop dynamics; identification with joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `inflow_without_offset_NEGATIVE`: at zero overall
balance, a positive extra inflow with no offsetting repatriation
or trade surplus makes the overall balance strictly positive --
external balance cannot be kept while absorbing the inflow for
free.

**Non-vacuity.** `witness_concrete`: base witness overall balance
is `40`, and `50` after an extra inflow of `10`.

**Status: PARTIAL.** The counterpart-obligation identity is exact;
the foreign-rate, capital-supply and tuple-identification
residuals above are not discharged.
-/

namespace ForeignInterestArbitrage

open CrossBorderOwnershipAndSettlement

/-- **Headline.** Extra foreign inflow `extra` is exactly offset
by raising home repatriation by `nominalRate * extra`: the
overall balance is unchanged. Composes `balance_of_payments`
(overall = trade + capital + income - repatriation, repatriation
foreign = home / rate) with `investment_flows` (capital balance
is inflow less outflow). -/
theorem inflow_offset_by_repatriation (s : CrossBorderSystem)
    {extra : ℝ} (hrate : 0 < s.nominalRate) :
    overallBalanceForeign
        { s with
          investmentInflowForeign :=
            s.investmentInflowForeign + extra
          repatriationHome :=
            s.repatriationHome + s.nominalRate * extra }
      = overallBalanceForeign s := by
  have hbal := (balance_of_payments s).1
  have hcap := (investment_flows s).1
  have hrep := (balance_of_payments s).2.2.2.2.2
  simp only [overallBalanceForeign, tradeBalanceForeign,
    capitalBalanceForeign, incomeReceiptsForeign,
    repatriationForeign, foreignValueOf]
  field_simp
  ring

/-- **NEGATIVE.** Unoffset positive inflow breaks external
balance by exactly the inflow amount. -/
theorem inflow_without_offset_NEGATIVE (s : CrossBorderSystem)
    {extra : ℝ} (hextra : 0 < extra)
    (hzero : overallBalanceForeign s = 0) :
    overallBalanceForeign
        { s with
          investmentInflowForeign :=
            s.investmentInflowForeign + extra }
      = extra ∧
    overallBalanceForeign
        { s with
          investmentInflowForeign :=
            s.investmentInflowForeign + extra } ≠ 0 := by
  have h : overallBalanceForeign
        { s with
          investmentInflowForeign :=
            s.investmentInflowForeign + extra }
      = overallBalanceForeign s + extra := by
    simp only [overallBalanceForeign, tradeBalanceForeign,
      capitalBalanceForeign, incomeReceiptsForeign,
      repatriationForeign, foreignValueOf]
    ring
  rw [h, hzero, zero_add]
  exact ⟨rfl, ne_of_gt hextra⟩

/-- **Non-vacuity witness.** Base witness balances `40`, then
`50` after an extra inflow of `10`. -/
theorem witness_concrete :
    overallBalanceForeign witnessSystem = 40 ∧
    overallBalanceForeign
        { witnessSystem with
          investmentInflowForeign :=
            witnessSystem.investmentInflowForeign + 10 } = 50 := by
  norm_num [overallBalanceForeign, tradeBalanceForeign,
    capitalBalanceForeign, incomeReceiptsForeign,
    repatriationForeign, foreignValueOf, witnessSystem]

end ForeignInterestArbitrage

#print axioms ForeignInterestArbitrage.inflow_offset_by_repatriation
#print axioms ForeignInterestArbitrage.inflow_without_offset_NEGATIVE
#print axioms ForeignInterestArbitrage.witness_concrete
