/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PaymentMediaAndSettlementEquilibrium
import PriceLevelAndInflationDynamics
import DebtIndependentMonetaryEquilibrium
import ESCIntegratedSettlementEquilibrium
import DynamicSettlement

/-!
# Banking re-entry negative (Stage 1762)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§3, proposed stage 1762; the Stage 1730
bridge output is not imported -- no separate draft is imported).
This file composes exact named published base theorems in-proof; it
redefines no money, settlement or equilibrium predicate. Legs are
stated as separate theorems and are never conjoined into one
banking, coexistence or joint-equilibrium claim.

**Headline.** What is proved is that the intermediary layers in
the base do not create the thing a bank would need to create.
Netting does not create settlement value: net obligations stay
positive and the netting saving stays below payment volume
(`netting_does_not_create_leg`, Stage 1379
`PaymentMediaAndSettlementEquilibrium.netting_does_not_create_NEGATIVE`),
while the settlement bundle itself settles exactly the payment
volume with non-positive redemption shortfall
(`settlement_bundle_leg`, Stage 1379
`settlement_equilibrium_bundle`). The price level is pinned by
stock, velocity and output (`price_level_leg`, Stage 1380
`PriceLevelAndInflationDynamics.price_level_formation`), and
debt-independent settlement capacity at the clearing price is
`settlementEfficiency * liquidityNeed`, a real quantity
(`settlement_capacity_leg`, Stage 1381
`DebtIndependentMonetaryEquilibrium.settlement_feasibility`).
Inside ESC settlement, changing the escrow coordinate does not
change successor cash (`escrow_not_cash_leg`, Stage 1346
`ESCIntegratedSettlementEquilibrium.negative_escrow_not_cash`):
a ledger/escrow entry is not cash. The waterfall pays exactly
`min Pool cs.sum` (`waterfall_leg`, Stage 1104
`DynamicSettlement.waterfall_total`), stated as a separate leg.

**Kill criterion applied.** Deposit creation, a bank balance
sheet, maturity transformation, bank runs, lender-of-last-resort
and incumbent-banking coexistence have no base module (`bank` is
absent from the manifest). Modelling any of them -- and therefore
proving either exclusion of banking re-entry or a coexistence
equilibrium -- would need supplied bank fields joined to the
settlement legs and the joint tuple. That is a new supplied field,
so both the exclusion claim and the coexistence claim are PARTIAL
and the stage stops at the non-creation legs above. In particular
this file does **not** prove that deposit-credit cannot re-enter
through an intermediary outside the named base predicates.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Payment economy, price economy, monetary economy fields; ESC package; pool and claims list | Supplied (base hypotheses/fields) |
| Netting non-creation; settled volume and shortfall bounds | Derived in-proof from Stage 1379 named theorems |
| Price-level identity | Derived in-proof from Stage 1380 named theorem |
| Settlement capacity identity; money non-creation NEGATIVE | Derived in-proof from Stage 1381 named theorems |
| Escrow-entry-is-not-cash; waterfall total | Derived in-proof from Stage 1346 / 1104 named theorems |
| Bank balance sheet, deposit creation, maturity transformation, exclusion of re-entry, coexistence/transition equilibrium | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `money_does_not_create_resources_NEGATIVE` (Stage
1381): if the savings pool falls short of investment need, no
money supply or price level makes the economy an equilibrium --
nominal creation does not repair a real shortfall.

**Non-vacuity.** `witness_concrete`: a pool of `5` against claims
`[3, 4]` settles `5` in total, and the Stage 1381 witness economy
has positive money supply.

**Status: PARTIAL (BRIDGE).** The non-creation legs are exact;
banking re-entry exclusion/coexistence is not discharged and must
not be quoted as closed.
-/

namespace BankingReentryNegative

/-- **Settlement bundle leg (Stage 1379).** Settled volume equals
payment volume and redemption shortfall is non-positive. -/
theorem settlement_bundle_leg
    {e : PaymentMediaAndSettlementEquilibrium.PaymentEconomy}
    (hT : 0 < e.paymentVolume) (hv : 0 < e.turnoverRate)
    (hb : 0 < e.acceptanceBenefit)
    (hcost : 0 < e.acceptanceCost +
      PaymentMediaAndSettlementEquilibrium.expectedLossRate e)
    (hben : e.acceptanceCost +
        PaymentMediaAndSettlementEquilibrium.expectedLossRate e
      < e.acceptanceBenefit)
    (hq0 : 0 ≤ e.nettingShare) (hq1 : e.nettingShare ≤ 1)
    (hback : PaymentMediaAndSettlementEquilibrium.requiredStock e 1
      ≤ e.reserveBacking)
    (hfee : PaymentMediaAndSettlementEquilibrium.breakEvenFee e 1
        (PaymentMediaAndSettlementEquilibrium.requiredStock e 1)
      ≤ e.settlementFee) :
    PaymentMediaAndSettlementEquilibrium.settledVolume e 1
        (PaymentMediaAndSettlementEquilibrium.requiredStock e 1)
      = e.paymentVolume ∧
    PaymentMediaAndSettlementEquilibrium.redemptionShortfall e
        (PaymentMediaAndSettlementEquilibrium.requiredStock e 1)
      ≤ 0 := by
  have h := PaymentMediaAndSettlementEquilibrium.settlement_equilibrium_bundle
    hT hv hb hcost hben hq0 hq1 hback hfee
  exact ⟨h.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **Netting non-creation leg (Stage 1379).** Net obligations stay
positive; netting saving stays below payment volume. -/
theorem netting_does_not_create_leg
    {e : PaymentMediaAndSettlementEquilibrium.PaymentEconomy}
    (hT : 0 < e.paymentVolume) (hq0 : 0 ≤ e.nettingShare)
    (hq1 : e.nettingShare < 1) :
    0 < PaymentMediaAndSettlementEquilibrium.netObligations e ∧
      PaymentMediaAndSettlementEquilibrium.nettingSaving e
        < e.paymentVolume := by
  have h :=
    PaymentMediaAndSettlementEquilibrium.netting_does_not_create_NEGATIVE
      hT hq0 hq1
  exact ⟨h.1, h.2.1⟩

/-- **Price-level leg (Stage 1380).** Price level times real output
equals money stock times velocity. -/
theorem price_level_leg
    {e : PriceLevelAndInflationDynamics.PriceEconomy}
    (hM : 0 < e.moneyStock) (hY : 0 < e.realOutput)
    (hV : 0 < e.velocity) :
    PriceLevelAndInflationDynamics.priceLevel e * e.realOutput
      = e.moneyStock * e.velocity :=
  (PriceLevelAndInflationDynamics.price_level_formation hM hY hV).2.1

/-- **Settlement capacity leg (Stage 1381).** Capacity at the
clearing price is efficiency times liquidity need. -/
theorem settlement_capacity_leg
    {e : DebtIndependentMonetaryEquilibrium.MonetaryEconomy}
    (hM : 0 < e.moneySupply) (hL : 0 < e.liquidityNeed)
    (hA : 0 < e.settlementEfficiency)
    (hT : 0 < e.transactionVolume) :
    DebtIndependentMonetaryEquilibrium.settlementCapacity e
        (DebtIndependentMonetaryEquilibrium.clearingPrice e)
      = e.settlementEfficiency * e.liquidityNeed :=
  (DebtIndependentMonetaryEquilibrium.settlement_feasibility
    hM hL hA hT).2.2.1

/-- **Escrow-is-not-cash leg (Stage 1346).** Changing the escrow
coordinate leaves successor cash unchanged. -/
theorem escrow_not_cash_leg {P J H : Type*} [DecidableEq P]
    [Fintype P] [Fintype J] [Fintype H] [Nonempty H]
    (pkg : ESCIntegratedSettlementEquilibrium.SettlementPackage
      P J H) (x : ℝ) :
    (ESCBookBudgetDynamics.stepStocks
        (ESCIntegratedSettlementEquilibrium.psiOf pkg)
        pkg.quantities { pkg.stocks with escrow := x }).cash
      = (ESCIntegratedSettlementEquilibrium.successorOf pkg).cash :=
  ESCIntegratedSettlementEquilibrium.negative_escrow_not_cash pkg x

/-- **Separate waterfall leg (Stage 1104).** Waterfall total is
`min Pool cs.sum`; not identified with any money stock above. -/
theorem waterfall_leg (Pool : ℕ) (cs : List ℕ) :
    (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum :=
  DynamicSettlement.waterfall_total Pool cs

/-- **NEGATIVE (Stage 1381).** A real savings shortfall cannot be
repaired by any money supply or price level. -/
theorem money_does_not_create_resources_NEGATIVE
    {e : DebtIndependentMonetaryEquilibrium.MonetaryEconomy}
    (hgap : e.savingsPool < e.investmentNeed) :
    ∀ M : ℝ, ∀ P : ℝ, ∀ θ : ℝ,
      ¬ DebtIndependentMonetaryEquilibrium.IsEquilibrium
        { e with moneySupply := M, priceLevel := P } P θ :=
  (DebtIndependentMonetaryEquilibrium.money_does_not_create_real_resources_NEGATIVE
    hgap).2.2

/-- **Non-vacuity witness.** Waterfall numbers and positive witness
money supply. -/
theorem witness_concrete :
    (FinancingClaims.waterfall 5 [3, 4]).sum = 5 ∧
      0 < DebtIndependentMonetaryEquilibrium.witnessEconomy.moneySupply := by
  refine ⟨?_,
    DebtIndependentMonetaryEquilibrium.witness_concrete.1⟩
  rw [waterfall_leg]
  norm_num

end BankingReentryNegative

#print axioms BankingReentryNegative.settlement_bundle_leg
#print axioms BankingReentryNegative.netting_does_not_create_leg
#print axioms BankingReentryNegative.price_level_leg
#print axioms BankingReentryNegative.settlement_capacity_leg
#print axioms BankingReentryNegative.escrow_not_cash_leg
#print axioms BankingReentryNegative.waterfall_leg
#print axioms
  BankingReentryNegative.money_does_not_create_resources_NEGATIVE
#print axioms BankingReentryNegative.witness_concrete
