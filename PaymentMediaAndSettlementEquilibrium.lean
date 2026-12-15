/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicSettlement
import EndogenousMoney
import ReserveChoice

/-!
# Payment media and settlement equilibrium (Stage 1379)

Roadmap 1367--1416, Stage 1379: how payment instruments are issued, accepted,
circulated and settled. The landed base has settlement of issued ownership units
financing investment and final settlement paths that never reverse
(`DynamicSettlement.settlement_path`, `distribution_total`, `waterfall_total`),
money balances held and worth their return (`EndogenousMoney.young_balances`,
`own_money`), and worst-case reserve coverage (`ReserveChoice.covers_iff`). What
it does not derive is the payment medium itself as an equilibrium object: an
instrument circulates only if people accept it, acceptance is worth more the more
others accept, its value is par only absent issuer risk, the stock needed to settle
a given volume depends on acceptance and turnover, and multilateral netting
economises final settlement liquidity without creating either acceptance or value.
This stage derives those objects and keeps the three roles apart: unit of account
(face value one), means of settlement (acceptance, circulation, netting, finality)
and financing (backing in productive assets whose return funds the issuer).

A `PaymentEconomy` has `paymentVolume` (gross obligations to settle per period),
`nettingShare` (fraction offset multilaterally before final settlement),
`turnoverRate` (times a unit of stock circulates per period),
`acceptanceBenefit` (convenience of accepting when everyone accepts),
`acceptanceCost` (handling and verification), `issuerRisk` (probability the
issuer fails to redeem at face), `recoveryRate` (fraction recovered if it does),
`reserveBacking` (productive assets held against the issued stock),
`settlementLag` (fraction of the period payments sit unsettled), `settlementFee`
and `operatingCost` per unit settled, and `backingReturn` earned on the backing.

Per unit of face value, expected redemption loss is `issuerRisk * (1 -
recoveryRate)`, so media value is one less that and the discount from par is
exactly that loss. Accepting at acceptance share `a` pays `acceptanceBenefit * a
- acceptanceCost - expectedLoss`: the network term is what makes acceptance a
coordination problem with a tipping threshold, a no-acceptance equilibrium and a
full-acceptance equilibrium at the same fundamentals. A stock `M` accepted by
share `a` settles `a * M * turnoverRate`, so settling gross volume `T` needs
stock `T / (a * turnoverRate)`. Netting leaves final settlement obligations
`(1 - nettingShare) * T`. The issuer earns fees plus the return on backing, pays
operating cost and provisions the expected redemption loss; the break-even fee is
where those meet. No interest-bearing debt appears anywhere: the medium is issued
against productive backing and priced by fee, risk and acceptance.

**Results.**

* `value_and_discount`: media value is `(1 - issuerRisk) + issuerRisk *
  recoveryRate`, the discount from par is exactly `issuerRisk * (1 -
  recoveryRate)`, value lies in `[0, 1]` for risk and recovery in `[0, 1]`, and
  par holds exactly when issuer risk is zero or recovery is full.
* `acceptance_threshold`: acceptance payoff factorises as `acceptanceBenefit *
  (a - threshold)` with `threshold = (acceptanceCost + expectedLoss) /
  acceptanceBenefit`; accepting pays exactly above the threshold, the threshold
  lies in `(0, 1)` exactly when cost plus loss lies in `(0, acceptanceBenefit)`,
  payoff at zero acceptance is `-(acceptanceCost + expectedLoss)` and at full
  acceptance is `acceptanceBenefit - acceptanceCost - expectedLoss`.
* `acceptance_equilibria`: when cost plus loss is positive but below the benefit,
  zero acceptance, full acceptance and the interior threshold are all acceptance
  equilibria at identical fundamentals. Circulation is selected, not implied.
* `circulation_and_required_stock`: the required stock settles exactly gross
  volume, settled volume scales exactly in acceptance, stock and turnover,
  doubling acceptance halves the required stock, and the required stock is
  positive and falls as turnover rises.
* `netting_and_settlement_liquidity`: net obligations plus netting saving equal
  gross volume, net is strictly below gross exactly when the netting share is
  positive, the net-to-gross ratio is `1 - nettingShare`, and netting changes
  neither media value, nor the acceptance threshold, nor the required stock.
* `backing_and_redemption`: backing ratio at least one exactly when backing
  covers the stock, the redemption shortfall is stock less backing, issuing more
  against fixed backing raises the shortfall unit for unit and lowers the ratio,
  and backing covering gross volume covers net obligations after netting.
* `settlement_finality_and_exposure`: in-flight unsettled value is
  `settlementLag * paymentVolume`, expected loss while unsettled is that times
  the expected loss rate, instant settlement zeroes the exposure, halving the
  lag halves it, and the lag does not move media value.
* `issuer_sustainability`: issuer profit is `(settlementFee - breakEvenFee) *
  settledVolume`, so profit is nonnegative exactly when the fee reaches the
  break-even fee; backing return raises profit by its full amount, a fee rise
  raises profit by the rise times settled volume, and when backing return covers
  the expected-loss provision the break-even fee is at most operating cost.
* `comparative_statics`: the acceptance threshold rises with acceptance cost and
  issuer risk and falls with recovery and benefit; the discount rises with risk
  and falls with recovery; required stock rises with volume and falls with
  acceptance; net obligations fall with the netting share. Exact magnitudes
  where the form allows.
* `settlement_equilibrium_bundle`: at full acceptance with the required stock,
  backing at least the stock and a fee at least break-even, the medium is an
  acceptance equilibrium settling exactly gross volume, net obligations do not
  exceed gross, there is no redemption shortfall, the backing ratio is at least
  one, acceptance payoff is positive and the issuer does not lose money.
* `issuance_without_acceptance_NEGATIVE` (NEGATIVE): at zero acceptance every
  stock settles zero and no stock settles a positive volume, and zero acceptance
  remains an equilibrium even when full acceptance would pay. Issuing a medium
  does not make it circulate.
* `par_not_guaranteed_NEGATIVE` (NEGATIVE): with positive issuer risk and
  incomplete recovery the medium trades below par even when backing covers the
  stock and settlement is instant. A backing ratio and fast finality, as
  modelled here, do not by themselves remove issuer risk.
* `netting_does_not_create_NEGATIVE` (NEGATIVE): with netting share below one,
  net obligations stay positive and the saving stays below gross volume, while
  gross volume, media value and the acceptance threshold are untouched by
  netting. Netting economises settlement liquidity; it creates neither
  acceptance nor value.
* `issuance_dilutes_backing_NEGATIVE` (NEGATIVE): issuing more against fixed
  backing strictly lowers the backing ratio and raises the shortfall by exactly
  the new issue, without moving media value or the acceptance threshold.
  Expanding the stock is not expanding its backing.
* `cited_settlement_legs`: landed legs cited whole --
  `DynamicSettlement.distribution_total`, `waterfall_total`,
  `EndogenousMoney.young_balances`, `own_money`, `ReserveChoice.covers_iff`.
* `witness_concrete`: non-vacuity at numbers (volume `120`, netting share `1 /
  4`, turnover `3`, benefit `1 / 2`, cost `1 / 10`, issuer risk `1 / 10`,
  recovery `1 / 2`, backing `50`, lag `1 / 5`, fee `1 / 50`, operating cost `1 /
  100`, backing return `1 / 25`): expected loss `1 / 20`, value `19 / 20`,
  threshold `3 / 10`, required stock `40` at full acceptance and `80` at half,
  net obligations `90`, saving `30`, backing ratio `5 / 4`, in-flight `24`,
  break-even fee `1 / 100` and issuer profit `6 / 5`.

**Supplied:** gross payment volume, netting share, turnover rate, acceptance
benefit and cost, issuer risk and recovery rate, reserve backing, settlement
lag, settlement fee, operating cost, and the return on backing assets.
**Derived:** expected redemption loss, media value and discount, the par
condition, acceptance payoff and tipping threshold, the three acceptance
equilibria, settled volume and required stock, net obligations and netting
saving, backing ratio and redemption shortfall, in-flight exposure and its
expected loss, issuer revenue, profit and break-even fee, every comparative
static, the settlement-equilibrium bundle, and all four NEGATIVEs.

**Built on.** `DynamicSettlement` (`distribution_total`, `waterfall_total`:
settled totals pay out exactly, by governance mix and by priority waterfall),
`EndogenousMoney` (`young_balances`, `own_money`: balances held are the money
stock and are worth their return), `ReserveChoice` (`covers_iff`: covering
every claims path needs capacity at least the largest claim). Every cited
statement is used as proved there, not re-derived. Neighbouring stages are
being drafted in parallel and are prose-cited only; nothing is imported from
them.

**Status: PARTIAL.** The scalar payment economy is complete as stated: one
medium, one acceptance share, one netting share, exact value, threshold, stock,
netting, backing and issuer-sustainability algebra. Not yet joined: competing
media and currency substitution, heterogeneous agents and acceptance networks
with structure, intraday liquidity queues and gridlock, credit and overdraft
inside the payment system, bankruptcy-remote segregated backing that would
actually remove issuer risk, endogenous turnover and netting share, dynamic
runs on the issuer, a general-equilibrium price level for the medium, and any
join to the landed general equilibrium.

**Not claimed.** No claim that the linear network benefit, the expected-loss
discount or the netting share describe any real payment system, stablecoin,
bank deposit or central-bank money; no optimal issuance, fee, reserve or
netting policy (the NEGATIVEs are sign and threshold statements inside the
model); no claim that full backing fails to give par under segregated custody,
which is not modelled; and no number about any real economy's payment volume,
velocity or discount. -/

noncomputable section

namespace PaymentMediaAndSettlementEquilibrium

open scoped BigOperators

/-- A scalar payment economy: gross payment volume, netting share, turnover rate, acceptance benefit,
acceptance cost, issuer risk, recovery rate, reserve backing, settlement lag, settlement fee, operating
cost, and the return on backing assets. Each field on its own line with its own type. -/
structure PaymentEconomy where
  paymentVolume : ℝ
  nettingShare : ℝ
  turnoverRate : ℝ
  acceptanceBenefit : ℝ
  acceptanceCost : ℝ
  issuerRisk : ℝ
  recoveryRate : ℝ
  reserveBacking : ℝ
  settlementLag : ℝ
  settlementFee : ℝ
  operatingCost : ℝ
  backingReturn : ℝ

#print axioms PaymentMediaAndSettlementEquilibrium.PaymentEconomy

/-- Expected redemption loss per unit of face value: issuer risk times the unrecovered fraction. -/
noncomputable def expectedLossRate (e : PaymentEconomy) : ℝ := e.issuerRisk * (1 - e.recoveryRate)

#print axioms PaymentMediaAndSettlementEquilibrium.expectedLossRate

/-- Media value per unit of face value: one less the expected redemption loss. Par is value one. -/
noncomputable def mediaValue (e : PaymentEconomy) : ℝ := 1 - expectedLossRate e

#print axioms PaymentMediaAndSettlementEquilibrium.mediaValue

/-- Discount from par per unit of face value: one less media value. -/
noncomputable def discount (e : PaymentEconomy) : ℝ := 1 - mediaValue e

#print axioms PaymentMediaAndSettlementEquilibrium.discount

/-- Acceptance payoff at acceptance share `a`: network benefit, less handling cost, less expected loss.
The benefit term is what makes acceptance a coordination problem. -/
noncomputable def acceptancePayoff (e : PaymentEconomy) (a : ℝ) : ℝ :=
  e.acceptanceBenefit * a - e.acceptanceCost - expectedLossRate e

#print axioms PaymentMediaAndSettlementEquilibrium.acceptancePayoff

/-- Acceptance tipping threshold: the share at which accepting exactly breaks even. -/
noncomputable def acceptanceThreshold (e : PaymentEconomy) : ℝ :=
  (e.acceptanceCost + expectedLossRate e) / e.acceptanceBenefit

#print axioms PaymentMediaAndSettlementEquilibrium.acceptanceThreshold

/-- An acceptance equilibrium: zero acceptance with nonpositive payoff, full acceptance with nonnegative
payoff, or an interior share at which accepting exactly breaks even. -/
def IsAcceptanceEquilibrium (e : PaymentEconomy) (a : ℝ) : Prop :=
  (a = 0 ∧ acceptancePayoff e a ≤ 0) ∨ (a = 1 ∧ 0 ≤ acceptancePayoff e a) ∨
    (0 < a ∧ a < 1 ∧ acceptancePayoff e a = 0)

#print axioms PaymentMediaAndSettlementEquilibrium.IsAcceptanceEquilibrium

/-- Net settlement obligations after multilateral netting: the unoffset fraction of gross volume. -/
noncomputable def netObligations (e : PaymentEconomy) : ℝ := (1 - e.nettingShare) * e.paymentVolume

#print axioms PaymentMediaAndSettlementEquilibrium.netObligations

/-- Netting saving: the offset fraction of gross volume that never needs final settlement liquidity. -/
noncomputable def nettingSaving (e : PaymentEconomy) : ℝ := e.nettingShare * e.paymentVolume

#print axioms PaymentMediaAndSettlementEquilibrium.nettingSaving

/-- Settled volume from stock `M` accepted by share `a`: acceptance times stock times turnover. -/
noncomputable def settledVolume (e : PaymentEconomy) (a : ℝ) (M : ℝ) : ℝ := a * M * e.turnoverRate

#print axioms PaymentMediaAndSettlementEquilibrium.settledVolume

/-- Required stock to settle gross volume at acceptance share `a`: volume over acceptance times turnover. -/
noncomputable def requiredStock (e : PaymentEconomy) (a : ℝ) : ℝ := e.paymentVolume / (a * e.turnoverRate)

#print axioms PaymentMediaAndSettlementEquilibrium.requiredStock

/-- In-flight unsettled value: the settlement-lag fraction of gross volume sitting unsettled. -/
noncomputable def inFlightExposure (e : PaymentEconomy) : ℝ := e.settlementLag * e.paymentVolume

#print axioms PaymentMediaAndSettlementEquilibrium.inFlightExposure

/-- Expected loss on in-flight value while it sits unsettled. -/
noncomputable def expectedSettlementLoss (e : PaymentEconomy) : ℝ := inFlightExposure e * expectedLossRate e

#print axioms PaymentMediaAndSettlementEquilibrium.expectedSettlementLoss

/-- Backing ratio of stock `M`: reserve backing over stock issued. One is full backing. -/
noncomputable def backingRatio (e : PaymentEconomy) (M : ℝ) : ℝ := e.reserveBacking / M

#print axioms PaymentMediaAndSettlementEquilibrium.backingRatio

/-- Redemption shortfall of stock `M`: stock less backing. Positive means under-backed. -/
noncomputable def redemptionShortfall (e : PaymentEconomy) (M : ℝ) : ℝ := M - e.reserveBacking

#print axioms PaymentMediaAndSettlementEquilibrium.redemptionShortfall

/-- Issuer fee revenue at acceptance `a` and stock `M`: fee times settled volume. -/
noncomputable def issuerRevenue (e : PaymentEconomy) (a : ℝ) (M : ℝ) : ℝ :=
  e.settlementFee * settledVolume e a M

#print axioms PaymentMediaAndSettlementEquilibrium.issuerRevenue

/-- Issuer profit: fee revenue plus return on backing, less operating cost and the expected-loss
provision on the stock. The backing is productive assets, not interest-bearing debt. -/
noncomputable def issuerProfit (e : PaymentEconomy) (a : ℝ) (M : ℝ) : ℝ :=
  issuerRevenue e a M + e.backingReturn * e.reserveBacking
    - e.operatingCost * settledVolume e a M - expectedLossRate e * M

#print axioms PaymentMediaAndSettlementEquilibrium.issuerProfit

/-- Break-even settlement fee at acceptance `a` and stock `M`: operating cost plus the expected-loss
provision net of backing return, per unit settled. -/
noncomputable def breakEvenFee (e : PaymentEconomy) (a : ℝ) (M : ℝ) : ℝ :=
  e.operatingCost + (expectedLossRate e * M - e.backingReturn * e.reserveBacking)
    / settledVolume e a M

#print axioms PaymentMediaAndSettlementEquilibrium.breakEvenFee

/-- **Media value and the discount from par.** Value is the probability-weighted redemption
`(1 - issuerRisk) + issuerRisk * recoveryRate`, the discount is exactly the expected loss
`issuerRisk * (1 - recoveryRate)`, value lies between zero and one when risk and recovery do, and par
holds exactly when there is no issuer risk or recovery is full. A payment medium is worth its redemption,
not its face. -/
theorem value_and_discount {e : PaymentEconomy} (hθ0 : 0 ≤ e.issuerRisk)
    (hθ1 : e.issuerRisk ≤ 1) (hρ0 : 0 ≤ e.recoveryRate) (hρ1 : e.recoveryRate ≤ 1) :
    mediaValue e = (1 - e.issuerRisk) + e.issuerRisk * e.recoveryRate ∧
    discount e = e.issuerRisk * (1 - e.recoveryRate) ∧ 0 ≤ discount e ∧
    mediaValue e ≤ 1 ∧ 0 ≤ mediaValue e ∧
    (mediaValue e = 1 ↔ e.issuerRisk = 0 ∨ e.recoveryRate = 1) ∧
    (e.issuerRisk < 1 → 0 < mediaValue e) := by
  have hloss : 0 ≤ expectedLossRate e := by
    unfold expectedLossRate
    exact mul_nonneg hθ0 (by linarith)
  have hlossle : expectedLossRate e ≤ 1 := by
    unfold expectedLossRate
    nlinarith [mul_nonneg hθ0 hρ0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - e.issuerRisk)
      (by linarith : (0:ℝ) ≤ 1 - e.recoveryRate)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mediaValue expectedLossRate
    ring
  · unfold discount mediaValue expectedLossRate
    ring
  · unfold discount mediaValue
    linarith
  · unfold mediaValue
    linarith
  · unfold mediaValue
    linarith
  · unfold mediaValue expectedLossRate
    constructor
    · intro h
      have hprod : e.issuerRisk * (1 - e.recoveryRate) = 0 := by linarith
      rw [mul_eq_zero] at hprod
      cases hprod with
      | inl h0 => exact Or.inl h0
      | inr h1 => exact Or.inr (by linarith)
    · intro h
      cases h with
      | inl h0 => rw [h0]; ring
      | inr h1 => rw [h1]; ring
  · intro hθ
    unfold mediaValue expectedLossRate
    nlinarith [mul_nonneg hθ0 hρ0]

#print axioms PaymentMediaAndSettlementEquilibrium.value_and_discount

/-- **The acceptance threshold.** Acceptance payoff factorises around the tipping threshold
`(acceptanceCost + expectedLoss) / acceptanceBenefit`: accepting pays exactly when the acceptance share
exceeds the threshold, breaks even exactly at it, and the threshold is interior exactly when cost plus
expected loss is positive but below the full-acceptance benefit. Payoff at zero acceptance is the negative
of cost plus loss; at full acceptance it is benefit less cost less loss. -/
theorem acceptance_threshold {e : PaymentEconomy} (hb : 0 < e.acceptanceBenefit) :
    (∀ a : ℝ, acceptancePayoff e a
        = e.acceptanceBenefit * (a - acceptanceThreshold e)) ∧
    (∀ a : ℝ, 0 < acceptancePayoff e a ↔ acceptanceThreshold e < a) ∧
    (∀ a : ℝ, acceptancePayoff e a = 0 ↔ a = acceptanceThreshold e) ∧
    (0 < acceptanceThreshold e ↔ 0 < e.acceptanceCost + expectedLossRate e) ∧
    (acceptanceThreshold e < 1
      ↔ e.acceptanceCost + expectedLossRate e < e.acceptanceBenefit) ∧
    acceptancePayoff e 0 = -(e.acceptanceCost + expectedLossRate e) ∧
    acceptancePayoff e 1
      = e.acceptanceBenefit - e.acceptanceCost - expectedLossRate e := by
  have hbne : e.acceptanceBenefit ≠ 0 := ne_of_gt hb
  have hfact : ∀ a : ℝ, acceptancePayoff e a
      = e.acceptanceBenefit * (a - acceptanceThreshold e) := by
    intro a
    unfold acceptancePayoff acceptanceThreshold
    field_simp
    ring
  refine ⟨hfact, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hfact a]
    constructor
    · intro h
      by_contra hle
      push_neg at hle
      have hnonpos : e.acceptanceBenefit * (a - acceptanceThreshold e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
      linarith
    · intro h
      exact mul_pos hb (by linarith)
  · intro a
    rw [hfact a]
    constructor
    · intro h
      cases (mul_eq_zero.mp h) with
      | inl h0 => exact absurd h0 hbne
      | inr h1 => linarith
    · intro h
      rw [h]
      ring
  · unfold acceptanceThreshold
    constructor
    · intro h
      by_contra hle
      push_neg at hle
      have hnonpos : (e.acceptanceCost + expectedLossRate e) / e.acceptanceBenefit ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hb.le
      linarith
    · intro h
      exact div_pos h hb
  · unfold acceptanceThreshold
    rw [div_lt_one hb]
  · unfold acceptancePayoff
    ring
  · unfold acceptancePayoff
    ring

#print axioms PaymentMediaAndSettlementEquilibrium.acceptance_threshold

/-- **Multiple acceptance equilibria.** When acceptance cost plus expected loss is positive but below the
full-acceptance benefit, zero acceptance, full acceptance and the interior tipping threshold are all
acceptance equilibria at identical fundamentals. Whether the medium circulates is a coordination outcome:
the same instrument, fee, backing and risk support both a circulating and a non-circulating equilibrium. -/
theorem acceptance_equilibria {e : PaymentEconomy} (hb : 0 < e.acceptanceBenefit)
    (hcost : 0 < e.acceptanceCost + expectedLossRate e)
    (hben : e.acceptanceCost + expectedLossRate e < e.acceptanceBenefit) :
    IsAcceptanceEquilibrium e 0 ∧ IsAcceptanceEquilibrium e 1 ∧
    IsAcceptanceEquilibrium e (acceptanceThreshold e) ∧
    0 < acceptanceThreshold e ∧ acceptanceThreshold e < 1 ∧
    acceptancePayoff e 0 < 0 ∧ 0 < acceptancePayoff e 1 := by
  have hthr := acceptance_threshold (e := e) hb
  have hpos : 0 < acceptanceThreshold e := hthr.2.2.2.1.mpr hcost
  have hlt : acceptanceThreshold e < 1 := hthr.2.2.2.2.1.mpr hben
  have hpay0 : acceptancePayoff e 0 < 0 := by
    rw [hthr.2.2.2.2.2.1]
    linarith
  have hpay1 : 0 < acceptancePayoff e 1 := by
    rw [hthr.2.2.2.2.2.2]
    linarith
  refine ⟨?_, ?_, ?_, hpos, hlt, hpay0, hpay1⟩
  · exact Or.inl ⟨rfl, hpay0.le⟩
  · exact Or.inr (Or.inl ⟨rfl, hpay1.le⟩)
  · refine Or.inr (Or.inr ⟨hpos, hlt, ?_⟩)
    exact (hthr.2.2.1 (acceptanceThreshold e)).mpr rfl

#print axioms PaymentMediaAndSettlementEquilibrium.acceptance_equilibria

/-- **Circulation and the required stock.** The required stock at acceptance `a` settles exactly gross
payment volume; settled volume scales exactly in acceptance, stock and turnover; doubling acceptance
halves the required stock; and the required stock is positive and strictly falls as turnover rises.
Circulation is acceptance times stock times turnover, so a medium nobody accepts needs an infinite stock
in the limit and settles nothing at any finite stock when acceptance is zero. -/
theorem circulation_and_required_stock {e : PaymentEconomy} (hT : 0 < e.paymentVolume)
    (hv : 0 < e.turnoverRate) :
    (∀ a : ℝ, a ≠ 0 → settledVolume e a (requiredStock e a) = e.paymentVolume) ∧
    (∀ a : ℝ, ∀ M : ℝ, 0 < a → settledVolume e (2 * a) M = 2 * settledVolume e a M ∧
      settledVolume e a (2 * M) = 2 * settledVolume e a M) ∧
    (∀ a : ℝ, 0 < a → requiredStock e (2 * a) = requiredStock e a / 2 ∧
      0 < requiredStock e a) ∧
    (∀ v₂ : ℝ, e.turnoverRate < v₂ →
      requiredStock { e with turnoverRate := v₂ } 1 < requiredStock e 1) ∧
    (∀ a₁ : ℝ, ∀ a₂ : ℝ, 0 < a₁ → a₁ < a₂ →
      requiredStock e a₂ < requiredStock e a₁) := by
  have hvne : e.turnoverRate ≠ 0 := ne_of_gt hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    unfold settledVolume requiredStock
    field_simp
  · intro a M _ha
    unfold settledVolume
    constructor <;> ring
  · intro a ha
    constructor
    · unfold requiredStock
      field_simp
      ring
    · unfold requiredStock
      exact div_pos hT (mul_pos ha hv)
  · intro v₂ hv₂
    have hv₂pos : 0 < v₂ := lt_trans hv hv₂
    show e.paymentVolume / (1 * v₂) < e.paymentVolume / (1 * e.turnoverRate)
    rw [one_mul, one_mul, div_lt_div_iff₀ hv₂pos hv]
    nlinarith [mul_lt_mul_of_pos_left hv₂ hT]
  · intro a₁ a₂ ha₁ ha
    have ha₂ : 0 < a₂ := lt_trans ha₁ ha
    unfold requiredStock
    rw [div_lt_div_iff₀ (mul_pos ha₂ hv) (mul_pos ha₁ hv)]
    have hmul : a₁ * e.turnoverRate < a₂ * e.turnoverRate :=
      mul_lt_mul_of_pos_right ha hv
    nlinarith [mul_lt_mul_of_pos_left hmul hT]

#print axioms PaymentMediaAndSettlementEquilibrium.circulation_and_required_stock

/-- **Netting and settlement liquidity.** Net obligations plus the netting saving equal gross volume; net
obligations are strictly below gross exactly when the netting share is positive; the net-to-gross ratio is
`1 - nettingShare`; net obligations are nonnegative for a share at most one; and raising the netting
share moves neither media value, nor the acceptance threshold, nor the required stock. Netting is a
settlement-liquidity technology, not an acceptance or valuation technology. -/
theorem netting_and_settlement_liquidity {e : PaymentEconomy} (hT : 0 < e.paymentVolume) :
    netObligations e + nettingSaving e = e.paymentVolume ∧
    (netObligations e < e.paymentVolume ↔ 0 < e.nettingShare) ∧
    netObligations e / e.paymentVolume = 1 - e.nettingShare ∧
    (e.nettingShare ≤ 1 → 0 ≤ netObligations e) ∧
    (∀ q₂ : ℝ, mediaValue { e with nettingShare := q₂ } = mediaValue e ∧
      acceptanceThreshold { e with nettingShare := q₂ } = acceptanceThreshold e ∧
      requiredStock { e with nettingShare := q₂ } 1 = requiredStock e 1 ∧
      netObligations { e with nettingShare := q₂ } = (1 - q₂) * e.paymentVolume) := by
  have hTne : e.paymentVolume ≠ 0 := ne_of_gt hT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold netObligations nettingSaving
    ring
  · unfold netObligations
    constructor
    · intro h
      by_contra hq
      push_neg at hq
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hq hT.le]
    · intro hq
      nlinarith [mul_pos hq hT]
  · unfold netObligations
    field_simp
  · intro hq
    unfold netObligations
    exact mul_nonneg (by linarith) hT.le
  · intro q₂
    refine ⟨rfl, rfl, rfl, rfl⟩

#print axioms PaymentMediaAndSettlementEquilibrium.netting_and_settlement_liquidity

/-- **Backing and redemption.** For a positive stock, the backing ratio is at least one exactly when
reserve backing covers the stock, the redemption shortfall is stock less backing and is nonpositive
exactly under full backing, issuing an extra amount against fixed backing raises the shortfall by exactly
that amount, and backing that covers gross volume also covers net obligations after netting. Backing is a
stock condition against the stock issued, not against the volume settled. -/
theorem backing_and_redemption {e : PaymentEconomy} (hT : 0 < e.paymentVolume)
    (hq0 : 0 ≤ e.nettingShare) (hq1 : e.nettingShare ≤ 1) :
    (∀ M : ℝ, 0 < M → (1 ≤ backingRatio e M ↔ M ≤ e.reserveBacking)) ∧
    (∀ M : ℝ, redemptionShortfall e M = M - e.reserveBacking ∧
      (redemptionShortfall e M ≤ 0 ↔ M ≤ e.reserveBacking)) ∧
    (∀ M : ℝ, ∀ Δ : ℝ, redemptionShortfall e (M + Δ)
        = redemptionShortfall e M + Δ) ∧
    (backingRatio e e.reserveBacking = 1 ∨ e.reserveBacking = 0) ∧
    (e.paymentVolume ≤ e.reserveBacking → netObligations e ≤ e.reserveBacking) ∧
    (∀ M : ℝ, M ≤ e.reserveBacking → redemptionShortfall e M ≤ 0 ∧
      netObligations e ≤ e.paymentVolume) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hM
    unfold backingRatio
    rw [le_div_iff₀ hM]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]
  · intro M
    unfold redemptionShortfall
    constructor
    · rfl
    · constructor <;> intro h <;> linarith
  · intro M Δ
    unfold redemptionShortfall
    ring
  · by_cases hR : e.reserveBacking = 0
    · exact Or.inr hR
    · left
      unfold backingRatio
      exact div_self hR
  · intro hcover
    unfold netObligations
    have hqT : 0 ≤ e.nettingShare * e.paymentVolume := mul_nonneg hq0 hT.le
    linarith [hqT, hcover]
  · intro M hM
    constructor
    · unfold redemptionShortfall
      linarith
    · unfold netObligations
      nlinarith [mul_nonneg hq0 hT.le]

#print axioms PaymentMediaAndSettlementEquilibrium.backing_and_redemption

/-- **Settlement finality and in-flight exposure.** In-flight unsettled value is the lag fraction of gross
volume, its expected loss is that exposure times the expected loss rate, instant settlement zeroes both,
halving the lag halves the exposure, exposure is below gross volume when the lag is below one, a shorter
lag strictly lowers expected settlement loss when volume and expected loss are positive, and the lag does
not move media value. Finality governs exposure while unsettled; it is not solvency. -/
theorem settlement_finality_and_exposure {e : PaymentEconomy} (hT : 0 < e.paymentVolume) :
    inFlightExposure e = e.settlementLag * e.paymentVolume ∧
    expectedSettlementLoss e
      = e.settlementLag * e.paymentVolume * expectedLossRate e ∧
    inFlightExposure { e with settlementLag := 0 } = 0 ∧
    expectedSettlementLoss { e with settlementLag := 0 } = 0 ∧
    inFlightExposure { e with settlementLag := e.settlementLag / 2 }
      = inFlightExposure e / 2 ∧
    (0 ≤ e.settlementLag → e.settlementLag < 1 → inFlightExposure e < e.paymentVolume) ∧
    (∀ ℓ₂ : ℝ, 0 < expectedLossRate e → ℓ₂ < e.settlementLag →
      expectedSettlementLoss { e with settlementLag := ℓ₂ }
        < expectedSettlementLoss e) ∧
    (∀ ℓ₂ : ℝ, mediaValue { e with settlementLag := ℓ₂ } = mediaValue e) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold expectedSettlementLoss inFlightExposure
    ring
  · show (0:ℝ) * e.paymentVolume = 0
    ring
  · show (0:ℝ) * e.paymentVolume * expectedLossRate e = 0
    ring
  · show e.settlementLag / 2 * e.paymentVolume
      = e.settlementLag * e.paymentVolume / 2
    ring
  · intro hℓ0 hℓ1
    unfold inFlightExposure
    nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - e.settlementLag) hT]
  · intro ℓ₂ hloss hℓ
    show ℓ₂ * e.paymentVolume * expectedLossRate e
      < e.settlementLag * e.paymentVolume * expectedLossRate e
    have hprod : 0 < e.paymentVolume * expectedLossRate e := mul_pos hT hloss
    nlinarith [mul_lt_mul_of_pos_right hℓ hprod]
  · intro ℓ₂
    rfl

#print axioms PaymentMediaAndSettlementEquilibrium.settlement_finality_and_exposure

/-- **Issuer sustainability and the break-even fee.** Issuer profit factorises as the fee margin over the
break-even fee times settled volume, so with positive settled volume the issuer does not lose money
exactly when the fee reaches break-even. Backing return raises profit by its full amount, a fee rise
raises profit by the rise times settled volume, an operating-cost rise lowers it likewise, and when the
return on backing covers the expected-loss provision the break-even fee is at most operating cost: a
medium backed by productive assets can be sustained by the backing's return rather than by fees alone. -/
theorem issuer_sustainability {e : PaymentEconomy} :
    (∀ a : ℝ, ∀ M : ℝ, settledVolume e a M ≠ 0 →
      issuerProfit e a M = (e.settlementFee - breakEvenFee e a M)
        * settledVolume e a M) ∧
    (∀ a : ℝ, ∀ M : ℝ, 0 < settledVolume e a M →
      (0 ≤ issuerProfit e a M ↔ breakEvenFee e a M ≤ e.settlementFee)) ∧
    (∀ a : ℝ, ∀ M : ℝ, issuerProfit { e with backingReturn := 0 } a M
        = issuerProfit e a M - e.backingReturn * e.reserveBacking) ∧
    (∀ a : ℝ, ∀ M : ℝ, ∀ Δ : ℝ,
      issuerProfit { e with settlementFee := e.settlementFee + Δ } a M
        = issuerProfit e a M + Δ * settledVolume e a M) ∧
    (∀ a : ℝ, ∀ M : ℝ, ∀ Δ : ℝ,
      issuerProfit { e with operatingCost := e.operatingCost + Δ } a M
        = issuerProfit e a M - Δ * settledVolume e a M) ∧
    (∀ a : ℝ, ∀ M : ℝ, 0 < settledVolume e a M →
      expectedLossRate e * M ≤ e.backingReturn * e.reserveBacking →
      breakEvenFee e a M ≤ e.operatingCost) := by
  have hfact : ∀ a : ℝ, ∀ M : ℝ, settledVolume e a M ≠ 0 →
      issuerProfit e a M = (e.settlementFee - breakEvenFee e a M)
        * settledVolume e a M := by
    intro a M hS
    unfold issuerProfit issuerRevenue breakEvenFee
    field_simp
    ring
  refine ⟨hfact, ?_, ?_, ?_, ?_, ?_⟩
  · intro a M hS
    rw [hfact a M hS (ne_of_gt hS)]
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      have hneg : (e.settlementFee - breakEvenFee e a M) * settledVolume e a M < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hS
      linarith
    · intro h
      exact mul_nonneg (by linarith) hS.le
  · intro a M
    show e.settlementFee * settledVolume e a M + 0 * e.reserveBacking
        - e.operatingCost * settledVolume e a M - expectedLossRate e * M
      = (e.settlementFee * settledVolume e a M
        + e.backingReturn * e.reserveBacking
        - e.operatingCost * settledVolume e a M - expectedLossRate e * M)
        - e.backingReturn * e.reserveBacking
    ring
  · intro a M Δ
    show (e.settlementFee + Δ) * settledVolume e a M
        + e.backingReturn * e.reserveBacking
        - e.operatingCost * settledVolume e a M - expectedLossRate e * M
      = (e.settlementFee * settledVolume e a M
        + e.backingReturn * e.reserveBacking
        - e.operatingCost * settledVolume e a M - expectedLossRate e * M)
        + Δ * settledVolume e a M
    ring
  · intro a M Δ
    show e.settlementFee * settledVolume e a M
        + e.backingReturn * e.reserveBacking
        - (e.operatingCost + Δ) * settledVolume e a M - expectedLossRate e * M
      = (e.settlementFee * settledVolume e a M
        + e.backingReturn * e.reserveBacking
        - e.operatingCost * settledVolume e a M - expectedLossRate e * M)
        - Δ * settledVolume e a M
    ring
  · intro a M hS hcover
    unfold breakEvenFee
    have hnonpos : (expectedLossRate e * M - e.backingReturn * e.reserveBacking)
        / settledVolume e a M ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
    linarith

#print axioms PaymentMediaAndSettlementEquilibrium.issuer_sustainability

/-- **Comparative statics.** The acceptance threshold rises by `Δ / acceptanceBenefit` when acceptance
cost rises by `Δ`, rises with issuer risk, and falls with recovery rate and with acceptance benefit; the
discount rises with issuer risk and falls with recovery; required stock rises with payment volume; net
obligations fall as the netting share rises, by the rise times volume. Cheaper handling, safer issuers
and better recovery all lower the coordination barrier; none of them is acceptance itself. -/
theorem comparative_statics {e : PaymentEconomy} (hT : 0 < e.paymentVolume)
    (hb : 0 < e.acceptanceBenefit) (hv : 0 < e.turnoverRate)
    (hρ1 : e.recoveryRate < 1) (hθ : 0 < e.issuerRisk)
    (hnum : 0 < e.acceptanceCost + expectedLossRate e) :
    (∀ Δ : ℝ, 0 < Δ →
      acceptanceThreshold { e with acceptanceCost := e.acceptanceCost + Δ }
        = acceptanceThreshold e + Δ / e.acceptanceBenefit) ∧
    (∀ Δ : ℝ, 0 < Δ →
      acceptanceThreshold e
        < acceptanceThreshold { e with issuerRisk := e.issuerRisk + Δ } ∧
      discount e < discount { e with issuerRisk := e.issuerRisk + Δ }) ∧
    (∀ Δ : ℝ, 0 < Δ → e.recoveryRate + Δ ≤ 1 →
      acceptanceThreshold { e with recoveryRate := e.recoveryRate + Δ }
        < acceptanceThreshold e ∧
      discount { e with recoveryRate := e.recoveryRate + Δ } < discount e) ∧
    (∀ b₂ : ℝ, e.acceptanceBenefit < b₂ →
      acceptanceThreshold { e with acceptanceBenefit := b₂ }
        < acceptanceThreshold e) ∧
    (∀ Δ : ℝ, 0 < Δ → requiredStock e 1
        < requiredStock { e with paymentVolume := e.paymentVolume + Δ } 1) ∧
    (∀ Δ : ℝ, 0 < Δ →
      netObligations { e with nettingShare := e.nettingShare + Δ }
        = netObligations e - Δ * e.paymentVolume) := by
  have hbne : e.acceptanceBenefit ≠ 0 := ne_of_gt hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ _hΔ
    show (e.acceptanceCost + Δ + e.issuerRisk * (1 - e.recoveryRate))
        / e.acceptanceBenefit
      = (e.acceptanceCost + e.issuerRisk * (1 - e.recoveryRate))
        / e.acceptanceBenefit + Δ / e.acceptanceBenefit
    field_simp
    ring
  · intro Δ hΔ
    have hloss : expectedLossRate e
        < (e.issuerRisk + Δ) * (1 - e.recoveryRate) := by
      unfold expectedLossRate
      nlinarith [mul_pos hΔ (by linarith : (0:ℝ) < 1 - e.recoveryRate)]
    constructor
    · show (e.acceptanceCost + e.issuerRisk * (1 - e.recoveryRate))
          / e.acceptanceBenefit
        < (e.acceptanceCost + (e.issuerRisk + Δ) * (1 - e.recoveryRate))
          / e.acceptanceBenefit
      unfold expectedLossRate at hloss
      exact div_lt_div_of_pos_right (by linarith) hb
    · simp only [discount, mediaValue, expectedLossRate]
      unfold expectedLossRate at hloss
      linarith
  · intro Δ hΔ _hρ
    have hloss : e.issuerRisk * (1 - (e.recoveryRate + Δ))
        < expectedLossRate e := by
      unfold expectedLossRate
      nlinarith [mul_pos hθ hΔ]
    constructor
    · show (e.acceptanceCost + e.issuerRisk * (1 - (e.recoveryRate + Δ)))
          / e.acceptanceBenefit
        < (e.acceptanceCost + e.issuerRisk * (1 - e.recoveryRate))
          / e.acceptanceBenefit
      unfold expectedLossRate at hloss
      exact div_lt_div_of_pos_right (by linarith) hb
    · simp only [discount, mediaValue, expectedLossRate]
      unfold expectedLossRate at hloss
      linarith
  · intro b₂ hb₂
    have hb₂pos : 0 < b₂ := lt_trans hb hb₂
    show (e.acceptanceCost + e.issuerRisk * (1 - e.recoveryRate)) / b₂
      < (e.acceptanceCost + e.issuerRisk * (1 - e.recoveryRate))
        / e.acceptanceBenefit
    rw [div_lt_div_iff₀ hb₂pos hb]
    unfold expectedLossRate at hnum
    nlinarith [mul_lt_mul_of_pos_left hb₂ hnum]
  · intro Δ hΔ
    show e.paymentVolume / (1 * e.turnoverRate)
      < (e.paymentVolume + Δ) / (1 * e.turnoverRate)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · intro Δ _hΔ
    show (1 - (e.nettingShare + Δ)) * e.paymentVolume
      = (1 - e.nettingShare) * e.paymentVolume - Δ * e.paymentVolume
    ring

#print axioms PaymentMediaAndSettlementEquilibrium.comparative_statics

/-- **The settlement-equilibrium bundle.** At full acceptance, with the required stock issued, backing at
least the stock, netting share in `[0, 1]` and a fee at least break-even: full acceptance is an acceptance
equilibrium with positive payoff, settled volume is exactly gross payment volume, net obligations do not
exceed gross, there is no redemption shortfall, the backing ratio is at least one, and the issuer does not
lose money. Issuance, acceptance, circulation, netting, backing and issuer sustainability hold together;
each condition is doing separate work. -/
theorem settlement_equilibrium_bundle {e : PaymentEconomy} (hT : 0 < e.paymentVolume)
    (hv : 0 < e.turnoverRate) (hb : 0 < e.acceptanceBenefit)
    (hcost : 0 < e.acceptanceCost + expectedLossRate e)
    (hben : e.acceptanceCost + expectedLossRate e < e.acceptanceBenefit)
    (hq0 : 0 ≤ e.nettingShare) (hq1 : e.nettingShare ≤ 1)
    (hback : requiredStock e 1 ≤ e.reserveBacking)
    (hfee : breakEvenFee e 1 (requiredStock e 1) ≤ e.settlementFee) :
    IsAcceptanceEquilibrium e 1 ∧ 0 < acceptancePayoff e 1 ∧
    settledVolume e 1 (requiredStock e 1) = e.paymentVolume ∧
    0 < requiredStock e 1 ∧ netObligations e ≤ e.paymentVolume ∧
    0 ≤ netObligations e ∧ redemptionShortfall e (requiredStock e 1) ≤ 0 ∧
    1 ≤ backingRatio e (requiredStock e 1) ∧
    0 ≤ issuerProfit e 1 (requiredStock e 1) := by
  have heq := acceptance_equilibria (e := e) hb hcost hben
  have hcirc := circulation_and_required_stock (e := e) hT hv
  have hstock : 0 < requiredStock e 1 := (hcirc.2.2.1 1 one_pos).2
  have hsettled : settledVolume e 1 (requiredStock e 1) = e.paymentVolume :=
    hcirc.1 1 one_ne_zero
  have hbacking := backing_and_redemption (e := e) hT hq0 hq1
  have hprofit : 0 ≤ issuerProfit e 1 (requiredStock e 1) := by
    have hS : 0 < settledVolume e 1 (requiredStock e 1) := by
      rw [hsettled]
      exact hT
    exact ((issuer_sustainability (e := e)).2.1 1 (requiredStock e 1) hS).mpr hfee
  refine ⟨heq.2.1, heq.2.2.2.2.2.2, hsettled, hstock, ?_, ?_, ?_, ?_, hprofit⟩
  · unfold netObligations
    nlinarith [mul_nonneg hq0 hT.le]
  · unfold netObligations
    exact mul_nonneg (by linarith) hT.le
  · unfold redemptionShortfall
    linarith
  · exact (hbacking.1 (requiredStock e 1) hstock).mpr hback

#print axioms PaymentMediaAndSettlementEquilibrium.settlement_equilibrium_bundle

/-- **NEGATIVE: issuance without acceptance settles nothing.** At zero acceptance every stock settles zero
volume and no stock settles a positive payment volume; and zero acceptance is an equilibrium with strictly
negative acceptance payoff even when cost plus loss is below the benefit, so full acceptance would pay.
Good fundamentals and a large issued stock do not imply circulation: acceptance is a coordination outcome
that issuance alone cannot force. -/
theorem issuance_without_acceptance_NEGATIVE {e : PaymentEconomy}
    (hT : 0 < e.paymentVolume) (hb : 0 < e.acceptanceBenefit)
    (hcost : 0 < e.acceptanceCost + expectedLossRate e)
    (hben : e.acceptanceCost + expectedLossRate e < e.acceptanceBenefit) :
    (∀ M : ℝ, settledVolume e 0 M = 0) ∧
    (∀ M : ℝ, settledVolume e 0 M ≠ e.paymentVolume) ∧
    IsAcceptanceEquilibrium e 0 ∧ acceptancePayoff e 0 < 0 ∧
    0 < acceptancePayoff e 1 := by
  have heq := acceptance_equilibria (e := e) hb hcost hben
  refine ⟨?_, ?_, heq.1, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2⟩
  · intro M
    unfold settledVolume
    ring
  · intro M hM
    unfold settledVolume at hM
    simp at hM
    linarith

#print axioms PaymentMediaAndSettlementEquilibrium.issuance_without_acceptance_NEGATIVE

/-- **NEGATIVE: par is not guaranteed by backing or finality as modelled.** With positive issuer risk and
incomplete recovery, media value is strictly below par and the discount is strictly positive, even for a
stock fully covered by backing and even under instant settlement. In this model the backing ratio and the
settlement lag do not enter the redemption-risk term; segregated, bankruptcy-remote backing that would
remove issuer risk is a further institutional condition, not a consequence of a ratio. -/
theorem par_not_guaranteed_NEGATIVE {e : PaymentEconomy} (hθ : 0 < e.issuerRisk)
    (hρ : e.recoveryRate < 1) :
    mediaValue e < 1 ∧ 0 < discount e ∧
    (∀ M : ℝ, M ≤ e.reserveBacking → mediaValue e < 1 ∧ 0 < discount e) ∧
    mediaValue { e with settlementLag := 0 } < 1 ∧
    discount { e with settlementLag := 0 } = discount e := by
  have hdisc : 0 < discount e := by
    unfold discount mediaValue expectedLossRate
    nlinarith [mul_pos hθ (by linarith : (0:ℝ) < 1 - e.recoveryRate)]
  have hval : mediaValue e < 1 := by
    unfold discount at hdisc
    linarith
  refine ⟨hval, hdisc, ?_, hval, rfl⟩
  · intro M _hM
    exact ⟨hval, hdisc⟩

#print axioms PaymentMediaAndSettlementEquilibrium.par_not_guaranteed_NEGATIVE

/-- **NEGATIVE: netting does not create acceptance or value.** With netting share below one, net
obligations stay strictly positive and the netting saving stays strictly below gross volume; and changing
the netting share leaves gross volume's settlement requirement, media value and the acceptance threshold
exactly where they were. Netting economises final settlement liquidity. It does not make anyone accept the
medium, does not raise its value, and does not settle the unoffset remainder. -/
theorem netting_does_not_create_NEGATIVE {e : PaymentEconomy} (hT : 0 < e.paymentVolume)
    (hq0 : 0 ≤ e.nettingShare) (hq1 : e.nettingShare < 1) :
    0 < netObligations e ∧ nettingSaving e < e.paymentVolume ∧
    (∀ q₂ : ℝ, mediaValue { e with nettingShare := q₂ } = mediaValue e ∧
      acceptanceThreshold { e with nettingShare := q₂ }
        = acceptanceThreshold e ∧
      requiredStock { e with nettingShare := q₂ } 1 = requiredStock e 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold netObligations
    exact mul_pos (by linarith) hT
  · unfold nettingSaving
    nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - e.nettingShare) hT]
  · intro q₂
    exact ⟨rfl, rfl, rfl⟩

#print axioms PaymentMediaAndSettlementEquilibrium.netting_does_not_create_NEGATIVE

/-- **NEGATIVE: issuance dilutes backing.** Issuing a positive extra amount against fixed backing strictly
lowers the backing ratio and raises the redemption shortfall by exactly the new issue, while media value
and the acceptance threshold do not move. Expanding the stock is not expanding its backing, and a larger
circulating stock bought by diluting coverage is a different medium from the one holders accepted. -/
theorem issuance_dilutes_backing_NEGATIVE {e : PaymentEconomy}
    (hR : 0 < e.reserveBacking) :
    (∀ M : ℝ, ∀ Δ : ℝ, 0 < M → 0 < Δ →
      backingRatio e (M + Δ) < backingRatio e M ∧
      redemptionShortfall e (M + Δ) = redemptionShortfall e M + Δ) ∧
    (∀ R₂ : ℝ, mediaValue { e with reserveBacking := R₂ } = mediaValue e ∧
      acceptanceThreshold { e with reserveBacking := R₂ }
        = acceptanceThreshold e) := by
  constructor
  · intro M Δ hM hΔ
    constructor
    · unfold backingRatio
      rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < M + Δ) hM]
      nlinarith [mul_pos hR hΔ]
    · unfold redemptionShortfall
      ring
  · intro R₂
    exact ⟨rfl, rfl⟩

#print axioms PaymentMediaAndSettlementEquilibrium.issuance_dilutes_backing_NEGATIVE

/-- **The landed settlement legs, cited whole.** `DynamicSettlement.distribution_total`: paying a settled
total out by the governance mix pays exactly that total. `waterfall_total`: paying a pool against a
priority list of claims pays the smaller of pool and claims -- final settlement cannot pay out more than
was settled. `EndogenousMoney.young_balances` and `own_money`: balances held are the money stock per
person and are worth their return -- the circulating stock this stage sizes. `ReserveChoice.covers_iff`:
covering every claims path needs capacity at least the largest claim, whatever the reserve -- the landed
form of the backing condition. -/
theorem cited_settlement_legs :
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ},
      (∑ i, x i = 1) → ∀ (μ : ℝ) (T : ℝ),
        ∑ i, GovernanceComparison.mix μ T x i = T) ∧
    (∀ (Pool : ℕ) (cs : List ℕ),
      (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum) ∧
    (∀ (M0 : ℝ) (N0 : ℝ) (G : ℝ) (μ : ℝ) (m : ℝ), 0 < M0 → 0 < N0 → 0 < G →
      -1 < μ → 0 < m → ∀ t : ℕ,
        EndogenousMoney.Mstock M0 μ t / EndogenousMoney.Npop N0 G t
            / EndogenousMoney.price M0 N0 G μ m t = m ∧
        EndogenousMoney.Mstock M0 μ t / EndogenousMoney.Npop N0 G t
            / EndogenousMoney.price M0 N0 G μ m (t + 1)
          = EndogenousMoney.ret G μ * m) ∧
    (∀ (Lmax : ℝ) (C : ℝ) (T : ℝ), 0 ≤ T → 0 ≤ Lmax →
      (ReserveChoice.covers Lmax C T ↔ Lmax ≤ C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _instF _instN x hx μ T
    exact DynamicSettlement.distribution_total (μ := μ) (T := T) (x := x) hx
  · intro Pool cs
    exact DynamicSettlement.waterfall_total (Pool := Pool) (cs := cs)
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact ⟨EndogenousMoney.young_balances (M0 := M0) (N0 := N0) (G := G) (μ := μ)
        (m := m) hM hN hG hμ hm t,
      EndogenousMoney.own_money (M0 := M0) (N0 := N0) (G := G) (μ := μ) (m := m)
        hM hN hG hμ hm t⟩
  · intro Lmax C T hT hL
    exact ReserveChoice.covers_iff (Lmax := Lmax) (C := C) (T := T) hT hL

#print axioms PaymentMediaAndSettlementEquilibrium.cited_settlement_legs

/-- The witness economy: payment volume `120`, netting share `1 / 4`, turnover rate `3`, acceptance benefit
`1 / 2`, acceptance cost `1 / 10`, issuer risk `1 / 10`, recovery rate `1 / 2`, reserve backing `50`,
settlement lag `1 / 5`, settlement fee `1 / 50`, operating cost `1 / 100`, backing return `1 / 25`. -/
noncomputable def witnessEconomy : PaymentEconomy where
  paymentVolume := 120
  nettingShare := 1 / 4
  turnoverRate := 3
  acceptanceBenefit := 1 / 2
  acceptanceCost := 1 / 10
  issuerRisk := 1 / 10
  recoveryRate := 1 / 2
  reserveBacking := 50
  settlementLag := 1 / 5
  settlementFee := 1 / 50
  operatingCost := 1 / 100
  backingReturn := 1 / 25

#print axioms PaymentMediaAndSettlementEquilibrium.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the witness numbers: expected loss `1 / 20`, media
value `19 / 20` with discount `1 / 20` (below par despite backing `50` covering the required stock `40`),
acceptance threshold `3 / 10` with payoff `-3 / 20` at zero acceptance and `7 / 20` at full acceptance, so
both are equilibria; required stock `40` at full acceptance settling exactly `120`, and `80` at half
acceptance; net obligations `90` with netting saving `30`; backing ratio `5 / 4` and redemption shortfall
`-10`; in-flight exposure `24` with expected settlement loss `6 / 5`; fee revenue `12 / 5`, break-even fee
`1 / 100` (backing return `2` exactly covering the expected-loss provision `2`) and issuer profit `6 / 5`;
zero acceptance settling `0` at stock `40`; issuing `10` more diluting the backing ratio to `1` and the
shortfall to `0`. The headline hypotheses are discharged at these numbers in the statement itself. -/
theorem witness_concrete : 0 < witnessEconomy.paymentVolume ∧
    0 ≤ witnessEconomy.nettingShare ∧ witnessEconomy.nettingShare < 1 ∧
    0 < witnessEconomy.turnoverRate ∧ 0 < witnessEconomy.acceptanceBenefit ∧
    0 < witnessEconomy.acceptanceCost + expectedLossRate witnessEconomy ∧
    witnessEconomy.acceptanceCost + expectedLossRate witnessEconomy
      < witnessEconomy.acceptanceBenefit ∧
    0 < witnessEconomy.issuerRisk ∧ witnessEconomy.recoveryRate < 1 ∧
    requiredStock witnessEconomy 1 ≤ witnessEconomy.reserveBacking ∧
    breakEvenFee witnessEconomy 1 (requiredStock witnessEconomy 1)
      ≤ witnessEconomy.settlementFee ∧
    expectedLossRate witnessEconomy = 1 / 20 ∧ mediaValue witnessEconomy = 19 / 20 ∧
    discount witnessEconomy = 1 / 20 ∧ acceptanceThreshold witnessEconomy = 3 / 10 ∧
    acceptancePayoff witnessEconomy 0 = -3 / 20 ∧
    acceptancePayoff witnessEconomy 1 = 7 / 20 ∧
    IsAcceptanceEquilibrium witnessEconomy 0 ∧
    IsAcceptanceEquilibrium witnessEconomy 1 ∧
    requiredStock witnessEconomy 1 = 40 ∧
    settledVolume witnessEconomy 1 (requiredStock witnessEconomy 1) = 120 ∧
    requiredStock witnessEconomy (1 / 2) = 80 ∧
    settledVolume witnessEconomy 0 40 = 0 ∧ netObligations witnessEconomy = 90 ∧
    nettingSaving witnessEconomy = 30 ∧ backingRatio witnessEconomy 40 = 5 / 4 ∧
    redemptionShortfall witnessEconomy 40 = -10 ∧
    inFlightExposure witnessEconomy = 24 ∧
    expectedSettlementLoss witnessEconomy = 6 / 5 ∧
    issuerRevenue witnessEconomy 1 40 = 12 / 5 ∧
    breakEvenFee witnessEconomy 1 40 = 1 / 100 ∧
    issuerProfit witnessEconomy 1 40 = 6 / 5 ∧
    backingRatio witnessEconomy (40 + 10) = 1 ∧
    redemptionShortfall witnessEconomy (40 + 10) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, expectedLossRate, mediaValue, discount,
      acceptancePayoff, acceptanceThreshold, IsAcceptanceEquilibrium,
      netObligations, nettingSaving, settledVolume, requiredStock,
      inFlightExposure, expectedSettlementLoss, backingRatio,
      redemptionShortfall, issuerRevenue, issuerProfit, breakEvenFee]

#print axioms PaymentMediaAndSettlementEquilibrium.witness_concrete

end PaymentMediaAndSettlementEquilibrium
