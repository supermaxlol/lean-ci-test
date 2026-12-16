/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims
import ReserveChoice
import ImportedCapital

/-!
# Sovereign and currency risk (Stage 1405)

Roadmap 1367--1416, Milestone 18 (1402--1406), Stage 1405: transfer
restrictions, sovereign default, foreign-exchange mismatch and jurisdictional
risks. The landed base already has the pieces separately: claims above the
assets cannot all be paid at par, units issued at a stated value recover
exactly the amount raised, and a priority waterfall pays the smaller of the
pool and the claims (`FinancingClaims.par_trilemma`, `units_value`,
`waterfall_sum`); reserve cover holds exactly when capacity reaches the
largest claim, and no finite reserve covers a capacity below it
(`ReserveChoice.covers_iff`, Stage 829); and imported hardware leaves a
foreign-exchange surplus whose least foreign repayment share and
home-retained remainder are stated exactly, with net foreign exchange
positive exactly at the stated bound (`ImportedCapital.share_star`,
`home_retained`, `nfx_pos_iff`, Stage 814). What no landed stage joins is
the sovereign-risk question: what a claim due abroad is actually paid when
the assets behind it fall short and a recovery share is applied, how much of
a requested transfer a restriction lets through and how much it blocks, what
a net foreign-currency liability costs in home currency now and at a stressed
rate, what foreign debt service takes from home income, whether reserves
cover imports and the external balance, what a jurisdictional haircut does
to an enforceable claim against stated collateral, what a maturity wall
needs after rollover, what contingent guarantees add to exposure, and where
the boundaries lie -- payment short of the claim, a transfer blocked at the
limit, depreciation raising a mismatch burden, and rollover need beyond the
reserve. This stage builds that join.

The restricted layer is one sovereign balance sheet and one period. Claims,
assets, transfers, liabilities, reserves and flows are stated in foreign
currency; home income and revenue are stated in home currency; the nominal
rate is home currency per unit of foreign currency, and a stressed rate is a
second stated rate for comparison. Recovery, blocked, haircut, rollover and
guarantee-call shares are stated fractions applied to stated amounts; there
is no interest-bearing claim in the layer, only claims due, amounts paid,
shares, limits, reserves and conversion at stated rates.

**Results.**

* `sovereign_claim_and_recovery`: the amount paid is the recovery share
  times the claim due; paid plus shortfall is the claim; the shortfall is
  positive exactly when the recovery share is below one at a positive claim;
  zero recovery pays nothing, full recovery pays the claim, and a higher
  recovery share pays at least as much at a non-negative claim.
* `assets_and_par_shortfall`: assets below the claim leave a positive asset
  gap; payment within the assets leaves a shortfall at least the asset gap;
  assets at or above the claim leave no positive gap; extra assets reduce
  the gap by exactly the extra amount.
* `transfer_restriction`: the allowed transfer is the smaller of the limit
  and the request, so it is within both; it equals the request when the
  request is within the limit and the limit when the limit is within the
  request; the blocked amount is the request less the allowed transfer and
  is non-negative; a higher limit allows at least as much.
* `blocked_share_and_net_transfer`: the net transfer after a blocked share
  is the complementary share of the request; blocked amount plus net is the
  request; the net is positive exactly when the blocked share is below one
  at a positive request; a higher blocked share lowers the net by exactly
  the share increase times the request; a unit blocked share nets zero.
* `currency_mismatch_position`: the net foreign position is foreign assets
  less foreign liabilities; it is negative exactly when liabilities exceed
  assets and zero exactly when they are equal; extra foreign assets raise
  the position by exactly the extra amount.
* `depreciation_and_mismatch_burden`: the home-currency net liability is
  the rate times liabilities less assets; moving to the stressed rate
  changes it by exactly the rate change times the net foreign liability; a
  higher stressed rate raises the burden when the net liability is
  positive, and leaves it unchanged when assets equal liabilities.
* `debt_service_and_home_income`: home-currency debt service is the rate
  times foreign debt service; its share of home income is that amount over
  home income, within a stated bound exactly when the amount is within the
  bound times home income at positive income; a stressed rate changes the
  home amount by exactly the rate change times the foreign service.
* `reserve_cover_and_external_balance`: reserve cover is reserve over import
  payments, at least a stated multiple exactly when the reserve is
  at least that multiple of imports at positive imports; the external
  balance is export receipts less import payments less debt service; next
  reserve is reserve plus the balance, non-negative exactly when the deficit
  is within the reserve.
* `jurisdictional_haircut_and_collateral`: the enforceable claim is the
  complementary share of the claim after the haircut; haircut amount plus
  enforceable claim is the claim; the enforceable claim is positive exactly
  when the haircut is below one at a positive claim; collateral at or above
  the enforceable claim leaves no positive collateral shortfall; a higher
  haircut lowers the enforceable claim exactly.
* `rollover_and_maturity_wall`: the rolled amount is the rollover share
  times the maturing claim and the cash need is the complementary share;
  the two sum to the maturing claim; the need is positive exactly when the
  rollover share is below one at a positive maturing claim; the need is
  within reserve plus export receipts exactly at the stated comparison; a
  higher rollover share lowers the need exactly.
* `contingent_exposure_and_guarantees`: total exposure is the claim due
  plus the contingent guarantee; it exceeds the claim exactly when the
  contingent amount is positive; assets cover total exposure exactly at the
  stated comparison; the called guarantee amount plus the uncalled remainder
  is the contingent amount.
* `sovereign_and_currency_risk` (headline): payment plus shortfall is the
  claim, the allowed transfer is within the limit, a blocked share below
  one leaves a positive net transfer, liabilities above assets give a
  negative net position, a higher stressed rate raises a positive mismatch
  burden, a deficit within the reserve leaves next reserve non-negative,
  and a haircut below one leaves a positive enforceable claim.
* `default_shortfall_NEGATIVE` (NEGATIVE): a claim of `200` against assets
  of `150` leaves an asset gap of `50`; a recovery share of `3 / 5` pays
  `120` and leaves a shortfall of `80`. A claim due is not an amount paid
  when the assets behind it fall short.
* `transfer_blocked_NEGATIVE` (NEGATIVE): a requested transfer of `80`
  against a limit of `50` allows `50` and blocks `30`; a blocked share of
  `3 / 8` nets exactly `50`, below the request by `30`. Entitlement to
  request a transfer is not permission to complete it in this layer.
* `depreciation_mismatch_NEGATIVE` (NEGATIVE): liabilities of `300` against
  foreign assets of `180` are a net foreign liability of `120`; at rate `4`
  the home burden is `480`, at a stressed rate of `5` it is `600`, an
  increase of `120` with no change in the foreign amounts. Depreciation
  reprices a mismatch; it does not create the foreign currency to meet it.
* `reserve_and_rollover_NEGATIVE` (NEGATIVE): a maturing claim of `100`
  with a rollover share of `2 / 5` needs `60` in cash against a reserve of
  `40`, a gap of `20`; export receipts `30`, import payments `50` and debt
  service `30` give an external balance of `-50` and next reserve `-10`.
  Rollover hoped for is not reserve held.
* `cited_risk_legs`: landed legs cited whole -- par claims above assets
  leaving a holder short, units at a stated value recovering the amount
  raised, and a waterfall paying the smaller of pool and claims
  (`FinancingClaims`); reserve cover exactly at capacity reaching the
  largest claim (`ReserveChoice`, Stage 829); and the least foreign share,
  home-retained surplus and net foreign-exchange condition for imported
  hardware (Stage 814).
* `witness_concrete`: claim `200`, assets `150`, asset gap `50`, recovery
  share `3 / 5`, paid `120`, shortfall `80`; requested transfer `80`, limit
  `50`, allowed `50`, blocked `30`, blocked share `3 / 8`, net transfer
  `50`; liabilities `300`, foreign assets `180`, net position `-120`, rate
  `4`, home burden `480`, stressed rate `5`, stressed burden `600`; debt
  service `60` foreign and `240` home against home income `900`, a share of
  `4 / 15`; reserve `90`, imports `60`, cover `3 / 2`, exports `110`,
  external balance `-10`, next reserve `80`; haircut `1 / 4`, enforceable
  claim `150`, collateral `90`, collateral shortfall `60`; maturing claim
  `100`, rollover share `3 / 5`, rolled `60`, cash need `40`; contingent
  guarantee `40`, total exposure `240`, called share `1 / 2`, called `20`.

**Supplied:** claim due, assets available, recovery share, requested
transfer, transfer limit, blocked share, nominal and stressed rates,
foreign liabilities and assets, home income, foreign debt service, reserve, import
payments, export receipts, jurisdictional haircut, collateral,
maturing claim, rollover share, contingent guarantee, guarantee-call share,
and domestic revenue. **Derived:** amount paid and shortfall, asset gap,
allowed and blocked transfers, net transfer, net foreign position, home
burden at both rates and its change, home debt service and its income
share, reserve cover, external balance, next reserve, enforceable claim,
collateral shortfall, rolled amount and cash need, total exposure, called
and uncalled guarantee amounts, and all four NEGATIVEs.

**Built on.** `FinancingClaims`, `ReserveChoice` (Stage 829),
`ImportedCapital` (Stage 814), cited as proved there, not re-derived.
Neighbouring Milestone 18 stages 1402--1404 and 1406 are prose-cited only, not imported.

**Status: PARTIAL.** The one-sovereign, one-period risk arithmetic is
complete as stated. Not yet joined: default, recovery and rollover shares
as outcomes of negotiation, litigation or market pricing rather than
supplied fractions; transfer restrictions as policy choices with
circumvention, queues and multiple windows; exchange-rate formation and the
stressed rate as a distribution rather than a second stated rate (Stage
1403); many creditors, seniorities and jurisdictions with actual
enforcement; contagion between sovereigns and banks; dynamics of the claim
stock as shortfalls are restructured; cross-border ownership behind the
claim (Stage 1404); joint open-economy equilibrium (1406); join to landed GE.

**Not claimed.** Claims, assets, shares, limits and rates are supplied
numbers, not measured exposures or predicted defaults; a recovery share
applied to a claim is not a restructuring outcome; an allowed transfer
within a stated limit is not legal permission in any jurisdiction; a
stressed rate is a stated comparison, not a forecast; reserve cover of
stated imports is not a claim that any reserve level is adequate; no number
about any real sovereign, currency, creditor or jurisdiction. -/

namespace SovereignAndCurrencyRisk

noncomputable section

/-- One sovereign balance sheet, one period. Each field on its own line with
its own type. -/
structure SovereignRiskSystem where
  claimDueForeign : ℝ
  assetsAvailableForeign : ℝ
  recoveryShare : ℝ
  transferRequestedForeign : ℝ
  transferLimitForeign : ℝ
  blockedShare : ℝ
  nominalRate : ℝ
  stressedRate : ℝ
  foreignLiabilitiesForeign : ℝ
  foreignAssetsForeign : ℝ
  homeIncomeHome : ℝ
  debtServiceForeign : ℝ
  reserveForeign : ℝ
  importPaymentsForeign : ℝ
  exportReceiptsForeign : ℝ
  jurisdictionalHaircutShare : ℝ
  collateralForeign : ℝ
  maturingClaimForeign : ℝ
  rolloverShare : ℝ
  contingentGuaranteeForeign : ℝ
  guaranteeCallShare : ℝ
  domesticRevenueHome : ℝ

#print axioms SovereignAndCurrencyRisk.SovereignRiskSystem

/-- Amount paid at a stated share of a claim. -/
def paidAtShareOf (share : ℝ) (claim : ℝ) : ℝ := share * claim

#print axioms SovereignAndCurrencyRisk.paidAtShareOf

/-- Remainder after a stated share is taken from an amount. -/
def remainderAfterShareOf (share : ℝ) (amount : ℝ) : ℝ := (1 - share) * amount

#print axioms SovereignAndCurrencyRisk.remainderAfterShareOf

/-- Home-currency value of a foreign-currency amount. -/
def homeValueOf (rate : ℝ) (amountForeign : ℝ) : ℝ := rate * amountForeign

#print axioms SovereignAndCurrencyRisk.homeValueOf

/-- Allowed transfer: the smaller of the limit and the request. -/
def allowedTransferForeign (s : SovereignRiskSystem) : ℝ :=
  min s.transferLimitForeign s.transferRequestedForeign

#print axioms SovereignAndCurrencyRisk.allowedTransferForeign

/-- Net foreign position: foreign assets less foreign liabilities. -/
def netForeignPositionForeign (s : SovereignRiskSystem) : ℝ :=
  s.foreignAssetsForeign - s.foreignLiabilitiesForeign

#print axioms SovereignAndCurrencyRisk.netForeignPositionForeign

/-- Net foreign liability: liabilities less foreign assets. -/
def netForeignLiabilityForeign (s : SovereignRiskSystem) : ℝ :=
  s.foreignLiabilitiesForeign - s.foreignAssetsForeign

#print axioms SovereignAndCurrencyRisk.netForeignLiabilityForeign

/-- External balance in foreign currency. -/
def externalBalanceForeign (s : SovereignRiskSystem) : ℝ :=
  s.exportReceiptsForeign - s.importPaymentsForeign - s.debtServiceForeign

#print axioms SovereignAndCurrencyRisk.externalBalanceForeign

/-- Next reserve: reserve plus the external balance. -/
def nextReserveForeign (s : SovereignRiskSystem) : ℝ :=
  s.reserveForeign + externalBalanceForeign s

#print axioms SovereignAndCurrencyRisk.nextReserveForeign

/-- Reserve cover of import payments. -/
def reserveCoverOf (reserve : ℝ) (imports : ℝ) : ℝ := reserve / imports

#print axioms SovereignAndCurrencyRisk.reserveCoverOf

/-- Total exposure: claim due plus contingent guarantee. -/
def totalExposureForeign (s : SovereignRiskSystem) : ℝ :=
  s.claimDueForeign + s.contingentGuaranteeForeign

#print axioms SovereignAndCurrencyRisk.totalExposureForeign

/-- The concrete witness system. -/
def witnessSystem : SovereignRiskSystem where
  claimDueForeign := 200
  assetsAvailableForeign := 150
  recoveryShare := 3 / 5
  transferRequestedForeign := 80
  transferLimitForeign := 50
  blockedShare := 3 / 8
  nominalRate := 4
  stressedRate := 5
  foreignLiabilitiesForeign := 300
  foreignAssetsForeign := 180
  homeIncomeHome := 900
  debtServiceForeign := 60
  reserveForeign := 90
  importPaymentsForeign := 60
  exportReceiptsForeign := 110
  jurisdictionalHaircutShare := 1 / 4
  collateralForeign := 90
  maturingClaimForeign := 100
  rolloverShare := 3 / 5
  contingentGuaranteeForeign := 40
  guaranteeCallShare := 1 / 2
  domesticRevenueHome := 1000

#print axioms SovereignAndCurrencyRisk.witnessSystem


/-- **Sovereign claim and recovery.** The amount paid is the recovery share
times the claim due; paid plus shortfall is the claim; the shortfall is
positive exactly below a unit recovery share at a positive claim; zero
recovery pays nothing and full recovery pays the claim. -/
theorem sovereign_claim_and_recovery (s : SovereignRiskSystem) :
    (paidAtShareOf s.recoveryShare s.claimDueForeign =
      s.recoveryShare * s.claimDueForeign) ∧
    (paidAtShareOf s.recoveryShare s.claimDueForeign +
        remainderAfterShareOf s.recoveryShare s.claimDueForeign = s.claimDueForeign) ∧
    (0 < s.claimDueForeign → (0 < remainderAfterShareOf s.recoveryShare
          s.claimDueForeign ↔ s.recoveryShare < 1)) ∧ (s.recoveryShare = 0 →
      paidAtShareOf s.recoveryShare s.claimDueForeign = 0) ∧ (s.recoveryShare = 1 →
      paidAtShareOf s.recoveryShare s.claimDueForeign = s.claimDueForeign) ∧
    (∀ (share₁ : ℝ), ∀ (share₂ : ℝ), share₁ ≤ share₂ → 0 ≤ s.claimDueForeign →
      paidAtShareOf share₁ s.claimDueForeign ≤
        paidAtShareOf share₂ s.claimDueForeign) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold paidAtShareOf remainderAfterShareOf
    ring
  · intro hclaim
    unfold remainderAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.recoveryShare := le_of_not_gt hcon
      have hnonpos : (1 - s.recoveryShare) * s.claimDueForeign ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hclaim.le
      linarith
    · intro h
      exact mul_pos (by linarith) hclaim
  · intro hshare
    unfold paidAtShareOf
    rw [hshare]
    ring
  · intro hshare
    unfold paidAtShareOf
    rw [hshare]
    ring
  · intro share₁ share₂ hshare hclaim
    unfold paidAtShareOf
    exact mul_le_mul_of_nonneg_right hshare hclaim

#print axioms SovereignAndCurrencyRisk.sovereign_claim_and_recovery

/-- **Assets and the par shortfall.** Assets below the claim leave a positive
asset gap; payment within the assets leaves a shortfall at least the gap;
assets at or above the claim leave no positive gap; extra assets reduce the
gap by exactly the extra amount. -/
theorem assets_and_par_shortfall (s : SovereignRiskSystem) :
    (s.assetsAvailableForeign < s.claimDueForeign →
      0 < s.claimDueForeign - s.assetsAvailableForeign) ∧
    (∀ (paid : ℝ), paid ≤ s.assetsAvailableForeign →
      s.claimDueForeign - s.assetsAvailableForeign ≤ s.claimDueForeign - paid) ∧
    (s.claimDueForeign ≤ s.assetsAvailableForeign →
      s.claimDueForeign - s.assetsAvailableForeign ≤ 0) ∧
    (s.assetsAvailableForeign = s.claimDueForeign →
      s.claimDueForeign - s.assetsAvailableForeign = 0) ∧ (∀ (extra : ℝ),
      s.claimDueForeign - (s.assetsAvailableForeign + extra) =
        (s.claimDueForeign - s.assetsAvailableForeign) - extra) ∧
    (0 < s.claimDueForeign - s.assetsAvailableForeign ↔
      s.assetsAvailableForeign < s.claimDueForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hgap
    linarith
  · intro paid hpaid
    linarith
  · intro hcover
    linarith
  · intro hequal
    rw [hequal]
    ring
  · intro extra
    ring
  · constructor <;> intro h <;>
    linarith

#print axioms SovereignAndCurrencyRisk.assets_and_par_shortfall

/-- **Transfer restriction.** The allowed transfer is the smaller of the
limit and the request, within both; it equals the request within the limit
and the limit within the request; the blocked amount is non-negative; a
higher limit allows at least as much. -/
theorem transfer_restriction (s : SovereignRiskSystem) : (allowedTransferForeign s =
      min s.transferLimitForeign s.transferRequestedForeign) ∧
    (allowedTransferForeign s ≤ s.transferLimitForeign) ∧ (allowedTransferForeign s ≤
      s.transferRequestedForeign) ∧
    (s.transferRequestedForeign ≤ s.transferLimitForeign → allowedTransferForeign s =
        s.transferRequestedForeign) ∧
    (s.transferLimitForeign ≤ s.transferRequestedForeign →
      allowedTransferForeign s = s.transferLimitForeign) ∧
    (0 ≤ s.transferRequestedForeign - allowedTransferForeign s) ∧
    (∀ (limit₂ : ℝ), s.transferLimitForeign ≤ limit₂ → allowedTransferForeign s ≤
        min limit₂ s.transferRequestedForeign) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold allowedTransferForeign
    exact min_le_left _ _
  · unfold allowedTransferForeign
    exact min_le_right _ _
  · intro hwithin
    unfold allowedTransferForeign
    exact min_eq_right hwithin
  · intro hwithin
    unfold allowedTransferForeign
    exact min_eq_left hwithin
  · have hle : allowedTransferForeign s ≤ s.transferRequestedForeign := by
      unfold allowedTransferForeign
      exact min_le_right _ _
    linarith
  · intro limit₂ hlimit
    unfold allowedTransferForeign
    exact min_le_min hlimit le_rfl

#print axioms SovereignAndCurrencyRisk.transfer_restriction

/-- **Blocked share and net transfer.** The net transfer is the complementary
share of the request; blocked amount plus net is the request; the net is
positive exactly below a unit blocked share at a positive request; a higher
blocked share lowers the net exactly. -/
theorem blocked_share_and_net_transfer
    (s : SovereignRiskSystem) : (s.blockedShare * s.transferRequestedForeign +
        remainderAfterShareOf s.blockedShare s.transferRequestedForeign =
      s.transferRequestedForeign) ∧ (0 < s.transferRequestedForeign →
      (0 < remainderAfterShareOf s.blockedShare s.transferRequestedForeign ↔
        s.blockedShare < 1)) ∧ (∀ (share₁ : ℝ), ∀ (share₂ : ℝ),
      remainderAfterShareOf share₂ s.transferRequestedForeign -
        remainderAfterShareOf share₁ s.transferRequestedForeign = -(share₂ - share₁) *
          s.transferRequestedForeign) ∧ (s.blockedShare = 1 →
      remainderAfterShareOf s.blockedShare s.transferRequestedForeign = 0) ∧
    (s.blockedShare = 0 → remainderAfterShareOf s.blockedShare
        s.transferRequestedForeign = s.transferRequestedForeign) ∧
    (0 ≤ s.blockedShare → s.blockedShare ≤ 1 → 0 ≤ s.transferRequestedForeign →
      remainderAfterShareOf s.blockedShare s.transferRequestedForeign ≤
        s.transferRequestedForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold remainderAfterShareOf
    ring
  · intro hrequest
    unfold remainderAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.blockedShare :=
        le_of_not_gt hcon
      have hnonpos : (1 - s.blockedShare) *
          s.transferRequestedForeign ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
          hrequest.le
      linarith
    · intro h
      exact mul_pos (by linarith) hrequest
  · intro share₁ share₂
    unfold remainderAfterShareOf
    ring
  · intro hshare
    unfold remainderAfterShareOf
    rw [hshare]
    ring
  · intro hshare
    unfold remainderAfterShareOf
    rw [hshare]
    ring
  · intro hshare0 hshare1 hrequest
    unfold remainderAfterShareOf
    nlinarith [mul_nonneg hshare0 hrequest]

#print axioms SovereignAndCurrencyRisk.blocked_share_and_net_transfer


/-- **Currency mismatch position.** The net foreign position is foreign
assets less foreign liabilities, negative exactly when liabilities exceed
assets and zero exactly at equality; extra foreign assets raise it exactly,
and the net liability is its negative. -/
theorem currency_mismatch_position
    (s : SovereignRiskSystem) : (netForeignPositionForeign s = s.foreignAssetsForeign -
        s.foreignLiabilitiesForeign) ∧ (netForeignPositionForeign s < 0 ↔
      s.foreignAssetsForeign < s.foreignLiabilitiesForeign) ∧
    (netForeignPositionForeign s = 0 ↔ s.foreignAssetsForeign =
        s.foreignLiabilitiesForeign) ∧ (netForeignLiabilityForeign s =
      -netForeignPositionForeign s) ∧ (∀ (extra : ℝ), (s.foreignAssetsForeign + extra) -
          s.foreignLiabilitiesForeign = netForeignPositionForeign s + extra) ∧
    (0 < netForeignLiabilityForeign s ↔ s.foreignAssetsForeign <
        s.foreignLiabilitiesForeign) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold netForeignPositionForeign
    constructor <;> intro h <;>
    linarith
  · unfold netForeignPositionForeign
    constructor <;> intro h <;>
    linarith
  · unfold netForeignLiabilityForeign netForeignPositionForeign
    ring
  · intro extra
    unfold netForeignPositionForeign
    ring
  · unfold netForeignLiabilityForeign
    constructor <;> intro h <;>
    linarith

#print axioms SovereignAndCurrencyRisk.currency_mismatch_position

/-- **Depreciation and the mismatch burden.** The home-currency net liability
is the rate times liabilities less assets; the stressed rate changes it by
exactly the rate change times the net foreign liability; a higher stressed
rate raises the burden at a positive net liability. -/
theorem depreciation_and_mismatch_burden (s : SovereignRiskSystem) :
    (homeValueOf s.nominalRate (netForeignLiabilityForeign s) =
      s.nominalRate * (s.foreignLiabilitiesForeign - s.foreignAssetsForeign)) ∧
    (homeValueOf s.stressedRate (netForeignLiabilityForeign s) -
        homeValueOf s.nominalRate (netForeignLiabilityForeign s) =
      (s.stressedRate - s.nominalRate) * netForeignLiabilityForeign s) ∧
    (s.nominalRate < s.stressedRate → 0 < netForeignLiabilityForeign s →
      homeValueOf s.nominalRate (netForeignLiabilityForeign s) <
        homeValueOf s.stressedRate (netForeignLiabilityForeign s)) ∧
    (s.foreignAssetsForeign = s.foreignLiabilitiesForeign → homeValueOf s.stressedRate
        (netForeignLiabilityForeign s) = 0) ∧ (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      rate₁ ≤ rate₂ → 0 ≤ netForeignLiabilityForeign s →
      homeValueOf rate₁ (netForeignLiabilityForeign s) ≤ homeValueOf rate₂
          (netForeignLiabilityForeign s)) ∧ (homeValueOf s.nominalRate
          (netForeignLiabilityForeign s) = -homeValueOf s.nominalRate
          (netForeignPositionForeign s)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold homeValueOf
    ring
  · intro hrate hliability
    have hchange : 0 < (s.stressedRate - s.nominalRate) *
        netForeignLiabilityForeign s := mul_pos (by linarith) hliability
    unfold homeValueOf at hchange ⊢
    nlinarith [hchange]
  · intro hequal
    unfold homeValueOf netForeignLiabilityForeign
    rw [hequal]
    ring
  · intro rate₁ rate₂ hrate hliability
    unfold homeValueOf
    exact mul_le_mul_of_nonneg_right hrate hliability
  · unfold homeValueOf netForeignLiabilityForeign netForeignPositionForeign
    ring

#print axioms SovereignAndCurrencyRisk.depreciation_and_mismatch_burden

/-- **Debt service and home income.** Home-currency debt service is the rate
times foreign debt service; its share of home income is within a stated
bound exactly at the stated comparison at positive income; the stressed
rate changes the home amount exactly. -/
theorem debt_service_and_home_income
    (s : SovereignRiskSystem) : (homeValueOf s.nominalRate s.debtServiceForeign =
      s.nominalRate * s.debtServiceForeign) ∧ (0 < s.homeIncomeHome → ∀ (bound : ℝ),
      (homeValueOf s.nominalRate s.debtServiceForeign / s.homeIncomeHome ≤ bound ↔
        homeValueOf s.nominalRate s.debtServiceForeign ≤ bound * s.homeIncomeHome)) ∧
    (homeValueOf s.stressedRate s.debtServiceForeign -
        homeValueOf s.nominalRate s.debtServiceForeign =
      (s.stressedRate - s.nominalRate) * s.debtServiceForeign) ∧
    (0 < s.nominalRate → 0 < s.debtServiceForeign → 0 < homeValueOf s.nominalRate
        s.debtServiceForeign) ∧ (∀ (extra : ℝ), homeValueOf s.nominalRate
          (s.debtServiceForeign + extra) =
        homeValueOf s.nominalRate s.debtServiceForeign + s.nominalRate * extra) ∧
    (s.debtServiceForeign = 0 → homeValueOf s.nominalRate s.debtServiceForeign =
        0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hincome bound
    rw [div_le_iff₀ hincome]
  · unfold homeValueOf
    ring
  · intro hrate hservice
    unfold homeValueOf
    exact mul_pos hrate hservice
  · intro extra
    unfold homeValueOf
    ring
  · intro hservice
    unfold homeValueOf
    rw [hservice]
    ring

#print axioms SovereignAndCurrencyRisk.debt_service_and_home_income

/-- **Reserve cover and the external balance.** Cover is reserve over import
payments, at least a stated multiple exactly at the stated comparison at
positive imports; the external balance is exports less imports less debt
service; next reserve is non-negative exactly when the deficit is within the reserve. -/
theorem reserve_cover_and_external_balance (s : SovereignRiskSystem) :
    (reserveCoverOf s.reserveForeign s.importPaymentsForeign =
      s.reserveForeign / s.importPaymentsForeign) ∧
    (0 < s.importPaymentsForeign → ∀ (multiple : ℝ),
      (multiple ≤ reserveCoverOf s.reserveForeign s.importPaymentsForeign ↔
        multiple * s.importPaymentsForeign ≤ s.reserveForeign)) ∧
    (externalBalanceForeign s = s.exportReceiptsForeign - s.importPaymentsForeign -
        s.debtServiceForeign) ∧ (nextReserveForeign s =
      s.reserveForeign + externalBalanceForeign s) ∧ (0 ≤ nextReserveForeign s ↔
      -externalBalanceForeign s ≤ s.reserveForeign) ∧ (externalBalanceForeign s = 0 →
      nextReserveForeign s = s.reserveForeign) ∧ (∀ (extra : ℝ),
      (s.reserveForeign + extra) + externalBalanceForeign s =
        nextReserveForeign s + extra) := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro himports multiple
    unfold reserveCoverOf
    rw [le_div_iff₀ himports]
  · unfold nextReserveForeign
    constructor <;> intro h <;>
    linarith
  · intro hbalance
    unfold nextReserveForeign
    rw [hbalance]
    ring
  · intro extra
    unfold nextReserveForeign
    ring

#print axioms SovereignAndCurrencyRisk.reserve_cover_and_external_balance


/-- **Jurisdictional haircut and collateral.** The enforceable claim is the
complementary share after the haircut; haircut amount plus enforceable
claim is the claim; the enforceable claim is positive exactly below a unit
haircut at a positive claim; collateral covering it leaves no positive shortfall. -/
theorem jurisdictional_haircut_and_collateral (s : SovereignRiskSystem) :
    (s.jurisdictionalHaircutShare * s.claimDueForeign + remainderAfterShareOf
          s.jurisdictionalHaircutShare s.claimDueForeign = s.claimDueForeign) ∧
    (0 < s.claimDueForeign → (0 < remainderAfterShareOf s.jurisdictionalHaircutShare
          s.claimDueForeign ↔ s.jurisdictionalHaircutShare < 1)) ∧
    (remainderAfterShareOf s.jurisdictionalHaircutShare
          s.claimDueForeign ≤ s.collateralForeign → remainderAfterShareOf
          s.jurisdictionalHaircutShare s.claimDueForeign - s.collateralForeign ≤ 0) ∧
    (∀ (share₁ : ℝ), ∀ (share₂ : ℝ), remainderAfterShareOf share₂ s.claimDueForeign -
          remainderAfterShareOf share₁ s.claimDueForeign =
        -(share₂ - share₁) * s.claimDueForeign) ∧ (s.jurisdictionalHaircutShare = 0 →
      remainderAfterShareOf s.jurisdictionalHaircutShare
          s.claimDueForeign = s.claimDueForeign) ∧ (∀ (extra : ℝ), remainderAfterShareOf
            s.jurisdictionalHaircutShare s.claimDueForeign -
          (s.collateralForeign + extra) = (remainderAfterShareOf
            s.jurisdictionalHaircutShare s.claimDueForeign - s.collateralForeign) -
          extra) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold remainderAfterShareOf
    ring
  · intro hclaim
    unfold remainderAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.jurisdictionalHaircutShare :=
        le_of_not_gt hcon
      have hnonpos : (1 - s.jurisdictionalHaircutShare) *
          s.claimDueForeign ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
          hclaim.le
      linarith
    · intro h
      exact mul_pos (by linarith) hclaim
  · intro hcover
    linarith
  · intro share₁ share₂
    unfold remainderAfterShareOf
    ring
  · intro hshare
    unfold remainderAfterShareOf
    rw [hshare]
    ring
  · intro extra
    ring

#print axioms SovereignAndCurrencyRisk.jurisdictional_haircut_and_collateral

/-- **Rollover and the maturity wall.** The rolled amount is the rollover
share times the maturing claim and the cash need is the complementary
share; the two sum to the maturing claim; the need is positive exactly
below a unit rollover share at a positive maturing claim. -/
theorem rollover_and_maturity_wall (s : SovereignRiskSystem) :
    (paidAtShareOf s.rolloverShare s.maturingClaimForeign +
        remainderAfterShareOf s.rolloverShare s.maturingClaimForeign =
      s.maturingClaimForeign) ∧ (0 < s.maturingClaimForeign →
      (0 < remainderAfterShareOf s.rolloverShare s.maturingClaimForeign ↔
        s.rolloverShare < 1)) ∧ (remainderAfterShareOf s.rolloverShare
          s.maturingClaimForeign ≤ s.reserveForeign + s.exportReceiptsForeign ↔
      remainderAfterShareOf s.rolloverShare s.maturingClaimForeign -
        s.exportReceiptsForeign ≤ s.reserveForeign) ∧ (∀ (share₁ : ℝ), ∀ (share₂ : ℝ),
      remainderAfterShareOf share₂ s.maturingClaimForeign - remainderAfterShareOf share₁
          s.maturingClaimForeign = -(share₂ - share₁) * s.maturingClaimForeign) ∧
    (s.rolloverShare = 1 → remainderAfterShareOf s.rolloverShare
        s.maturingClaimForeign = 0) ∧ (s.rolloverShare = 0 →
      remainderAfterShareOf s.rolloverShare s.maturingClaimForeign =
        s.maturingClaimForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold paidAtShareOf remainderAfterShareOf
    ring
  · intro hmaturing
    unfold remainderAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.rolloverShare := le_of_not_gt hcon
      have hnonpos : (1 - s.rolloverShare) * s.maturingClaimForeign ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hmaturing.le
      linarith
    · intro h
      exact mul_pos (by linarith) hmaturing
  · constructor <;> intro h <;>
    linarith
  · intro share₁ share₂
    unfold remainderAfterShareOf
    ring
  · intro hshare
    unfold remainderAfterShareOf
    rw [hshare]
    ring
  · intro hshare
    unfold remainderAfterShareOf
    rw [hshare]
    ring

#print axioms SovereignAndCurrencyRisk.rollover_and_maturity_wall

/-- **Contingent exposure and guarantees.** Total exposure is the claim due
plus the contingent guarantee, exceeding the claim exactly when the
contingent amount is positive; assets cover total exposure exactly at the
stated comparison; called plus uncalled guarantee is the contingent amount. -/
theorem contingent_exposure_and_guarantees (s : SovereignRiskSystem) :
    (totalExposureForeign s = s.claimDueForeign + s.contingentGuaranteeForeign) ∧
    (s.claimDueForeign < totalExposureForeign s ↔ 0 < s.contingentGuaranteeForeign) ∧
    (totalExposureForeign s ≤ s.assetsAvailableForeign ↔ s.contingentGuaranteeForeign ≤
        s.assetsAvailableForeign - s.claimDueForeign) ∧
    (paidAtShareOf s.guaranteeCallShare s.contingentGuaranteeForeign +
        remainderAfterShareOf s.guaranteeCallShare s.contingentGuaranteeForeign =
      s.contingentGuaranteeForeign) ∧ (s.contingentGuaranteeForeign = 0 →
      totalExposureForeign s = s.claimDueForeign) ∧ (∀ (extra : ℝ),
      totalExposureForeign s + extra = s.claimDueForeign +
          (s.contingentGuaranteeForeign + extra)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold totalExposureForeign
    constructor <;> intro h <;>
    linarith
  · unfold totalExposureForeign
    constructor <;> intro h <;>
    linarith
  · unfold paidAtShareOf remainderAfterShareOf
    ring
  · intro hcontingent
    unfold totalExposureForeign
    rw [hcontingent]
    ring
  · intro extra
    unfold totalExposureForeign
    ring

#print axioms SovereignAndCurrencyRisk.contingent_exposure_and_guarantees

/-- **Headline: sovereign and currency risk.** Payment plus shortfall is the
claim; the allowed transfer is within the limit; a blocked share below one
leaves a positive net transfer; liabilities above assets give a negative
net position; a higher stressed rate raises a positive mismatch burden; a
deficit within the reserve leaves next reserve non-negative; a haircut
below one leaves a positive enforceable claim. -/
theorem sovereign_and_currency_risk
    (s : SovereignRiskSystem) : (paidAtShareOf s.recoveryShare s.claimDueForeign +
        remainderAfterShareOf s.recoveryShare s.claimDueForeign = s.claimDueForeign) ∧
    (allowedTransferForeign s ≤ s.transferLimitForeign) ∧
    (0 < s.transferRequestedForeign → s.blockedShare < 1 →
      0 < remainderAfterShareOf s.blockedShare s.transferRequestedForeign) ∧
    (s.foreignAssetsForeign < s.foreignLiabilitiesForeign →
      netForeignPositionForeign s < 0) ∧ (s.nominalRate < s.stressedRate →
      0 < netForeignLiabilityForeign s → homeValueOf s.nominalRate
          (netForeignLiabilityForeign s) < homeValueOf s.stressedRate
          (netForeignLiabilityForeign s)) ∧
    (-externalBalanceForeign s ≤ s.reserveForeign → 0 ≤ nextReserveForeign s) ∧
    (0 < s.claimDueForeign → s.jurisdictionalHaircutShare < 1 →
      0 < remainderAfterShareOf s.jurisdictionalHaircutShare s.claimDueForeign) ∧
    (s.assetsAvailableForeign < s.claimDueForeign → 0 < s.claimDueForeign -
        s.assetsAvailableForeign) := by
  have hrecovery := sovereign_claim_and_recovery s
  have htransfer := transfer_restriction s
  have hblocked := blocked_share_and_net_transfer s
  have hposition := currency_mismatch_position s
  have hburden := depreciation_and_mismatch_burden s
  have hreserve := reserve_cover_and_external_balance s
  have hhaircut :=
    jurisdictional_haircut_and_collateral s
  have hassets := assets_and_par_shortfall s
  refine ⟨hrecovery.2.1, htransfer.2.1, ?_, ?_, hburden.2.2.1, ?_, ?_, hassets.1⟩
  · intro hrequest hshare
    exact (hblocked.2.1 hrequest).2 hshare
  · intro hliabilities
    exact hposition.2.1.2 hliabilities
  · intro hdeficit
    exact hreserve.2.2.2.2.1.2 hdeficit
  · intro hclaim hshare
    exact (hhaircut.2.1 hclaim).2 hshare

#print axioms SovereignAndCurrencyRisk.sovereign_and_currency_risk


/-- **NEGATIVE: default shortfall.** Claim `200`, assets `150`: asset gap
`50`; recovery share `3 / 5` pays `120`, shortfall `80`, below the claim by
exactly the shortfall. -/
theorem default_shortfall_NEGATIVE : ((200 : ℝ) - 150 = 50) ∧
    (paidAtShareOf (3 / 5) 200 = 120) ∧ (remainderAfterShareOf (3 / 5) 200 = 80) ∧
    (paidAtShareOf (3 / 5) 200 < 200) ∧ ((200 : ℝ) - paidAtShareOf (3 / 5) 200 = 80) ∧
    (∀ (claim : ℝ), ∀ (assets : ℝ), assets < claim → 0 < claim - assets) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [paidAtShareOf]
  · norm_num [remainderAfterShareOf]
  · norm_num [paidAtShareOf]
  · norm_num [paidAtShareOf]
  · intro claim assets hgap
    linarith

#print axioms SovereignAndCurrencyRisk.default_shortfall_NEGATIVE

/-- **NEGATIVE: transfer blocked.** Requested `80`, limit `50`: allowed `50`,
blocked `30`; blocked share `3 / 8` nets `50`, below the request by `30`. -/
theorem transfer_blocked_NEGATIVE : (min (50 : ℝ) 80 = 50) ∧
    ((80 : ℝ) - min 50 80 = 30) ∧ (remainderAfterShareOf (3 / 8) 80 = 50) ∧
    (remainderAfterShareOf (3 / 8) 80 < 80) ∧
    ((80 : ℝ) - remainderAfterShareOf (3 / 8) 80 = 30) ∧ (¬ (80 : ℝ) ≤ 50) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [remainderAfterShareOf]

#print axioms SovereignAndCurrencyRisk.transfer_blocked_NEGATIVE

/-- **NEGATIVE: depreciation mismatch.** Liabilities `300`, foreign assets
`180`: net foreign liability `120`; home burden `480` at rate `4` and `600`
at stressed rate `5`, an increase of `120`. -/
theorem depreciation_mismatch_NEGATIVE :
    ((300 : ℝ) - 180 = 120) ∧ (homeValueOf 4 (300 - 180) = 480) ∧
    (homeValueOf 5 (300 - 180) = 600) ∧ (homeValueOf 5 (300 - 180) -
      homeValueOf 4 (300 - 180) = 120) ∧ (homeValueOf 4 (300 - 180) <
      homeValueOf 5 (300 - 180)) ∧ ((5 : ℝ) - 4 = 1 ∧ (1 : ℝ) * 120 = 120) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [homeValueOf]

#print axioms SovereignAndCurrencyRisk.depreciation_mismatch_NEGATIVE

/-- **NEGATIVE: reserve and rollover.** Maturing claim `100`, rollover share
`2 / 5`: cash need `60` against reserve `40`, gap `20`; exports `30`,
imports `50`, debt service `30` give external balance `-50` and next reserve `-10`. -/
theorem reserve_and_rollover_NEGATIVE : (remainderAfterShareOf (2 / 5) 100 = 60) ∧
    (remainderAfterShareOf (2 / 5) 100 - 40 = 20) ∧ ((30 : ℝ) - 50 - 30 = -50) ∧
    ((40 : ℝ) + (-50) = -10) ∧ ((40 : ℝ) + (-50) < 0) ∧
    (∀ (reserve : ℝ), ∀ (balance : ℝ), -balance > reserve → reserve + balance < 0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · norm_num [remainderAfterShareOf]
  · norm_num [remainderAfterShareOf]
  · intro reserve balance hdeficit
    linarith

#print axioms SovereignAndCurrencyRisk.reserve_and_rollover_NEGATIVE

/-- **Cited landed legs.** Par claims above assets leave a holder short;
units at a stated value recover the amount raised; a waterfall pays the
smaller of pool and claims; reserve cover holds exactly at capacity
reaching the largest claim; the least foreign share, home-retained surplus
and net foreign-exchange condition for imported hardware. -/
theorem cited_risk_legs :
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧ (∀ (Pool : ℕ), ∀ (cs : List ℕ),
      (FinancingClaims.waterfall Pool cs).sum = min Pool cs.sum) ∧
    (∀ (Lmax : ℝ), ∀ (C : ℝ), ∀ (T : ℝ), 0 ≤ T → 0 ≤ Lmax →
      (ReserveChoice.covers Lmax C T ↔ Lmax ≤ C)) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ), ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c → c / T / ImportedCapital.m p o δ c *
            ImportedCapital.m p o δ c = c / T ∧ (c / T / ImportedCapital.m p o δ c ≤ 1 ↔
          c / T ≤ ImportedCapital.m p o δ c)) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ), ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c → (1 - c / T / ImportedCapital.m p o δ c) *
          ImportedCapital.m p o δ c = ImportedCapital.m p o δ c - c / T) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ), ∀ (T : ℝ), ∀ (f : ℝ),
      0 < ImportedCapital.m p o δ c - c / T - f ↔ f < p - o - δ * c - c / T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay hshort
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro Pool cs
    exact FinancingClaims.waterfall_sum (P := Pool) (cs := cs)
  · intro Lmax C T hT hL
    exact ReserveChoice.covers_iff (Lmax := Lmax) (C := C) (T := T) hT hL
  · intro p o δ c T hm
    exact ImportedCapital.share_star (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T hm
    exact ImportedCapital.home_retained (p := p) (o := o) (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T f
    exact ImportedCapital.nfx_pos_iff p o δ c T f

#print axioms SovereignAndCurrencyRisk.cited_risk_legs

/-- **Concrete witness.** Paid `120`, shortfall `80`, asset gap `50`; allowed
transfer `50`, blocked `30`, net transfer `50`; net position `-120`, home
burden `480`, stressed burden `600`; home debt service `240`, income share
`4 / 15`; reserve cover `3 / 2`, external balance `-10`, next reserve `80`;
enforceable claim `150`, collateral shortfall `60`; rolled `60`, cash need
`40`; total exposure `240`, called guarantee `20`. -/
theorem witness_concrete :
    (paidAtShareOf witnessSystem.recoveryShare witnessSystem.claimDueForeign = 120) ∧
    (remainderAfterShareOf witnessSystem.recoveryShare
      witnessSystem.claimDueForeign = 80) ∧ (witnessSystem.claimDueForeign -
      witnessSystem.assetsAvailableForeign = 50) ∧
    (allowedTransferForeign witnessSystem = 50) ∧
    (witnessSystem.transferRequestedForeign -
      allowedTransferForeign witnessSystem = 30) ∧
    (remainderAfterShareOf witnessSystem.blockedShare
      witnessSystem.transferRequestedForeign = 50) ∧
    (netForeignPositionForeign witnessSystem = -120) ∧
    (homeValueOf witnessSystem.nominalRate (netForeignLiabilityForeign witnessSystem) =
        480) ∧ (homeValueOf witnessSystem.stressedRate
      (netForeignLiabilityForeign witnessSystem) = 600) ∧
    (homeValueOf witnessSystem.nominalRate witnessSystem.debtServiceForeign = 240) ∧
    (homeValueOf witnessSystem.nominalRate witnessSystem.debtServiceForeign /
      witnessSystem.homeIncomeHome = 4 / 15) ∧
    (reserveCoverOf witnessSystem.reserveForeign
      witnessSystem.importPaymentsForeign = 3 / 2) ∧
    (externalBalanceForeign witnessSystem = -10) ∧
    (nextReserveForeign witnessSystem = 80) ∧ (remainderAfterShareOf
        witnessSystem.jurisdictionalHaircutShare witnessSystem.claimDueForeign = 150) ∧
    (remainderAfterShareOf witnessSystem.jurisdictionalHaircutShare
          witnessSystem.claimDueForeign - witnessSystem.collateralForeign = 60) ∧
    (paidAtShareOf witnessSystem.rolloverShare
      witnessSystem.maturingClaimForeign = 60) ∧
    (remainderAfterShareOf witnessSystem.rolloverShare
      witnessSystem.maturingClaimForeign = 40) ∧
    (totalExposureForeign witnessSystem = 240) ∧
    (paidAtShareOf witnessSystem.guaranteeCallShare
      witnessSystem.contingentGuaranteeForeign = 20) ∧
    (witnessSystem.domesticRevenueHome = 1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [paidAtShareOf, remainderAfterShareOf,
      allowedTransferForeign, netForeignPositionForeign,
      netForeignLiabilityForeign, homeValueOf, reserveCoverOf, externalBalanceForeign,
      nextReserveForeign, totalExposureForeign, witnessSystem]

#print axioms SovereignAndCurrencyRisk.witness_concrete

end

end SovereignAndCurrencyRisk
