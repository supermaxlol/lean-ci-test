/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FactorShares
import OwnershipDistribution
import FinancingClaims

/-!
# Observable implications of ownership economies (Stage 1407)

Roadmap 1367--1416, Milestone 19 (1407--1411), Stage 1407, the milestone
opener: testable implications of the theory for output, investment,
ownership, risk and distribution. The landed base already has the pieces
separately: capital income is the fraction `α` of output in the stationary
split (`FactorShares.capital_income`, Stage 928); capital income is
distributed exactly in proportion to ownership, and total household wealth
is labour income plus the whole profit when ownership shares sum to one
(`OwnershipDistribution.capital_income_share`, `total_wealth`, Stage 250);
and claims above the assets cannot all be paid at par, while payment at
net asset value pays out exactly the assets (`FinancingClaims.par_trilemma`,
`nav_total`). The neighbouring Milestone 19 stages state the rest of the
empirical programme in prose for this opener: identification and calibration
(1408), the evidence dataset (1409), matched comparison of financial
architectures (1410), and out-of-sample validation (1411). What no landed
stage joins is the observable question stated before any data are consulted:
if an ownership economy is observed through output, consumption, investment,
public spending, the wage bill, profit, other income, broad and top
ownership shares, the capital stock, saving, assets, claims, reserves, a
prediction made in advance with a stated tolerance, a comparator economy,
downside profit and population, which combinations of those observables the
theory rules in, which it rules out, and exactly where the boundaries lie --
an accounting residual that is not zero, ownership shares summing above
one, a prediction landing outside its tolerance, and claims beyond assets
plus reserves. This stage builds that join.

The restricted layer is one economy, one period, and a stated set of
observables, with no dataset in hand and none claimed. Every number is a
supplied observable or a supplied prediction; an implication here is a
conditional arithmetic statement of the form: if the observables take these
values and the stated conditions hold, then the derived observable must take
that value, and a measured departure is a residual of exactly the stated
size. Nothing is estimated, sampled, or fitted in this layer, and no
observable is asserted to occur in any real economy.

**Results.**

* `output_accounting_implication`: the accounting residual is output less
  consumption less investment less public spending; it is zero exactly when
  output equals that absorption, positive exactly when output exceeds it,
  and extra output raises it by exactly the extra amount.
* `income_split_implication`: the income residual is output less the wage
  bill less profit less other income; it is zero exactly when the three
  income parts exhaust output, and at positive output the profit share of
  output is profit over output, below one exactly when profit is below output.
* `investment_and_capital_implication`: next capital is undepreciated
  capital plus investment; it exceeds current capital exactly when
  investment exceeds depreciation, and the investment share of output is
  investment over output at positive output.
* `ownership_income_implication`: broad and top ownership incomes are their
  shares times profit; when the shares sum to one the incomes sum to profit,
  and at non-zero profit each income share of profit is exactly its
  ownership share.
* `distribution_implication`: the top-less-broad income gap is the share gap
  times profit; at positive profit its sign is exactly the sign of the share
  gap, and equal shares give equal incomes.
* `risk_sharing_implication`: when profit falls to its downside value, the
  broad and top income losses are their shares of the profit fall, the two
  losses sum to the whole fall when the shares sum to one, and downside
  incomes are the shares of downside profit.
* `saving_investment_implication`: saving less investment is zero exactly
  when saving equals investment, positive exactly when saving exceeds it,
  and extra saving raises the surplus by exactly the extra amount.
* `reserve_and_claims_implication`: the cover surplus is assets plus
  reserves less claims; it is non-negative exactly when claims are within
  assets plus reserves, and a shortfall is claims less that cover.
* `prediction_residual_implication`: the prediction residual is observed
  output less predicted output; it lies within tolerance exactly when it is
  between minus tolerance and tolerance, and outside exactly when it is
  below minus tolerance or above tolerance.
* `comparative_implication`: the output difference against the comparator
  is output less comparator output, positive exactly when output exceeds the
  comparator, and per-capita output is output over population.
* `measurement_revision_implication`: revising an observed value by a stated
  amount revises its residual against any prediction by exactly that
  amount, a revision that closes the residual brings the revised value to
  the prediction, and two residuals against the same prediction differ by
  exactly the difference of the observed values.
* `breadth_concentration_implication`: at shares summing to one, the broad
  share exceeds one half exactly when broad income exceeds top income at
  positive profit; the concentration gap top less broad is twice the top
  share less one, times profit; a zero broad share gives zero broad income
  at any profit.
* `joint_observable_conditions`: under a zero accounting residual, shares
  summing to one, a prediction within tolerance and claims within cover,
  output equals absorption, ownership incomes sum to profit, the residual
  is within its band, and the cover surplus is non-negative.
* `scale_and_units_implication`: scaling output and investment by the same
  non-zero factor leaves the investment share unchanged; scaling profit and
  broad income together leaves the broad share of profit unchanged; per-
  capita output times population returns output at non-zero population.
* `observable_implications_of_ownership_economies` (headline): under the
  stated accounting, share, tolerance and cover conditions, output equals
  absorption, the income parts exhaust output at a zero income residual,
  ownership incomes sum to profit with the broad share of profit equal to
  the broad ownership share, downside losses split by shares, the prediction
  residual is within tolerance, claims are covered, and capital grows
  exactly when investment exceeds depreciation.
* `accounting_residual_NEGATIVE` (NEGATIVE): output `900` against
  consumption `600`, investment `250` and public spending `150` leaves an
  accounting residual of `-100`. Absorption beyond output is not an
  observable implication of the theory; it is a measurement or a model
  failure of exactly that size.
* `shares_above_one_NEGATIVE` (NEGATIVE): broad and top shares of `3 / 5`
  each sum to `6 / 5`, and at profit `300` the two ownership incomes sum to
  `360`, above the profit there is to distribute. Shares of one profit
  cannot sum above one.
* `prediction_outside_tolerance_NEGATIVE` (NEGATIVE): observed output `1040`
  against a prediction of `980` leaves a residual of `60`, outside a
  tolerance of `25` by `35`. A prediction stated with a tolerance is
  falsified, in this layer, exactly by landing outside it.
* `claims_beyond_cover_NEGATIVE` (NEGATIVE): claims of `900` against assets
  of `800` and reserves of `50` leave a cover surplus of `-50`. Claims
  beyond assets plus reserves cannot all be paid from that cover.
* `cited_observable_legs`: landed legs cited whole -- capital income as the
  fraction `α` of output (Stage 928), capital income distributed in
  proportion to ownership and total wealth as labour income plus profit
  (Stage 250), and par claims above assets leaving a holder short with net-
  asset-value payment paying exactly the assets and units at a stated value
  recovering the amount raised (`FinancingClaims`).
* `witness_concrete`: output `1000`, consumption `600`, investment `250`,
  public spending `150`, accounting residual `0`; wage bill `550`, profit
  `300`, other income `150`, income residual `0`; broad share `3 / 5`, top
  share `2 / 5`, broad income `180`, top income `120`; capital `2000`,
  depreciation rate `1 / 20`, depreciation `100`, next capital `2150`;
  saving `400`, saving less investment `150`; assets `800`, claims `750`,
  reserves `100`, cover surplus `150`; predicted output `980`, prediction
  residual `20`, tolerance `25`; comparator output `950`, difference `50`;
  downside profit `200`, broad downside income `120`, broad loss `60`;
  population `50`, per-capita output `20`.

**Supplied:** output, consumption, investment, public spending, wage bill,
profit, other income, broad and top ownership shares, capital stock,
depreciation rate, saving, assets, claims, reserves, predicted output,
tolerance, comparator output, downside profit, and population. No dataset
is supplied or claimed in hand; these are the observables a dataset would
have to report, at whatever values it reports them.
**Derived:** accounting and income residuals, profit and investment shares
of output, depreciation and next capital, broad and top ownership incomes
and their gap, downside incomes and losses, the saving-investment surplus,
the cover surplus and shortfall, the prediction residual and its position
against tolerance, the comparator difference, per-capita output, and all
four NEGATIVEs.

**Built on.** `FactorShares` (Stage 928), `OwnershipDistribution`
(Stage 250), `FinancingClaims`, cited as proved there, not re-derived.
Neighbouring Milestone 19 stages 1408--1411 are prose-cited only, not
imported.

**Status: PARTIAL.** The one-economy, one-period observable arithmetic is
complete as stated, and it opens Milestone 19 as a checked set of
conditional implications stated before data are consulted. Not yet joined:
any dataset, measurement definition, or sampling frame (1409);
identification of the parameters behind the observables and calibration
against moments (1408); matched comparison against debt-based, equity-based
and mixed architectures (1410); out-of-sample testing on evidence not used
to state the implications (1411); dynamics of the observables across
periods; heterogeneity within the broad and top groups; join to landed GE.

**Not claimed.** No data are in hand and none are claimed; supplied numbers
are not measured economies, estimates, or forecasts; a zero residual at
supplied numbers is not evidence the theory holds anywhere; a prediction
within tolerance at supplied numbers is not a successful prediction;
ownership income as a share of profit is not a claim about welfare or
distribution within either group; no number about any real country, sector,
firm or household. -/

namespace ObservableImplicationsOfOwnershipEconomies

noncomputable section

/-- One ownership economy observed for one period. Each field on its own
line with its own type. -/
structure ObservableSystem where
  output : ℝ
  consumption : ℝ
  investment : ℝ
  publicSpending : ℝ
  wageBill : ℝ
  profit : ℝ
  otherIncome : ℝ
  broadShare : ℝ
  topShare : ℝ
  capitalStock : ℝ
  depreciationRate : ℝ
  saving : ℝ
  assets : ℝ
  claims : ℝ
  reserves : ℝ
  predictedOutput : ℝ
  tolerance : ℝ
  comparatorOutput : ℝ
  downsideProfit : ℝ
  population : ℝ

#print axioms ObservableImplicationsOfOwnershipEconomies.ObservableSystem

/-- Value of a share of an amount. -/
def shareOf (share : ℝ) (amount : ℝ) : ℝ := share * amount

#print axioms ObservableImplicationsOfOwnershipEconomies.shareOf

/-- One observable as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms ObservableImplicationsOfOwnershipEconomies.ratioOf

/-- Residual of an observed value against a predicted value. -/
def residualOf (observed : ℝ) (predicted : ℝ) : ℝ := observed - predicted

#print axioms ObservableImplicationsOfOwnershipEconomies.residualOf

/-- Accounting residual: output less stated absorption. -/
def accountingResidual (s : ObservableSystem) : ℝ :=
  s.output - s.consumption - s.investment - s.publicSpending

#print axioms ObservableImplicationsOfOwnershipEconomies.accountingResidual

/-- Income residual: output less the stated income parts. -/
def incomeResidual (s : ObservableSystem) : ℝ :=
  s.output - s.wageBill - s.profit - s.otherIncome

#print axioms ObservableImplicationsOfOwnershipEconomies.incomeResidual

/-- Broad owners' income from profit. -/
def broadIncome (s : ObservableSystem) : ℝ := shareOf s.broadShare s.profit

#print axioms ObservableImplicationsOfOwnershipEconomies.broadIncome

/-- Top owners' income from profit. -/
def topIncome (s : ObservableSystem) : ℝ := shareOf s.topShare s.profit

#print axioms ObservableImplicationsOfOwnershipEconomies.topIncome

/-- Depreciation of the capital stock in the period. -/
def depreciation (s : ObservableSystem) : ℝ :=
  s.depreciationRate * s.capitalStock

#print axioms ObservableImplicationsOfOwnershipEconomies.depreciation

/-- Next capital: undepreciated capital plus investment. -/
def nextCapital (s : ObservableSystem) : ℝ :=
  s.capitalStock - depreciation s + s.investment

#print axioms ObservableImplicationsOfOwnershipEconomies.nextCapital

/-- Cover surplus: assets plus reserves less claims. -/
def coverSurplus (s : ObservableSystem) : ℝ := s.assets + s.reserves - s.claims

#print axioms ObservableImplicationsOfOwnershipEconomies.coverSurplus

/-- Prediction residual for output. -/
def predictionResidual (s : ObservableSystem) : ℝ :=
  residualOf s.output s.predictedOutput

#print axioms ObservableImplicationsOfOwnershipEconomies.predictionResidual

/-- Per-capita output. -/
def perCapitaOutput (s : ObservableSystem) : ℝ := ratioOf s.output s.population

#print axioms ObservableImplicationsOfOwnershipEconomies.perCapitaOutput

/-- The concrete witness system. -/
def witnessSystem : ObservableSystem where
  output := 1000
  consumption := 600
  investment := 250
  publicSpending := 150
  wageBill := 550
  profit := 300
  otherIncome := 150
  broadShare := 3 / 5
  topShare := 2 / 5
  capitalStock := 2000
  depreciationRate := 1 / 20
  saving := 400
  assets := 800
  claims := 750
  reserves := 100
  predictedOutput := 980
  tolerance := 25
  comparatorOutput := 950
  downsideProfit := 200
  population := 50

#print axioms ObservableImplicationsOfOwnershipEconomies.witnessSystem

/-- **Output accounting implication.** The accounting residual is output
less consumption less investment less public spending; it is zero exactly
when output equals that absorption, positive exactly when output exceeds
it, and extra output raises it exactly. -/
theorem output_accounting_implication (s : ObservableSystem) :
    (accountingResidual s = s.output - s.consumption - s.investment -
        s.publicSpending) ∧
    (accountingResidual s = 0 ↔ s.output = s.consumption + s.investment +
        s.publicSpending) ∧
    (0 < accountingResidual s ↔ s.consumption + s.investment +
        s.publicSpending < s.output) ∧
    (accountingResidual s < 0 ↔ s.output < s.consumption + s.investment +
        s.publicSpending) ∧ (∀ (extra : ℝ),
      (s.output + extra) - s.consumption - s.investment - s.publicSpending =
        accountingResidual s + extra) ∧ (∀ (extra : ℝ),
      s.output - (s.consumption + extra) - s.investment - s.publicSpending =
        accountingResidual s - extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold accountingResidual
    constructor <;> intro h <;> linarith
  · unfold accountingResidual
    constructor <;> intro h <;> linarith
  · unfold accountingResidual
    constructor <;> intro h <;> linarith
  · intro extra
    unfold accountingResidual
    ring
  · intro extra
    unfold accountingResidual
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.output_accounting_implication

/-- **Income split implication.** The income residual is output less the
wage bill less profit less other income, zero exactly when the income
parts exhaust output; the profit share of output is profit over output,
below one exactly when profit is below positive output. -/
theorem income_split_implication (s : ObservableSystem) :
    (incomeResidual s = s.output - s.wageBill - s.profit - s.otherIncome) ∧
    (incomeResidual s = 0 ↔ s.output = s.wageBill + s.profit + s.otherIncome) ∧
    (ratioOf s.profit s.output = s.profit / s.output) ∧
    (0 < s.output → (ratioOf s.profit s.output < 1 ↔ s.profit < s.output)) ∧
    (0 < s.output → (0 < ratioOf s.profit s.output ↔ 0 < s.profit)) ∧
    (s.wageBill + s.profit + s.otherIncome = s.output →
      incomeResidual s = 0) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · unfold incomeResidual
    constructor <;> intro h <;> linarith
  · intro houtput
    unfold ratioOf
    rw [div_lt_one houtput]
  · intro houtput
    unfold ratioOf
    constructor
    · intro h
      by_contra hcon
      have hle : s.profit ≤ 0 := le_of_not_gt hcon
      have hnonpos : s.profit / s.output ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle houtput.le
      linarith
    · intro h
      exact div_pos h houtput
  · intro hsplit
    unfold incomeResidual
    linarith

#print axioms ObservableImplicationsOfOwnershipEconomies.income_split_implication

/-- **Investment and capital implication.** Next capital is undepreciated
capital plus investment; it exceeds current capital exactly when investment
exceeds depreciation, equals it exactly at equality, and the investment
share of output is investment over output. -/
theorem investment_and_capital_implication (s : ObservableSystem) :
    (nextCapital s = s.capitalStock - depreciation s + s.investment) ∧
    (depreciation s = s.depreciationRate * s.capitalStock) ∧
    (s.capitalStock < nextCapital s ↔ depreciation s < s.investment) ∧
    (nextCapital s = s.capitalStock ↔ s.investment = depreciation s) ∧
    (nextCapital s < s.capitalStock ↔ s.investment < depreciation s) ∧
    (ratioOf s.investment s.output = s.investment / s.output) ∧
    (∀ (extra : ℝ), s.capitalStock - depreciation s + (s.investment + extra) =
        nextCapital s + extra) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · unfold nextCapital
    constructor <;> intro h <;> linarith
  · unfold nextCapital
    constructor <;> intro h <;> linarith
  · unfold nextCapital
    constructor <;> intro h <;> linarith
  · intro extra
    unfold nextCapital
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.investment_and_capital_implication

/-- **Ownership income implication.** Broad and top ownership incomes are
their shares times profit; when the shares sum to one the incomes sum to
profit, and at non-zero profit each income share of profit is exactly its
ownership share. -/
theorem ownership_income_implication (s : ObservableSystem) :
    (broadIncome s = s.broadShare * s.profit) ∧
    (topIncome s = s.topShare * s.profit) ∧
    (s.broadShare + s.topShare = 1 → broadIncome s + topIncome s = s.profit) ∧
    (s.profit ≠ 0 → ratioOf (broadIncome s) s.profit = s.broadShare) ∧
    (s.profit ≠ 0 → ratioOf (topIncome s) s.profit = s.topShare) ∧
    (0 ≤ s.broadShare → 0 ≤ s.profit → 0 ≤ broadIncome s) ∧
    (∀ (share₁ : ℝ), ∀ (share₂ : ℝ), share₁ ≤ share₂ → 0 ≤ s.profit →
      shareOf share₁ s.profit ≤ shareOf share₂ s.profit) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hshares
    unfold broadIncome topIncome shareOf
    calc s.broadShare * s.profit + s.topShare * s.profit =
        (s.broadShare + s.topShare) * s.profit := by ring
      _ = s.profit := by rw [hshares]; ring
  · intro hprofit
    unfold ratioOf broadIncome shareOf
    exact mul_div_cancel_right₀ s.broadShare hprofit
  · intro hprofit
    unfold ratioOf topIncome shareOf
    exact mul_div_cancel_right₀ s.topShare hprofit
  · intro hshare hprofit
    unfold broadIncome shareOf
    exact mul_nonneg hshare hprofit
  · intro share₁ share₂ hshare hprofit
    unfold shareOf
    exact mul_le_mul_of_nonneg_right hshare hprofit

#print axioms ObservableImplicationsOfOwnershipEconomies.ownership_income_implication

/-- **Distribution implication.** The top-less-broad income gap is the share
gap times profit; at positive profit the gap is positive exactly when the
top share exceeds the broad share, negative exactly in the reverse case,
and equal shares give equal incomes. -/
theorem distribution_implication (s : ObservableSystem) :
    (topIncome s - broadIncome s = (s.topShare - s.broadShare) * s.profit) ∧
    (0 < s.profit → (broadIncome s < topIncome s ↔ s.broadShare < s.topShare)) ∧
    (0 < s.profit → (topIncome s < broadIncome s ↔ s.topShare < s.broadShare)) ∧
    (s.broadShare = s.topShare → broadIncome s = topIncome s) ∧
    (s.broadShare + s.topShare = 1 → topIncome s = s.profit - broadIncome s) ∧
    (∀ (profit : ℝ), shareOf s.broadShare profit + shareOf s.topShare profit =
        (s.broadShare + s.topShare) * profit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold topIncome broadIncome shareOf
    ring
  · intro hprofit
    unfold broadIncome topIncome shareOf
    constructor
    · intro h
      by_contra hcon
      have hle : s.topShare ≤ s.broadShare := le_of_not_gt hcon
      have hle' : s.topShare * s.profit ≤ s.broadShare * s.profit :=
        mul_le_mul_of_nonneg_right hle hprofit.le
      linarith
    · intro h
      exact mul_lt_mul_of_pos_right h hprofit
  · intro hprofit
    unfold broadIncome topIncome shareOf
    constructor
    · intro h
      by_contra hcon
      have hle : s.broadShare ≤ s.topShare := le_of_not_gt hcon
      have hle' : s.broadShare * s.profit ≤ s.topShare * s.profit :=
        mul_le_mul_of_nonneg_right hle hprofit.le
      linarith
    · intro h
      exact mul_lt_mul_of_pos_right h hprofit
  · intro hshares
    unfold broadIncome topIncome shareOf
    rw [hshares]
  · intro hshares
    unfold broadIncome topIncome shareOf
    have hsum : s.broadShare * s.profit + s.topShare * s.profit = s.profit := by
      calc s.broadShare * s.profit + s.topShare * s.profit =
          (s.broadShare + s.topShare) * s.profit := by ring
        _ = s.profit := by rw [hshares]; ring
    linarith
  · intro profit
    unfold shareOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.distribution_implication

/-- **Risk-sharing implication.** When profit falls to its downside value,
the broad and top income losses are their shares of the profit fall, the
two losses sum to the whole fall when the shares sum to one, and downside
incomes are the shares of downside profit. -/
theorem risk_sharing_implication (s : ObservableSystem) :
    (broadIncome s - shareOf s.broadShare s.downsideProfit =
        s.broadShare * (s.profit - s.downsideProfit)) ∧
    (topIncome s - shareOf s.topShare s.downsideProfit =
        s.topShare * (s.profit - s.downsideProfit)) ∧
    (s.broadShare + s.topShare = 1 →
      (broadIncome s - shareOf s.broadShare s.downsideProfit) +
        (topIncome s - shareOf s.topShare s.downsideProfit) =
        s.profit - s.downsideProfit) ∧
    (shareOf s.broadShare s.downsideProfit + shareOf s.topShare s.downsideProfit =
        (s.broadShare + s.topShare) * s.downsideProfit) ∧
    (0 ≤ s.broadShare → s.downsideProfit ≤ s.profit →
      shareOf s.broadShare s.downsideProfit ≤ broadIncome s) ∧
    (s.downsideProfit = s.profit →
      shareOf s.broadShare s.downsideProfit = broadIncome s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold broadIncome shareOf
    ring
  · unfold topIncome shareOf
    ring
  · intro hshares
    unfold broadIncome topIncome shareOf
    linear_combination (s.profit - s.downsideProfit) * hshares
  · unfold shareOf
    ring
  · intro hshare hdown
    unfold broadIncome shareOf
    exact mul_le_mul_of_nonneg_left hdown hshare
  · intro hdown
    unfold broadIncome shareOf
    rw [hdown]

#print axioms ObservableImplicationsOfOwnershipEconomies.risk_sharing_implication

/-- **Saving and investment implication.** Saving less investment is zero
exactly when saving equals investment, positive exactly when saving exceeds
it, negative exactly in the reverse case, and extra saving raises the
surplus exactly. -/
theorem saving_investment_implication (s : ObservableSystem) :
    (s.saving - s.investment = 0 ↔ s.saving = s.investment) ∧
    (0 < s.saving - s.investment ↔ s.investment < s.saving) ∧
    (s.saving - s.investment < 0 ↔ s.saving < s.investment) ∧
    (∀ (extra : ℝ), (s.saving + extra) - s.investment =
        (s.saving - s.investment) + extra) ∧
    (∀ (extra : ℝ), s.saving - (s.investment + extra) =
        (s.saving - s.investment) - extra) ∧
    (s.saving = s.investment + (s.saving - s.investment)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by ring⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro extra
    ring
  · intro extra
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.saving_investment_implication

/-- **Reserve and claims implication.** The cover surplus is assets plus
reserves less claims; it is non-negative exactly when claims are within
assets plus reserves, negative exactly when claims exceed that cover, and
the shortfall is then claims less the cover. -/
theorem reserve_and_claims_implication (s : ObservableSystem) :
    (coverSurplus s = s.assets + s.reserves - s.claims) ∧
    (0 ≤ coverSurplus s ↔ s.claims ≤ s.assets + s.reserves) ∧
    (coverSurplus s < 0 ↔ s.assets + s.reserves < s.claims) ∧
    (coverSurplus s = 0 ↔ s.claims = s.assets + s.reserves) ∧
    (s.claims - (s.assets + s.reserves) = -coverSurplus s) ∧
    (∀ (extra : ℝ), (s.assets + extra) + s.reserves - s.claims =
        coverSurplus s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coverSurplus
    constructor <;> intro h <;> linarith
  · unfold coverSurplus
    constructor <;> intro h <;> linarith
  · unfold coverSurplus
    constructor <;> intro h <;> linarith
  · unfold coverSurplus
    ring
  · intro extra
    unfold coverSurplus
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.reserve_and_claims_implication

/-- **Prediction residual implication.** The prediction residual is
observed output less predicted output; it lies within tolerance exactly
when it is between minus tolerance and tolerance, and outside exactly when
it is below minus tolerance or above tolerance. -/
theorem prediction_residual_implication (s : ObservableSystem) :
    (predictionResidual s = s.output - s.predictedOutput) ∧
    (predictionResidual s = 0 ↔ s.output = s.predictedOutput) ∧
    (0 < predictionResidual s ↔ s.predictedOutput < s.output) ∧
    (|predictionResidual s| ≤ s.tolerance ↔
      -s.tolerance ≤ predictionResidual s ∧
        predictionResidual s ≤ s.tolerance) ∧
    (s.tolerance < |predictionResidual s| ↔
      predictionResidual s < -s.tolerance ∨ s.tolerance < predictionResidual s) ∧
    (∀ (extra : ℝ), residualOf (s.output + extra) s.predictedOutput =
        predictionResidual s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold predictionResidual residualOf
    constructor <;> intro h <;> linarith
  · unfold predictionResidual residualOf
    constructor <;> intro h <;> linarith
  · exact abs_le
  · constructor
    · intro h
      by_contra hcon
      have hle : |predictionResidual s| ≤ s.tolerance :=
        abs_le.mpr ⟨le_of_not_gt (not_or.mp hcon).1,
          le_of_not_gt (not_or.mp hcon).2⟩
      linarith
    · intro h
      rcases h with h | h
      · have hle := neg_le_abs (predictionResidual s)
        linarith
      · have hle := le_abs_self (predictionResidual s)
        linarith
  · intro extra
    unfold predictionResidual residualOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.prediction_residual_implication

/-- **Comparative implication.** The output difference against the
comparator is output less comparator output, positive exactly when output
exceeds the comparator and zero exactly at equality; per-capita output is
output over population, positive at positive output and population. -/
theorem comparative_implication (s : ObservableSystem) :
    (residualOf s.output s.comparatorOutput = s.output - s.comparatorOutput) ∧
    (0 < residualOf s.output s.comparatorOutput ↔ s.comparatorOutput < s.output) ∧
    (residualOf s.output s.comparatorOutput = 0 ↔ s.output = s.comparatorOutput) ∧
    (perCapitaOutput s = s.output / s.population) ∧
    (0 < s.output → 0 < s.population → 0 < perCapitaOutput s) ∧
    (s.population ≠ 0 → perCapitaOutput s * s.population = s.output) ∧
    (∀ (extra : ℝ), residualOf (s.output + extra) s.comparatorOutput =
        residualOf s.output s.comparatorOutput + extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold residualOf
    constructor <;> intro h <;> linarith
  · unfold residualOf
    constructor <;> intro h <;> linarith
  · intro houtput hpopulation
    unfold perCapitaOutput ratioOf
    exact div_pos houtput hpopulation
  · intro hpopulation
    unfold perCapitaOutput ratioOf
    exact div_mul_cancel₀ s.output hpopulation
  · intro extra
    unfold residualOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.comparative_implication

/-- **Measurement revision implication.** Revising an observed value by a
stated amount revises its residual against any prediction by exactly that
amount; a revision closing the residual brings the revised value to the
prediction; two residuals against one prediction differ by the difference
of the observed values. -/
theorem measurement_revision_implication (s : ObservableSystem) :
    (∀ (revision : ℝ), residualOf (s.output + revision) s.predictedOutput =
        predictionResidual s + revision) ∧
    (∀ (revision : ℝ), predictionResidual s + revision = 0 →
      s.output + revision = s.predictedOutput) ∧
    (∀ (observed₁ : ℝ), ∀ (observed₂ : ℝ),
      residualOf observed₁ s.predictedOutput -
          residualOf observed₂ s.predictedOutput = observed₁ - observed₂) ∧
    (∀ (revision : ℝ), residualOf s.output (s.predictedOutput + revision) =
        predictionResidual s - revision) ∧
    (residualOf s.output s.output = 0) ∧
    (∀ (observed : ℝ), ∀ (predicted : ℝ),
      residualOf observed predicted = -residualOf predicted observed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro revision
    unfold predictionResidual residualOf
    ring
  · intro revision hclose
    unfold predictionResidual residualOf at hclose
    linarith
  · intro observed₁ observed₂
    unfold residualOf
    ring
  · intro revision
    unfold predictionResidual residualOf
    ring
  · unfold residualOf
    ring
  · intro observed predicted
    unfold residualOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.measurement_revision_implication

/-- **Breadth and concentration implication.** At shares summing to one
and positive profit, the broad share exceeds one half exactly when broad
income exceeds top income; the concentration gap is twice the top share
less one, times profit; a zero share gives zero income at any profit. -/
theorem breadth_concentration_implication (s : ObservableSystem) :
    (s.broadShare + s.topShare = 1 → 0 < s.profit →
      (1 / 2 < s.broadShare ↔ topIncome s < broadIncome s)) ∧
    (s.broadShare + s.topShare = 1 →
      topIncome s - broadIncome s = (2 * s.topShare - 1) * s.profit) ∧
    (s.broadShare = 0 → broadIncome s = 0) ∧
    (s.topShare = 0 → topIncome s = 0) ∧
    (s.broadShare = 1 → broadIncome s = s.profit) ∧
    (∀ (share : ℝ), shareOf share 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hshares hprofit
    unfold broadIncome topIncome shareOf
    constructor
    · intro hhalf
      have htop : s.topShare < s.broadShare := by linarith
      exact mul_lt_mul_of_pos_right htop hprofit
    · intro hgap
      by_contra hcon
      have hle : s.broadShare ≤ 1 / 2 := le_of_not_gt hcon
      have htop : s.broadShare ≤ s.topShare := by linarith
      have hle' : s.broadShare * s.profit ≤ s.topShare * s.profit :=
        mul_le_mul_of_nonneg_right htop hprofit.le
      linarith
  · intro hshares
    unfold broadIncome topIncome shareOf
    linear_combination (-s.profit) * hshares
  · intro hshare
    unfold broadIncome shareOf
    rw [hshare]
    ring
  · intro hshare
    unfold topIncome shareOf
    rw [hshare]
    ring
  · intro hshare
    unfold broadIncome shareOf
    rw [hshare]
    ring
  · intro share
    unfold shareOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.breadth_concentration_implication

/-- **Joint observable conditions.** Under a zero accounting residual,
ownership shares summing to one, a prediction within tolerance and claims
within cover, output equals absorption, ownership incomes sum to profit,
the prediction residual is within its band, and the cover surplus is
non-negative. -/
theorem joint_observable_conditions (s : ObservableSystem) :
    (accountingResidual s = 0 → s.broadShare + s.topShare = 1 →
      |predictionResidual s| ≤ s.tolerance → s.claims ≤ s.assets + s.reserves →
      (s.output = s.consumption + s.investment + s.publicSpending) ∧
      (broadIncome s + topIncome s = s.profit) ∧
      (-s.tolerance ≤ predictionResidual s ∧
        predictionResidual s ≤ s.tolerance) ∧ (0 ≤ coverSurplus s)) ∧
    (accountingResidual s = 0 →
      s.output = s.consumption + s.investment + s.publicSpending) ∧
    (s.broadShare + s.topShare = 1 → broadIncome s + topIncome s = s.profit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro haccounting hshares htolerance hcover
    refine ⟨(output_accounting_implication s).2.1.1 haccounting,
      (ownership_income_implication s).2.2.1 hshares,
      (prediction_residual_implication s).2.2.2.1.1 htolerance,
      (reserve_and_claims_implication s).2.1.2 hcover⟩
  · intro haccounting
    exact (output_accounting_implication s).2.1.1 haccounting
  · intro hshares
    exact (ownership_income_implication s).2.2.1 hshares

#print axioms ObservableImplicationsOfOwnershipEconomies.joint_observable_conditions

/-- **Scale and units implication.** Scaling output and investment by the
same non-zero factor leaves the investment share of output unchanged;
scaling profit and broad income together leaves the broad share of profit
unchanged; per-capita output times population returns output. -/
theorem scale_and_units_implication (s : ObservableSystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.investment) (factor * s.output) =
        ratioOf s.investment s.output) ∧
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * broadIncome s) (factor * s.profit) =
        ratioOf (broadIncome s) s.profit) ∧
    (s.population ≠ 0 → perCapitaOutput s * s.population = s.output) ∧
    (∀ (factor : ℝ), shareOf s.broadShare (factor * s.profit) =
        factor * broadIncome s) ∧
    (s.output ≠ 0 → ratioOf s.investment s.output * s.output =
      s.investment) ∧
    (∀ (factor : ℝ), residualOf (factor * s.output) (factor * s.predictedOutput) =
        factor * predictionResidual s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.investment s.output hfactor
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left (broadIncome s) s.profit hfactor
  · intro hpopulation
    exact (comparative_implication s).2.2.2.2.2.1 hpopulation
  · intro factor
    unfold broadIncome shareOf
    ring
  · intro houtput
    unfold ratioOf
    exact div_mul_cancel₀ s.investment houtput
  · intro factor
    unfold predictionResidual residualOf
    ring

#print axioms ObservableImplicationsOfOwnershipEconomies.scale_and_units_implication

/-- **Headline: observable implications of ownership economies.** Under the
stated accounting, income, share, tolerance and cover conditions, output
equals absorption, the income parts exhaust output, ownership incomes sum
to profit with the broad share of profit equal to the broad ownership
share, downside losses split by shares, the prediction residual is within
tolerance, claims are covered, and capital grows exactly when investment
exceeds depreciation. -/
theorem observable_implications_of_ownership_economies (s : ObservableSystem) :
    (accountingResidual s = 0 → incomeResidual s = 0 →
      s.broadShare + s.topShare = 1 → s.profit ≠ 0 →
      |predictionResidual s| ≤ s.tolerance → s.claims ≤ s.assets + s.reserves →
      (s.output = s.consumption + s.investment + s.publicSpending) ∧
      (s.output = s.wageBill + s.profit + s.otherIncome) ∧
      (broadIncome s + topIncome s = s.profit) ∧
      (ratioOf (broadIncome s) s.profit = s.broadShare) ∧
      ((broadIncome s - shareOf s.broadShare s.downsideProfit) +
        (topIncome s - shareOf s.topShare s.downsideProfit) =
        s.profit - s.downsideProfit) ∧
      (-s.tolerance ≤ predictionResidual s ∧
        predictionResidual s ≤ s.tolerance) ∧ (0 ≤ coverSurplus s) ∧
      (s.capitalStock < nextCapital s ↔ depreciation s < s.investment)) ∧
    (0 < residualOf s.output s.comparatorOutput ↔ s.comparatorOutput < s.output) ∧
    (s.saving - s.investment = 0 ↔ s.saving = s.investment) := by
  refine ⟨?_, ?_, ?_⟩
  · intro haccounting hincome hshares hprofit htolerance hcover
    have hjoint := (joint_observable_conditions s).1
      haccounting hshares htolerance hcover
    refine ⟨hjoint.1, (income_split_implication s).2.1.1 hincome, hjoint.2.1,
      (ownership_income_implication s).2.2.2.1 hprofit,
      (risk_sharing_implication s).2.2.1 hshares, hjoint.2.2.1, hjoint.2.2.2,
      (investment_and_capital_implication s).2.2.1⟩
  · exact (comparative_implication s).2.1
  · exact (saving_investment_implication s).1

#print axioms ObservableImplicationsOfOwnershipEconomies.observable_implications_of_ownership_economies

/-- **NEGATIVE: accounting residual.** Output `900`, consumption `600`,
investment `250`, public spending `150`: absorption `1000`, residual
`-100`, not zero. -/
theorem accounting_residual_NEGATIVE :
    ((900 : ℝ) - 600 - 250 - 150 = -100) ∧ ((600 : ℝ) + 250 + 150 = 1000) ∧
    ((900 : ℝ) - 600 - 250 - 150 < 0) ∧ ((900 : ℝ) - 600 - 250 - 150 ≠ 0) ∧
    ((1000 : ℝ) - 900 = 100) ∧ (∀ (output : ℝ), ∀ (absorption : ℝ),
      output < absorption → output - absorption < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro output absorption hgap
  linarith

#print axioms ObservableImplicationsOfOwnershipEconomies.accounting_residual_NEGATIVE

/-- **NEGATIVE: shares above one.** Broad and top shares of `3 / 5` each sum
to `6 / 5`; at profit `300` each ownership income is `180` and the two sum
to `360`, above the profit. -/
theorem shares_above_one_NEGATIVE : ((3 / 5 : ℝ) + 3 / 5 = 6 / 5) ∧
    (1 < (3 / 5 : ℝ) + 3 / 5) ∧ (shareOf (3 / 5) 300 = 180) ∧
    (shareOf (3 / 5) 300 + shareOf (3 / 5) 300 = 360) ∧
    ((300 : ℝ) < shareOf (3 / 5) 300 + shareOf (3 / 5) 300) ∧
    (∀ (broad : ℝ), ∀ (top : ℝ), ∀ (profit : ℝ), 1 < broad + top →
      0 < profit → profit < shareOf broad profit + shareOf top profit) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num [shareOf]
  · norm_num [shareOf]
  · norm_num [shareOf]
  · intro broad top profit hshares hprofit
    unfold shareOf
    calc profit = 1 * profit := by ring
      _ < (broad + top) * profit := mul_lt_mul_of_pos_right hshares hprofit
      _ = broad * profit + top * profit := by ring

#print axioms ObservableImplicationsOfOwnershipEconomies.shares_above_one_NEGATIVE

/-- **NEGATIVE: prediction outside tolerance.** Observed output `1040`,
prediction `980`: residual `60`, outside a tolerance of `25` by `35`. -/
theorem prediction_outside_tolerance_NEGATIVE :
    (residualOf 1040 980 = 60) ∧ ((25 : ℝ) < residualOf 1040 980) ∧
    (residualOf 1040 980 - 25 = 35) ∧
    (¬ (|residualOf 1040 980| ≤ 25)) ∧ ((980 : ℝ) + 25 = 1005) ∧
    (∀ (residual : ℝ), ∀ (tolerance : ℝ), tolerance < residual →
      tolerance < |residual|) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · norm_num [residualOf]
  · norm_num [residualOf]
  · norm_num [residualOf]
  · norm_num [residualOf]
  · intro residual tolerance hgt
    exact lt_of_lt_of_le hgt (le_abs_self residual)

#print axioms ObservableImplicationsOfOwnershipEconomies.prediction_outside_tolerance_NEGATIVE

/-- **NEGATIVE: claims beyond cover.** Claims `900`, assets `800`, reserves
`50`: cover `850`, cover surplus `-50`, shortfall `50`. -/
theorem claims_beyond_cover_NEGATIVE : ((800 : ℝ) + 50 = 850) ∧
    ((800 : ℝ) + 50 - 900 = -50) ∧ ((800 : ℝ) + 50 - 900 < 0) ∧
    ((900 : ℝ) - (800 + 50) = 50) ∧ ((850 : ℝ) < 900) ∧
    (∀ (assets : ℝ), ∀ (reserves : ℝ), ∀ (claims : ℝ),
      assets + reserves < claims → assets + reserves - claims < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro assets reserves claims hshort
  linarith

#print axioms ObservableImplicationsOfOwnershipEconomies.claims_beyond_cover_NEGATIVE

/-- **Cited landed legs.** Capital income as the fraction `α` of output;
capital income distributed in proportion to ownership, and total wealth as
labour income plus profit at shares summing to one; par claims above
assets leaving a holder short, net-asset-value payment paying exactly the
assets, and units at a stated value recovering the amount raised. -/
theorem cited_observable_legs :
    (∀ (α : ℝ), ∀ (A : ℝ), ∀ (K : ℝ), 0 < K →
      ModifiedGoldenRule.mpk α A K * K = α * (A * K ^ α)) ∧
    (∀ {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ), π ≠ 0 →
      (∑ h, θ h = 1) → ∀ (h : H), θ h * π / ∑ k, θ k * π = θ h) ∧
    (∀ {H : Type*} [Fintype H] (L : H → ℝ) (θ : H → ℝ) (π : ℝ),
      (∑ h, θ h = 1) → ∑ h, OwnershipDistribution.wealth L θ π h =
        (∑ h, L h) + π) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α A K hK
    exact FactorShares.capital_income α A K hK
  · intro H _inst θ π hπ hθ h
    exact OwnershipDistribution.capital_income_share θ π hπ hθ h
  · intro H _inst L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay hshort
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv

#print axioms ObservableImplicationsOfOwnershipEconomies.cited_observable_legs

/-- **Concrete witness.** Output `1000` equals absorption `600 + 250 + 150`
and income `550 + 300 + 150`; broad income `180`, top income `120`;
depreciation `100`, next capital `2150`; saving less investment `150`;
cover surplus `150`; prediction residual `20` within tolerance `25`;
comparator difference `50`; broad downside income `120`, broad loss `60`;
per-capita output `20`. -/
theorem witness_concrete :
    (accountingResidual witnessSystem = 0) ∧ (incomeResidual witnessSystem = 0) ∧
    (broadIncome witnessSystem = 180) ∧ (topIncome witnessSystem = 120) ∧
    (broadIncome witnessSystem + topIncome witnessSystem = 300) ∧
    (depreciation witnessSystem = 100) ∧ (nextCapital witnessSystem = 2150) ∧
    (witnessSystem.saving - witnessSystem.investment = 150) ∧
    (coverSurplus witnessSystem = 150) ∧ (predictionResidual witnessSystem = 20) ∧
    (|predictionResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    (residualOf witnessSystem.output witnessSystem.comparatorOutput = 50) ∧
    (shareOf witnessSystem.broadShare witnessSystem.downsideProfit = 120) ∧
    (broadIncome witnessSystem -
      shareOf witnessSystem.broadShare witnessSystem.downsideProfit = 60) ∧
    (perCapitaOutput witnessSystem = 20) ∧
    (ratioOf witnessSystem.profit witnessSystem.output = 3 / 10) ∧
    (ratioOf witnessSystem.investment witnessSystem.output = 1 / 4) ∧
    (witnessSystem.broadShare + witnessSystem.topShare = 1) ∧
    (ratioOf (broadIncome witnessSystem) witnessSystem.profit = 3 / 5) ∧
    (topIncome witnessSystem - broadIncome witnessSystem = -60) ∧
    (witnessSystem.capitalStock < nextCapital witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [accountingResidual, incomeResidual,
      broadIncome, topIncome, depreciation, nextCapital, coverSurplus,
      predictionResidual, residualOf, shareOf, perCapitaOutput, ratioOf,
      witnessSystem]

#print axioms ObservableImplicationsOfOwnershipEconomies.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (accountingResidual witnessSystem = 0) ∧
    (incomeResidual witnessSystem = 0) ∧
    (witnessSystem.broadShare + witnessSystem.topShare = 1) ∧
    (witnessSystem.profit ≠ 0) ∧
    (|predictionResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    (witnessSystem.claims ≤ witnessSystem.assets + witnessSystem.reserves) ∧
    ((witnessSystem.output = witnessSystem.consumption + witnessSystem.investment + witnessSystem.publicSpending) ∧
      (witnessSystem.output = witnessSystem.wageBill + witnessSystem.profit + witnessSystem.otherIncome) ∧
      (broadIncome witnessSystem + topIncome witnessSystem = witnessSystem.profit) ∧
      (ratioOf (broadIncome witnessSystem) witnessSystem.profit = witnessSystem.broadShare) ∧
      ((broadIncome witnessSystem - shareOf witnessSystem.broadShare witnessSystem.downsideProfit) +
        (topIncome witnessSystem - shareOf witnessSystem.topShare witnessSystem.downsideProfit) =
        witnessSystem.profit - witnessSystem.downsideProfit) ∧
      (-witnessSystem.tolerance ≤ predictionResidual witnessSystem ∧
        predictionResidual witnessSystem ≤ witnessSystem.tolerance) ∧ (0 ≤ coverSurplus witnessSystem) ∧
      (witnessSystem.capitalStock < nextCapital witnessSystem ↔ depreciation witnessSystem < witnessSystem.investment)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [accountingResidual, witnessSystem]
  · norm_num [incomeResidual, witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [predictionResidual, residualOf, witnessSystem]
  · norm_num [witnessSystem]
  · exact (observable_implications_of_ownership_economies witnessSystem).1 (by norm_num [accountingResidual, witnessSystem]) (by norm_num [incomeResidual, witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [predictionResidual, residualOf, witnessSystem]) (by norm_num [witnessSystem])
#print axioms ObservableImplicationsOfOwnershipEconomies.headline_witness

end

end ObservableImplicationsOfOwnershipEconomies
