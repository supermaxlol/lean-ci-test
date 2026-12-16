/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import ComparativeStaticsCollateral
import ComparativeStaticsConcentration
import ComparativeStaticsRevaluation
import IdentificationLimits
import ParameterBounds

/-!
# Calibration bridge capstone (Stage 1316)

Milestone 10 closes here. Stages 1309–1314 stated the restricted
model's predictions in checkable form — observable, sign, and
parameter region — and Stage 1315 (DOC, no Lean module) recorded
which Dhaka land and listed-firm series would test each prediction,
what is in hand, and what is missing. This stage assembles the
table: prediction, Lean stage, sign, data series, status.

The status column is documentation state, not a theorem. On the
confirmations recorded in Stage 1315 — no series yet confirmed in
hand, binding-status and separator data missing — every row stands
at `untested`. Nothing in this module asserts that any series
exists, has any coverage, or takes any value; the series column
names the kind of series Stage 1315 requires, marked to-confirm
there. Consistent, when a row reaches it, is not confirmed
(Stages 1312–1313).

**Results.**

* `bridgeTable`: three rows, one per prediction. P1 collateral
  (Stage 1310): investment of low-land operators decreases in the
  pledgeability requirement, strict on the binding region, flat
  off it. P2 concentration (Stage 1311): top ownership share
  rises with the lender–borrower return gap. P3 revaluation
  (Stage 1312): land revaluation raises investment only where
  pledgeability binds, exactly zero response where it does not.
  `bridge_table_shape`: stages `1310, 1311, 1312` in order, every
  status `untested`.
* `bridge_predictions`: each prediction restated as its stage's
  bundled statement (sign, region, observable), with the Stage
  1314 sign regions beside it and the Stage 1313 identification
  caveat attached to the whole table: the observable vector alone
  does not identify the regime, so no row is testable without a
  separator series.
* `acceptance_tests_m10`: the three prediction bundles applied at
  the stages' witness numbers, with the identification pair and
  the region witnesses.
* `boundaries_m10` (NEGATIVE): consistent is not confirmed — a
  null revaluation response has four model configurations behind
  it (Stage 1312), the regime is not identified from the
  observables and more of the same data does not help (Stage
  1313), no estimator reading only the observable list returns
  the right regime for both economies, the observable is not the
  parameter (Stage 1309), and outside its sign region a
  prediction asserts nothing — at `gamma = 2` the elasticity
  sign reverses by Stage 1169's own formula (Stage 1314). No
  estimator, no sampling theory, and no country claim is proved
  anywhere in the milestone.
* `bridge_witness`: non-vacuity — table shape plus every stage's
  numeric witness, so each row's prediction, region, and caveat
  are exhibited at numbers where all hypotheses hold.

**Built on.** Stages 1309 (`ObservableMap`), 1310
(`ComparativeStaticsCollateral`), 1311
(`ComparativeStaticsConcentration`), 1312
(`ComparativeStaticsRevaluation`), 1313 (`IdentificationLimits`),
1314 (`ParameterBounds`), and the Stage 1315 data checklist
(documentation only) for the series and status columns. Every
prediction, region, and NEGATIVE is cited from its stage, not
re-derived.

**Status: PARTIAL.** Assembly plus table. The Lean content is the
restatement of proved sign/region/caveat statements and the table
shape; the empirical content — whether any series exists, whether
real parameters lie in any sign region, whether any row moves
from `untested` to `consistent` or `inconsistent` — is outside
"proved" by the Stage 1099 boundary and is not claimed.

**Not claimed.** No estimator, standard error, or sampling
statement. No claim about Dhaka, Bangladesh, or any named economy:
the revaluation null is consistent with non-binding pledgeability
and equally with its rivals, and consistency selects among none
of them. No regime identification from the Stage 1309 observable
list, at any sample size. Predictions outside their Stage 1314
sign regions assert nothing, and an observation there neither
confirms nor refutes a row.
-/

universe u

namespace BridgeCapstone

/-- Documentation status of a bridge prediction (Stage 1315):
`untested` until a series is confirmed in hand, then `consistent`
or `inconsistent` against the signed prediction inside its region.
Consistent is not confirmed (Stages 1312–1313). This is a record
of documentation state, not a theorem about data. -/
inductive Status where
  | untested : Status
  | consistent : Status
  | inconsistent : Status
deriving DecidableEq

#print axioms BridgeCapstone.Status

/-- One row of the bridge table: prediction, Lean stage, sign,
data series (Stage 1315), status. Each field on its own line with
its own type. -/
structure PredictionRow where
  prediction : String
  stage : ℕ
  sign : String
  series : String
  status : Status

#print axioms BridgeCapstone.PredictionRow

/-- The bridge table. Series entries name the kind of series
Stage 1315 requires for each row, with its to-confirm marking;
no series is asserted to exist or to take any value. Every row
is `untested` on the confirmations Stage 1315 records: nothing
in hand, binding-status and separator data missing. -/
def bridgeTable : List PredictionRow :=
  [⟨"P1 collateral: low-land operator investment against "
      ++ "the pledgeability requirement",
    1310,
    "negative in requirement; strict on binding region, "
      ++ "flat off it, kink at boundary",
    "operator investment and output split by land holding; "
      ++ "loan collateral composition and required ratio; "
      ++ "separator series alongside (to-confirm)",
    Status.untested⟩,
   ⟨"P2 concentration: top ownership share against the "
      ++ "lender-borrower return gap",
    1311,
    "positive in return gap; strict for interior shares, "
      ++ "flat at share boundaries, capped by share floor",
    "holder-level shareholding history (top share, "
      ++ "Herfindahl); lender return and borrower return; "
      ++ "interest payments as separator (to-confirm)",
    Status.untested⟩,
   ⟨"P3 revaluation: investment response to land revaluation",
    1312,
    "positive where pledgeability binds; exactly zero "
      ++ "where it does not",
    "dated land values and revaluation events; borrowing and "
      ++ "investment split by pre-revaluation binding status; "
      ++ "collateral limits applied (to-confirm)",
    Status.untested⟩]

#print axioms BridgeCapstone.bridgeTable

/-- **Table shape.** Three rows, stages `1310, 1311, 1312` in
order, every status `untested`. The status leg is documentation
state recorded in Stage 1315, stated here so a status change is a
visible edit to this table, never a silent reinterpretation. -/
theorem bridge_table_shape :
    bridgeTable.length = 3 ∧
    bridgeTable.map PredictionRow.stage = [1310, 1311, 1312] ∧
    bridgeTable.map PredictionRow.status =
      [Status.untested, Status.untested, Status.untested] :=
  ⟨rfl, rfl, rfl⟩

#print axioms BridgeCapstone.bridge_table_shape

/-- **The predictions, assembled.** Each row restated as its
stage's bundled statement — sign, region, observable — with the
Stage 1314 sign regions beside the collateral, concentration,
and revaluation legs, the elasticity region that accompanies
them, and the Stage 1313 identification caveat attached to the
whole table. Quantified over the parameters each bundle takes;
nothing is specialised to a named economy. -/
theorem bridge_predictions :
    (∀ own land sought output : ℝ, 0 < land → 0 < output →
      (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
        ComparativeStaticsCollateral.investmentAtRequirement
            own req₂ land sought
          ≤ ComparativeStaticsCollateral.investmentAtRequirement
            own req₁ land sought) ∧
      (∀ χ₁ χ₂ : ℝ, χ₁ < χ₂ →
        own + χ₂ * land ≤ sought → 0 ≤ own + χ₁ * land →
        CollateralConstraint.investmentR1At own χ₁ land sought
          < CollateralConstraint.investmentR1At own χ₂ land
            sought) ∧
      (∀ χ₁ χ₂ : ℝ, 0 ≤ sought →
        sought ≤ own + χ₁ * land → sought ≤ own + χ₂ * land →
        CollateralConstraint.investmentR1At own χ₁ land sought
          = CollateralConstraint.investmentR1At own χ₂ land
            sought) ∧
      (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
        (ObservableMap.observableMap
            (ComparativeStaticsCollateral.quantitiesAt
              own req₂ land sought output)).investmentRate
          ≤ (ObservableMap.observableMap
              (ComparativeStaticsCollateral.quantitiesAt
                own req₁ land sought output)).investmentRate)) ∧
    (∀ a Rg : ℝ, 1 / 2 ≤ a → a ≤ 1 → 0 < Rg →
      MonotoneOn (fun g =>
          ObservableMap.topShare
            (ComparativeStaticsConcentration.successorShares
              a Rg g))
          (Set.Ici 0) ∧
      (a < 1 → ∀ g : ℝ, 0 < g →
        ObservableMap.topShare
            (ComparativeStaticsConcentration.successorShares
              a Rg 0)
          < ObservableMap.topShare
              (ComparativeStaticsConcentration.successorShares
                a Rg g)) ∧
      (∀ g : ℝ, 0 < g →
        Filter.Tendsto
          (ComparativeStaticsConcentration.lenderSharePath
            a Rg g)
          Filter.atTop (nhds 1))) ∧
    (∀ own χ sought output : ℝ, 0 < χ → 0 < output →
      (∀ land land' : ℝ, land ≤ land' →
        CollateralConstraint.investmentR1At own χ land sought
          ≤ CollateralConstraint.investmentR1At own χ land'
            sought) ∧
      (∀ land land' : ℝ, own + χ * land' ≤ sought →
        0 ≤ own + χ * land → land < land' →
        ComparativeStaticsRevaluation.response
            own χ land land' sought
          = χ * (land' - land)) ∧
      (∀ land land' : ℝ, 0 ≤ sought →
        sought ≤ own + χ * land → land ≤ land' →
        ComparativeStaticsRevaluation.response
            own χ land land' sought = 0) ∧
      (∀ land land' : ℝ, own + χ * land' ≤ sought →
        0 ≤ own + χ * land → land < land' →
        (ObservableMap.observableMap
            (ComparativeStaticsRevaluation.quantitiesAtLand
              own χ land sought output)).investmentRate
          < (ObservableMap.observableMap
              (ComparativeStaticsRevaluation.quantitiesAtLand
                own χ land' sought output)).investmentRate)) ∧
    (∀ desired land rho₁ rho₂ : ℝ, 0 < land → 0 < rho₁ →
      rho₁ < rho₂ → land / rho₁ ≤ desired →
      ParameterBounds.collateralInvestment desired land rho₂
        < ParameterBounds.collateralInvestment desired land
          rho₁) ∧
    (∀ s Rg Rd₁ Rd₂ : ℝ, 0 < s → s < 1 → 0 < Rg → 0 < Rd₁ →
      Rd₁ < Rd₂ →
      ParameterBounds.lenderShare s Rd₁ Rg
        < ParameterBounds.lenderShare s Rd₂ Rg) ∧
    (∀ desired chi land₁ land₂ : ℝ, 0 < chi → land₁ < land₂ →
      chi * land₂ ≤ desired →
      ParameterBounds.revaluationInvestment desired chi land₁
        < ParameterBounds.revaluationInvestment desired chi
          land₂) ∧
    (∀ gamma : ℝ, gamma < 1 →
      ParameterBounds.elasticity gamma < 0) ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
    IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy ∧
    IdentificationLimits.r0Economy.regime
        = IdentificationLimits.Regime.R0 ∧
    IdentificationLimits.r1Economy.regime
        = IdentificationLimits.Regime.R1 ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r0Economy
      = IdentificationLimits.regimeObservables
          IdentificationLimits.r1Economy := by
  obtain ⟨hvalid₀, hvalid₁, hreg₀, hreg₁, -, -, -, hobs, -, -, -,
    -⟩ :=
    IdentificationLimits.regime_not_identified_from_observables
  exact ⟨fun own land sought output hland houtput =>
      ComparativeStaticsCollateral.collateral_prediction
        own land sought output hland houtput,
    fun a Rg ha ha1 hRg =>
      ComparativeStaticsConcentration.concentration_prediction
        (a := a) (Rg := Rg) ha ha1 hRg,
    fun own χ sought output hχ houtput =>
      ComparativeStaticsRevaluation.revaluation_prediction
        own χ sought output hχ houtput,
    fun desired land rho₁ rho₂ hland hrho₁ h hbind =>
      ParameterBounds.collateral_sign_region
        (desired := desired) (land := land) (rho₁ := rho₁)
        (rho₂ := rho₂) hland hrho₁ h hbind,
    fun s Rg Rd₁ Rd₂ hs0 hs1 hRg hRd₁ h =>
      ParameterBounds.lenderShare_strictMono_return
        (s := s) (Rg := Rg) (Rd₁ := Rd₁) (Rd₂ := Rd₂)
        hs0 hs1 hRg hRd₁ h,
    fun desired chi land₁ land₂ hchi h hbind =>
      ParameterBounds.revaluation_sign_region
        (desired := desired) (chi := chi) (land₁ := land₁)
        (land₂ := land₂) hchi h hbind,
    fun gamma hgamma =>
      (ParameterBounds.elasticity_sign_region
        (gamma := gamma)).1 hgamma,
    hvalid₀, hvalid₁, hreg₀, hreg₁, hobs⟩

#print axioms BridgeCapstone.bridge_predictions

/-- **Acceptance legs at the witnesses.** Each prediction bundle
applied at its stage's witness numbers — collateral at own funds
zero, land `2`, sought `1`, output `4`; concentration at equal
initial shares and productive return `3 / 2`; revaluation at
share `1 / 2`, sought `1 / 2`, output `2` — beside the Stage 1313
identification pair and the Stage 1314 region witness. Every
hypothesis of every bundle holds at these numbers, so no row of
the table is vacuous. -/
theorem acceptance_tests_m10 :
    (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
      ComparativeStaticsCollateral.investmentAtRequirement
          0 req₂ 2 1
        ≤ ComparativeStaticsCollateral.investmentAtRequirement
          0 req₁ 2 1) ∧
    MonotoneOn (fun g =>
        ObservableMap.topShare
          (ComparativeStaticsConcentration.successorShares
            (1 / 2) (3 / 2) g))
        (Set.Ici 0) ∧
    (∀ land land' : ℝ, land ≤ land' →
      CollateralConstraint.investmentR1At 0 (1 / 2) land (1 / 2)
        ≤ CollateralConstraint.investmentR1At 0 (1 / 2) land'
            (1 / 2)) ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r0Economy
      = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r1Economy
      = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    ParameterBounds.collateralInvestment 2 4 4 = 1 ∧
    ParameterBounds.lenderShare (1 / 2) 2 1 = 2 / 3 ∧
    ParameterBounds.revaluationInvestment 2 (1 / 2) 2 = 1 ∧
    ParameterBounds.elasticity (1 / 2) = -2 := by
  obtain ⟨hcoll, -, -, -⟩ :=
    ComparativeStaticsCollateral.collateral_prediction
      0 2 1 4 (by norm_num) (by norm_num)
  obtain ⟨hconc, -, -⟩ :=
    ComparativeStaticsConcentration.concentration_prediction
      (a := 1 / 2) (Rg := 3 / 2) le_rfl (by norm_num)
      (by norm_num)
  obtain ⟨hrev, -, -, -⟩ :=
    ComparativeStaticsRevaluation.revaluation_prediction
      0 (1 / 2) (1 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨hobs₀, hobs₁⟩ :=
    IdentificationLimits.observables_pair
  obtain ⟨-, -, hcollreg, -, -, hconcreg, -, hrecreg, -, -,
    helast, -, -⟩ :=
    ParameterBounds.parameter_bounds_witness
  exact ⟨hcoll, hconc, hrev, hobs₀, hobs₁, hcollreg, hconcreg,
    hrecreg, helast⟩

#print axioms BridgeCapstone.acceptance_tests_m10

/-- **NEGATIVE: the boundaries of the bridge.** Consistent is
not confirmed. A null revaluation response is produced by four
configurations — R1 non-binding, R0 with no debt market, R1 with
zero amount sought, R1 with unpledgeable land (Stage 1312
`null_not_confirmation`, cited whole). The regime is not
identified from the observable list, more of the same data does
not help, and no estimator reading only that list returns the
right regime for both economies (Stage 1313). The observable is
not the parameter (Stage 1309). Outside its sign region a
prediction asserts nothing: at `gamma = 2` derived demand doubles
when price doubles, the reverse of the in-region sign (Stage
1314 `sign_region_not_point`, quantified). No estimator, no
sampling theory, no country claim is proved in this milestone,
and no row of the table is confirmed by consistency alone. -/
theorem boundaries_m10 :
    (ComparativeStaticsRevaluation.response 0 (1 / 2) 2 4
        (1 / 2) = 0 ∧
      CollateralConstraint.investmentR1At 0 (1 / 2) 2 (1 / 2)
        = 1 / 2 ∧
      CollateralConstraint.borrowingBoundAt (1 / 2) 2
        < CollateralConstraint.borrowingBoundAt (1 / 2) 4 ∧
      CollateralConstraint.investmentR0At 0 (1 / 2) (1 / 2)
        = 1 / 2 ∧
      ComparativeStaticsRevaluation.response 0 (1 / 2) (1 / 2)
        1 0 = 0 ∧
      ComparativeStaticsRevaluation.response 0 0 1 2 1 = 0 ∧
      (0 : ℝ) + 0 * 2 < 1 ∧
      CollateralConstraint.investmentR1At 0 0 2 1 = 0) ∧
    (∀ (β : Type u) (g : ObservableMap.ObservableVector → β),
      g (IdentificationLimits.regimeObservables
          IdentificationLimits.r0Economy)
        = g (IdentificationLimits.regimeObservables
            IdentificationLimits.r1Economy)) ∧
    (∀ n : ℕ,
      (fun _ : Fin n =>
          IdentificationLimits.regimeObservables
            IdentificationLimits.r0Economy)
        = (fun _ : Fin n =>
            IdentificationLimits.regimeObservables
              IdentificationLimits.r1Economy)) ∧
    ¬ (∃ est : ObservableMap.ObservableVector →
          IdentificationLimits.Regime,
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r0Economy)
          = IdentificationLimits.Regime.R0 ∧
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r1Economy)
          = IdentificationLimits.Regime.R1) ∧
    ObservableMap.fibrePoint₁ ≠ ObservableMap.fibrePoint₂ ∧
    ObservableMap.observableMap ObservableMap.fibrePoint₁
      = ObservableMap.observableMap ObservableMap.fibrePoint₂ ∧
    (∀ A α K L p : ℝ, 0 < A → 0 < K → 0 < L → 0 < p →
      FirmOptimalComputeDemand.Cstar A α 2 K L (2 * p)
        = 2 * FirmOptimalComputeDemand.Cstar A α 2 K L p ∧
      FirmOptimalComputeDemand.Cstar A α 2 K L p
        < FirmOptimalComputeDemand.Cstar A α 2 K L (2 * p)) := by
  obtain ⟨hfibre, hobs, -, -⟩ :=
    ObservableMap.observable_not_parameter
  exact ⟨ComparativeStaticsRevaluation.null_not_confirmation,
    (IdentificationLimits.more_of_same_data_no_help.{u}).1,
    (IdentificationLimits.more_of_same_data_no_help.{u}).2,
    IdentificationLimits.identification_not_estimation,
    hfibre, hobs,
    fun A α K L p hA hK hL hp =>
      ParameterBounds.sign_region_not_point
        (A := A) (α := α) (K := K) (L := L) (p := p)
        hA hK hL hp⟩

#print axioms BridgeCapstone.boundaries_m10

/-- **Non-vacuity witness.** The table shape beside every
stage's numeric witness, cited whole: Stage 1309 observables
`(1/2, 1/2, 3/4, 5/8, 1/4)` at both fibre points, Stage 1310
investment `1/2, 1, 1` across the kink, Stage 1311 top shares
`1/2, 4/7, 5/8` across the gap, Stage 1312 binding response
`1/4` and non-binding response `0`, Stage 1313 identical
observable vectors `(1, 1/2, 3/4, 5/8, 1/4)` across regimes with
separators distinct, Stage 1314 regions inside, on the boundary,
and outside. Each row's prediction, region, and caveat hold at
numbers; the statuses remain `untested`, because exhibiting the
model side settles nothing on the data side. -/
theorem bridge_witness :
    bridgeTable.length = 3 ∧
    bridgeTable.map PredictionRow.stage = [1310, 1311, 1312] ∧
    bridgeTable.map PredictionRow.status =
      [Status.untested, Status.untested, Status.untested] ∧
    ObservableMap.QuantitiesValid ObservableMap.fibrePoint₁ ∧
    ObservableMap.QuantitiesValid ObservableMap.fibrePoint₂ ∧
    ObservableMap.observableMap ObservableMap.fibrePoint₁
      = ⟨1 / 2, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    ComparativeStaticsCollateral.kinkChi 0 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 1 = 1 ∧
    CollateralConstraint.investmentR1At 0 (3 / 4) 2 1 = 1 ∧
    ComparativeStaticsConcentration.lenderShare
        (1 / 2) (3 / 2) 0 = 1 / 2 ∧
    ComparativeStaticsConcentration.lenderShare
        (1 / 2) (3 / 2) (1 / 2) = 4 / 7 ∧
    ComparativeStaticsConcentration.lenderShare
        (1 / 2) (3 / 2) 1 = 5 / 8 ∧
    ComparativeStaticsRevaluation.response
        0 (1 / 2) (1 / 2) 1 (1 / 2) = 1 / 4 ∧
    ComparativeStaticsRevaluation.response
        0 (1 / 2) 2 4 (1 / 2) = 0 ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r0Economy
      = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    IdentificationLimits.regimeObservables
        IdentificationLimits.r1Economy
      = ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ ∧
    ParameterBounds.collateralInvestment 2 4 1 = 2 ∧
    ParameterBounds.collateralInvestment 2 4 4 = 1 ∧
    ParameterBounds.elasticity (1 / 2) = -2 ∧
    ParameterBounds.elasticity 2 = 1 := by
  obtain ⟨hlen, hstages, hstatus⟩ := bridge_table_shape
  obtain ⟨hvalid₁, hvalid₂, hobs, -, -, -⟩ :=
    ObservableMap.observable_witness
  obtain ⟨hkink, hinv₁, hinv₂, hinv₃, -, -, -, -, -, -, -, -, -⟩ :=
    ComparativeStaticsCollateral.collateral_statics_witness
  obtain ⟨hshare₀, hshare₁, hshare₂, -, -, -, -, -, -, -⟩ :=
    ComparativeStaticsConcentration.concentration_witness
  obtain ⟨-, -, hrespbind, -, -, -, hrespflat, -, -, -, -, -⟩ :=
    ComparativeStaticsRevaluation.revaluation_witness
  obtain ⟨hpair₀, hpair₁⟩ :=
    IdentificationLimits.observables_pair
  obtain ⟨hregflat, -, hregbind, -, -, -, -, -, -, -, helastin,
    -, helastout⟩ :=
    ParameterBounds.parameter_bounds_witness
  exact ⟨hlen, hstages, hstatus, hvalid₁, hvalid₂, hobs, hkink,
    hinv₁, hinv₂, hinv₃, hshare₀, hshare₁, hshare₂, hrespbind,
    hrespflat, hpair₀, hpair₁, hregflat, hregbind, helastin,
    helastout⟩

#print axioms BridgeCapstone.bridge_witness

end BridgeCapstone
