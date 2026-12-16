/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import CollateralConstraint
import AdversarialComputeEvidence

/-!
# Comparative statics: collateral (Stage 1310)

Milestone 10 states the restricted model's predictions in
checkable form: sign, region, and observable. This stage takes
the Stage 1295 collateral bound and states its comparative
static. The pledgeability share `χ` is the share of land value
that may be borrowed against, so a higher `χ` is a looser
requirement. The requirement form is `req = 1 - χ`: investment
is antitone in `req`, equivalently monotone in `χ` (Stage 1295
`investment_r1_mono_chi`, cited).

**Results.**

* `investment_antitone_requirement`: at non-negative land
  value, R1 investment weakly decreases as the collateral
  requirement rises. This is the signed prediction.
* `binding_formula` and `flat_above_kink`: on the binding
  region (`own + χ * land ≤ sought`) investment is exactly
  `own + χ * land`; above the kink it is exactly the amount
  sought. The kink is located at `kinkChi = (sought - own) /
  land` (`kink_located`): the constraint binds exactly below
  it. The kink is stated, not smoothed.
* `strict_on_binding`: strictly inside the binding region, at
  positive land value, investment strictly increases in `χ`
  (strictly decreases in the requirement). `flat_off_binding`:
  once the bound covers the amount sought at both shares,
  investment does not move. Strict on the binding region, flat
  off it — that is the testable shape.
* `zero_land_flat`: a zero-land operator's investment is
  constant in the requirement. Correction to the roadmap
  wording, stated plainly: the strict decrease holds for
  low-but-positive land on the binding region; at exactly zero
  land the bound is zero at every share (Stage 1295
  `zero_land_zero_borrowing`), so there is nothing left for a
  tighter requirement to take away. The weak decrease holds
  everywhere.
* `observable_rate_antitone`: the same sign at the Stage 1309
  observable level — the investment-rate observable, with
  compute investment set to the operator's R1 investment and
  output held fixed, is antitone in the requirement.
* `collateral_prediction`: sign, region and observable bundled
  as one statement, the form Stage 1314 attaches parameter
  regions to and Stage 1315 matches to data series.

**NEGATIVE.** `static_not_identification`: the same signed
pattern is produced in R0 by low audits. At price `1`, fine
`4`, audit rates `1/16, 1/8, 3/16` — all below the deterrence
bound `a ≥ 1/4`, so false reports pay (Stage 1143
`underaudit_profits`) — leakage-adjusted R0 investment takes
exactly the values `1/4, 1/2, 3/4` that R1 investment takes at
pledgeability shares `1/4, 1/2, 3/4`. A rising investment
response to loosening is consistent with both regimes; the
sign alone does not identify the regime. This anticipates
Stage 1313.

**Built on.** Stage 1295 `CollateralConstraint`
(`investmentR1At`, `investmentR0At`, `investment_r1_mono_chi`,
`investment_r1_eq_sought_of_bound`), Stage 1309 `ObservableMap`
(`ModelQuantities`, `observableMap`), Stage 1143
`AdversarialComputeEvidence` (`underaudit_profits`, for the
NEGATIVE only).

**Status: PARTIAL.** The sign is proved as stated, for one
operator at one date, output and amount sought held fixed.
Aggregation across operators, endogenous land values, and any
response of the amount sought itself are not modelled; the
parameter region where the sign is strict is Stage 1314.

**Not claimed.** That any real economy sits on the binding
region, that the requirement is the margin that moved in any
episode, or any number about a real economy. Checking the
prediction against data is empirical and stays outside
"proved".
-/

namespace ComparativeStaticsCollateral

/-- R1 investment stated against the collateral requirement
`req = 1 - χ`: the share of land value that must remain
unpledged. Higher `req` is a tighter requirement. -/
def investmentAtRequirement (own req land sought : ℝ) : ℝ :=
  CollateralConstraint.investmentR1At own (1 - req) land sought

/-- The kink share: the pledgeability share at which own funds
plus the borrowing bound exactly cover the amount sought.
Below it collateral binds; above it investment is the amount
sought. -/
noncomputable def kinkChi (own land sought : ℝ) : ℝ :=
  (sought - own) / land

/-- Leakage-adjusted R0 investment at audit rate `a`: subscribed
funds are scaled by the deterrence ratio `a * F / price`,
capped at one. Below the deterrence bound `a * F < price`
false reports pay (Stage 1143) and effective subscriptions
shrink with the audit rate. Used only for the NEGATIVE. -/
noncomputable def r0AuditedInvestment
    (own subscribed sought price F a : ℝ) : ℝ :=
  CollateralConstraint.investmentR0At own
    (subscribed * min 1 (a * F / price)) sought

/-- **The signed prediction, weak form.** At non-negative land
value, R1 investment weakly decreases as the collateral
requirement rises (Stage 1295 monotonicity in `χ`, cited). -/
theorem investment_antitone_requirement
    {req₁ req₂ : ℝ} (hreq : req₁ ≤ req₂)
    (own land sought : ℝ) (hland : 0 ≤ land) :
    investmentAtRequirement own req₂ land sought
      ≤ investmentAtRequirement own req₁ land sought :=
  CollateralConstraint.investment_r1_mono_chi
    (by linarith) own land sought hland

/-- **Binding-region formula.** Where own funds plus the
borrowing bound do not cover the amount sought, investment is
exactly own funds plus the bound: every unit of pledgeability
is a unit of investment, scaled by land value. -/
theorem binding_formula (own χ land sought : ℝ)
    (hbind : own + χ * land ≤ sought)
    (hpos : 0 ≤ own + χ * land) :
    CollateralConstraint.investmentR1At own χ land sought
      = own + χ * land := by
  unfold CollateralConstraint.investmentR1At
    CollateralConstraint.borrowingBoundAt
  rw [min_eq_right hbind, max_eq_right hpos]

/-- **Flat above the kink.** Where the bound covers the amount
sought, investment is the amount sought and the requirement
does not bind (Stage 1295, cited). -/
theorem flat_above_kink (own χ land sought : ℝ)
    (hsought : 0 ≤ sought)
    (hcover : sought ≤ own + χ * land) :
    CollateralConstraint.investmentR1At own χ land sought
      = sought :=
  CollateralConstraint.investment_r1_eq_sought_of_bound
    own χ land sought hsought hcover

/-- **The kink located.** At positive land value, the bound
covers the amount sought exactly at pledgeability shares at
or above `kinkChi`. -/
theorem kink_located (own χ land sought : ℝ)
    (hland : 0 < land) :
    (sought ≤ own + χ * land) ↔ kinkChi own land sought ≤ χ := by
  unfold kinkChi
  rw [div_le_iff₀ hland]
  constructor <;> intro h <;> linarith

/-- **Strict on the binding region.** At positive land value,
with both shares binding, investment strictly increases in
the pledgeability share — strictly decreases in the
requirement. This is where the prediction has bite. -/
theorem strict_on_binding {χ₁ χ₂ : ℝ} (hχ : χ₁ < χ₂)
    (own land sought : ℝ) (hland : 0 < land)
    (hbind : own + χ₂ * land ≤ sought)
    (hpos : 0 ≤ own + χ₁ * land) :
    CollateralConstraint.investmentR1At own χ₁ land sought
      < CollateralConstraint.investmentR1At own χ₂ land sought := by
  have hbind₁ : own + χ₁ * land ≤ sought := by
    have : χ₁ * land ≤ χ₂ * land :=
      mul_le_mul_of_nonneg_right hχ.le hland.le
    linarith
  have hpos₂ : 0 ≤ own + χ₂ * land := by
    have : χ₁ * land ≤ χ₂ * land :=
      mul_le_mul_of_nonneg_right hχ.le hland.le
    linarith
  rw [binding_formula own χ₁ land sought hbind₁ hpos,
    binding_formula own χ₂ land sought hbind hpos₂]
  have : χ₁ * land < χ₂ * land :=
    mul_lt_mul_of_pos_right hχ hland
  linarith

/-- **Flat off the binding region.** Once the bound covers the
amount sought at both shares, investment is the amount sought
at both: loosening further does nothing. -/
theorem flat_off_binding (χ₁ χ₂ own land sought : ℝ)
    (hsought : 0 ≤ sought)
    (hcover₁ : sought ≤ own + χ₁ * land)
    (hcover₂ : sought ≤ own + χ₂ * land) :
    CollateralConstraint.investmentR1At own χ₁ land sought
      = CollateralConstraint.investmentR1At own χ₂ land sought := by
  rw [flat_above_kink own χ₁ land sought hsought hcover₁,
    flat_above_kink own χ₂ land sought hsought hcover₂]

/-- **Zero land is flat, not strict.** A zero-land operator's
investment does not depend on the requirement at all: the
bound is zero at every share. The strict comparative static
needs positive land on the binding region; the weak decrease
is all that holds at zero land. -/
theorem zero_land_flat (own req land sought : ℝ)
    (hland : land = 0) :
    investmentAtRequirement own req land sought
      = max 0 (min sought own) := by
  unfold investmentAtRequirement
    CollateralConstraint.investmentR1At
    CollateralConstraint.borrowingBoundAt
  rw [hland, mul_zero, add_zero]

/-- Model quantities for the observable leg: compute
investment is the operator's R1 investment at requirement
`req`, goods investment zero, output supplied and held fixed,
one holder with the whole ownership share, no default mass. -/
def quantitiesAt (own req land sought output : ℝ) :
    ObservableMap.ModelQuantities (Fin 1) where
  chi := 1 - req
  landValue := land
  debt := 1
  invG := 0
  invC := investmentAtRequirement own req land sought
  output := output
  shares := ![1]
  defaultMass := 0
  stateMass := 1

/-- **The sign at the observable level.** The Stage 1309
investment-rate observable, output held fixed and positive, is
antitone in the collateral requirement. -/
theorem observable_rate_antitone
    {req₁ req₂ : ℝ} (hreq : req₁ ≤ req₂)
    (own land sought output : ℝ)
    (hland : 0 ≤ land) (houtput : 0 < output) :
    (ObservableMap.observableMap
        (quantitiesAt own req₂ land sought output)).investmentRate
      ≤ (ObservableMap.observableMap
          (quantitiesAt own req₁ land sought output)).investmentRate := by
  have h := investment_antitone_requirement hreq own land sought
    hland
  show (0 + investmentAtRequirement own req₂ land sought) / output
      ≤ (0 + investmentAtRequirement own req₁ land sought) / output
  exact (div_le_div_iff_of_pos_right houtput).mpr (by simpa using h)

/-- **The prediction, bundled.** Sign (antitone in the
requirement), region (strict exactly on the binding region at
positive land, flat above the kink and at zero land), and
observable (investment rate, output fixed) in one statement. -/
theorem collateral_prediction
    (own land sought output : ℝ)
    (hland : 0 < land) (houtput : 0 < output) :
    (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
      investmentAtRequirement own req₂ land sought
        ≤ investmentAtRequirement own req₁ land sought) ∧
    (∀ χ₁ χ₂ : ℝ, χ₁ < χ₂ →
      own + χ₂ * land ≤ sought → 0 ≤ own + χ₁ * land →
      CollateralConstraint.investmentR1At own χ₁ land sought
        < CollateralConstraint.investmentR1At own χ₂ land sought) ∧
    (∀ χ₁ χ₂ : ℝ, 0 ≤ sought →
      sought ≤ own + χ₁ * land → sought ≤ own + χ₂ * land →
      CollateralConstraint.investmentR1At own χ₁ land sought
        = CollateralConstraint.investmentR1At own χ₂ land sought) ∧
    (∀ req₁ req₂ : ℝ, req₁ ≤ req₂ →
      (ObservableMap.observableMap
          (quantitiesAt own req₂ land sought output)).investmentRate
        ≤ (ObservableMap.observableMap
            (quantitiesAt own req₁ land sought output)).investmentRate) := by
  refine ⟨fun req₁ req₂ hreq =>
      investment_antitone_requirement hreq own land sought hland.le,
    fun χ₁ χ₂ hχ hbind hpos =>
      strict_on_binding hχ own land sought hland hbind hpos,
    fun χ₁ χ₂ hsought hcover₁ hcover₂ =>
      flat_off_binding χ₁ χ₂ own land sought hsought hcover₁ hcover₂,
    fun req₁ req₂ hreq =>
      observable_rate_antitone hreq own land sought output
        hland.le houtput⟩

/-- **NEGATIVE: the sign does not identify the regime.** R1
investment at pledgeability shares `1/4, 1/2, 3/4` (own funds
zero, land `1`, sought `1`) equals leakage-adjusted R0
investment at audit rates `1/16, 1/8, 3/16` with price `1` and
fine `4` — every audit rate below the deterrence bound
`a ≥ 1/4`, so false reports pay in R0 (Stage 1143
`underaudit_profits`). The same rising response to loosening,
two regimes: sign alone does not separate them. -/
theorem static_not_identification :
    CollateralConstraint.investmentR1At 0 (1 / 4) 1 1 = 1 / 4 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 1 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (3 / 4) 1 1 = 3 / 4 ∧
    r0AuditedInvestment 0 1 1 1 4 (1 / 16) = 1 / 4 ∧
    r0AuditedInvestment 0 1 1 1 4 (1 / 8) = 1 / 2 ∧
    r0AuditedInvestment 0 1 1 1 4 (3 / 16) = 3 / 4 ∧
    (1 / 16 : ℝ) * 4 < 1 ∧ (1 / 8 : ℝ) * 4 < 1 ∧
    (3 / 16 : ℝ) * 4 < 1 ∧
    0 < 1 - (3 / 16 : ℝ) * 4 := by
  have h := (AdversarialComputeEvidence.underaudit_profits
    (price := 1) (a := 3 / 16) (F := 4) (by norm_num) 0).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    by norm_num, h⟩ <;>
    norm_num [r0AuditedInvestment,
      CollateralConstraint.investmentR1At,
      CollateralConstraint.investmentR0At,
      CollateralConstraint.borrowingBoundAt]

/-- **Non-vacuity witness, all numbers computed.** Own funds
zero, sought `1`. At land `2` the kink is at `χ = 1/2`:
investment at shares `1/4, 1/2, 3/4` is `1/2, 1, 1` — strict
below the kink, flat above it; in requirement form
`req = 3/4, 1/2, 1/4` gives the same values decreasing in
`req`. At land `1` every share binds: `1/4, 1/2, 3/4`,
strict throughout. At land `0` investment is `0` at every
share. The investment-rate observable at output `4`, land
`2`, requirement `3/4` is `1/8`. Every hypothesis of the
headline theorems holds at these numbers. -/
theorem collateral_statics_witness :
    kinkChi 0 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 1 = 1 ∧
    CollateralConstraint.investmentR1At 0 (3 / 4) 2 1 = 1 ∧
    investmentAtRequirement 0 (3 / 4) 2 1 = 1 / 2 ∧
    investmentAtRequirement 0 (1 / 2) 2 1 = 1 ∧
    investmentAtRequirement 0 (1 / 4) 2 1 = 1 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 1 1 = 1 / 4 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 1 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (3 / 4) 1 1 = 3 / 4 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 0 1 = 0 ∧
    CollateralConstraint.investmentR1At 0 (3 / 4) 0 1 = 0 ∧
    (ObservableMap.observableMap
        (quantitiesAt 0 (3 / 4) 2 1 4)).investmentRate
      = 1 / 8 := by
  norm_num [kinkChi, investmentAtRequirement, quantitiesAt,
    ObservableMap.observableMap,
    CollateralConstraint.investmentR1At,
    CollateralConstraint.borrowingBoundAt]

end ComparativeStaticsCollateral

#print axioms ComparativeStaticsCollateral.investmentAtRequirement
#print axioms ComparativeStaticsCollateral.kinkChi
#print axioms ComparativeStaticsCollateral.r0AuditedInvestment
#print axioms ComparativeStaticsCollateral.investment_antitone_requirement
#print axioms ComparativeStaticsCollateral.binding_formula
#print axioms ComparativeStaticsCollateral.flat_above_kink
#print axioms ComparativeStaticsCollateral.kink_located
#print axioms ComparativeStaticsCollateral.strict_on_binding
#print axioms ComparativeStaticsCollateral.flat_off_binding
#print axioms ComparativeStaticsCollateral.zero_land_flat
#print axioms ComparativeStaticsCollateral.quantitiesAt
#print axioms ComparativeStaticsCollateral.observable_rate_antitone
#print axioms ComparativeStaticsCollateral.collateral_prediction
#print axioms ComparativeStaticsCollateral.static_not_identification
#print axioms ComparativeStaticsCollateral.collateral_statics_witness
