/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DepreciationGolden
import FirmOptimalComputeDemand
import CRRAComputeHouseholds
import IssuanceFloorFixedPoint
import LeviesAndInheritance

/-!
# Comparative statics and sensitivity (Stage 1358)

The signed-statics drafts (Stages 1310--1312) and the parameter-bounds draft (Stage 1314) are not
integrated, so nothing here imports them; they are cited in prose only. This stage instead signs
comparative statics on landed closed forms and on elementary closed forms identified with landed
quantities: the stationary capital stock of Stage 922, firm-optimal compute demand and the compute
expenditure share of Stages 1167/1169, the CRRA saving and compute shares of Stage 1178, the equal-
part issuance floor of Stage 1285, and the levy step, revenue and grant of Stage 1261. The gap in
the closure map -- statics for the parameters of the canonical economy as a joined object -- remains
open: every result below moves one parameter of a landed formula or of an identified closed form,
holding the rest of that formula fixed. No result here differentiates through the canonical
equilibrium map, because that map's parameter dependence is not a landed closed form.

**Notation, disambiguated once.** Three different parameters are called gamma in the landed modules
and they are kept apart throughout: `gammaC` is the compute exponent in production (Stage 1167 `γ`),
`gammaI` is the issuance rate in the share dynamics (Stages 882/1261/1285 `γ`), and the CRRA
curvature is `sigma` (Stage 1178 `σ`), never gamma. The issuance rule split is `lam`, patience is
`beta`, depreciation is `delta`, the compute preference weight is `theta`, the levy rate is `tau`,
and `psi` is a recognition weight scaling a claim's recognised value. Where a landed statement is
cited, its arguments are supplied explicitly under these names.

**Results.**

* Stationary capital (Stage 922 `kstar_d`, identified as `stationaryCapital`): strictly decreasing
  in depreciation `delta` (cited), strictly increasing in patience `beta` and in productivity `A`
  (proved here from the closed form), with explicit upper and lower bounds for `delta ∈ [0, 1]` in
  terms of the zero-depreciation and unit-return benchmarks. Stationary consumption at that stock
  is positive, and at a fixed stock consumption is decreasing in `delta` (a partial static,
  labelled as such).
* Compute (Stages 1167/1169): derived demand `Cstar` is strictly decreasing in the compute price (cited), the price elasticity is exact by the cited scaling law, and
  expenditure at the optimum is the compute share `gammaC * Y` of output (cited, identified as
  `computeSpend`). The expenditure required for the household spending equation `theta * e =
  gammaC * Y` is `requiredExpenditure = gammaC * Y / theta`: increasing in `gammaC`, decreasing in `theta`, with a threshold trichotomy against output -- required expenditure
  exceeds, equals or falls short of `Y` exactly as `theta` is below, equal to or above `gammaC`.
  That threshold is the closure regime flip: below it the spending equation cannot be met out of
  current output alone.
* CRRA shares (Stage 1178): the saving share is strictly increasing in patience `beta` (proved
  here), its return response and the compute share's price response change sign at `sigma = 1`
  (cited), and at the log knife edge the compute share is exactly `theta`, hence strictly
  increasing in `theta` (cited identification).
* Issuance floor (Stage 1285 `floorOf`, identified as `floorShare` at `n` holders): strictly
  increasing in the issuance rate `gammaI`, strictly decreasing in the rule split `lam` and in the
  holder count `n`, bounded above by `1 / n`, positive exactly when the grant leg is active
  (`gammaI > 0` and `lam < 1`), and Lipschitz in `lam` with constant `1 / n`.
* Levy (Stage 1261): the post-levy share moves by `(tau2 - tau1) * (1 / n - x)` exactly, so its
  sign is the sign of the gap to the equal split; share gaps contract by the factor `1 - tau`;
  revenue and the per-capita grant are increasing in `tau`.
* Recognition: recognised value `psi * V` is increasing in both arguments, the recognition
  threshold for meeting a target claim is `psi ≥ c / V` exactly, and effective patience `psi *
  beta` is increasing in `psi`.
* Sensitivity bounds: exact Lipschitz identities for required expenditure in `gammaC` and the floor
  in `lam`; a two-sided-parameter bound for
  required expenditure in `theta` on `theta ≥ thetaMin > 0`; contraction of levy gaps; and the
  capital bounds above.
* `headline_statics`: the signed statics joined at one parameter tuple satisfying the standing
  hypotheses. `witness_1358`: the same tuple at explicit numbers, with every quantity evaluated.

**NEGATIVE results (headline).**

* `levy_sign_ambiguous_NEGATIVE`: there is no sign for "the" levy static. At two holders, raising
  `tau` from `0` to `1 / 2` moves a zero share up to `1 / 4` and a full share down to `3 / 4`; the
  sign is a property of the holder's position relative to the equal split, not of the levy.
* `required_expenditure_unbounded_NEGATIVE`: sensitivity of required expenditure to `theta` is
  unbounded near `theta = 0`. For every bound `M` there is a weight `theta ∈ (0, 1)` at which
  required expenditure exceeds `M` (at `gammaC = Y = 1`). No global Lipschitz constant in `theta`
  exists on `(0, 1)`; the bound above needs `theta` bounded away from zero, and that hypothesis
  cannot be dropped.
* `share_response_sign_flip_NEGATIVE`: the compute share's price response has no parameter-free
  sign either. At `theta = 1 / 2`, a price rise from `1` to `2` lowers the share when `sigma = 1 /
  2` and raises it when `sigma = 2` (Stage 1178, cited at those numbers). A signed static stated
  without the curvature regime is false in one of the two regimes.

**Supplied:** the parameter values and the standing ranges they are assumed to lie in, the holder
count, the claims value, the recognition weight, and the landed closed forms themselves.
**Derived:** every sign, threshold, bound and Lipschitz constant below, the identification of the
local closed forms with the landed quantities, the headline join, the three NEGATIVE results and the
numerical witness.

**Built on.** Stage 922 (`DepreciationGolden`: `kstar_d`, `kstar_d_pos`, `kstar_d_anti`,
`golden_rule_d`, `D_pos`), Stage 1169 (`FirmOptimalComputeDemand`: `Cstar`, `demand_derived`,
`demand_strictAntiOn_price`, `demand_scaling`), Stage 1167
(`ComputeAugmentedProduction.Y`, through Stage 1169), Stage 1178 (`CRRAComputeHouseholds`: `share`,
`savingShare`, `saving_elasticity_sign`, `compute_share_price_response`, `log_recovers`), Stage 1285
(`IssuanceFloorFixedPoint.floorOf`), Stage 1261 (`LeviesAndInheritance`: `levyStep`, `levyRevenue`,
`grantPerCapita`). Every cited statement is used as proved there, not re-derived. Draft Stages 1310
--1312 and 1314 are prose antecedents only and are not imported.

**Status: PARTIAL.** Statics are proved for landed closed forms and for closed forms identified with
landed quantities, one parameter at a time. Not proved here: statics of the canonical economy's
equilibrium objects in its parameters (the closure-map gap, pending integration of the canonical
economy stages), statics through endogenous prices or through the ownership path, local derivative
formulae beyond the exact scaling and difference identities stated, and any static in which two
parameters move together. Draft, not integrated; compiler verification is by CI.

**Not claimed.** No sign is claimed outside the stated parameter ranges; in particular the levy and
compute-share statics are proved to have no regime-free sign. No empirical magnitude, no welfare
ranking of parameter changes, and no claim that a parameter which raises a quantity here raises it
once prices and shares adjust in the joined economy.
-/

namespace ComparativeStaticsAndSensitivity

/-- The parameter tuple at which statics are stated. Production: `alpha`, `prodA`, `gammaC`.
Household: `beta`, `theta`, `sigma`. Depreciation: `delta`. Prices and output: `price`,
`outputY`. Issuance and levy: `gammaI`, `lam`, `tau`, `holders`. Recognition: `psi`. -/
structure Params where
  alpha : ℝ
  prodA : ℝ
  beta : ℝ
  delta : ℝ
  gammaC : ℝ
  theta : ℝ
  sigma : ℝ
  price : ℝ
  outputY : ℝ
  gammaI : ℝ
  lam : ℝ
  tau : ℝ
  holders : ℝ
  psi : ℝ
#print axioms ComparativeStaticsAndSensitivity.Params

/-- Stationary capital stock at depreciation `delta`: Stage 922's `kstar_d`, renamed so the
depreciation argument is explicit. -/
def stationaryCapital (alpha prodA beta delta : ℝ) : ℝ :=
  DepreciationGolden.kstar_d alpha prodA beta delta
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital

/-- Stationary consumption at the stationary stock: output `prodA * K ^ alpha` less replacement
`delta * K`, at `K = stationaryCapital alpha prodA beta delta`. -/
def stationaryConsumption (alpha prodA beta delta : ℝ) : ℝ :=
  prodA * stationaryCapital alpha prodA beta delta ^ alpha -
    delta * stationaryCapital alpha prodA beta delta
#print axioms ComparativeStaticsAndSensitivity.stationaryConsumption

/-- Consumption at a supplied stock `K`: the partial-static object, with the stock held fixed while
`prodA` or `delta` moves. -/
def consumptionAt (alpha prodA delta K : ℝ) : ℝ :=
  prodA * K ^ alpha - delta * K
#print axioms ComparativeStaticsAndSensitivity.consumptionAt

/-- Compute expenditure at the firm optimum: the compute share `gammaC` of output `Y` (Stages
1167/1169). -/
def computeSpend (gammaC Y : ℝ) : ℝ :=
  gammaC * Y
#print axioms ComparativeStaticsAndSensitivity.computeSpend

/-- Expenditure required to meet the household spending equation `theta * e = gammaC * Y`: `e =
gammaC * Y / theta`. -/
def requiredExpenditure (theta gammaC Y : ℝ) : ℝ :=
  gammaC * Y / theta
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure

/-- The equal-part issuance floor at `n` holders, issuance rate `gammaI` and rule split `lam`: Stage
1285's `floorOf` with the holder count as a real parameter. -/
def floorShare (n gammaI lam : ℝ) : ℝ :=
  (1 - lam) * gammaI / n / (1 + gammaI)
#print axioms ComparativeStaticsAndSensitivity.floorShare

/-- A holder's share after a levy at rate `tau` with equal redistribution among `n` holders, from
pre-levy share `x` (Stage 1261). -/
def postLevyShare (n tau x : ℝ) : ℝ :=
  (1 - tau) * x + tau / n
#print axioms ComparativeStaticsAndSensitivity.postLevyShare

/-- Gross levy revenue on aggregate claims value `V` at rate `tau` (Stage 1261). -/
def levyTake (tau V : ℝ) : ℝ :=
  tau * V
#print axioms ComparativeStaticsAndSensitivity.levyTake

/-- The equal-part grant each holder receives when the levy take on aggregate value `V` is
redistributed among `n` holders (Stage 1261). -/
def grantEach (n tau V : ℝ) : ℝ :=
  tau / n * V
#print axioms ComparativeStaticsAndSensitivity.grantEach

/-- Recognised value of a claim of face value `V` at recognition weight `psi`. -/
def recognisedValue (psi V : ℝ) : ℝ :=
  psi * V
#print axioms ComparativeStaticsAndSensitivity.recognisedValue

/-- Effective patience under recognition weight `psi`: the patience weight that recognised claims
carry in saving comparisons. -/
def effectivePatience (psi beta : ℝ) : ℝ :=
  psi * beta
#print axioms ComparativeStaticsAndSensitivity.effectivePatience

/-- The CRRA saving share of Stage 1178, renamed so curvature `sigma`, patience `beta` and gross
return `R` are explicit. -/
def savingShareOf (sigma beta R : ℝ) : ℝ :=
  CRRAComputeHouseholds.savingShare sigma beta R
#print axioms ComparativeStaticsAndSensitivity.savingShareOf

/-- **Identification: the floor at `n + 1` holders is Stage 1285's `floorOf`** on `Fin (n + 1)`, with issuance
rate `gammaI` and split `lam` supplied by name. -/
theorem floorShare_eq_floorOf (n : ℕ) (gammaI lam : ℝ) :
    floorShare ((n + 1 : ℕ) : ℝ) gammaI lam =
      IssuanceFloorFixedPoint.floorOf (I := Fin (n + 1)) gammaI lam := by
  unfold floorShare IssuanceFloorFixedPoint.floorOf
  rw [Fintype.card_fin]
#print axioms ComparativeStaticsAndSensitivity.floorShare_eq_floorOf

/-- **Identification: the post-levy share is Stage 1261's `levyStep`** on `Fin (n + 1)`, pointwise. -/
theorem postLevyShare_eq_levyStep (n : ℕ) (tau : ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    postLevyShare ((n + 1 : ℕ) : ℝ) tau (x i) =
      LeviesAndInheritance.levyStep tau x i := by
  unfold postLevyShare LeviesAndInheritance.levyStep
  rw [Fintype.card_fin]
#print axioms ComparativeStaticsAndSensitivity.postLevyShare_eq_levyStep

/-- **Identification: levy revenue and the per-capita grant are Stage 1261's `levyRevenue` and
`grantPerCapita`** on `Fin (n + 1)`. -/
theorem levyTake_grantEach_eq (n : ℕ) (tau V : ℝ) :
    levyTake tau V = LeviesAndInheritance.levyRevenue tau V ∧
      grantEach ((n + 1 : ℕ) : ℝ) tau V =
        LeviesAndInheritance.grantPerCapita (I := Fin (n + 1)) tau V := by
  refine ⟨rfl, ?_⟩
  unfold grantEach LeviesAndInheritance.grantPerCapita
  rw [Fintype.card_fin]
#print axioms ComparativeStaticsAndSensitivity.levyTake_grantEach_eq

/-- **Identification: expenditure at derived compute demand is the compute share of output** (Stage
1169 `demand_derived`, with the compute exponent supplied as `gammaC`). -/
theorem computeSpend_eq_demand (prodA alpha gammaC K L price : ℝ)
    (hA : 0 < prodA) (hK : 0 < K) (hL : 0 < L)
    (hgamma : 0 < gammaC) (hgamma1 : gammaC < 1) (hp : 0 < price) :
    price * FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L price =
      computeSpend gammaC
        (ComputeAugmentedProduction.Y prodA alpha gammaC K L
          (FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L price)) :=
  FirmOptimalComputeDemand.demand_derived prodA alpha gammaC K L price
    hA hK hL hgamma hgamma1 hp
#print axioms ComparativeStaticsAndSensitivity.computeSpend_eq_demand

/-- **Identification: required expenditure meets the spending equation.** At `theta ≠ 0`, `theta *
requiredExpenditure theta gammaC Y` is exactly the compute share `gammaC * Y`. -/
theorem requiredExpenditure_meets (theta gammaC Y : ℝ)
    (htheta : theta ≠ 0) :
    theta * requiredExpenditure theta gammaC Y = computeSpend gammaC Y := by
  unfold requiredExpenditure computeSpend
  field_simp [htheta]
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_meets

/-- **Stationary capital is positive** (Stage 922 `kstar_d_pos`). -/
theorem stationaryCapital_pos (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (hA : 0 < prodA) (hbeta : 0 < beta)
    (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    0 < stationaryCapital alpha prodA beta delta :=
  DepreciationGolden.kstar_d_pos alpha prodA beta delta
    halpha hA hbeta hbeta1 hdelta
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_pos

/-- **Depreciation static: faster wear lowers the stationary stock** (Stage 922 `kstar_d_anti`,
cited). The sign is strict for any `delta1 < delta2` with `delta1 ≥ 0`. -/
theorem stationaryCapital_anti_delta (alpha prodA beta delta1 delta2 : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (h0 : 0 ≤ delta1)
    (hlt : delta1 < delta2) :
    stationaryCapital alpha prodA beta delta2 <
      stationaryCapital alpha prodA beta delta1 :=
  DepreciationGolden.kstar_d_anti alpha prodA beta delta1 delta2
    halpha halpha1 hA hbeta hbeta1 h0 hlt
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_anti_delta

/-- **Patience static: a more patient holder sustains a strictly larger stationary stock.** Proved
from the Stage 922 closed form: the base `alpha * prodA * beta / (1 - beta * (1 - delta))` is
strictly increasing in `beta`. -/
theorem stationaryCapital_mono_beta (alpha prodA beta1 beta2 delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta1 : 0 < beta1) (hbeta2 : beta2 < 1) (hdelta : 0 ≤ delta)
    (hlt : beta1 < beta2) :
    stationaryCapital alpha prodA beta1 delta <
      stationaryCapital alpha prodA beta2 delta := by
  have hD1 : 0 < 1 - beta1 * (1 - delta) :=
    DepreciationGolden.D_pos beta1 delta hbeta1 (by linarith) hdelta
  have hD2 : 0 < 1 - beta2 * (1 - delta) :=
    DepreciationGolden.D_pos beta2 delta (by linarith) hbeta2 hdelta
  have hnum : 0 < alpha * prodA * beta1 := by positivity
  have hbase : alpha * prodA * beta1 / (1 - beta1 * (1 - delta)) <
      alpha * prodA * beta2 / (1 - beta2 * (1 - delta)) := by
    rw [div_lt_div_iff₀ hD1 hD2]
    nlinarith [mul_pos (mul_pos halpha hA) (sub_pos.mpr hlt)]
  unfold stationaryCapital DepreciationGolden.kstar_d
  exact Real.rpow_lt_rpow (div_pos hnum hD1).le hbase
    (div_pos one_pos (by linarith))
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_mono_beta

/-- **Productivity static: higher `prodA` raises the stationary stock strictly**, at fixed patience
and depreciation. -/
theorem stationaryCapital_mono_prodA (alpha prodA1 prodA2 beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA1 : 0 < prodA1)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta)
    (hlt : prodA1 < prodA2) :
    stationaryCapital alpha prodA1 beta delta <
      stationaryCapital alpha prodA2 beta delta := by
  have hD : 0 < 1 - beta * (1 - delta) :=
    DepreciationGolden.D_pos beta delta hbeta hbeta1 hdelta
  have hnum : 0 < alpha * prodA1 * beta := by positivity
  have hbase : alpha * prodA1 * beta / (1 - beta * (1 - delta)) <
      alpha * prodA2 * beta / (1 - beta * (1 - delta)) := by
    apply div_lt_div_of_pos_right _ hD
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt halpha) hbeta
  unfold stationaryCapital DepreciationGolden.kstar_d
  exact Real.rpow_lt_rpow (div_pos hnum hD).le hbase
    (div_pos one_pos (by linarith))
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_mono_prodA

/-- **Capital sensitivity bound, above.** For `delta ∈ [0, 1]` the stationary stock is at most the
zero-depreciation benchmark `(alpha * prodA * beta / (1 - beta)) ^ (1 / (1 - alpha))`:
depreciation only shrinks the denominator's distance from one. -/
theorem stationaryCapital_le_zero_depreciation
    (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    stationaryCapital alpha prodA beta delta ≤
      (alpha * prodA * beta / (1 - beta)) ^ (1 / (1 - alpha)) := by
  have hnum : 0 ≤ alpha * prodA * beta := by positivity
  have hden : 1 - beta ≤ 1 - beta * (1 - delta) := by
    nlinarith [mul_nonneg hbeta.le hdelta0]
  have hbase : alpha * prodA * beta / (1 - beta * (1 - delta)) ≤
      alpha * prodA * beta / (1 - beta) :=
    div_le_div_of_nonneg_left hnum (by linarith) hden
  unfold stationaryCapital DepreciationGolden.kstar_d
  exact Real.rpow_le_rpow
    (div_nonneg hnum
      (DepreciationGolden.D_pos beta delta hbeta hbeta1 hdelta0).le)
    hbase (div_nonneg zero_le_one (by linarith))
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_le_zero_depreciation

/-- **Capital sensitivity bound, below.** For `delta ∈ [0, 1]` the stationary stock is at least
`(alpha * prodA * beta) ^ (1 / (1 - alpha))`: the denominator `1 - beta * (1 - delta)` never
exceeds one on that range, so wear cannot push the stock below the unit-denominator benchmark. -/
theorem stationaryCapital_ge_unit_denominator
    (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    (alpha * prodA * beta) ^ (1 / (1 - alpha)) ≤
      stationaryCapital alpha prodA beta delta := by
  have hnum : 0 ≤ alpha * prodA * beta := by positivity
  have hD : 0 < 1 - beta * (1 - delta) :=
    DepreciationGolden.D_pos beta delta hbeta hbeta1 hdelta0
  have hden : 1 - beta * (1 - delta) ≤ 1 := by nlinarith
  have hbase : alpha * prodA * beta ≤
      alpha * prodA * beta / (1 - beta * (1 - delta)) := by
    rw [le_div_iff₀ hD]
    nlinarith [mul_nonneg hnum
      (mul_nonneg hbeta.le (sub_nonneg.mpr hdelta1))]
  unfold stationaryCapital DepreciationGolden.kstar_d
  exact Real.rpow_le_rpow hnum hbase
    (div_nonneg zero_le_one (by linarith))
#print axioms ComparativeStaticsAndSensitivity.stationaryCapital_ge_unit_denominator

/-- **Stationary consumption is positive.** At the Stage 922 stock the Euler condition `beta * (1 -
delta + alpha * prodA * K ^ (alpha - 1)) = 1` (Stage 922 `golden_rule_d`) forces output above
replacement. -/
theorem stationaryConsumption_pos (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    0 < stationaryConsumption alpha prodA beta delta := by
  set K : ℝ := stationaryCapital alpha prodA beta delta with hKdef
  have hK : 0 < K :=
    stationaryCapital_pos alpha prodA beta delta
      halpha hA hbeta hbeta1 hdelta
  have hg : beta * (1 - delta + alpha * (prodA * K ^ (alpha - 1))) = 1 := by
    have h := DepreciationGolden.golden_rule_d alpha prodA beta delta
      halpha halpha1 hA hbeta hbeta1 hdelta
    unfold DepreciationGolden.rgross ModifiedGoldenRule.mpk at h
    rw [hKdef]
    unfold stationaryCapital
    linear_combination h
  have hKalpha : K ^ alpha = K * K ^ (alpha - 1) := by
    conv_lhs => rw [show alpha = (alpha - 1) + 1 by ring]
    rw [Real.rpow_add hK, Real.rpow_one]
  have hcons : stationaryConsumption alpha prodA beta delta =
      K * (prodA * K ^ (alpha - 1) - delta) := by
    unfold stationaryConsumption
    rw [← hKdef, hKalpha]
    ring
  have hmargin : 0 < alpha * (prodA * K ^ (alpha - 1) - delta) := by
    have he : alpha * (prodA * K ^ (alpha - 1) - delta) =
        ((1 - beta) + beta * delta * (1 - alpha)) / beta := by
      field_simp [hbeta.ne']
      linear_combination hg
    rw [he]
    apply div_pos _ hbeta
    nlinarith [mul_nonneg (mul_nonneg hbeta.le hdelta)
      (by linarith : (0 : ℝ) ≤ 1 - alpha)]
  rw [hcons]
  exact mul_pos hK (pos_of_mul_pos_left hmargin halpha.le)
#print axioms ComparativeStaticsAndSensitivity.stationaryConsumption_pos

/-- **Partial consumption static in depreciation.** At a fixed positive stock, higher `delta` lowers
consumption strictly: replacement absorbs more of the same output. This holds the stock fixed;
the total static through the stock is the depreciation static above, not this one. -/
theorem consumptionAt_anti_delta (alpha prodA delta1 delta2 K : ℝ)
    (hK : 0 < K) (hlt : delta1 < delta2) :
    consumptionAt alpha prodA delta2 K <
      consumptionAt alpha prodA delta1 K := by
  unfold consumptionAt
  nlinarith [mul_lt_mul_of_pos_right hlt hK]
#print axioms ComparativeStaticsAndSensitivity.consumptionAt_anti_delta

/-- **Compute price static: derived demand falls strictly in price** (Stage 1169
`demand_strictAntiOn_price`, cited at two prices). -/
theorem cstar_anti_price (prodA alpha gammaC K L price1 price2 : ℝ)
    (hA : 0 < prodA) (hK : 0 < K) (hL : 0 < L)
    (hgamma : 0 < gammaC) (hgamma1 : gammaC < 1)
    (hp1 : 0 < price1) (hp2 : 0 < price2) (hlt : price1 < price2) :
    FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L price2 <
      FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L price1 :=
  FirmOptimalComputeDemand.demand_strictAntiOn_price prodA alpha gammaC K L
    hA hK hL hgamma hgamma1
    (by exact hp1 : price1 ∈ Set.Ioi (0 : ℝ))
    (by exact hp2 : price2 ∈ Set.Ioi (0 : ℝ)) hlt
#print axioms ComparativeStaticsAndSensitivity.cstar_anti_price

/-- **Exact price elasticity of derived demand.** Scaling the price by `t > 0` scales demand by `t ^
(-(1 / (1 - gammaC)))` (Stage 1169 `demand_scaling`, cited): the sensitivity is a power law, not
a bound. -/
theorem cstar_scaling (prodA alpha gammaC K L price t : ℝ)
    (hA : 0 < prodA) (hK : 0 < K) (hL : 0 < L)
    (hgamma : 0 < gammaC) (hp : 0 < price) (ht : 0 < t) :
    FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L (t * price) =
      t ^ (-(1 / (1 - gammaC))) *
        FirmOptimalComputeDemand.Cstar prodA alpha gammaC K L price :=
  FirmOptimalComputeDemand.demand_scaling prodA alpha gammaC K L price t
    hA hK hL hgamma hp ht
#print axioms ComparativeStaticsAndSensitivity.cstar_scaling

/-- **Required-expenditure static in `theta`: a stronger compute preference weight lowers the
expenditure needed** to meet the spending equation, strictly. -/
theorem requiredExpenditure_anti_theta (theta1 theta2 gammaC Y : ℝ)
    (htheta1 : 0 < theta1) (hlt : theta1 < theta2)
    (hgamma : 0 < gammaC) (hY : 0 < Y) :
    requiredExpenditure theta2 gammaC Y <
      requiredExpenditure theta1 gammaC Y := by
  unfold requiredExpenditure
  exact div_lt_div_of_pos_left (mul_pos hgamma hY) htheta1 hlt
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_anti_theta

/-- **Required-expenditure static in `gammaC`: a larger compute share of output raises the
expenditure needed**, strictly at fixed `theta, Y`. -/
theorem requiredExpenditure_mono_gammaC (theta gammaC1 gammaC2 Y : ℝ)
    (htheta : 0 < theta) (hY : 0 < Y) (hlt : gammaC1 < gammaC2) :
    requiredExpenditure theta gammaC1 Y <
      requiredExpenditure theta gammaC2 Y := by
  unfold requiredExpenditure
  apply div_lt_div_of_pos_right _ htheta
  exact mul_lt_mul_of_pos_right hlt hY
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_mono_gammaC

/-- **Threshold trichotomy: the closure regime flip.** Required expenditure exceeds output exactly
when `theta < gammaC`, equals output exactly when `theta = gammaC`, and falls short of output
exactly when `gammaC < theta`. -/
theorem requiredExpenditure_threshold (theta gammaC Y : ℝ)
    (htheta : 0 < theta) (hY : 0 < Y) :
    (Y < requiredExpenditure theta gammaC Y ↔ theta < gammaC) ∧
      (requiredExpenditure theta gammaC Y = Y ↔ theta = gammaC) ∧
      (requiredExpenditure theta gammaC Y < Y ↔ gammaC < theta) := by
  unfold requiredExpenditure
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ htheta]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hY.le]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h hY]
  · rw [div_eq_iff htheta.ne']
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith [mul_lt_mul_of_pos_left hlt hY]
      · nlinarith [mul_lt_mul_of_pos_left hgt hY]
    · intro h
      rw [h]
      ring
  · rw [div_lt_iff₀ htheta]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      nlinarith [mul_le_mul_of_nonneg_left hle hY.le]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h hY]
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_threshold

/-- **Sensitivity of required expenditure in `gammaC` is exact:** the difference is `(Y / theta)`
times the parameter difference, so `Y / theta` is the exact Lipschitz constant on any range. -/
theorem requiredExpenditure_lipschitz_gammaC
    (theta gammaC1 gammaC2 Y : ℝ) (htheta : theta ≠ 0) :
    |requiredExpenditure theta gammaC1 Y -
        requiredExpenditure theta gammaC2 Y| =
      |Y / theta| * |gammaC1 - gammaC2| := by
  unfold requiredExpenditure
  have he : gammaC1 * Y / theta - gammaC2 * Y / theta =
      (Y / theta) * (gammaC1 - gammaC2) := by
    field_simp [htheta]
    ring
  rw [he, abs_mul]
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_lipschitz_gammaC

/-- **Sensitivity of required expenditure in `theta`, bounded away from zero.** On `theta ≥ thetaMin
> 0` the Lipschitz constant `gammaC * Y / thetaMin ^ 2` works. The NEGATIVE below shows the
`thetaMin` hypothesis cannot be removed. -/
theorem requiredExpenditure_lipschitz_theta
    (theta1 theta2 thetaMin gammaC Y : ℝ)
    (hmin : 0 < thetaMin) (h1 : thetaMin ≤ theta1)
    (h2 : thetaMin ≤ theta2) (hgamma : 0 ≤ gammaC) (hY : 0 ≤ Y) :
    |requiredExpenditure theta1 gammaC Y -
        requiredExpenditure theta2 gammaC Y| ≤
      (gammaC * Y / thetaMin ^ 2) * |theta1 - theta2| := by
  have ht1 : 0 < theta1 := lt_of_lt_of_le hmin h1
  have ht2 : 0 < theta2 := lt_of_lt_of_le hmin h2
  have he : requiredExpenditure theta1 gammaC Y -
        requiredExpenditure theta2 gammaC Y =
      gammaC * Y * (theta2 - theta1) / (theta1 * theta2) := by
    unfold requiredExpenditure
    field_simp [ht1.ne', ht2.ne']
    ring
  rw [he]
  simp only [abs_div, abs_mul]
  have hnum : |gammaC| * |Y| * |theta2 - theta1| =
      gammaC * Y * |theta1 - theta2| := by
    rw [abs_of_nonneg hgamma, abs_of_nonneg hY, abs_sub_comm theta2 theta1]
    ring
  rw [hnum, abs_of_pos (mul_pos ht1 ht2)]
  rw [div_le_iff₀ (mul_pos ht1 ht2)]
  have hprod : thetaMin ^ 2 ≤ theta1 * theta2 := by
    nlinarith [mul_le_mul h1 h2 hmin.le (le_trans hmin.le h1)]
  calc gammaC * Y * |theta1 - theta2| =
        (gammaC * Y / thetaMin ^ 2) * |theta1 - theta2| * thetaMin ^ 2 := by
        field_simp [hmin.ne']
        ring
    _ ≤ (gammaC * Y / thetaMin ^ 2) * |theta1 - theta2| *
          (theta1 * theta2) := by
        apply mul_le_mul_of_nonneg_left hprod
        exact mul_nonneg (div_nonneg (mul_nonneg hgamma hY)
          (sq_nonneg thetaMin)) (abs_nonneg _)
#print axioms ComparativeStaticsAndSensitivity.requiredExpenditure_lipschitz_theta

/-- **Patience static for the saving share:** at fixed curvature and gross return, a more patient
household saves a strictly larger share (Stage 1178 `savingShare` closed form). -/
theorem savingShare_mono_beta (sigma beta1 beta2 R : ℝ)
    (hsigma : 0 < sigma) (hbeta1 : 0 < beta1) (hR : 0 < R)
    (hlt : beta1 < beta2) :
    savingShareOf sigma beta1 R < savingShareOf sigma beta2 R := by
  unfold savingShareOf CRRAComputeHouseholds.savingShare
  apply Real.rpow_lt_rpow _ _ (by positivity : (0 : ℝ) < 1 / sigma)
  · exact mul_nonneg hbeta1.le (Real.rpow_nonneg hR.le _)
  · exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hR _)
#print axioms ComparativeStaticsAndSensitivity.savingShare_mono_beta

/-- **Return static for the saving share, signed by curvature regime** (Stage 1178
`saving_elasticity_sign`, cited): the share rises in the return when `sigma < 1`, falls when
`sigma > 1`, and is flat at `sigma = 1`. -/
theorem savingShare_return_sign (sigma beta R1 R2 : ℝ)
    (hsigma : 0 < sigma) (hbeta : 0 < beta)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hlt : R1 < R2) :
    (sigma < 1 → savingShareOf sigma beta R1 < savingShareOf sigma beta R2) ∧
      (1 < sigma → savingShareOf sigma beta R2 < savingShareOf sigma beta R1) ∧
      (sigma = 1 → savingShareOf sigma beta R1 = savingShareOf sigma beta R2) :=
  CRRAComputeHouseholds.saving_elasticity_sign hsigma hbeta hR1 hR2 hlt
#print axioms ComparativeStaticsAndSensitivity.savingShare_return_sign

/-- **Price static for the compute share, signed by curvature regime** (Stage 1178
`compute_share_price_response`, cited): the expenditure share falls in price when `sigma < 1`,
rises when `sigma > 1`, and is flat at `sigma = 1`. -/
theorem computeShare_price_sign (sigma theta price1 price2 : ℝ)
    (hsigma : 0 < sigma) (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hp1 : 0 < price1) (hp2 : 0 < price2) (hlt : price1 < price2) :
    (sigma < 1 → CRRAComputeHouseholds.share sigma theta price2 <
        CRRAComputeHouseholds.share sigma theta price1) ∧
      (1 < sigma → CRRAComputeHouseholds.share sigma theta price1 <
        CRRAComputeHouseholds.share sigma theta price2) ∧
      (sigma = 1 → CRRAComputeHouseholds.share sigma theta price1 =
        CRRAComputeHouseholds.share sigma theta price2) :=
  CRRAComputeHouseholds.compute_share_price_response
    hsigma htheta0 htheta1 hp1 hp2 hlt
#print axioms ComparativeStaticsAndSensitivity.computeShare_price_sign

/-- **Compute-weight static at the log knife edge:** at `sigma = 1` the compute share is exactly
`theta` (Stage 1178 `log_recovers`, cited), so it is strictly increasing in `theta` and price-
invariant there. -/
theorem computeShare_log_mono_theta (theta1 theta2 price : ℝ)
    (htheta1 : 0 < theta1) (htheta2 : theta2 < 1)
    (hp : 0 < price) (hlt : theta1 < theta2) :
    CRRAComputeHouseholds.share 1 theta1 price <
      CRRAComputeHouseholds.share 1 theta2 price := by
  have h1 := (CRRAComputeHouseholds.log_recovers htheta1
    (by linarith) hp one_pos).1
  have h2 := (CRRAComputeHouseholds.log_recovers (by linarith)
    htheta2 hp one_pos).1
  rw [h1, h2]
  exact hlt
#print axioms ComparativeStaticsAndSensitivity.computeShare_log_mono_theta

/-- **Floor static in the issuance rate:** a higher `gammaI` raises the equal-part floor strictly,
at fixed holder count and split `lam < 1`. The mechanism is `gammaI / (1 + gammaI)` strictly
increasing. -/
theorem floorShare_mono_gammaI (n gammaI1 gammaI2 lam : ℝ)
    (hn : 0 < n) (hlam : lam < 1) (hg1 : 0 ≤ gammaI1)
    (hlt : gammaI1 < gammaI2) :
    floorShare n gammaI1 lam < floorShare n gammaI2 lam := by
  have hfrac : gammaI1 / (1 + gammaI1) < gammaI2 / (1 + gammaI2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hlt]
  have hcoef : 0 < (1 - lam) / n := div_pos (by linarith) hn
  unfold floorShare
  have he : ∀ g : ℝ, 0 ≤ g → (1 - lam) * g / n / (1 + g) =
      ((1 - lam) / n) * (g / (1 + g)) := by
    intro g hg
    field_simp [hn.ne', (by linarith : (1 : ℝ) + g ≠ 0)]
    ring
  rw [he gammaI1 hg1, he gammaI2 (by linarith)]
  exact mul_lt_mul_of_pos_left hfrac hcoef
#print axioms ComparativeStaticsAndSensitivity.floorShare_mono_gammaI

/-- **Floor static in the rule split:** a higher `lam` (more of the issuance allocated by saving
rather than equally) lowers the floor strictly, at positive issuance. -/
theorem floorShare_anti_lam (n gammaI lam1 lam2 : ℝ)
    (hn : 0 < n) (hgamma : 0 < gammaI) (hlt : lam1 < lam2) :
    floorShare n gammaI lam2 < floorShare n gammaI lam1 := by
  unfold floorShare
  apply div_lt_div_of_pos_right _ (by linarith)
  apply div_lt_div_of_pos_right _ hn
  nlinarith [mul_lt_mul_of_pos_right hlt hgamma]
#print axioms ComparativeStaticsAndSensitivity.floorShare_anti_lam

/-- **Floor static in the holder count:** more holders dilute the equal-part floor strictly, when
the grant leg is active. -/
theorem floorShare_anti_holders (n1 n2 gammaI lam : ℝ)
    (hn1 : 0 < n1) (hlt : n1 < n2) (hgamma : 0 < gammaI)
    (hlam : lam < 1) :
    floorShare n2 gammaI lam < floorShare n1 gammaI lam := by
  unfold floorShare
  apply div_lt_div_of_pos_right _ (by linarith)
  exact div_lt_div_of_pos_left (mul_pos (by linarith) hgamma) hn1 hlt
#print axioms ComparativeStaticsAndSensitivity.floorShare_anti_holders

/-- **Floor bound:** the floor never exceeds the equal split `1 / n`, and is nonnegative on the
standing ranges. Sensitivity in `gammaI` and `lam` is therefore confined to `[0, 1 / n]`. -/
theorem floorShare_bounds (n gammaI lam : ℝ)
    (hn : 0 < n) (hgamma : 0 ≤ gammaI)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 ≤ floorShare n gammaI lam ∧ floorShare n gammaI lam ≤ 1 / n := by
  unfold floorShare
  constructor
  · exact div_nonneg (div_nonneg (mul_nonneg (by linarith) hgamma) hn.le)
      (by linarith)
  · rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + gammaI),
      div_le_iff₀ hn]
    field_simp [hn.ne']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam) hgamma,
      mul_nonneg hn.le hgamma, mul_nonneg (by linarith : (0 : ℝ) ≤ lam)
        hgamma]
#print axioms ComparativeStaticsAndSensitivity.floorShare_bounds

/-- **Floor threshold: positivity is exactly the active grant leg.** The floor is strictly positive
iff `gammaI > 0` and `lam < 1`; at `gammaI = 0` or `lam = 1` it vanishes. This is the regime
flip behind Stage 1285's interior-stationarity condition. -/
theorem floorShare_pos_iff (n gammaI lam : ℝ)
    (hn : 0 < n) (hgamma : 0 ≤ gammaI) (hlam : lam ≤ 1) :
    (0 < floorShare n gammaI lam) ↔ (0 < gammaI ∧ lam < 1) := by
  unfold floorShare
  constructor
  · intro h
    have hnum : 0 < (1 - lam) * gammaI / n := by
      by_contra hle
      push Not at hle
      have : (1 - lam) * gammaI / n / (1 + gammaI) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (by linarith)
      linarith
    have hprod : 0 < (1 - lam) * gammaI := by
      by_contra hle
      push Not at hle
      have : (1 - lam) * gammaI / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hn.le
      linarith
    constructor
    · by_contra hle
      push Not at hle
      have hg0 : gammaI = 0 := le_antisymm hle hgamma
      rw [hg0, mul_zero] at hprod
      exact lt_irrefl 0 hprod
    · by_contra hle
      push Not at hle
      have hl1 : lam = 1 := le_antisymm hlam hle
      rw [hl1] at hprod
      norm_num at hprod
  · rintro ⟨hg, hl⟩
    exact div_pos (div_pos (mul_pos (by linarith) hg) hn) (by linarith)
#print axioms ComparativeStaticsAndSensitivity.floorShare_pos_iff

/-- **Sensitivity of the floor in `lam` is exact and small:** the difference is `gammaI / (n * (1 +
gammaI))` times the parameter difference, hence at most `(1 / n)` times it. -/
theorem floorShare_lipschitz_lam (n gammaI lam1 lam2 : ℝ)
    (hn : 0 < n) (hgamma : 0 ≤ gammaI) :
    |floorShare n gammaI lam1 - floorShare n gammaI lam2| =
        (gammaI / (n * (1 + gammaI))) * |lam1 - lam2| ∧
      |floorShare n gammaI lam1 - floorShare n gammaI lam2| ≤
        (1 / n) * |lam1 - lam2| := by
  have he : floorShare n gammaI lam1 - floorShare n gammaI lam2 =
      -(gammaI / (n * (1 + gammaI))) * (lam1 - lam2) := by
    unfold floorShare
    field_simp [hn.ne', (by linarith : (1 : ℝ) + gammaI ≠ 0)]
    ring
  have hcoef : 0 ≤ gammaI / (n * (1 + gammaI)) :=
    div_nonneg hgamma (mul_nonneg hn.le (by linarith))
  have hcoef_le : gammaI / (n * (1 + gammaI)) ≤ 1 / n := by
    rw [div_le_div_iff₀ (mul_pos hn (by linarith)) hn]
    nlinarith [mul_nonneg hn.le hgamma]
  constructor
  · rw [he, abs_mul, abs_neg, abs_of_nonneg hcoef]
  · rw [he, abs_mul, abs_neg, abs_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
#print axioms ComparativeStaticsAndSensitivity.floorShare_lipschitz_lam

/-- **Levy static, exact difference:** raising the levy from `tau1` to `tau2` moves a share by
`(tau2 - tau1) * (1 / n - x)`. The sign is the sign of the gap to the equal split; there is no
other term. -/
theorem postLevyShare_diff (n tau1 tau2 x : ℝ) (hn : n ≠ 0) :
    postLevyShare n tau2 x - postLevyShare n tau1 x =
      (tau2 - tau1) * (1 / n - x) := by
  unfold postLevyShare
  field_simp [hn]
  ring
#print axioms ComparativeStaticsAndSensitivity.postLevyShare_diff

/-- **Levy sign below the equal split:** a holder below `1 / n` gains strictly from a higher levy. -/
theorem postLevyShare_mono_tau_below (n tau1 tau2 x : ℝ)
    (hn : 0 < n) (hlt : tau1 < tau2) (hx : x < 1 / n) :
    postLevyShare n tau1 x < postLevyShare n tau2 x := by
  have h := postLevyShare_diff n tau1 tau2 x hn.ne'
  have hpos : 0 < (tau2 - tau1) * (1 / n - x) :=
    mul_pos (by linarith) (by linarith)
  linarith
#print axioms ComparativeStaticsAndSensitivity.postLevyShare_mono_tau_below

/-- **Levy sign above the equal split:** a holder above `1 / n` loses strictly from a higher levy. -/
theorem postLevyShare_anti_tau_above (n tau1 tau2 x : ℝ)
    (hn : 0 < n) (hlt : tau1 < tau2) (hx : 1 / n < x) :
    postLevyShare n tau2 x < postLevyShare n tau1 x := by
  have h := postLevyShare_diff n tau1 tau2 x hn.ne'
  have hneg : (tau2 - tau1) * (1 / n - x) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith
#print axioms ComparativeStaticsAndSensitivity.postLevyShare_anti_tau_above

/-- **Levy gap contraction (sensitivity bound):** post-levy gaps are exactly `1 - tau` times pre-
levy gaps, so the levy is a contraction on share differences with constant `1 - tau`. -/
theorem postLevyShare_gap (n tau x y : ℝ)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |postLevyShare n tau x - postLevyShare n tau y| =
      (1 - tau) * |x - y| := by
  have he : postLevyShare n tau x - postLevyShare n tau y =
      (1 - tau) * (x - y) := by
    unfold postLevyShare
    ring
  rw [he, abs_mul, abs_of_nonneg (by linarith)]
#print axioms ComparativeStaticsAndSensitivity.postLevyShare_gap

/-- **Levy revenue and grant statics:** both rise strictly in the levy rate at positive claims
value, and the grant is the revenue split equally, `grantEach n tau V = levyTake tau V / n`. -/
theorem levyTake_grantEach_mono_tau (n tau1 tau2 V : ℝ)
    (hn : 0 < n) (hV : 0 < V) (hlt : tau1 < tau2) :
    levyTake tau1 V < levyTake tau2 V ∧
      grantEach n tau1 V < grantEach n tau2 V ∧
      grantEach n tau2 V = levyTake tau2 V / n := by
  unfold levyTake grantEach
  refine ⟨mul_lt_mul_of_pos_right hlt hV, ?_, by ring⟩
  apply mul_lt_mul_of_pos_right _ hV
  exact div_lt_div_of_pos_right hlt hn
#print axioms ComparativeStaticsAndSensitivity.levyTake_grantEach_mono_tau

/-- **Recognition statics:** recognised value rises strictly in the recognition weight at positive
face value, and in face value at a positive weight; effective patience rises strictly in `psi`. -/
theorem recognised_mono (psi1 psi2 V1 V2 beta : ℝ)
    (hV : 0 < V1) (hpsi : 0 < psi1) (hbeta : 0 < beta)
    (hltpsi : psi1 < psi2) (hltV : V1 < V2) :
    recognisedValue psi1 V1 < recognisedValue psi2 V1 ∧
      recognisedValue psi1 V1 < recognisedValue psi1 V2 ∧
      effectivePatience psi1 beta < effectivePatience psi2 beta := by
  unfold recognisedValue effectivePatience
  exact ⟨mul_lt_mul_of_pos_right hltpsi hV,
    mul_lt_mul_of_pos_left hltV hpsi,
    mul_lt_mul_of_pos_right hltpsi hbeta⟩
#print axioms ComparativeStaticsAndSensitivity.recognised_mono

/-- **Recognition threshold:** recognised value meets a target claim `c` exactly when `psi ≥ c / V`.
Below the threshold the claim is recognised short; the flip is at `psi = c / V`, with no slack
term. -/
theorem recognised_threshold (psi V c : ℝ) (hV : 0 < V) :
    (c ≤ recognisedValue psi V) ↔ (c / V ≤ psi) := by
  unfold recognisedValue
  rw [div_le_iff₀ hV]
  constructor
  · intro h
    linarith [h]
  · intro h
    linarith [h]
#print axioms ComparativeStaticsAndSensitivity.recognised_threshold

/-- **NEGATIVE: the levy static has no regime-free sign.** At two holders, raising `tau` from `0` to
`1 / 2` moves a zero share up to `1 / 4` and a full share down to `3 / 4`. -/
theorem levy_sign_ambiguous_NEGATIVE :
    postLevyShare 2 0 0 < postLevyShare 2 (1 / 2) 0 ∧
      postLevyShare 2 (1 / 2) 1 < postLevyShare 2 0 1 ∧
      postLevyShare 2 (1 / 2) 0 = 1 / 4 ∧
      postLevyShare 2 (1 / 2) 1 = 3 / 4 := by
  unfold postLevyShare
  norm_num
#print axioms ComparativeStaticsAndSensitivity.levy_sign_ambiguous_NEGATIVE

/-- **NEGATIVE: sensitivity in `theta` is unbounded near zero.** For every bound `M` there is a
compute weight `theta ∈ (0, 1)` at which required expenditure (at `gammaC = Y = 1`) exceeds `M`. -/
theorem required_expenditure_unbounded_NEGATIVE (M : ℝ) :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧
      M < requiredExpenditure theta 1 1 := by
  refine ⟨1 / (|M| + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    have h : (0 : ℝ) ≤ |M| := abs_nonneg M
    linarith
  · unfold requiredExpenditure
    rw [one_mul, one_div_div]
    have h : M ≤ |M| := le_abs_self M
    linarith
#print axioms ComparativeStaticsAndSensitivity.required_expenditure_unbounded_NEGATIVE

/-- **NEGATIVE: the compute-share price response flips sign with curvature.** At `theta = 1 / 2`, a
price rise from `1` to `2` lowers the share when `sigma = 1 / 2` and raises it when `sigma = 2`
(Stage 1178 `compute_share_price_response` at those numbers). -/
theorem share_response_sign_flip_NEGATIVE :
    CRRAComputeHouseholds.share (1 / 2) (1 / 2) 2 <
        CRRAComputeHouseholds.share (1 / 2) (1 / 2) 1 ∧
      CRRAComputeHouseholds.share 2 (1 / 2) 1 <
        CRRAComputeHouseholds.share 2 (1 / 2) 2 := by
  constructor
  · exact (computeShare_price_sign (1 / 2) (1 / 2) 1 2
      (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num)).1 (by norm_num)
  · exact (computeShare_price_sign 2 (1 / 2) 1 2
      (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num)).2.1 (by norm_num)
#print axioms ComparativeStaticsAndSensitivity.share_response_sign_flip_NEGATIVE

/-- **Headline package: the signed statics joined at one parameter tuple.** At any tuple in the
standing ranges: capital falls in depreciation and rises in patience; derived compute demand
falls in price; required expenditure falls in `theta` and rises in `gammaC`. -/
theorem headline_statics (par : Params)
    (halpha : 0 < par.alpha) (halpha1 : par.alpha < 1)
    (hA : 0 < par.prodA) (hbeta : 0 < par.beta) (hbeta1 : par.beta < 1)
    (hdelta : 0 ≤ par.delta) (hdelta1 : par.delta < 1)
    (hgammaC : 0 < par.gammaC) (hgammaC1 : par.gammaC < 1)
    (htheta : 0 < par.theta) (htheta1 : par.theta < 1)
    (hsigma : 0 < par.sigma) (hprice : 0 < par.price)
    (hY : 0 < par.outputY) (hgammaI : 0 < par.gammaI)
    (hlam : par.lam < 1) (hn : 1 < par.holders)
    (hpsi : 0 < par.psi) :
    stationaryCapital par.alpha par.prodA par.beta (par.delta + 1 / 10) <
        stationaryCapital par.alpha par.prodA par.beta par.delta ∧
      stationaryCapital par.alpha par.prodA par.beta par.delta <
        stationaryCapital par.alpha par.prodA ((par.beta + 1) / 2) par.delta ∧
      FirmOptimalComputeDemand.Cstar par.prodA par.alpha par.gammaC 1 1
          (2 * par.price) <
        FirmOptimalComputeDemand.Cstar par.prodA par.alpha par.gammaC 1 1
          par.price ∧
      requiredExpenditure ((par.theta + 1) / 2) par.gammaC par.outputY <
        requiredExpenditure par.theta par.gammaC par.outputY ∧
      requiredExpenditure par.theta par.gammaC par.outputY <
        requiredExpenditure par.theta (par.gammaC + 1 / 10) par.outputY ∧
      floorShare par.holders par.gammaI par.lam <
        floorShare par.holders (par.gammaI + 1 / 10) par.lam ∧
      floorShare par.holders par.gammaI ((par.lam + 1) / 2) <
        floorShare par.holders par.gammaI par.lam ∧
      postLevyShare par.holders 0 0 <
        postLevyShare par.holders (1 / 2) 0 ∧
      postLevyShare par.holders (1 / 2) 1 <
        postLevyShare par.holders 0 1 ∧
      recognisedValue par.psi par.outputY <
        recognisedValue (par.psi + 1 / 10) par.outputY ∧
      savingShareOf par.sigma par.beta 1 <
        savingShareOf par.sigma ((par.beta + 1) / 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stationaryCapital_anti_delta par.alpha par.prodA par.beta
      par.delta (par.delta + 1 / 10) halpha halpha1 hA hbeta hbeta1
      hdelta (by linarith)
  · exact stationaryCapital_mono_beta par.alpha par.prodA par.beta
      ((par.beta + 1) / 2) par.delta halpha halpha1 hA hbeta
      (by linarith) hdelta (by linarith)
  · exact cstar_anti_price par.prodA par.alpha par.gammaC 1 1
      par.price (2 * par.price) hA one_pos one_pos hgammaC hgammaC1
      hprice (by linarith) (by linarith)
  · exact requiredExpenditure_anti_theta par.theta ((par.theta + 1) / 2)
      par.gammaC par.outputY htheta (by linarith) hgammaC hY
  · exact requiredExpenditure_mono_gammaC par.theta par.gammaC
      (par.gammaC + 1 / 10) par.outputY htheta hY (by linarith)
  · exact floorShare_mono_gammaI par.holders par.gammaI
      (par.gammaI + 1 / 10) par.lam (by linarith) hlam hgammaI.le (by linarith)
  · exact floorShare_anti_lam par.holders par.gammaI par.lam
      ((par.lam + 1) / 2) (by linarith) hgammaI (by linarith)
  · exact postLevyShare_mono_tau_below par.holders 0 (1 / 2) 0
      (by linarith) (by norm_num)
      (div_pos one_pos (by linarith))
  · exact postLevyShare_anti_tau_above par.holders 0 (1 / 2) 1
      (by linarith) (by norm_num)
      (by rw [div_lt_one (by linarith)]; exact hn)
  · exact (recognised_mono par.psi (par.psi + 1 / 10) par.outputY
      (par.outputY + 1) par.beta hY hpsi hbeta (by linarith)
      (by linarith)).1
  · exact savingShare_mono_beta par.sigma par.beta ((par.beta + 1) / 2) 1
      hsigma hbeta one_pos (by linarith)
#print axioms ComparativeStaticsAndSensitivity.headline_statics

/-- The witness parameter tuple: `alpha = gammaC = theta = beta = lam = 1 / 2`, `prodA = holders =
sigma = 2`, `delta = tau = 1 / 4`, `price = 1`, `outputY = 4`, `gammaI = 1`, `psi = 3 / 4`. Note
`theta = gammaC`, so required expenditure sits exactly at the closure threshold. -/
def witnessParams : Params where
  alpha := 1 / 2
  prodA := 2
  beta := 1 / 2
  delta := 1 / 4
  gammaC := 1 / 2
  theta := 1 / 2
  sigma := 2
  price := 1
  outputY := 4
  gammaI := 1
  lam := 1 / 2
  tau := 1 / 4
  holders := 2
  psi := 3 / 4
#print axioms ComparativeStaticsAndSensitivity.witnessParams

/-- **Non-vacuity witness at explicit numbers.** Every headline hypothesis holds at `witnessParams`
(so `headline_statics` applies there), and the quantities evaluate: stationary capital `16 /
25`, stationary consumption `36 / 25`, derived compute demand `1`. -/
theorem witness_1358 :
    stationaryCapital (1 / 2) 2 (1 / 2) (1 / 4) = 16 / 25 ∧
      stationaryConsumption (1 / 2) 2 (1 / 2) (1 / 4) = 36 / 25 ∧
      FirmOptimalComputeDemand.Cstar 2 (1 / 2) (1 / 2) 1 1 1 = 1 ∧
      computeSpend (1 / 2) 4 = 2 ∧
      requiredExpenditure (1 / 2) (1 / 2) 4 = 4 ∧
      floorShare 2 1 (1 / 2) = 1 / 8 ∧
      postLevyShare 2 (1 / 4) 0 = 1 / 8 ∧
      postLevyShare 2 (1 / 4) 1 = 7 / 8 ∧
      levyTake (1 / 4) 4 = 1 ∧
      grantEach 2 (1 / 4) 4 = 1 / 2 ∧
      recognisedValue (3 / 4) 4 = 3 ∧
      (stationaryCapital witnessParams.alpha witnessParams.prodA
          witnessParams.beta (witnessParams.delta + 1 / 10) <
        stationaryCapital witnessParams.alpha witnessParams.prodA
          witnessParams.beta witnessParams.delta) := by
  have hk : stationaryCapital (1 / 2) 2 (1 / 2) (1 / 4) = 16 / 25 := by
    unfold stationaryCapital DepreciationGolden.kstar_d
    rw [show ((1 : ℝ) / 2 * 2 * (1 / 2)) / (1 - (1 / 2) * (1 - 1 / 4)) =
          4 / 5 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hsqrt : ((16 : ℝ) / 25) ^ ((1 : ℝ) / 2) = 4 / 5 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 * 4 by norm_num,
          Real.sqrt_mul_self (by norm_num)],
      show Real.sqrt (25 : ℝ) = 5 by
        rw [show (25 : ℝ) = 5 * 5 by norm_num,
          Real.sqrt_mul_self (by norm_num)]]
  refine ⟨hk, ?_, ?_, by norm_num [computeSpend],
    by norm_num [requiredExpenditure], by norm_num [floorShare],
    by norm_num [postLevyShare], by norm_num [postLevyShare],
    by norm_num [levyTake], by norm_num [grantEach],
    by norm_num [recognisedValue], ?_⟩
  · unfold stationaryConsumption
    rw [hk, hsqrt]
    norm_num
  · unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
    rw [show (1 : ℝ) / 2 * (2 * (1 : ℝ) ^ ((1 : ℝ) / 2) *
          (1 : ℝ) ^ (1 - 1 / 2 - 1 / 2)) / 1 = 1 by
        norm_num [Real.one_rpow], Real.one_rpow]
  · exact (headline_statics witnessParams
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])
      (by norm_num [witnessParams]) (by norm_num [witnessParams])).1
#print axioms ComparativeStaticsAndSensitivity.witness_1358

end ComparativeStaticsAndSensitivity
