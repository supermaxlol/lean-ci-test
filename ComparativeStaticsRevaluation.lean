/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ObservableMap
import CollateralConstraint

/-!
# Comparative statics: revaluation (Stage 1312)

Milestone 10 states the restricted model's predictions in
checkable form: sign, region, and observable. This stage takes
the Stage 1295 collateral bound and varies pledgeable land
value: a revaluation, `land` up, pledgeability share `χ`, own
funds and amount sought held fixed.

One precision first, stated plainly. The borrowing *bound*
`χ * land` rises with land value whenever `χ > 0`, binding or
not (`capacity_strict`). What responds only when pledgeability
binds is investment — and with it borrowing actually taken.
"Revaluation raises borrowing capacity" is therefore true of
the bound and false, in the non-binding region, of investment.
The prediction below is about investment and the Stage 1309
investment-rate observable, not about the bound alone.

**Results.**

* `investment_mono_revaluation`: investment weakly rises with
  land value at a non-negative share (Stage 1295
  `investment_r1_mono_land`, cited).
* `binding_response`: with both land values on the binding
  region, the response is exactly `χ * (land' - land)`,
  strictly positive at `χ > 0` and a genuine revaluation.
* `crossing_response`: binding before, covered after — the
  response is exactly the shortfall `sought - (own + χ * land)`,
  strictly positive.
* `nonbinding_zero_response`: if own funds plus the bound
  already cover the amount sought before the revaluation, the
  response is exactly zero. The flat leg is proved, not
  approximated.
* `observable_rate_response`: the same dichotomy at the
  Stage 1309 observable level, output held fixed.
* `revaluation_prediction`: sign, regions and observable
  bundled, the form Stages 1314/1315 consume.
* `null_consistent_with_nonbinding`: there are parameters —
  positive share, positive amount sought, investment equal
  to the full amount sought before and after — at
  which a revaluation produces an exact zero investment
  response, because pledgeability does not bind. This is the
  formal content of "a null response is consistent with
  non-binding pledgeability": a satisfiability statement
  inside the model. It is not a proof about Dhaka, or about
  any named economy. Whether any observed null sits in this
  region is empirical and stays outside "proved".

**NEGATIVE.** `null_not_confirmation`: the same exact zero
response is produced by at least three other configurations —
R0, where there is no debt market and land value does not
enter investment at all; R1 with zero amount sought, where
there is nothing to finance; and R1 with `χ = 0`, where land
is not pledgeable and the constraint binds before and after
with investment stuck at own funds. A null response does not
select among non-binding pledgeability, no debt market, no
investment demand, and no pledgeability. Rival explanations
the model also allows — a rate rise offsetting the bound, a
fall in the amount sought, verification failure in R0 — are
outside this stage's held-fixed list and are named here, not
modelled. This feeds Stage 1313.

**Built on.** Stage 1295 `CollateralConstraint`
(`borrowingBoundAt`, `investmentR1At`, `investmentR0At`,
`investment_r1_mono_land`,
`investment_r1_eq_sought_of_bound`), Stage 1309
`ObservableMap` (`ModelQuantities`, `observableMap`).

**Status: PARTIAL.** The dichotomy is proved as stated, for
one operator at one date, share, own funds, amount sought and
output held fixed. Aggregation across operators with
different binding status, endogenous land values, and any
response of the amount sought or the rate to the revaluation
itself are not modelled; the parameter region is Stage 1314,
separating data Stage 1313.

**Not claimed.** That any observed revaluation episode sat in
either region, that a null response confirms non-binding
pledgeability, or any number about a real economy. Consistent
is not confirmed.
-/

namespace ComparativeStaticsRevaluation

/-- Investment response to a revaluation from `land` to
`land'`, share, own funds and amount sought held fixed. -/
noncomputable def response (own χ land land' sought : ℝ) : ℝ :=
  CollateralConstraint.investmentR1At own χ land' sought
    - CollateralConstraint.investmentR1At own χ land sought

/-- **The bound always rises.** At a positive pledgeability
share, a genuine revaluation strictly raises the borrowing
bound, binding or not. Capacity in this sense is not the
prediction; investment is. -/
theorem capacity_strict {land land' : ℝ} (hland : land < land')
    (χ : ℝ) (hχ : 0 < χ) :
    CollateralConstraint.borrowingBoundAt χ land
      < CollateralConstraint.borrowingBoundAt χ land' := by
  unfold CollateralConstraint.borrowingBoundAt
  exact mul_lt_mul_of_pos_left hland hχ

/-- **The signed prediction, weak form.** At a non-negative
share, investment weakly rises with land value (Stage 1295,
cited). -/
theorem investment_mono_revaluation {land land' : ℝ}
    (hland : land ≤ land') (own χ sought : ℝ) (hχ : 0 ≤ χ) :
    CollateralConstraint.investmentR1At own χ land sought
      ≤ CollateralConstraint.investmentR1At own χ land' sought :=
  CollateralConstraint.investment_r1_mono_land hland own χ
    sought hχ

/-- Binding-region formula, restated for the response legs:
where own funds plus the bound do not cover the amount
sought, investment is exactly own funds plus the bound. -/
theorem binding_formula (own χ land sought : ℝ)
    (hbind : own + χ * land ≤ sought)
    (hpos : 0 ≤ own + χ * land) :
    CollateralConstraint.investmentR1At own χ land sought
      = own + χ * land := by
  unfold CollateralConstraint.investmentR1At
    CollateralConstraint.borrowingBoundAt
  rw [min_eq_right hbind, max_eq_right hpos]

/-- **Binding response, exact.** With both land values on the
binding region, the response is `χ * (land' - land)`: every
unit of revaluation is `χ` units of investment. Strictly
positive at a positive share and a genuine revaluation. -/
theorem binding_response (own χ land land' sought : ℝ)
    (hbind : own + χ * land' ≤ sought)
    (hpos : 0 ≤ own + χ * land)
    (hχ : 0 < χ) (hland : land < land') :
    response own χ land land' sought = χ * (land' - land) ∧
    0 < response own χ land land' sought := by
  have hmono : χ * land ≤ χ * land' :=
    mul_le_mul_of_nonneg_left hland.le hχ.le
  have hbind₁ : own + χ * land ≤ sought := by linarith
  have hpos₂ : 0 ≤ own + χ * land' := by linarith
  unfold response
  rw [binding_formula own χ land' sought hbind hpos₂,
    binding_formula own χ land sought hbind₁ hpos]
  constructor
  · ring
  · have : 0 < χ * (land' - land) :=
      mul_pos hχ (sub_pos.mpr hland)
    linarith

/-- **Crossing response, exact.** Binding before the
revaluation, covered after it: investment rises to the amount
sought and the response is exactly the pre-revaluation
shortfall, strictly positive. -/
theorem crossing_response (own χ land land' sought : ℝ)
    (hbind : own + χ * land < sought)
    (hpos : 0 ≤ own + χ * land)
    (hcover : sought ≤ own + χ * land') :
    response own χ land land' sought
        = sought - (own + χ * land) ∧
    0 < response own χ land land' sought := by
  have hsought : 0 ≤ sought := by linarith
  unfold response
  rw [CollateralConstraint.investment_r1_eq_sought_of_bound
      own χ land' sought hsought hcover,
    binding_formula own χ land sought hbind.le hpos]
  constructor
  · ring
  · linarith

/-- **Non-binding response is exactly zero.** If own funds
plus the bound already cover the amount sought before the
revaluation, investment is the amount sought before and
after: the flat leg, proved not approximated. The bound
itself still rises (`capacity_strict`); nothing is taken
against the increase. -/
theorem nonbinding_zero_response (own χ land land' sought : ℝ)
    (hsought : 0 ≤ sought)
    (hcover : sought ≤ own + χ * land)
    (hχ : 0 ≤ χ) (hland : land ≤ land') :
    response own χ land land' sought = 0 := by
  have hcover' : sought ≤ own + χ * land' := by
    have : χ * land ≤ χ * land' :=
      mul_le_mul_of_nonneg_left hland hχ
    linarith
  unfold response
  rw [CollateralConstraint.investment_r1_eq_sought_of_bound
      own χ land' sought hsought hcover',
    CollateralConstraint.investment_r1_eq_sought_of_bound
      own χ land sought hsought hcover,
    sub_self]

/-- Model quantities for the observable leg: compute
investment is the operator's R1 investment at land value
`land`, goods investment zero, output supplied and held
fixed, one holder with the whole ownership share, no default
mass. -/
noncomputable def quantitiesAtLand (own χ land sought output : ℝ) :
    ObservableMap.ModelQuantities (Fin 1) where
  chi := χ
  landValue := land
  debt := 1
  invG := 0
  invC := CollateralConstraint.investmentR1At own χ land sought
  output := output
  shares := ![1]
  defaultMass := 0
  stateMass := 1

/-- **The dichotomy at the observable level.** The Stage 1309
investment-rate observable, output held fixed and positive:
strictly rises with a revaluation on the binding region,
exactly flat in the non-binding region. -/
theorem observable_rate_response (own χ sought output : ℝ)
    (houtput : 0 < output) :
    (∀ land land' : ℝ, own + χ * land' ≤ sought →
      0 ≤ own + χ * land → 0 < χ → land < land' →
      (ObservableMap.observableMap
          (quantitiesAtLand own χ land sought output))
          .investmentRate
        < (ObservableMap.observableMap
            (quantitiesAtLand own χ land' sought output))
            .investmentRate) ∧
    (∀ land land' : ℝ, 0 ≤ sought →
      sought ≤ own + χ * land → 0 ≤ χ → land ≤ land' →
      (ObservableMap.observableMap
          (quantitiesAtLand own χ land' sought output))
          .investmentRate
        = (ObservableMap.observableMap
            (quantitiesAtLand own χ land sought output))
            .investmentRate) := by
  constructor
  · intro land land' hbind hpos hχ hland
    have hresp := (binding_response own χ land land' sought
      hbind hpos hχ hland).2
    show (0 + CollateralConstraint.investmentR1At own χ land
          sought) / output
        < (0 + CollateralConstraint.investmentR1At own χ land'
            sought) / output
    apply (div_lt_div_iff_of_pos_right houtput).mpr
    unfold response at hresp
    linarith
  · intro land land' hsought hcover hχ hland
    have hresp := nonbinding_zero_response own χ land land'
      sought hsought hcover hχ hland
    show (0 + CollateralConstraint.investmentR1At own χ land'
          sought) / output
        = (0 + CollateralConstraint.investmentR1At own χ land
            sought) / output
    unfold response at hresp
    rw [sub_eq_zero] at hresp
    rw [hresp]

/-- **The prediction, bundled.** Sign (weakly rising in land
value), region (strict with exact slope `χ` on the binding
region, exact shortfall crossing it, exactly flat
non-binding), and observable (investment rate, output fixed)
in one statement. -/
theorem revaluation_prediction (own χ sought output : ℝ)
    (hχ : 0 < χ) (houtput : 0 < output) :
    (∀ land land' : ℝ, land ≤ land' →
      CollateralConstraint.investmentR1At own χ land sought
        ≤ CollateralConstraint.investmentR1At own χ land'
          sought) ∧
    (∀ land land' : ℝ, own + χ * land' ≤ sought →
      0 ≤ own + χ * land → land < land' →
      response own χ land land' sought
        = χ * (land' - land)) ∧
    (∀ land land' : ℝ, 0 ≤ sought →
      sought ≤ own + χ * land → land ≤ land' →
      response own χ land land' sought = 0) ∧
    (∀ land land' : ℝ, own + χ * land' ≤ sought →
      0 ≤ own + χ * land → land < land' →
      (ObservableMap.observableMap
          (quantitiesAtLand own χ land sought output))
          .investmentRate
        < (ObservableMap.observableMap
            (quantitiesAtLand own χ land' sought output))
            .investmentRate) := by
  refine ⟨fun land land' hland =>
      investment_mono_revaluation hland own χ sought hχ.le,
    fun land land' hbind hpos hland =>
      (binding_response own χ land land' sought hbind hpos hχ
        hland).1,
    fun land land' hsought hcover hland =>
      nonbinding_zero_response own χ land land' sought hsought
        hcover hχ.le hland,
    fun land land' hbind hpos hland =>
      (observable_rate_response own χ sought output
        houtput).1 land land' hbind hpos hχ hland⟩

/-- **A null is consistent with non-binding pledgeability.**
There are parameters with a positive share, a positive amount
sought and investment equal to the full amount sought at which
a genuine revaluation — land value doubling — produces an
exact zero investment response, because the bound already
covered the amount sought. Satisfiability inside the model;
not a statement about any named economy, and by
`null_not_confirmation` not evidence for this configuration
over its rivals. -/
theorem null_consistent_with_nonbinding :
    ∃ own χ land land' sought : ℝ,
      0 < χ ∧ 0 < sought ∧ land < land' ∧
      sought ≤ own + χ * land ∧
      0 < CollateralConstraint.investmentR1At own χ land
        sought ∧
      CollateralConstraint.investmentR1At own χ land sought
        = sought ∧
      response own χ land land' sought = 0 := by
  refine ⟨1 / 4, 1 / 2, 1, 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    norm_num [response, CollateralConstraint.investmentR1At,
      CollateralConstraint.borrowingBoundAt]

/-- **NEGATIVE: a null does not confirm.** Exact zero
response at a genuine revaluation, four ways. (1) R1
non-binding: own `0`, share `1/2`, sought `1/2`, land `2` to
`4` — investment `1/2` throughout, the bound rising `1` to
`2` unused. (2) R0: no debt market, subscribed `1/2`, sought
`1/2` — investment `1/2`, and land value does not enter the
R0 formula at all, so no revaluation moves it. (3) R1 with
zero amount sought: land `1/2` to `1`, investment `0`
throughout — nothing to finance. (4) R1 with `χ = 0`: land
`1` to `2`, sought `1`, own `0` — the constraint binds
before and after (`0 < 1`) and investment stays `0`; land
that is not pledgeable does not fund investment however it
is revalued. The null does not select among these. -/
theorem null_not_confirmation :
    response 0 (1 / 2) 2 4 (1 / 2) = 0 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 (1 / 2)
      = 1 / 2 ∧
    CollateralConstraint.borrowingBoundAt (1 / 2) 2
      < CollateralConstraint.borrowingBoundAt (1 / 2) 4 ∧
    CollateralConstraint.investmentR0At 0 (1 / 2) (1 / 2)
      = 1 / 2 ∧
    response 0 (1 / 2) (1 / 2) 1 0 = 0 ∧
    response 0 0 1 2 1 = 0 ∧
    (0 : ℝ) + 0 * 2 < 1 ∧
    CollateralConstraint.investmentR1At 0 0 2 1 = 0 := by
  norm_num [response, CollateralConstraint.investmentR1At,
    CollateralConstraint.investmentR0At,
    CollateralConstraint.borrowingBoundAt]

/-- **Non-vacuity witness, all numbers computed.** Stage 1295
numbers: share `χ = 1/2`, own funds `0`, sought `1/2`.
Binding point: land `1/2` to `1` — bound `1/4` to `1/2`,
investment `1/4` to `1/2`, response `1/4 = χ * (1 - 1/2)`.
Crossing point: land `1/2` to `2` — response `1/4`, the
shortfall `1/2 - 1/4`. Non-binding point: land `2` to `4` —
investment `1/2` throughout, response exactly `0`, bound
rising `1` to `2`. Observable: investment rate at output `2`
rises `1/8` to `1/4` across the binding revaluation and is
flat at `1/4` across the non-binding one. Every hypothesis
of the headline theorems holds at these numbers. -/
theorem revaluation_witness :
    CollateralConstraint.investmentR1At 0 (1 / 2) (1 / 2)
        (1 / 2) = 1 / 4 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 1 (1 / 2)
      = 1 / 2 ∧
    response 0 (1 / 2) (1 / 2) 1 (1 / 2) = 1 / 4 ∧
    response 0 (1 / 2) (1 / 2) 2 (1 / 2) = 1 / 4 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 2 (1 / 2)
      = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 2) 4 (1 / 2)
      = 1 / 2 ∧
    response 0 (1 / 2) 2 4 (1 / 2) = 0 ∧
    CollateralConstraint.borrowingBoundAt (1 / 2) 2 = 1 ∧
    CollateralConstraint.borrowingBoundAt (1 / 2) 4 = 2 ∧
    (ObservableMap.observableMap
        (quantitiesAtLand 0 (1 / 2) (1 / 2) (1 / 2) 2))
        .investmentRate = 1 / 8 ∧
    (ObservableMap.observableMap
        (quantitiesAtLand 0 (1 / 2) 1 (1 / 2) 2))
        .investmentRate = 1 / 4 ∧
    (ObservableMap.observableMap
        (quantitiesAtLand 0 (1 / 2) 4 (1 / 2) 2))
        .investmentRate = 1 / 4 := by
  norm_num [response, quantitiesAtLand,
    ObservableMap.observableMap,
    CollateralConstraint.investmentR1At,
    CollateralConstraint.borrowingBoundAt]

end ComparativeStaticsRevaluation

#print axioms ComparativeStaticsRevaluation.response
#print axioms ComparativeStaticsRevaluation.capacity_strict
#print axioms ComparativeStaticsRevaluation.investment_mono_revaluation
#print axioms ComparativeStaticsRevaluation.binding_formula
#print axioms ComparativeStaticsRevaluation.binding_response
#print axioms ComparativeStaticsRevaluation.crossing_response
#print axioms ComparativeStaticsRevaluation.nonbinding_zero_response
#print axioms ComparativeStaticsRevaluation.quantitiesAtLand
#print axioms ComparativeStaticsRevaluation.observable_rate_response
#print axioms ComparativeStaticsRevaluation.revaluation_prediction
#print axioms ComparativeStaticsRevaluation.null_consistent_with_nonbinding
#print axioms ComparativeStaticsRevaluation.null_not_confirmation
#print axioms ComparativeStaticsRevaluation.revaluation_witness
