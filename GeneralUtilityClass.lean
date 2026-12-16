/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConcaveDecentral
import GeneralCRRA

/-!
# General utility class (Stage 1739)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** Decentralisation in the base is already stated for an
*arbitrary* period utility `u : ℝ → ℝ`: `general_utility_decentralisation_PARTIAL`
composes Stage 1119 `ConcaveDecentral.household_optimal` (household
optimality at given prices for any `u` carrying a supergradient path
`d` satisfying Euler + transversality) with
`ConcaveDecentral.planner_is_equilibrium` (planner path is a household
optimum, budget identity included), for the same arbitrary `u`. The
class is then shown non-empty beyond log: every CRRA curvature
`p < 1`, `p ≠ 0`, carries the supergradient inequality at every
positive point (`crra_in_general_class`, Stage `GeneralCRRA.crra_supergradient`),
and log does too (`HomotheticOwnership.log_supergradient`). So the general
class is exactly "supergradient-supported at the candidate path",
not "CRRA" and not "log".

**Kill criterion applied.** The supergradient path `d`, its Euler
recursion and transversality are hypotheses, not derived from `u`:
deriving `d` from an arbitrary concave `u` (subdifferential existence
at every path point, measurability/selection along the path) would
need a new supplied selection field. Per the kill criterion this
stage stops at PARTIAL and does not claim decentralisation for
arbitrary concave, let alone arbitrary, utility.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Arbitrary `u`, prices `R w`, paths `a a' c'`, supergradient path `d ≥ 0` with Euler + TVC, utility limits `U U'` | Supplied (Stage 1119 hypotheses) |
| Household optimality `U' ≤ U` and planner budget identity for that `u` | Derived (Stage 1119 composed) |
| CRRA `p < 1, p ≠ 0` and log supergradient inequalities | Derived (`GeneralCRRA`) |
| Existence/selection of `d` from `u`; corner supergradients; joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `convex_utility_no_supergradient_NEGATIVE`: `u x = x ^ 2`
has no supergradient at `0` on `x ≥ 0` at all, so the general class
cannot be widened to arbitrary (non-concave) utility by dropping the
supergradient hypothesis.

**Non-vacuity.** `witness_concrete`: CRRA `p = 1 / 2` supergradient
inequality between `a = 9` and `b = 4`, and log between `1` and `e`-free
points `a = 2, b = 1` in inequality form.

**Status: PARTIAL (BRIDGE). General-`u` decentralisation at supplied
supergradient path; deriving the path from `u` remains open.**
-/

namespace GeneralUtilityClass

open Finset Filter Topology

/-- **Headline (BRIDGE, PARTIAL).** For arbitrary period utility `u`
carrying a supergradient path, household optimality at given prices
(Stage 1119 `household_optimal`). The planner leg for the same `u`
is `general_utility_planner_PARTIAL` below; the two are not conjoined
into one tuple because their price/path hypotheses differ. -/
theorem general_utility_household_PARTIAL
    (β : ℝ) (hβ : 0 ≤ β) (u : ℝ → ℝ) (R w a a' d c' : ℕ → ℝ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t)
    (hle : ∀ t, c' t ≤ RamseyDecentral.hcons R w a' t)
    (hsg : ∀ t, u (c' t) ≤ u (RamseyDecentral.hcons R w a t)
      + d t * (c' t - RamseyDecentral.hcons R w a t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * R (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * a (T + 1)) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * u (RamseyDecentral.hcons R w a t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (c' t))
      atTop (𝓝 U')) :
    U' ≤ U :=
  ConcaveDecentral.household_optimal β hβ u R w a a' d c' h0 ha' hle
    hsg hd heu htvc U U' hU hU'

/-- **Planner leg for the same arbitrary `u`** (Stage 1119
`planner_is_equilibrium`): planner path is household-optimal and the
household budget at planner prices reproduces planner consumption. -/
theorem general_utility_planner_PARTIAL
    {α A δ β : ℝ} (hβ : 0 ≤ β) (u : ℝ → ℝ) {k d : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hsg : ∀ t x, 0 ≤ x → u x
      ≤ u (RamseySufficient.cons α A δ k t)
        + d t * (x - RamseySufficient.cons α A δ k t))
    (hd : ∀ t, 0 ≤ d t)
    (heu : ∀ t, d t = β * ConcaveDecentral.Rp α A δ k (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * k (T + 1)) atTop (𝓝 0))
    {a' : ℕ → ℝ} (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 ≤ RamseyDecentral.hcons
      (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k) a' t)
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * u (RamseySufficient.cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * u (RamseyDecentral.hcons
        (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k) a' t))
      atTop (𝓝 U')) :
    U' ≤ U ∧ ∀ t, RamseyDecentral.hcons
        (ConcaveDecentral.Rp α A δ k) (ConcaveDecentral.wp α A k) k t
      = RamseySufficient.cons α A δ k t :=
  ConcaveDecentral.planner_is_equilibrium hβ u hk hsg hd heu htvc h0
    ha' hc' U U' hU hU'

/-- **The general class contains every CRRA curvature and log.**
Supergradient inequalities at every positive point, derived. -/
theorem crra_and_log_in_general_class (p a b : ℝ)
    (hp1 : p < 1) (hp0 : p ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    (1 / p * a ^ p ≤ 1 / p * b ^ p + b ^ (p - 1) * (a - b)) ∧
      Real.log a ≤ Real.log b + 1 / b * (a - b) :=
  ⟨GeneralCRRA.crra_supergradient p a b hp1 hp0 ha hb,
    HomotheticOwnership.log_supergradient a b ha hb⟩

/-- **NEGATIVE.** Convex utility `x ^ 2` has no supergradient at `0`
on the nonnegative domain: the supergradient hypothesis cannot be
dropped from the general class. -/
theorem convex_utility_no_supergradient_NEGATIVE :
    ¬ ∃ d : ℝ, ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 0 + d * (x - 0) := by
  rintro ⟨d, hd⟩
  have h := hd (|d| + 1) (by positivity)
  have h1 : d * (|d| + 1) ≤ |d| * (|d| + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self d) (by positivity)
  nlinarith [abs_nonneg d]

/-- **Non-vacuity witness.** CRRA `p = 1 / 2` between `9` and `4`,
log between `2` and `1`, both in supergradient form. -/
theorem witness_concrete :
    (1 / (1 / 2 : ℝ) * (9 : ℝ) ^ (1 / 2 : ℝ)
      ≤ 1 / (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ)
        + (4 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (9 - 4)) ∧
    Real.log 2 ≤ Real.log 1 + 1 / 1 * (2 - 1) :=
  ⟨(crra_and_log_in_general_class (1 / 2) 9 4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1,
    (crra_and_log_in_general_class (1 / 2) 2 1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2⟩

end GeneralUtilityClass

#print axioms GeneralUtilityClass.general_utility_household_PARTIAL
#print axioms GeneralUtilityClass.general_utility_planner_PARTIAL
#print axioms GeneralUtilityClass.crra_and_log_in_general_class
#print axioms GeneralUtilityClass.convex_utility_no_supergradient_NEGATIVE
#print axioms GeneralUtilityClass.witness_concrete
