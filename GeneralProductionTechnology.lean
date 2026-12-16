/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FactorPrices
import ComputeAugmentedProduction

/-!
# General production technology (Stage 1367)

Milestone 11 opens the move from one productive technology to a
general theory of production. The landed programme works with
Cobb--Douglas forms: two factors in Stage 1005 (`FactorPrices`,
output `A * K ^ α * L ^ (1 - α)`, marginal products, Euler
exhaustion, homogeneity of the factor prices) and three factors
with compute in Stage 1167 (`ComputeAugmentedProduction`, factor
shares equal to the exponents, recovery of the two-factor form at
`γ = 0`, essentiality of compute when `γ > 0`). Those results are
exact, but they are properties of one functional form. This stage
states the technology axioms that the Cobb--Douglas form is an
instance of, derives what the axioms alone imply, and marks
precisely which Cobb--Douglas conclusions do not follow from the
axioms.

A `Technology I` over a finite input set `I` is an output map
with: no output from no input (`output_zero`), nonnegative
output at nonnegative inputs (`output_nonneg`), monotonicity in
inputs (`monotone`, free disposal), concavity (`concave`), and
homogeneity of a stated `degree` (`homogeneous`,
`output (c • x) = c ^ degree * output x` for `c > 0`, written
pointwise). Essentiality of an input is a separate predicate
(`Essential`), not an axiom: the boundary theorem below shows
the axioms do not decide it. Feasibility of an input bundle for
an output target is `Feasible`.

**Results.**

* `output_combo_ge_min`: concavity implies quasiconcavity --
  a convex combination of input bundles produces at least the
  smaller of the two outputs.
* `feasible_combo_and_disposal`: the input requirement set
  `{x | Feasible T q x}` is convex, and feasibility is preserved
  under free disposal (more input never hurts).
* `ray_returns_bounds`: concavity with `output 0 = 0` bounds
  returns along every ray: scaling inputs down by `c ≤ 1` loses
  at most the proportion `c` of output, and scaling up by
  `c ≥ 1` gains at most the proportion `c`. Average product
  along a ray is nonincreasing. This is derived from concavity
  alone, with no homogeneity assumed.
* `degree_le_one_of_pos_output`: a concave technology that
  produces a positive output somewhere has `degree ≤ 1`.
  Increasing returns to scale are excluded by concavity, not
  assumed away separately.
* `euler_general`: given a marginal-product schedule `m` whose
  ray derivative at `x` is `∑ i, m i * x i` (the chain-rule
  regularity, supplied as a hypothesis), homogeneity of degree
  `r` gives the general Euler identity
  `∑ i, m i * x i = r * output x`. The proof differentiates
  `c ↦ c ^ r * output x` at `c = 1` and uses uniqueness of the
  derivative; no functional form is assumed.
* `euler_residual_and_exhaustion`: the residual
  `output x - ∑ i, m i * x i` is exactly `(1 - r) * output x`.
  Constant returns (`r = 1`) exhaust output in marginal-product
  payments; decreasing returns (`r < 1`, positive output) leave
  a strictly positive residual that marginal-product payments do
  not distribute -- it accrues to whatever owns the fixed factor
  or the technology itself, which is an ownership question, not
  a production question. Combined with
  `degree_le_one_of_pos_output`, the residual of a concave
  technology is never negative.
* `cost_min_of_supergradient`: if input prices are a positive
  multiple `lam` of marginal products at `x` and the
  supergradient inequality holds at `x` (supplied regularity),
  then `x` minimises cost among all bundles producing at least
  `output x`. `profit_max_of_supergradient` is the dual
  statement: at output price `p` with input prices `p` times
  marginal products, `x` maximises profit over all nonnegative
  bundles. `cost_eq_lam_degree_output` ties the two together:
  total cost at such prices is `lam * r * output x`, so the
  multiplier `lam` is cost per unit of `r`-weighted output.
* `cost_scaling_crs`: under constant returns, cost minimisation
  scales: if `x` minimises cost for target `q`, then `c • x`
  minimises cost for target `c * q` and cost scales by `c`.
  The cost function is homogeneous of degree one in the target.
* `cesOutput_homogeneous_and_nonneg`: the CES aggregate
  `(∑ i, a i * (x i) ^ ρ) ^ (1 / ρ)` is nonnegative at
  nonnegative weights and inputs and homogeneous of degree one
  for every `ρ ≠ 0`. Concavity of CES for `ρ ≤ 1` is not
  proved here and is not claimed; homogeneity alone does not
  make CES a `Technology` in this file.
* `cobb_douglas_cited` and `compute_augmented_cited`: the
  landed Cobb--Douglas results cited whole -- Stage 1005 Euler
  exhaustion, positive factor prices, marginal products as
  partial derivatives, scale invariance of factor prices;
  Stage 1167 three-factor shares, Euler identity, recovery at
  `γ = 0`, and the essentiality boundary at `C = 0`.
* `cobb_douglas_shares_constant`: in the Cobb--Douglas form the
  wage bill is exactly the fraction `1 - α` of output and the
  rent bill exactly the fraction `α`, at every input bundle.
  Constant factor shares are a property of the functional form.
* `essentiality_not_decided_by_axioms`: the linear technology
  `x 0 + x 1` satisfies every axiom and input `0` is not
  essential for it, while both inputs are essential for the
  Leontief technology `min (x 0) (x 1)`, which also satisfies
  every axiom. Essentiality must be imposed or derived from a
  functional form (as Stage 1167 derives it for compute); the
  general axioms are silent.
* `factor_shares_not_pinned_NEGATIVE` (NEGATIVE): two
  constant-returns technologies satisfying every axiom, at the
  same input bundle `(1, 1)` with the same output `3` and
  genuine ray-derivative marginal products, pay input `0` the
  share `2 / 3` of output in one case and `1 / 3` in the
  other. Concavity, monotonicity and constant returns together
  do not pin factor shares; the constant shares of
  Cobb--Douglas come from the exponents, and any claim about
  the division of output between factor owners needs more than
  the technology axioms -- it needs the functional form, the
  prices, or an institutional rule.
* `increasing_returns_breaks_exhaustion_NEGATIVE` (NEGATIVE):
  the single-input technology `x ↦ x ^ 2` is homogeneous of
  degree `2` and monotone on nonnegative inputs, but it is not
  concave, marginal-product payment at `x = 1` is `2`, strictly
  more than output `1` (exhaustion fails in the deficit
  direction), and profit at output price `1` and input price
  `1` is unbounded above, so no price-taking profit maximum
  exists. Dropping concavity breaks both exhaustion and
  price-taking existence; the concave class above is where the
  decentralised statements live.
* `witness_sqrt`: non-vacuity at concrete numbers. The
  decreasing-returns technology `sqrt (x 0) + sqrt (x 1)`
  (degree `1 / 2`, a `Technology` by `sqrtTechnology`) at input
  `(4, 9)` produces `5`; marginal products `(1 / 4, 1 / 6)`
  pay out `5 / 2 = (1 / 2) * 5`, leaving residual `5 / 2`; the
  ray derivative and the supergradient inequality are
  discharged at this bundle, so `euler_general`,
  `cost_min_of_supergradient` (prices `(3, 2) = 12` times
  marginal products, cost `30`, minimal among bundles producing
  at least `5`) and `profit_max_of_supergradient` (output price
  `12`, maximal profit `30`) all apply with their hypotheses
  verified, not assumed.

**Supplied:** the technology itself (output map, degree, and
the five axiom fields); in the Euler and cost results, the
marginal-product schedule and its regularity (ray derivative,
supergradient inequality) at the bundle in question; input and
output prices in the cost and profit statements; CES weights
and exponent. **Derived:** quasiconcavity, convexity of input
requirement sets, free disposal, ray returns bounds, the degree
bound `degree ≤ 1`, the general Euler identity and residual
formula, cost minimisation and profit maximisation from the
supergradient condition, the cost--multiplier identity, cost
scaling under constant returns, CES homogeneity, Cobb--Douglas
constant shares from the landed definitions, and both
NEGATIVEs.

**Built on.** Stage 1005 (`FactorPrices`: `output`, `wage`,
`rent`, `euler`, `prices_pos`, `hasDerivAt_L`, `hasDerivAt_K`,
`homogeneous`) and Stage 1167 (`ComputeAugmentedProduction`:
`Y`, `rentC`, `wageC`, `rC`, `factor_shares`,
`euler_augmented`, `recovers_factor_prices`,
`no_compute_no_output`), cited as proved there. The general
axioms are new in this stage; the landed Cobb--Douglas modules
are the motivating instances, and no landed module is
re-derived.

**Status: PARTIAL.** The axiom system and its first
consequences are proved as stated, with three concrete
technologies (weighted linear, Leontief, square-root sum)
constructed as instances. What is not done: concavity of CES
for `ρ ≤ 1` and of Cobb--Douglas itself (so neither is
exhibited as a `Technology` instance here -- Cobb--Douglas is
cited through its landed marginal-product results instead, and
the Cobb--Douglas limit of CES as `ρ → 0` is not touched);
existence of marginal products or supergradients from
concavity (regularity is supplied where used, not derived --
the Leontief kink is the standing reminder that concavity
alone does not supply a marginal product at every bundle);
uniqueness of cost minimisers (strict concavity is not
assumed); and any equilibrium statement, which belongs to
Stage 1371.

**Not claimed.** No equilibrium, no price formation, no claim
that any real technology is concave or homogeneous, no
empirical content, and no division of the decreasing-returns
residual between owners -- the residual formula says how much
marginal-product payments leave undistributed, not who receives
it. Factor shares in general are shown not to be pinned by the
axioms; nothing here replaces the missing institutional or
functional-form input.
-/

namespace GeneralProductionTechnology

open scoped BigOperators
open Topology

/-- A general production technology over a finite input set
`I`: an output map, a returns-to-scale `degree`, and the five
axioms -- no output from no input, nonnegative output,
monotonicity (free disposal), concavity, and homogeneity of
the stated degree. Each field on its own line with its own
type. -/
structure Technology (I : Type*) [Fintype I] where
  output : (I → ℝ) → ℝ
  degree : ℝ
  output_zero : output 0 = 0
  output_nonneg : ∀ x : I → ℝ,
    (∀ i : I, 0 ≤ x i) → 0 ≤ output x
  monotone : ∀ x y : I → ℝ,
    (∀ i : I, 0 ≤ x i) → (∀ i : I, x i ≤ y i) →
      output x ≤ output y
  concave : ∀ x y : I → ℝ,
    (∀ i : I, 0 ≤ x i) → (∀ i : I, 0 ≤ y i) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t * output x + (1 - t) * output y ≤
          output (fun i : I => t * x i + (1 - t) * y i)
  homogeneous : ∀ (c : ℝ) (x : I → ℝ),
    0 < c → (∀ i : I, 0 ≤ x i) →
      output (fun i : I => c * x i) = c ^ degree * output x

#print axioms GeneralProductionTechnology.Technology

/-- Input `i` is essential for `T` if every nonnegative bundle
with none of input `i` produces nothing. A separate predicate,
not an axiom: see `essentiality_not_decided_by_axioms`. -/
def Essential {I : Type*} [Fintype I] (T : Technology I)
    (i : I) : Prop :=
  ∀ x : I → ℝ, (∀ j : I, 0 ≤ x j) → x i = 0 → T.output x = 0

#print axioms GeneralProductionTechnology.Essential

/-- Bundle `x` is feasible for output target `q` if it is
nonnegative and produces at least `q`. The input requirement
set for `q` is the set of such bundles. -/
def Feasible {I : Type*} [Fintype I] (T : Technology I)
    (q : ℝ) (x : I → ℝ) : Prop :=
  (∀ i : I, 0 ≤ x i) ∧ q ≤ T.output x

#print axioms GeneralProductionTechnology.Feasible

/-- **Concavity implies quasiconcavity.** A convex combination
of two nonnegative input bundles produces at least the smaller
of the two outputs. -/
theorem output_combo_ge_min {I : Type*} [Fintype I]
    (T : Technology I) (x y : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i) (hy : ∀ i : I, 0 ≤ y i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (T.output x) (T.output y) ≤
      T.output (fun i : I => t * x i + (1 - t) * y i) := by
  have hconc : t * T.output x + (1 - t) * T.output y ≤
      T.output (fun i : I => t * x i + (1 - t) * y i) :=
    T.concave x y hx hy t ht0 ht1
  have hmin : min (T.output x) (T.output y) ≤
      t * T.output x + (1 - t) * T.output y := by
    rcases le_total (T.output x) (T.output y) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith)
        (show (0 : ℝ) ≤ T.output y - T.output x by linarith)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg ht0
        (show (0 : ℝ) ≤ T.output x - T.output y by linarith)]
  linarith

#print axioms GeneralProductionTechnology.output_combo_ge_min

/-- **Input requirement sets are convex, and feasibility
survives free disposal.** A convex combination of bundles
feasible for `q` is feasible for `q`; and any bundle
componentwise above a feasible bundle is feasible. -/
theorem feasible_combo_and_disposal {I : Type*} [Fintype I]
    (T : Technology I) (q : ℝ) :
    (∀ x y : I → ℝ, Feasible T q x → Feasible T q y →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Feasible T q (fun i : I => t * x i + (1 - t) * y i)) ∧
    (∀ x y : I → ℝ, Feasible T q x →
      (∀ i : I, x i ≤ y i) → Feasible T q y) := by
  constructor
  · intro x y hx hy t ht0 ht1
    refine ⟨fun i : I => add_nonneg
      (mul_nonneg ht0 (hx.1 i))
      (mul_nonneg (by linarith) (hy.1 i)), ?_⟩
    have hconc : t * T.output x + (1 - t) * T.output y ≤
        T.output (fun i : I => t * x i + (1 - t) * y i) :=
      T.concave x y hx.1 hy.1 t ht0 ht1
    have hq : t * q + (1 - t) * q ≤
        t * T.output x + (1 - t) * T.output y :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ht0)
        (mul_le_mul_of_nonneg_left hy.2 (by linarith))
    have hqq : t * q + (1 - t) * q = q := by ring
    linarith
  · intro x y hx hxy
    exact ⟨fun i : I => le_trans (hx.1 i) (hxy i),
      le_trans hx.2 (T.monotone x y hx.1 hxy)⟩

#print axioms GeneralProductionTechnology.feasible_combo_and_disposal

/-- **Concavity bounds returns along every ray.** Scaling a
nonnegative bundle down by `c ≤ 1` loses at most the
proportion `c` of output; scaling up by `c ≥ 1` gains at most
the proportion `c`. Average product along a ray is
nonincreasing. Derived from concavity and `output 0 = 0`
alone; homogeneity is not used. -/
theorem ray_returns_bounds {I : Type*} [Fintype I]
    (T : Technology I) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i) :
    (∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      c * T.output x ≤ T.output (fun i : I => c * x i)) ∧
    (∀ c : ℝ, 1 ≤ c →
      T.output (fun i : I => c * x i) ≤ c * T.output x) := by
  have hdown : ∀ z : I → ℝ, (∀ i : I, 0 ≤ z i) →
      ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      c * T.output z ≤ T.output (fun i : I => c * z i) := by
    intro z hz c hc0 hc1
    have h : c * T.output z + (1 - c) * T.output 0 ≤
        T.output (fun i : I => c * z i + (1 - c) * (0 : I → ℝ) i) :=
      T.concave z 0 hz (fun i : I => by simp) c hc0 hc1
    rw [T.output_zero] at h
    simpa using h
  refine ⟨hdown x hx, fun c hc => ?_⟩
  have hcpos : (0 : ℝ) < c := by linarith
  have hscaled : (1 / c) * T.output (fun i : I => c * x i) ≤
      T.output x := by
    have h := hdown (fun j : I => c * x j)
      (fun i : I => mul_nonneg hcpos.le (hx i)) (1 / c)
      (by positivity) (by rw [div_le_one hcpos]; linarith)
    have hfun : (fun i : I => (1 / c) * (c * x i)) = x := by
      funext i
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcpos.ne',
        one_mul]
    simpa only [hfun] using h
  have hmul := mul_le_mul_of_nonneg_left hscaled hcpos.le
  rw [← mul_assoc, mul_one_div_cancel hcpos.ne', one_mul] at hmul
  exact hmul

#print axioms GeneralProductionTechnology.ray_returns_bounds

/-- **Concavity excludes increasing returns.** A technology
producing a positive output at some nonnegative bundle has
`degree ≤ 1`: homogeneity at scale `2` would otherwise
contradict the ray bound from concavity. -/
theorem degree_le_one_of_pos_output {I : Type*} [Fintype I]
    (T : Technology I)
    (hpos : ∃ x : I → ℝ, (∀ i : I, 0 ≤ x i) ∧ 0 < T.output x) :
    T.degree ≤ 1 := by
  obtain ⟨x, hx, hxpos⟩ := hpos
  have hle : T.output (fun i : I => (2 : ℝ) * x i) ≤
      2 * T.output x :=
    (ray_returns_bounds T x hx).2 2 (by norm_num)
  rw [T.homogeneous 2 x (by norm_num) hx] at hle
  have h2 : (2 : ℝ) ^ T.degree ≤ 2 :=
    le_of_mul_le_mul_right hle hxpos
  by_contra h
  push Not at h
  have hlt : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ T.degree :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [Real.rpow_one] at hlt
  linarith

#print axioms GeneralProductionTechnology.degree_le_one_of_pos_output

/-- **The general Euler identity.** If the marginal-product
schedule `m` at `x` gives the derivative of output along the
ray through `x` at scale `1` (supplied chain-rule regularity),
then total marginal-product payment is `degree` times output:
`∑ i, m i * x i = T.degree * T.output x`. Proved by
differentiating `c ↦ c ^ T.degree * T.output x` at `c = 1`
and using uniqueness of the derivative. -/
theorem euler_general {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i)
    (hray : HasDerivAt (fun c : ℝ =>
        T.output (fun i : I => c * x i))
      (∑ i : I, m i * x i) 1) :
    (∑ i : I, m i * x i) = T.degree * T.output x := by
  have hderiv : HasDerivAt
      (fun c : ℝ => c ^ T.degree * T.output x)
      (T.degree * T.output x) 1 := by
    have h := (Real.hasDerivAt_rpow_const (p := T.degree)
      (Or.inl one_ne_zero)).mul_const (T.output x)
    simpa using h
  have heq : (fun c : ℝ => T.output (fun i : I => c * x i))
      =ᶠ[𝓝 1] (fun c : ℝ => c ^ T.degree * T.output x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)]
      with c hc
    exact T.homogeneous c x hc hx
  have hpoint : T.output (fun i : I => (1 : ℝ) * x i) =
      (1 : ℝ) ^ T.degree * T.output x := by
    simp
  exact hray.unique (hderiv.congr_of_eventuallyEq heq)

#print axioms GeneralProductionTechnology.euler_general

/-- **Exhaustion and the residual.** The part of output not
paid out at marginal products is exactly
`(1 - T.degree) * T.output x`. Constant returns exhaust
output; decreasing returns at positive output leave a strictly
positive residual. Who receives the residual is not decided
here. -/
theorem euler_residual_and_exhaustion {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i)
    (hray : HasDerivAt (fun c : ℝ =>
        T.output (fun i : I => c * x i))
      (∑ i : I, m i * x i) 1) :
    (T.output x - (∑ i : I, m i * x i) =
      (1 - T.degree) * T.output x) ∧
    (T.degree = 1 → (∑ i : I, m i * x i) = T.output x) ∧
    (T.degree < 1 → 0 < T.output x →
      (∑ i : I, m i * x i) < T.output x) := by
  have heuler : (∑ i : I, m i * x i) = T.degree * T.output x :=
    euler_general T m x hx hray
  refine ⟨by rw [heuler]; ring, fun hdeg => by rw [heuler, hdeg,
    one_mul], fun hdeg hpos => ?_⟩
  rw [heuler]
  have h := mul_lt_mul_of_pos_right hdeg hpos
  rwa [one_mul] at h

#print axioms GeneralProductionTechnology.euler_residual_and_exhaustion

/-- **Cost minimisation from the supergradient condition.** If
input prices `w` are a positive multiple `lam` of marginal
products `m` at `x`, and the supergradient inequality holds at
`x` (supplied regularity), then `x` minimises cost among all
nonnegative bundles producing at least `T.output x`. -/
theorem cost_min_of_supergradient {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (w : I → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hw : ∀ i : I, w i = lam * m i)
    (hsuper : ∀ y : I → ℝ, (∀ i : I, 0 ≤ y i) →
      T.output y ≤ T.output x + ∑ i : I, m i * (y i - x i))
    (y : I → ℝ) (hy : ∀ i : I, 0 ≤ y i)
    (hfeas : T.output x ≤ T.output y) :
    (∑ i : I, w i * x i) ≤ ∑ i : I, w i * y i := by
  have hgap : (0 : ℝ) ≤ ∑ i : I, m i * (y i - x i) := by
    have h := hsuper y hy
    linarith
  have hcost : (∑ i : I, w i * y i) - (∑ i : I, w i * x i) =
      lam * (∑ i : I, m i * (y i - x i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]
    ring
  have hnonneg : (0 : ℝ) ≤
      lam * (∑ i : I, m i * (y i - x i)) :=
    mul_nonneg hlam.le hgap
  linarith

#print axioms GeneralProductionTechnology.cost_min_of_supergradient

/-- **Profit maximisation from the supergradient condition.**
At output price `p > 0` with input prices `p` times marginal
products at `x`, and the supergradient inequality at `x`
(supplied regularity), `x` maximises profit over all
nonnegative bundles. -/
theorem profit_max_of_supergradient {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (w : I → ℝ) (p : ℝ) (hp : 0 < p)
    (hw : ∀ i : I, w i = p * m i)
    (hsuper : ∀ y : I → ℝ, (∀ i : I, 0 ≤ y i) →
      T.output y ≤ T.output x + ∑ i : I, m i * (y i - x i))
    (y : I → ℝ) (hy : ∀ i : I, 0 ≤ y i) :
    p * T.output y - (∑ i : I, w i * y i) ≤
      p * T.output x - (∑ i : I, w i * x i) := by
  have h1 : p * (T.output y - T.output x) ≤
      p * (∑ i : I, m i * (y i - x i)) :=
    mul_le_mul_of_nonneg_left
      (by have h := hsuper y hy; linarith) hp.le
  rw [mul_sub] at h1
  have hcost : (∑ i : I, w i * y i) - (∑ i : I, w i * x i) =
      p * (∑ i : I, m i * (y i - x i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]
    ring
  linarith

#print axioms GeneralProductionTechnology.profit_max_of_supergradient

/-- **Total cost at marginal-product prices.** With prices
`lam` times marginal products and the ray-derivative
regularity, total cost is `lam * T.degree * T.output x`: the
multiplier is cost per unit of degree-weighted output. -/
theorem cost_eq_lam_degree_output {I : Type*} [Fintype I]
    (T : Technology I) (m : I → ℝ) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i)
    (hray : HasDerivAt (fun c : ℝ =>
        T.output (fun i : I => c * x i))
      (∑ i : I, m i * x i) 1)
    (w : I → ℝ) (lam : ℝ)
    (hw : ∀ i : I, w i = lam * m i) :
    (∑ i : I, w i * x i) = lam * T.degree * T.output x := by
  have heuler : (∑ i : I, m i * x i) = T.degree * T.output x :=
    euler_general T m x hx hray
  have hsum : (∑ i : I, w i * x i) =
      lam * (∑ i : I, m i * x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]
    ring
  rw [hsum, heuler]
  ring

#print axioms GeneralProductionTechnology.cost_eq_lam_degree_output

/-- **Cost minimisation scales under constant returns.** If
`T.degree = 1` and `x` minimises cost at prices `w` among
bundles feasible for target `q`, then `c • x` (pointwise) is
feasible for `c * q`, its cost is `c` times the cost of `x`,
and it minimises cost among bundles feasible for `c * q`. The
cost function is homogeneous of degree one in the target. -/
theorem cost_scaling_crs {I : Type*} [Fintype I]
    (T : Technology I) (hdeg : T.degree = 1)
    (w : I → ℝ) (q : ℝ) (x : I → ℝ)
    (hxfeas : Feasible T q x)
    (hmin : ∀ y : I → ℝ, Feasible T q y →
      (∑ i : I, w i * x i) ≤ ∑ i : I, w i * y i)
    (c : ℝ) (hc : 0 < c) :
    Feasible T (c * q) (fun i : I => c * x i) ∧
    (∑ i : I, w i * (c * x i)) = c * (∑ i : I, w i * x i) ∧
    (∀ y : I → ℝ, Feasible T (c * q) y →
      (∑ i : I, w i * (c * x i)) ≤ ∑ i : I, w i * y i) := by
  have houtput : T.output (fun i : I => c * x i) =
      c * T.output x := by
    rw [T.homogeneous c x hc hxfeas.1, hdeg, Real.rpow_one]
  have hcost : (∑ i : I, w i * (c * x i)) =
      c * (∑ i : I, w i * x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨⟨fun i : I => mul_nonneg hc.le (hxfeas.1 i), by
    rw [houtput]
    exact mul_le_mul_of_nonneg_left hxfeas.2 hc.le⟩,
    hcost, fun y hy => ?_⟩
  have hzfeas : Feasible T q (fun i : I => y i / c) := by
    refine ⟨fun i : I => div_nonneg (hy.1 i) hc.le, ?_⟩
    have hfun : (fun i : I => y i / c) =
        (fun i : I => (1 / c) * y i) := by
      funext i
      ring
    rw [hfun, T.homogeneous (1 / c) y (by positivity) hy.1,
      hdeg, Real.rpow_one, one_div,
      mul_comm (c⁻¹ : ℝ) (T.output y), ← div_eq_mul_inv,
      le_div_iff₀ hc]
    linarith [hy.2]
  have hzcost : (∑ i : I, w i * (y i / c)) =
      (∑ i : I, w i * y i) / c := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle := hmin (fun i : I => y i / c) hzfeas
  rw [hzcost] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hmul
  rw [hcost]
  exact hmul

#print axioms GeneralProductionTechnology.cost_scaling_crs

/-- The CES aggregate with weights `a` and exponent `ρ`:
`(∑ i, a i * (x i) ^ ρ) ^ (1 / ρ)`. Defined for every `ρ`;
the homogeneity theorem assumes `ρ ≠ 0`. -/
noncomputable def cesOutput {I : Type*} [Fintype I] (a : I → ℝ) (ρ : ℝ)
    (x : I → ℝ) : ℝ :=
  (∑ i : I, a i * (x i) ^ ρ) ^ (1 / ρ)

#print axioms GeneralProductionTechnology.cesOutput

/-- **CES is homogeneous of degree one.** At nonnegative
weights and inputs and any exponent `ρ ≠ 0`, the CES aggregate
is nonnegative and scaling all inputs by `c > 0` scales the
aggregate by `c`. Concavity of CES for `ρ ≤ 1` is not proved
here; homogeneity alone does not exhibit CES as a
`Technology`. -/
theorem cesOutput_homogeneous_and_nonneg {I : Type*}
    [Fintype I] (a : I → ℝ) (ρ : ℝ) (hρ : ρ ≠ 0)
    (ha : ∀ i : I, 0 ≤ a i) (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i) (c : ℝ) (hc : 0 < c) :
    cesOutput a ρ (fun i : I => c * x i) =
      c * cesOutput a ρ x ∧
    0 ≤ cesOutput a ρ x := by
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i : I, a i * (x i) ^ ρ :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (ha i) (Real.rpow_nonneg (hx i) ρ))
  have hnonneg : (0 : ℝ) ≤ cesOutput a ρ x := by
    unfold cesOutput
    exact Real.rpow_nonneg hsum_nonneg _
  refine ⟨?_, hnonneg⟩
  have hsum_eq : (∑ i : I, a i * (c * x i) ^ ρ) =
      c ^ ρ * (∑ i : I, a i * (x i) ^ ρ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.mul_rpow hc.le (hx i)]
    ring
  have hcc : (c ^ ρ) ^ ((1 : ℝ) / ρ) = c := by
    rw [← Real.rpow_mul hc.le, mul_one_div_cancel hρ,
      Real.rpow_one]
  unfold cesOutput
  rw [hsum_eq,
    Real.mul_rpow (Real.rpow_nonneg hc.le ρ) hsum_nonneg, hcc]

#print axioms GeneralProductionTechnology.cesOutput_homogeneous_and_nonneg

/-- The weighted linear technology `a * x 0 + b * x 1` on two
inputs, constant returns. A concrete instance of the axioms;
with `a, b > 0` neither input is essential. -/
def weightedLinear (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Technology (Fin 2) where
  output := fun x : Fin 2 → ℝ => a * x 0 + b * x 1
  degree := 1
  output_zero := by simp
  output_nonneg := fun x hx => add_nonneg
    (mul_nonneg ha (hx 0)) (mul_nonneg hb (hx 1))
  monotone := fun x y _ hxy => add_le_add
    (mul_le_mul_of_nonneg_left (hxy 0) ha)
    (mul_le_mul_of_nonneg_left (hxy 1) hb)
  concave := by
    intro x y _ _ t _ _
    show t * (a * x 0 + b * x 1) + (1 - t) * (a * y 0 + b * y 1) ≤
      a * (t * x 0 + (1 - t) * y 0) +
        b * (t * x 1 + (1 - t) * y 1)
    exact le_of_eq (by ring)
  homogeneous := by
    intro c x _ _
    show a * (c * x 0) + b * (c * x 1) =
      c ^ (1 : ℝ) * (a * x 0 + b * x 1)
    rw [Real.rpow_one]
    ring

#print axioms GeneralProductionTechnology.weightedLinear

/-- The Leontief technology `min (x 0) (x 1)` on two inputs,
constant returns, both inputs essential, no substitution. A
concrete instance of the axioms; its kink at `x 0 = x 1` is
why marginal-product regularity is supplied where used rather
than derived from concavity. -/
def leontiefTechnology : Technology (Fin 2) where
  output := fun x : Fin 2 → ℝ => min (x 0) (x 1)
  degree := 1
  output_zero := by simp
  output_nonneg := fun x hx => le_min (hx 0) (hx 1)
  monotone := fun x y _ hxy =>
    min_le_min (hxy 0) (hxy 1)
  concave := by
    intro x y _ _ t ht0 ht1
    show t * min (x 0) (x 1) + (1 - t) * min (y 0) (y 1) ≤
      min (t * x 0 + (1 - t) * y 0) (t * x 1 + (1 - t) * y 1)
    apply le_min
    · have h1 : t * min (x 0) (x 1) ≤ t * x 0 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
      have h2 : (1 - t) * min (y 0) (y 1) ≤ (1 - t) * y 0 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      linarith
    · have h1 : t * min (x 0) (x 1) ≤ t * x 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      have h2 : (1 - t) * min (y 0) (y 1) ≤ (1 - t) * y 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      linarith
  homogeneous := by
    intro c x hc _
    show min (c * x 0) (c * x 1) =
      c ^ (1 : ℝ) * min (x 0) (x 1)
    rw [Real.rpow_one]
    rcases le_total (x 0) (x 1) with h | h
    · rw [min_eq_left h,
        min_eq_left (mul_le_mul_of_nonneg_left h hc.le)]
    · rw [min_eq_right h,
        min_eq_right (mul_le_mul_of_nonneg_left h hc.le)]

#print axioms GeneralProductionTechnology.leontiefTechnology

/-- The square-root-sum technology `sqrt (x 0) + sqrt (x 1)`
on two inputs, degree `1 / 2`: decreasing returns, neither
input essential. The witness technology below. -/
noncomputable def sqrtTechnology : Technology (Fin 2) where
  output := fun x : Fin 2 → ℝ =>
    Real.sqrt (x 0) + Real.sqrt (x 1)
  degree := 1 / 2
  output_zero := by simp
  output_nonneg := fun x _ => add_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  monotone := fun x y _ hxy => add_le_add
    (Real.sqrt_le_sqrt (hxy 0)) (Real.sqrt_le_sqrt (hxy 1))
  concave := by
    intro x y hx hy t ht0 ht1
    have h0 := Real.strictConcaveOn_sqrt.concaveOn.2 (hx 0) (hy 0) ht0
      (show (0 : ℝ) ≤ 1 - t by linarith)
      (show t + (1 - t) = 1 by ring)
    have h1 := Real.strictConcaveOn_sqrt.concaveOn.2 (hx 1) (hy 1) ht0
      (show (0 : ℝ) ≤ 1 - t by linarith)
      (show t + (1 - t) = 1 by ring)
    simp only [smul_eq_mul] at h0 h1
    show t * (Real.sqrt (x 0) + Real.sqrt (x 1)) +
        (1 - t) * (Real.sqrt (y 0) + Real.sqrt (y 1)) ≤
      Real.sqrt (t * x 0 + (1 - t) * y 0) +
        Real.sqrt (t * x 1 + (1 - t) * y 1)
    have heq : t * (Real.sqrt (x 0) + Real.sqrt (x 1)) +
        (1 - t) * (Real.sqrt (y 0) + Real.sqrt (y 1)) =
        (t * Real.sqrt (x 0) + (1 - t) * Real.sqrt (y 0)) +
          (t * Real.sqrt (x 1) + (1 - t) * Real.sqrt (y 1)) := by
      ring
    rw [heq]
    linarith
  homogeneous := by
    intro c x hc _
    show Real.sqrt (c * x 0) + Real.sqrt (c * x 1) =
      c ^ ((1 : ℝ) / 2) * (Real.sqrt (x 0) + Real.sqrt (x 1))
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le,
      ← Real.sqrt_eq_rpow]
    ring

#print axioms GeneralProductionTechnology.sqrtTechnology

/-- **The axioms do not decide essentiality.** Input `0` is
not essential for the linear technology `x 0 + x 1`, while
both inputs are essential for the Leontief technology. Both
satisfy every axiom, so essentiality is extra structure: it
must be imposed, or derived from a functional form as Stage
1167 derives it for compute. -/
theorem essentiality_not_decided_by_axioms :
    ¬ Essential (weightedLinear 1 1 (by norm_num) (by norm_num)) 0 ∧
    Essential leontiefTechnology 0 ∧
    Essential leontiefTechnology 1 := by
  refine ⟨fun h => ?_, fun x hx hx0 => ?_, fun x hx hx1 => ?_⟩
  · have hnonneg : ∀ j : Fin 2, (0 : ℝ) ≤
        (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1) j := by
      intro j
      by_cases hj : j = 0 <;> simp [hj]
    have hzero := h (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)
      hnonneg (by simp)
    simp [weightedLinear] at hzero
  · show min (x 0) (x 1) = 0
    rw [hx0]
    exact min_eq_left (hx 1)
  · show min (x 0) (x 1) = 0
    rw [hx1]
    exact min_eq_right (hx 0)

#print axioms GeneralProductionTechnology.essentiality_not_decided_by_axioms

/-- **NEGATIVE: the axioms do not pin factor shares.** The
constant-returns technologies `2 * x 0 + x 1` and
`x 0 + 2 * x 1` both satisfy every axiom, both produce `3` at
the bundle `(1, 1)`, and their marginal products there are
genuine ray derivatives, yet input `0` receives share `2 / 3`
of output under the first and `1 / 3` under the second.
Concavity, monotonicity and constant returns together say
nothing about the division of output between factor owners;
constant Cobb--Douglas shares come from the exponents, not
from the axioms. -/
theorem factor_shares_not_pinned_NEGATIVE :
    (weightedLinear 2 1 (by norm_num) (by norm_num)).degree = 1 ∧
    (weightedLinear 1 2 (by norm_num) (by norm_num)).degree = 1 ∧
    (weightedLinear 2 1 (by norm_num) (by norm_num)).output
      (fun _ : Fin 2 => (1 : ℝ)) = 3 ∧
    (weightedLinear 1 2 (by norm_num) (by norm_num)).output
      (fun _ : Fin 2 => (1 : ℝ)) = 3 ∧
    HasDerivAt (fun c : ℝ =>
        (weightedLinear 2 1 (by norm_num) (by norm_num)).output
          (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i))
      (∑ i : Fin 2,
        (fun j : Fin 2 => if j = 0 then (2 : ℝ) else 1) i *
          (fun _ : Fin 2 => (1 : ℝ)) i) 1 ∧
    HasDerivAt (fun c : ℝ =>
        (weightedLinear 1 2 (by norm_num) (by norm_num)).output
          (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i))
      (∑ i : Fin 2,
        (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 2) i *
          (fun _ : Fin 2 => (1 : ℝ)) i) 1 ∧
    (2 : ℝ) / 3 ≠ 1 / 3 := by
  have hray₁ : HasDerivAt (fun c : ℝ =>
        (weightedLinear 2 1 (by norm_num) (by norm_num)).output
          (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i))
      (∑ i : Fin 2,
        (fun j : Fin 2 => if j = 0 then (2 : ℝ) else 1) i *
          (fun _ : Fin 2 => (1 : ℝ)) i) 1 := by
    have hfun : (fun c : ℝ =>
          (weightedLinear 2 1 (by norm_num) (by norm_num)).output
            (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i)) =
        (fun c : ℝ => 3 * c) := by
      funext c
      show 2 * (c * 1) + 1 * (c * 1) = 3 * c
      ring
    have hsum : (∑ i : Fin 2,
          (fun j : Fin 2 => if j = 0 then (2 : ℝ) else 1) i *
            (fun _ : Fin 2 => (1 : ℝ)) i) = 3 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hfun, hsum]
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (3 : ℝ)
  have hray₂ : HasDerivAt (fun c : ℝ =>
        (weightedLinear 1 2 (by norm_num) (by norm_num)).output
          (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i))
      (∑ i : Fin 2,
        (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 2) i *
          (fun _ : Fin 2 => (1 : ℝ)) i) 1 := by
    have hfun : (fun c : ℝ =>
          (weightedLinear 1 2 (by norm_num) (by norm_num)).output
            (fun i : Fin 2 => c * (fun _ : Fin 2 => (1 : ℝ)) i)) =
        (fun c : ℝ => 3 * c) := by
      funext c
      show 1 * (c * 1) + 2 * (c * 1) = 3 * c
      ring
    have hsum : (∑ i : Fin 2,
          (fun j : Fin 2 => if j = 0 then (1 : ℝ) else 2) i *
            (fun _ : Fin 2 => (1 : ℝ)) i) = 3 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hfun, hsum]
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (3 : ℝ)
  refine ⟨rfl, rfl, by norm_num [weightedLinear],
    by norm_num [weightedLinear], hray₁, hray₂, by norm_num⟩

#print axioms GeneralProductionTechnology.factor_shares_not_pinned_NEGATIVE

/-- **NEGATIVE: increasing returns break exhaustion and
price-taking.** The single-input map `x ↦ x ^ 2` is homogeneous
of degree `2` and monotone on nonnegative inputs, but it is
not concave, its marginal-product payment at `x = 1` exceeds
output, and profit at output price `1` and input price `1` is
unbounded above, so no profit maximum exists. Concavity is
the hypothesis that keeps exhaustion and decentralised
price-taking alive. -/
theorem increasing_returns_NEGATIVE :
    (∀ c x : ℝ, 0 ≤ c → (c * x) ^ 2 = c ^ (2 : ℝ) * x ^ 2) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2) ∧
    ¬ (∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 →
        t * x ^ 2 + (1 - t) * y ^ 2 ≤ (t * x + (1 - t) * y) ^ 2) ∧
    (∀ B : ℝ, ∃ x : ℝ, 0 ≤ x ∧ B < x ^ 2 - x) ∧
    (1 : ℝ) ^ 2 < (2 * 1) * 1 := by
  refine ⟨fun c x _ => by rw [Real.rpow_two]; ring,
    fun x y hx hxy => by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ y - x by linarith)
        (show (0 : ℝ) ≤ y + x by linarith)],
    fun h => by
      have hcontra := h 0 2 (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at hcontra,
    fun B => ⟨|B| + 2, by positivity, by
      nlinarith [le_abs_self B, sq_nonneg |B|, abs_nonneg B]⟩,
    by norm_num⟩

#print axioms GeneralProductionTechnology.increasing_returns_NEGATIVE

/-- **Cobb--Douglas, cited from Stage 1005.** Euler
exhaustion, positive wage and rent, marginal products as
partial derivatives of output, and scale invariance of both
factor prices, as proved in `FactorPrices`. This is the
constant-returns, two-factor instance the general axioms
abstract from; its concavity is not re-proved here. -/
theorem cobb_douglas_cited (A α K L : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) :
    FactorPrices.wage A α K L * L +
        FactorPrices.rent A α K L * K =
      FactorPrices.output A α K L ∧
    0 < FactorPrices.wage A α K L ∧
    0 < FactorPrices.rent A α K L ∧
    HasDerivAt (fun x : ℝ => FactorPrices.output A α K x)
      (FactorPrices.wage A α K L) L ∧
    HasDerivAt (fun x : ℝ => FactorPrices.output A α x L)
      (FactorPrices.rent A α K L) K ∧
    (∀ c : ℝ, 0 < c →
      FactorPrices.wage A α (c * K) (c * L) =
        FactorPrices.wage A α K L ∧
      FactorPrices.rent A α (c * K) (c * L) =
        FactorPrices.rent A α K L) := by
  refine ⟨FactorPrices.euler (A := A) (α := α) (K := K) (L := L)
      hK hL,
    (FactorPrices.prices_pos (A := A) (α := α) (K := K) (L := L)
      hα hα1 hA hK hL).1,
    (FactorPrices.prices_pos (A := A) (α := α) (K := K) (L := L)
      hα hα1 hA hK hL).2,
    FactorPrices.hasDerivAt_L (A := A) (α := α) (K := K)
      (L := L) hL,
    FactorPrices.hasDerivAt_K (A := A) (α := α) (K := K)
      (L := L) hK,
    fun c hc => FactorPrices.homogeneous (A := A) (α := α)
      (K := K) (L := L) (c := c) hc hK hL⟩

#print axioms GeneralProductionTechnology.cobb_douglas_cited

/-- **Three-factor Cobb--Douglas with compute, cited from
Stage 1167.** Factor shares equal the exponents, the Euler
identity over capital, labour and compute, recovery of the
two-factor form at `γ = 0`, and essentiality of compute when
`γ > 0`, as proved in `ComputeAugmentedProduction`. -/
theorem compute_augmented_cited (A α γ K L C : ℝ)
    (hγ : 0 < γ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) :
    (ComputeAugmentedProduction.rentC A α γ K L C * K =
        α * ComputeAugmentedProduction.Y A α γ K L C ∧
      ComputeAugmentedProduction.wageC A α γ K L C * L =
        (1 - α - γ) * ComputeAugmentedProduction.Y A α γ K L C ∧
      ComputeAugmentedProduction.rC A α γ K L C * C =
        γ * ComputeAugmentedProduction.Y A α γ K L C) ∧
    ComputeAugmentedProduction.rentC A α γ K L C * K +
        ComputeAugmentedProduction.wageC A α γ K L C * L +
        ComputeAugmentedProduction.rC A α γ K L C * C =
      ComputeAugmentedProduction.Y A α γ K L C ∧
    ComputeAugmentedProduction.Y A α 0 K L C =
      FactorPrices.output A α K L ∧
    ComputeAugmentedProduction.Y A α γ K L 0 = 0 ∧
    0 < FactorPrices.output A α K L := by
  refine ⟨ComputeAugmentedProduction.factor_shares
      (A := A) (α := α) (γ := γ) (K := K) (L := L) (C := C)
      hK hL hC,
    ComputeAugmentedProduction.euler_augmented
      (A := A) (α := α) (γ := γ) (K := K) (L := L) (C := C)
      hK hL hC,
    ComputeAugmentedProduction.recovers_factor_prices
      (A := A) (α := α) (K := K) (L := L) (C := C) hC,
    (ComputeAugmentedProduction.no_compute_no_output
      (A := A) (α := α) (γ := γ) (K := K) (L := L)
      hγ hA hK hL).1,
    (ComputeAugmentedProduction.no_compute_no_output
      (A := A) (α := α) (γ := γ) (K := K) (L := L)
      hγ hA hK hL).2.1⟩

#print axioms GeneralProductionTechnology.compute_augmented_cited

/-- **Cobb--Douglas factor shares are constant.** The wage
bill is exactly the fraction `1 - α` of output and the rent
bill exactly the fraction `α`, at every positive input bundle,
derived from the Stage 1005 definitions. Contrast
`factor_shares_not_pinned_NEGATIVE`: constancy of shares is a
property of this functional form, not of the general axioms. -/
theorem cobb_douglas_shares_constant (A α K L : ℝ)
    (hK : 0 < K) (hL : 0 < L) :
    FactorPrices.wage A α K L * L =
        (1 - α) * FactorPrices.output A α K L ∧
    FactorPrices.rent A α K L * K =
        α * FactorPrices.output A α K L := by
  have hL' : L ^ (-α) * L = L ^ (1 - α) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1
    ring
  have hK' : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne', div_mul_cancel₀ _ hK.ne']
  constructor
  · unfold FactorPrices.wage FactorPrices.output
    calc (1 - α) * A * K ^ α * L ^ (-α) * L
        = (1 - α) * (A * K ^ α * (L ^ (-α) * L)) := by ring
      _ = (1 - α) * (A * K ^ α * L ^ (1 - α)) := by rw [hL']
  · unfold FactorPrices.rent FactorPrices.output
    calc α * A * K ^ (α - 1) * L ^ (1 - α) * K
        = α * (A * (K ^ (α - 1) * K) * L ^ (1 - α)) := by ring
      _ = α * (A * K ^ α * L ^ (1 - α)) := by rw [hK']

#print axioms GeneralProductionTechnology.cobb_douglas_shares_constant

/-- The witness input bundle `(4, 9)`. -/
def witnessInput : Fin 2 → ℝ :=
  fun i : Fin 2 => if i = 0 then 4 else 9

#print axioms GeneralProductionTechnology.witnessInput

/-- Marginal products of `sqrtTechnology` at `witnessInput`:
`(1 / 4, 1 / 6)`. -/
noncomputable def witnessMarginal : Fin 2 → ℝ :=
  fun i : Fin 2 => if i = 0 then 1 / 4 else 1 / 6

#print axioms GeneralProductionTechnology.witnessMarginal

/-- Witness input prices `(3, 2)`, twelve times the witness
marginal products. -/
def witnessPrices : Fin 2 → ℝ :=
  fun i : Fin 2 => if i = 0 then 3 else 2

#print axioms GeneralProductionTechnology.witnessPrices

/-- **Non-vacuity witness.** `sqrtTechnology` at input
`(4, 9)` produces `5` with degree `1 / 2`; marginal products
`(1 / 4, 1 / 6)` pay out `5 / 2`, leaving residual `5 / 2`;
the ray-derivative and supergradient hypotheses of the
headline theorems are discharged at this bundle, so Euler,
cost minimisation at prices `(3, 2)` with cost `30`, and
profit maximisation at output price `12` with profit `30` all
hold with verified hypotheses. -/
theorem witness_sqrt :
    witnessInput 0 = 4 ∧ witnessInput 1 = 9 ∧
    sqrtTechnology.output witnessInput = 5 ∧
    sqrtTechnology.degree = 1 / 2 ∧
    Feasible sqrtTechnology 5 witnessInput ∧
    (∑ i : Fin 2, witnessMarginal i * witnessInput i) = 5 / 2 ∧
    sqrtTechnology.output witnessInput -
        (∑ i : Fin 2, witnessMarginal i * witnessInput i) =
      5 / 2 ∧
    HasDerivAt (fun c : ℝ =>
        sqrtTechnology.output (fun i : Fin 2 =>
          c * witnessInput i))
      (∑ i : Fin 2, witnessMarginal i * witnessInput i) 1 ∧
    (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ y i) →
      sqrtTechnology.output y ≤
        sqrtTechnology.output witnessInput +
          ∑ i : Fin 2,
            witnessMarginal i * (y i - witnessInput i)) ∧
    (∑ i : Fin 2, witnessPrices i * witnessInput i) = 30 ∧
    (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ y i) →
      5 ≤ sqrtTechnology.output y →
      (30 : ℝ) ≤ ∑ i : Fin 2, witnessPrices i * y i) ∧
    (∀ y : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ y i) →
      12 * sqrtTechnology.output y -
          (∑ i : Fin 2, witnessPrices i * y i) ≤ 30) := by
  have hx0 : witnessInput 0 = 4 := by simp [witnessInput]
  have hx1 : witnessInput 1 = 9 := by simp [witnessInput]
  have hm0 : witnessMarginal 0 = 1 / 4 := by
    simp [witnessMarginal]
  have hm1 : witnessMarginal 1 = 1 / 6 := by
    simp [witnessMarginal]
  have hw0 : witnessPrices 0 = 3 := by simp [witnessPrices]
  have hw1 : witnessPrices 1 = 2 := by simp [witnessPrices]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have houtput : sqrtTechnology.output witnessInput = 5 := by
    show Real.sqrt (witnessInput 0) +
        Real.sqrt (witnessInput 1) = 5
    rw [hx0, hx1, hsqrt4, hsqrt9]
    norm_num
  have hxnonneg : ∀ i : Fin 2, (0 : ℝ) ≤ witnessInput i := by
    intro i
    fin_cases i <;> simp [witnessInput]
  have hsum : (∑ i : Fin 2,
      witnessMarginal i * witnessInput i) = 5 / 2 := by
    rw [Fin.sum_univ_two, hm0, hm1, hx0, hx1]
    norm_num
  have hcost : (∑ i : Fin 2,
      witnessPrices i * witnessInput i) = 30 := by
    rw [Fin.sum_univ_two, hw0, hw1, hx0, hx1]
    norm_num
  have hw : ∀ i : Fin 2,
      witnessPrices i = 12 * witnessMarginal i := by
    intro i
    fin_cases i <;> simp [witnessPrices, witnessMarginal] <;>
      norm_num
  have hsuper : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ y i) →
      sqrtTechnology.output y ≤
        sqrtTechnology.output witnessInput +
          ∑ i : Fin 2,
            witnessMarginal i * (y i - witnessInput i) := by
    intro y hy
    have hA : Real.sqrt (y 0) ≤ 2 + (1 / 4) * (y 0 - 4) := by
      have hsq : (0 : ℝ) ≤ (Real.sqrt (y 0) - 2) ^ 2 :=
        sq_nonneg _
      rw [sub_pow_two, Real.sq_sqrt (hy 0)] at hsq
      linarith
    have hB : Real.sqrt (y 1) ≤ 3 + (1 / 6) * (y 1 - 9) := by
      have hsq : (0 : ℝ) ≤ (Real.sqrt (y 1) - 3) ^ 2 :=
        sq_nonneg _
      rw [sub_pow_two, Real.sq_sqrt (hy 1)] at hsq
      linarith
    show Real.sqrt (y 0) + Real.sqrt (y 1) ≤
      sqrtTechnology.output witnessInput +
        ∑ i : Fin 2, witnessMarginal i * (y i - witnessInput i)
    rw [houtput, Fin.sum_univ_two, hm0, hm1, hx0, hx1]
    linarith
  have hray : HasDerivAt (fun c : ℝ =>
        sqrtTechnology.output (fun i : Fin 2 =>
          c * witnessInput i))
      (∑ i : Fin 2, witnessMarginal i * witnessInput i) 1 := by
    rw [hsum]
    have hfun : (fun c : ℝ =>
          sqrtTechnology.output (fun i : Fin 2 =>
            c * witnessInput i)) =
        (fun c : ℝ => Real.sqrt (4 * c) + Real.sqrt (9 * c)) := by
      funext c
      show Real.sqrt (c * witnessInput 0) +
          Real.sqrt (c * witnessInput 1) =
        Real.sqrt (4 * c) + Real.sqrt (9 * c)
      rw [hx0, hx1, mul_comm c 4, mul_comm c 9]
    rw [hfun]
    have h1 : HasDerivAt (fun c : ℝ => Real.sqrt (4 * c)) 1 1 := by
      have h := (Real.hasDerivAt_sqrt (x := (4 : ℝ) * 1)
        (by norm_num)).comp (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).const_mul (4 : ℝ))
      refine h.congr_deriv ?_
      rw [mul_one, hsqrt4]
      norm_num
    have h2 : HasDerivAt (fun c : ℝ => Real.sqrt (9 * c))
        (3 / 2) 1 := by
      have h := (Real.hasDerivAt_sqrt (x := (9 : ℝ) * 1)
        (by norm_num)).comp (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).const_mul (9 : ℝ))
      refine h.congr_deriv ?_
      rw [mul_one, hsqrt9]
      norm_num
    have hsumderiv := h1.add h2
    refine hsumderiv.congr_deriv ?_
    norm_num
  have heuler : (∑ i : Fin 2,
        witnessMarginal i * witnessInput i) =
      sqrtTechnology.degree *
        sqrtTechnology.output witnessInput :=
    euler_general sqrtTechnology witnessMarginal witnessInput
      hxnonneg hray
  refine ⟨hx0, hx1, houtput, rfl,
    ⟨hxnonneg, le_of_eq houtput.symm⟩, hsum,
    by
      have hdeg : sqrtTechnology.degree = 1 / 2 := rfl
      rw [heuler, hdeg, houtput]
      norm_num,
    hray, hsuper, hcost,
    fun y hy hfeas => ?_, fun y hy => ?_⟩
  · have h := cost_min_of_supergradient sqrtTechnology
      witnessMarginal witnessInput witnessPrices 12
      (by norm_num) hw hsuper y hy (by rw [houtput]; exact hfeas)
    rwa [hcost] at h
  · have h := profit_max_of_supergradient sqrtTechnology
      witnessMarginal witnessInput witnessPrices 12
      (by norm_num) hw hsuper y hy
    rw [houtput, hcost] at h
    linarith

#print axioms GeneralProductionTechnology.witness_sqrt

end GeneralProductionTechnology
