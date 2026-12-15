/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DepreciationGolden
import GoldenCompare
import SolowBridge
import OLGMoney
import IncompleteExistence
import InterestFreeImplementation

/-!
# Benchmark economic models (Stage 1359)

The closure map records this stage as new: no matched-assumption comparison against the
standard benchmark families -- general equilibrium, Ramsey, overlapping generations,
incomplete markets -- existed in the repository. This stage builds that comparison on
landed closed forms and landed existence statements only. One primitive tuple (`Params`:
`alpha`, `prodA`, `beta`, `delta`, `growth`, `eYoung`, `eOld`, `sigma`, `saveShare`) is
fed to every benchmark, and what each benchmark pins down -- stationary stock and
consumption, gross and net return, existence condition, budget set -- is compared at those
same primitives. Where two benchmarks coincide, the exact coincidence condition is proved;
where they do not, the difference is quantified or exhibited at explicit numbers. Draft
Stages 1294 (investment equivalence) and 1295 (collateral constraint) are prose
antecedents for the debt-versus-ownership comparison and are not imported; nothing from
the unintegrated draft ranges is imported.

**The benchmarks, at matched primitives.**

* Ramsey / patient holder (Stages 916, 922): stock `ramseyStock` is Stage 922's
  `kstar_d`; Euler `beta * R = 1` holds there and nowhere else positive, so gross return
  is exactly `beta` inverse and net rate exactly `(1 - beta) / beta > 0`. A strictly less
  patient household has discounted return strictly below one at that stock.
* Golden rule (Stage 982): stock `goldStock` is Stage 982's `kgold`; marginal product
  equals depreciation there, net rate exactly zero, stationary consumption maximal. The
  Ramsey stock is strictly below it and Ramsey stationary consumption at most golden:
  discounting, not technology, separates the benchmarks.
* Solow fixed share (Stages 951, 959): rest stock `solowStock` at share `s` is strictly
  increasing in `s`, equals the golden stock exactly when `s = alpha`, and at full
  depreciation with `s = alpha * beta` equals the Ramsey stock (Stage 959 bridge). Since
  `alpha * beta < alpha`, that share undersaves relative to the golden share.
* Overlapping generations with fiat money (Stage 369): money returns exactly `growth`,
  net rate `growth - 1`, of either sign. A stationary monetary equilibrium exists exactly
  under the Samuelson condition (cited); at unit curvature exactly when
  `eOld < beta * growth * eYoung`. Ramsey and OLG net rates agree exactly when
  `growth = beta` inverse.
* Incomplete markets (Stage 366): equity-and-bond equilibrium exists (cited) with bond
  gross return strictly between lowest and highest state output, so the net bond rate is
  trapped between `Y lo - 1` and `Y hi - 1` and its sign is not pinned when the output
  range straddles one. Tilted mean output also lies strictly inside the range (cited).
* Arrow-Debreu and interest-free implementation (Stage 320): under spanning, the contract
  budget set equals the Arrow-Debreu budget set, a fixed debt claim is replicated by the
  spanning contracts, and adding debt enlarges no budget set. State-contingent ownership
  claims span, so complete markets are implementable with ownership contracts alone.
  Without spanning this fails (NEGATIVE below).
* Debt versus ownership: a fixed claim pays the same in every state, an ownership share
  in proportion to state output. They agree state by state exactly when output is
  state-independent (nonzero share); equal expected payoff does not give state-by-state
  equality (NEGATIVE below).

**Results.** `headline_benchmarks`: Ramsey, golden, Solow and OLG comparisons joined at
one tuple in the standing ranges, OLG utility supplied. `headline_market_benchmarks`:
incomplete-markets existence and return bounds joined with Arrow-Debreu budget equality
and debt redundancy at supplied state data. `witness_1359`: both headlines discharged at
explicit numbers, every stock, rate and consumption evaluated.

**NEGATIVE results (headline).**

* `matched_rates_distinct_NEGATIVE`: matched primitives pin no common rate. At
  `beta = 1 / 2`, `growth = 3 / 2` the Ramsey, golden and OLG net rates are `1`, `0`
  and `1 / 2`: three benchmarks, three rates, one primitive tuple.
* `ramsey_ne_gold_NEGATIVE`: for `beta < 1`, `delta > 0` the Ramsey stock and net rate
  differ from the golden ones; coincidence needs the boundary `beta = 1` stated exactly
  in `equivalence_condition`.
* `expected_equality_not_statewise_NEGATIVE`: ownership share and fixed claim with the
  same expected payoff (outputs `2`, `4`; share `1 / 2`; claim `3 / 2`) pay differently
  in both states. Mean equivalence is not contract equivalence.
* `nonspanning_budget_NEGATIVE`: one constant-payoff contract over two states cannot
  reach the Arrow-Debreu-affordable bundle `(1, -1)`. Spanning cannot be dropped.
* `equivalence_fails_NEGATIVE`: the original stub numbers kept: fixed claim `3` against
  ownership payoff `2`, shortfall `1`, everything else matched.

**Supplied:** primitive values and standing ranges; OLG and incomplete-markets utilities
with derivative conditions (discharged at unit curvature by the logarithm in the
witness); state probabilities, outputs, endowments, curvatures, state prices; the landed
closed forms and existence theorems. **Derived:** every rate formula, ordering,
coincidence condition and budget comparison, identifications with landed quantities, the
two headline joins, five NEGATIVE results and the numerical witness.

**Built on.** Stage 916 (`ModifiedGoldenRule`: `mpk`, `kstar`, `golden_rule`), Stage 922
(`DepreciationGolden`: `kstar_d`, `rgross`, `kstar_d_pos`, `golden_rule_d`,
`golden_unique_d`, `kstar_d_zero`, `kstar_d_anti`, `others_d`), Stage 951 (`SolowStep.kss`,
through Stage 959), Stage 959 (`SolowBridge.rest_eq`), Stage 982 (`GoldenCompare`:
`kgold`, `kgold_pos`, `mpk_kgold`, `golden_max`, `below_golden`, `cons_below_golden`),
Stage 369 (`OLGMoney`: `Samuelson`, `IsMonEq`, `exists_iff`, `price_return`), Stage 366
(`IncompleteExistence`: `tm`, `tilted_mem`, `exists_equilibrium`), Stage 320
(`InterestFreeImpl`: `pay`, `val`, `Abudget`, `ADbudget`, `budget_eq`, `debt_redundant`,
`debt_adds_nothing`, `arrow`, `arrow_spans`). Cited statements are used as proved there.
Draft Stages 1294 and 1295 are prose antecedents only and are not imported.

**Status: PARTIAL.** Exact for the landed stationary and one-date forms of each benchmark
at matched primitives. Not proved here: comparison inside the canonical joined economy
(the closure-map gap, pending the canonical economy stages); transition paths; welfare
rankings across benchmarks beyond stationary consumption; Ramsey/golden existence beyond
the landed stationary statements; incomplete-markets or OLG results beyond the landed
one-date and stationary forms; comparisons with endogenous price, share or ownership-path
adjustment across benchmarks. Draft, not integrated; compiler verification is by CI.

**Not claimed.** No welfare ranking of the benchmarks: higher golden stationary
consumption is not a welfare statement, and the Ramsey stock below it is not an
inefficiency claim. No claim that the ownership economy attains any benchmark allocation;
implementation here is about budget sets under spanning at supplied state prices. No
empirical magnitude.
-/

namespace BenchmarkEconomicModels

/-- The matched primitive tuple fed to every benchmark. Production: `alpha`, `prodA`,
`delta`. Household: `beta`, `sigma`. Generations: `growth`, `eYoung`, `eOld`. Fixed-share
saving: `saveShare`. -/
structure Params where
  alpha : ℝ
  prodA : ℝ
  beta : ℝ
  delta : ℝ
  growth : ℝ
  eYoung : ℝ
  eOld : ℝ
  sigma : ℝ
  saveShare : ℝ
#print axioms BenchmarkEconomicModels.Params

/-- Two primitive tuples are matched when every primitive agrees. Benchmark comparisons
below are stated at one tuple, so matching is by construction; this predicate records what
that means when two tuples are compared. -/
def MatchedPrimitives (par par' : Params) : Prop :=
  par.alpha = par'.alpha ∧ par.prodA = par'.prodA ∧ par.beta = par'.beta ∧
    par.delta = par'.delta ∧ par.growth = par'.growth ∧
    par.eYoung = par'.eYoung ∧ par.eOld = par'.eOld ∧
    par.sigma = par'.sigma ∧ par.saveShare = par'.saveShare
#print axioms BenchmarkEconomicModels.MatchedPrimitives

/-- The Ramsey stationary stock: Stage 922's `kstar_d` at the matched production and
patience primitives. -/
noncomputable def ramseyStock (alpha prodA beta delta : ℝ) : ℝ :=
  DepreciationGolden.kstar_d alpha prodA beta delta
#print axioms BenchmarkEconomicModels.ramseyStock

/-- The golden-rule stock: Stage 982's `kgold`, the stock maximising stationary
consumption. -/
noncomputable def goldStock (alpha prodA delta : ℝ) : ℝ :=
  GoldenCompare.kgold alpha prodA delta
#print axioms BenchmarkEconomicModels.goldStock

/-- The Solow rest stock at fixed saving share `s`: Stage 951's `kss`. -/
noncomputable def solowStock (alpha prodA delta s : ℝ) : ℝ :=
  SolowStep.kss alpha prodA delta s
#print axioms BenchmarkEconomicModels.solowStock

/-- Stationary consumption at a supplied stock: output less replacement. -/
noncomputable def stationaryCons (alpha prodA delta K : ℝ) : ℝ :=
  prodA * K ^ alpha - delta * K
#print axioms BenchmarkEconomicModels.stationaryCons

/-- The gross return on capital at a supplied stock: Stage 922's `rgross`, undepreciated
capital plus the marginal product. -/
noncomputable def grossReturn (alpha prodA delta K : ℝ) : ℝ :=
  DepreciationGolden.rgross alpha prodA delta K
#print axioms BenchmarkEconomicModels.grossReturn

/-- The net rate corresponding to a gross return. -/
def netRate (gross : ℝ) : ℝ :=
  gross - 1
#print axioms BenchmarkEconomicModels.netRate

/-- The Ramsey net rate: the net return at the Ramsey stationary stock. -/
noncomputable def ramseyNetRate (alpha prodA beta delta : ℝ) : ℝ :=
  netRate (grossReturn alpha prodA delta (ramseyStock alpha prodA beta delta))
#print axioms BenchmarkEconomicModels.ramseyNetRate

/-- The golden net rate: marginal product less depreciation at the golden stock. -/
noncomputable def goldNetRate (alpha prodA delta : ℝ) : ℝ :=
  ModifiedGoldenRule.mpk alpha prodA (goldStock alpha prodA delta) - delta
#print axioms BenchmarkEconomicModels.goldNetRate

/-- The OLG net rate: fiat money returns the growth rate, so the net rate is growth less
one (Stage 369). -/
def olgNetRate (growth : ℝ) : ℝ :=
  growth - 1
#print axioms BenchmarkEconomicModels.olgNetRate

/-- The payoff of an ownership share `share` of state output `Y`: proportional to output,
with no fixed obligation. -/
def ownershipPayoff (share Y : ℝ) : ℝ :=
  share * Y
#print axioms BenchmarkEconomicModels.ownershipPayoff

/-- The payoff of a fixed claim of face value `d` in a state with output `Y`: independent
of the state. -/
def debtPayoff (d Y : ℝ) : ℝ :=
  d
#print axioms BenchmarkEconomicModels.debtPayoff

/-- **Matched primitives give matched benchmark objects.** If two tuples agree on every
primitive, their Ramsey stocks, golden stocks and OLG net rates agree: any difference in
benchmark outcomes at matched primitives comes from the benchmark, not the inputs. -/
theorem matched_primitives (par par' : Params)
    (h : MatchedPrimitives par par') :
    ramseyStock par.alpha par.prodA par.beta par.delta =
        ramseyStock par'.alpha par'.prodA par'.beta par'.delta ∧
      goldStock par.alpha par.prodA par.delta =
        goldStock par'.alpha par'.prodA par'.delta ∧
      olgNetRate par.growth = olgNetRate par'.growth := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := h
  rw [h1, h2, h3, h4, h5]
  exact ⟨rfl, rfl, rfl⟩
#print axioms BenchmarkEconomicModels.matched_primitives

/-- **The Ramsey Euler condition** (Stage 922 `golden_rule_d`, cited): at the Ramsey stock
the patient holder's discounted gross return is exactly one. -/
theorem ramsey_euler (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    beta * grossReturn alpha prodA delta
        (ramseyStock alpha prodA beta delta) = 1 :=
  DepreciationGolden.golden_rule_d alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta
#print axioms BenchmarkEconomicModels.ramsey_euler

/-- **The Ramsey gross return is exactly the inverse of patience.** This is the benchmark's
rate formula: technology and depreciation move the stock, not the stationary return. -/
theorem ramsey_gross_eq_inv_beta (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    grossReturn alpha prodA delta (ramseyStock alpha prodA beta delta) =
      beta⁻¹ := by
  have h := ramsey_euler alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta
  field_simp [hbeta.ne']
  linarith [h]
#print axioms BenchmarkEconomicModels.ramsey_gross_eq_inv_beta

/-- **The Ramsey net rate is `(1 - beta) / beta` exactly.** -/
theorem ramsey_net_rate_eq (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    ramseyNetRate alpha prodA beta delta = (1 - beta) / beta := by
  unfold ramseyNetRate netRate
  rw [ramsey_gross_eq_inv_beta alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta]
  field_simp [hbeta.ne']
#print axioms BenchmarkEconomicModels.ramsey_net_rate_eq

/-- **The Ramsey net rate is strictly positive** for a discounting holder, `beta < 1`. -/
theorem ramsey_net_rate_pos (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    0 < ramseyNetRate alpha prodA beta delta := by
  rw [ramsey_net_rate_eq alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta]
  exact div_pos (by linarith) hbeta
#print axioms BenchmarkEconomicModels.ramsey_net_rate_pos

/-- **The Ramsey stock is positive** (Stage 922 `kstar_d_pos`, cited). -/
theorem ramsey_stock_pos (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    0 < ramseyStock alpha prodA beta delta :=
  DepreciationGolden.kstar_d_pos alpha prodA beta delta
    halpha hA hbeta hbeta1 hdelta
#print axioms BenchmarkEconomicModels.ramsey_stock_pos

/-- **The Ramsey stock is the unique positive stock satisfying the Euler condition**
(Stage 922 `golden_unique_d`, cited): the benchmark pins one stationary stock, not a
range. -/
theorem ramsey_stock_unique (alpha prodA beta delta K : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta)
    (hK : 0 < K)
    (h : beta * grossReturn alpha prodA delta K = 1) :
    K = ramseyStock alpha prodA beta delta :=
  DepreciationGolden.golden_unique_d alpha prodA beta delta K
    halpha halpha1 hA hbeta hbeta1 hdelta hK h
#print axioms BenchmarkEconomicModels.ramsey_stock_unique

/-- **A strictly less patient household does not hold capital at the Ramsey stock:** its
discounted gross return is strictly below one. The non-strict form for `betaI ≤ beta` is
Stage 922's `others_d` (cited in `less_patient_le` below). -/
theorem less_patient_strict (alpha prodA betaI beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta)
    (hlt : betaI < beta) (hbetaI : 0 ≤ betaI) :
    betaI * grossReturn alpha prodA delta
        (ramseyStock alpha prodA beta delta) < 1 := by
  rw [ramsey_gross_eq_inv_beta alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta]
  rw [mul_inv_lt_iff₀ hbeta]
  linarith [hlt]
#print axioms BenchmarkEconomicModels.less_patient_strict

/-- **Less patient households hold no capital, non-strict form** (Stage 922 `others_d`,
cited at the matched primitives). -/
theorem less_patient_le (alpha prodA betaI beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbetaI : 0 < betaI) (hbetaI1 : betaI < 1) (hdelta : 0 ≤ delta)
    (hle : beta ≤ betaI) :
    beta * grossReturn alpha prodA delta
        (ramseyStock alpha prodA betaI delta) ≤ 1 :=
  DepreciationGolden.others_d alpha prodA betaI delta beta
    halpha halpha1 hA hbetaI hbetaI1 hdelta hle
#print axioms BenchmarkEconomicModels.less_patient_le

/-- **Depreciation moves the Ramsey stock, not its rate:** faster wear lowers the stock
strictly (Stage 922 `kstar_d_anti`, cited), while `ramsey_net_rate_eq` shows the net rate
is the same at both depreciation rates. -/
theorem ramsey_stock_anti_delta (alpha prodA beta delta1 delta2 : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (h0 : 0 ≤ delta1)
    (hlt : delta1 < delta2) :
    ramseyStock alpha prodA beta delta2 <
        ramseyStock alpha prodA beta delta1 ∧
      ramseyNetRate alpha prodA beta delta2 =
        ramseyNetRate alpha prodA beta delta1 := by
  constructor
  · exact DepreciationGolden.kstar_d_anti alpha prodA beta delta1 delta2
      halpha halpha1 hA hbeta hbeta1 h0 hlt
  · rw [ramsey_net_rate_eq alpha prodA beta delta2 halpha halpha1 hA
        hbeta hbeta1 (by linarith),
      ramsey_net_rate_eq alpha prodA beta delta1 halpha halpha1 hA
        hbeta hbeta1 h0]
#print axioms BenchmarkEconomicModels.ramsey_stock_anti_delta

/-- **Zero depreciation recovers the Stage 916 benchmark:** the Ramsey stock at
`delta = 0` is Stage 916's `kstar` (Stage 922 `kstar_d_zero`, cited), and the Euler
condition there is Stage 916's `golden_rule` (cited). -/
theorem ramsey_zero_depreciation (alpha prodA beta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    ramseyStock alpha prodA beta 0 = ModifiedGoldenRule.kstar alpha prodA beta ∧
      beta * (1 + ModifiedGoldenRule.mpk alpha prodA
        (ramseyStock alpha prodA beta 0)) = 1 := by
  constructor
  · exact DepreciationGolden.kstar_d_zero alpha prodA beta
  · rw [show ramseyStock alpha prodA beta 0
        = ModifiedGoldenRule.kstar alpha prodA beta from
      DepreciationGolden.kstar_d_zero alpha prodA beta]
    exact ModifiedGoldenRule.golden_rule alpha prodA beta
      halpha halpha1 hA hbeta hbeta1
#print axioms BenchmarkEconomicModels.ramsey_zero_depreciation

/-- **At the golden stock the marginal product equals depreciation** (Stage 982
`mpk_kgold`, cited). -/
theorem gold_mpk_eq_delta (alpha prodA delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hdelta : 0 < delta) :
    ModifiedGoldenRule.mpk alpha prodA (goldStock alpha prodA delta) =
      delta :=
  GoldenCompare.mpk_kgold alpha prodA delta halpha halpha1 hA hdelta
#print axioms BenchmarkEconomicModels.gold_mpk_eq_delta

/-- **The golden net rate is exactly zero:** the consumption-maximising benchmark carries
no net return above replacement. -/
theorem gold_net_rate_zero (alpha prodA delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hdelta : 0 < delta) :
    goldNetRate alpha prodA delta = 0 := by
  unfold goldNetRate
  rw [gold_mpk_eq_delta alpha prodA delta halpha halpha1 hA hdelta]
  ring
#print axioms BenchmarkEconomicModels.gold_net_rate_zero

/-- **The golden stock is positive** (Stage 982 `kgold_pos`, cited). -/
theorem gold_stock_pos (alpha prodA delta : ℝ)
    (halpha : 0 < alpha) (hA : 0 < prodA) (hdelta : 0 < delta) :
    0 < goldStock alpha prodA delta :=
  GoldenCompare.kgold_pos alpha prodA delta halpha hA hdelta
#print axioms BenchmarkEconomicModels.gold_stock_pos

/-- **Golden stationary consumption is maximal** over all positive stocks (Stage 982
`golden_max`, cited, in `stationaryCons` form). -/
theorem gold_cons_max (alpha prodA delta K : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hdelta : 0 < delta) (hK : 0 < K) :
    stationaryCons alpha prodA delta K ≤
      stationaryCons alpha prodA delta (goldStock alpha prodA delta) :=
  GoldenCompare.golden_max alpha prodA delta K
    halpha halpha1 hA hdelta hK
#print axioms BenchmarkEconomicModels.gold_cons_max

/-- **The Ramsey stock lies strictly below the golden stock** (Stage 982 `below_golden`,
cited): a discounting holder stops short of the consumption-maximising stock at the same
technology and depreciation. -/
theorem ramsey_below_gold (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 < delta) :
    ramseyStock alpha prodA beta delta < goldStock alpha prodA delta :=
  GoldenCompare.below_golden alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta
#print axioms BenchmarkEconomicModels.ramsey_below_gold

/-- **Ramsey stationary consumption is at most golden stationary consumption** (Stage 982
`cons_below_golden`, cited). Only the non-strict comparison is claimed; strictness of the
consumption gap is not a landed statement and is not asserted here. -/
theorem ramsey_cons_le_gold (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 < delta) :
    stationaryCons alpha prodA delta
        (ramseyStock alpha prodA beta delta) ≤
      stationaryCons alpha prodA delta (goldStock alpha prodA delta) :=
  GoldenCompare.cons_below_golden alpha prodA beta delta
    halpha halpha1 hA hbeta hbeta1 hdelta
#print axioms BenchmarkEconomicModels.ramsey_cons_le_gold

/-- **Coincidence condition for the Ramsey and golden rates:** at positive patience the
Ramsey net rate equals the golden net rate (zero) exactly at the boundary `beta = 1`,
outside the standing discounting range. -/
theorem equivalence_condition (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hdelta : 0 < delta) (hbeta1 : beta ≤ 1) :
    (ramseyNetRate alpha prodA beta delta =
      goldNetRate alpha prodA delta) ↔ (beta = 1) := by
  have hgold : goldNetRate alpha prodA delta = 0 :=
    gold_net_rate_zero alpha prodA delta halpha halpha1 hA hdelta
  by_cases hb1 : beta = 1
  · subst hb1
    rw [hgold]
    constructor
    · intro _
      rfl
    · intro _
      have hstock : ramseyStock alpha prodA 1 delta =
          goldStock alpha prodA delta := by
        have hbase : alpha * prodA * 1 / (1 - 1 * (1 - delta)) =
            alpha * prodA / delta := by
          field_simp [hdelta.ne']
          ring
        unfold ramseyStock DepreciationGolden.kstar_d
          goldStock GoldenCompare.kgold
        rw [hbase]
      unfold ramseyNetRate netRate grossReturn
        DepreciationGolden.rgross
      rw [hstock, gold_mpk_eq_delta alpha prodA delta
        halpha halpha1 hA hdelta]
      ring
  · have hlt : beta < 1 := lt_of_le_of_ne hbeta1 hb1
    rw [hgold,
      ramsey_net_rate_eq alpha prodA beta delta halpha halpha1 hA
        hbeta hlt hdelta.le]
    constructor
    · intro h
      have hpos : 0 < (1 - beta) / beta := div_pos (by linarith) hbeta
      linarith [h, hpos]
    · intro h
      exact absurd h hb1
#print axioms BenchmarkEconomicModels.equivalence_condition

/-- **The Solow rest stock is positive** at a positive saving share, from the Stage 951
closed form. -/
theorem solow_stock_pos (alpha prodA delta s : ℝ)
    (hA : 0 < prodA) (hdelta : 0 < delta) (hs : 0 < s) :
    0 < solowStock alpha prodA delta s := by
  unfold solowStock SolowStep.kss
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hs hA) hdelta) _
#print axioms BenchmarkEconomicModels.solow_stock_pos

/-- **The Solow rest stock is strictly increasing in the saving share:** more fixed-share
saving sustains a strictly larger rest stock at the same technology and depreciation. -/
theorem solow_mono_share (alpha prodA delta s1 s2 : ℝ)
    (halpha1 : alpha < 1) (hA : 0 < prodA) (hdelta : 0 < delta)
    (hs1 : 0 < s1) (hlt : s1 < s2) :
    solowStock alpha prodA delta s1 < solowStock alpha prodA delta s2 := by
  have hbase : s1 * prodA / delta < s2 * prodA / delta := by
    apply div_lt_div_of_pos_right _ hdelta
    exact mul_lt_mul_of_pos_right hlt hA
  unfold solowStock SolowStep.kss
  exact Real.rpow_lt_rpow (div_pos (mul_pos hs1 hA) hdelta).le hbase
    (inv_pos.mpr (by linarith))
#print axioms BenchmarkEconomicModels.solow_mono_share

/-- **The golden saving share is `alpha`:** at `s = alpha` the Solow rest stock is the
golden stock, by the two closed forms. -/
theorem solow_eq_gold_of_share_eq_alpha (alpha prodA delta : ℝ) :
    solowStock alpha prodA delta alpha = goldStock alpha prodA delta := by
  unfold solowStock SolowStep.kss goldStock GoldenCompare.kgold
  rw [one_div]
#print axioms BenchmarkEconomicModels.solow_eq_gold_of_share_eq_alpha

/-- **Coincidence condition for the Solow and golden stocks:** at a positive saving share
the rest stock equals the golden stock exactly when the share is the golden share
`alpha`; below it the rest stock is strictly below the golden stock, above it strictly
above. -/
theorem solow_eq_gold_iff (alpha prodA delta s : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hdelta : 0 < delta) (hs : 0 < s) :
    ((solowStock alpha prodA delta s = goldStock alpha prodA delta) ↔
        (s = alpha)) ∧
      (s < alpha → solowStock alpha prodA delta s <
        goldStock alpha prodA delta) ∧
      (alpha < s → goldStock alpha prodA delta <
        solowStock alpha prodA delta s) := by
  have hgold : goldStock alpha prodA delta =
      solowStock alpha prodA delta alpha :=
    (solow_eq_gold_of_share_eq_alpha alpha prodA delta).symm
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : solowStock alpha prodA delta s <
            solowStock alpha prodA delta alpha :=
          solow_mono_share alpha prodA delta s alpha halpha1 hA hdelta hs hlt
        rw [← hgold] at h1
        linarith [h, h1]
      · have h1 : solowStock alpha prodA delta alpha <
            solowStock alpha prodA delta s :=
          solow_mono_share alpha prodA delta alpha s halpha1 hA hdelta
            halpha hgt
        rw [← hgold] at h1
        linarith [h, h1]
    · intro h
      rw [h]
      exact solow_eq_gold_of_share_eq_alpha alpha prodA delta
  · intro hlt
    have h1 : solowStock alpha prodA delta s <
        solowStock alpha prodA delta alpha :=
      solow_mono_share alpha prodA delta s alpha halpha1 hA hdelta hs hlt
    rwa [solow_eq_gold_of_share_eq_alpha alpha prodA delta] at h1
  · intro hgt
    have h1 : solowStock alpha prodA delta alpha <
        solowStock alpha prodA delta s :=
      solow_mono_share alpha prodA delta alpha s halpha1 hA hdelta
        halpha hgt
    rwa [solow_eq_gold_of_share_eq_alpha alpha prodA delta] at h1
#print axioms BenchmarkEconomicModels.solow_eq_gold_iff

/-- **The Solow-Ramsey bridge at full depreciation** (Stage 959 `rest_eq`, cited): the
fixed share `alpha * beta` rest stock at `delta = 1` is the Ramsey stock at `delta = 1`.
The optimal path of that benchmark is a fixed-share path; the share is pinned by patience,
not chosen freely. -/
theorem solow_ramsey_bridge (alpha prodA beta : ℝ) :
    solowStock alpha prodA 1 (alpha * beta) =
      ramseyStock alpha prodA beta 1 :=
  SolowBridge.rest_eq alpha prodA beta
#print axioms BenchmarkEconomicModels.solow_ramsey_bridge

/-- **The Ramsey-equivalent saving share undersaves:** `alpha * beta < alpha` for
`beta < 1`, so the Solow rest stock at share `alpha * beta` lies strictly below the
golden stock at any positive depreciation. -/
theorem solow_ramsey_share_below_gold (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 < delta) :
    alpha * beta < alpha ∧
      solowStock alpha prodA delta (alpha * beta) <
        goldStock alpha prodA delta := by
  have hshare : alpha * beta < alpha := by
    have h := mul_lt_mul_of_pos_left hbeta1 halpha
    rwa [mul_one] at h
  exact ⟨hshare,
    (solow_eq_gold_iff alpha prodA delta (alpha * beta) halpha halpha1 hA
      hdelta (mul_pos halpha hbeta)).2.1 hshare⟩
#print axioms BenchmarkEconomicModels.solow_ramsey_share_below_gold

/-- **The logarithm discharges the unit-curvature derivative condition** used by the OLG
and incomplete-markets benchmarks: its derivative at positive consumption is consumption
to the power minus one. -/
theorem log_hasDeriv (c : ℝ) (hc : 0 < c) :
    HasDerivAt Real.log (c ^ (-(1 : ℝ))) c := by
  have h := Real.hasDerivAt_log hc.ne'
  rwa [Real.rpow_neg_one] 
#print axioms BenchmarkEconomicModels.log_hasDeriv

/-- **OLG existence is exactly the Samuelson condition** (Stage 369 `exists_iff`, cited,
with the utility and its derivative condition supplied). -/
theorem olg_exists_iff (sigma beta growth eYoung eOld : ℝ)
    (u : ℝ → ℝ)
    (hu : ∀ (c : ℝ), 0 < c → HasDerivAt u (c ^ (-sigma)) c)
    (hsigma : 0 < sigma) (hbeta : 0 < beta) (hgrowth : 0 < growth)
    (heYoung : 0 < eYoung) (heOld : 0 < eOld) :
    ((∃ (m : ℝ), OLGMoney.IsMonEq u beta growth eYoung eOld m) ↔
      OLGMoney.Samuelson sigma beta growth eYoung eOld) :=
  OLGMoney.exists_iff sigma beta growth eYoung eOld u hu
    hsigma hbeta hgrowth heYoung heOld
#print axioms BenchmarkEconomicModels.olg_exists_iff

/-- **The Samuelson condition at unit curvature, in endowment form:** it holds exactly
when old endowment is below discounted, growth-scaled young endowment. -/
theorem samuelson_unit_curvature (beta growth eYoung eOld : ℝ)
    (hbeta : 0 < beta) (hgrowth : 0 < growth)
    (heYoung : 0 < eYoung) (heOld : 0 < eOld) :
    (OLGMoney.Samuelson 1 beta growth eYoung eOld) ↔
      (eOld < beta * growth * eYoung) := by
  unfold OLGMoney.Samuelson
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  constructor
  · intro h
    have h1 : eYoung⁻¹ * (eYoung * eOld) <
        beta * growth * eOld⁻¹ * (eYoung * eOld) :=
      mul_lt_mul_of_pos_right h (mul_pos heYoung heOld)
    have e1 : eYoung⁻¹ * (eYoung * eOld) = eOld := by
      field_simp [heYoung.ne']
    have e2 : beta * growth * eOld⁻¹ * (eYoung * eOld) =
        beta * growth * eYoung := by
      field_simp [heOld.ne']
    rwa [e1, e2] at h1
  · intro h
    have h1 : eOld / (eYoung * eOld) <
        beta * growth * eYoung / (eYoung * eOld) :=
      div_lt_div_of_pos_right h (mul_pos heYoung heOld)
    have e1 : eOld / (eYoung * eOld) = eYoung⁻¹ := by
      field_simp [heYoung.ne', heOld.ne']
    have e2 : beta * growth * eYoung / (eYoung * eOld) =
        beta * growth * eOld⁻¹ := by
      field_simp [heYoung.ne', heOld.ne']
    rwa [e1, e2] at h1
#print axioms BenchmarkEconomicModels.samuelson_unit_curvature

/-- **Fiat money returns exactly the growth rate** (Stage 369 `price_return`, cited):
the price ratio along the stationary path is `growth`, with money stock, initial
population and real balances supplied. -/
theorem olg_money_return (moneyStock pop0 growth balances : ℝ)
    (hM : 0 < moneyStock) (hN : 0 < pop0) (hgrowth : 0 < growth)
    (hm : 0 < balances) (t : ℕ) :
    OLGMoney.price moneyStock pop0 growth balances t /
        OLGMoney.price moneyStock pop0 growth balances (t + 1) =
      growth :=
  OLGMoney.price_return moneyStock pop0 growth balances hM hN hgrowth hm t
#print axioms BenchmarkEconomicModels.olg_money_return

/-- **Sign of the OLG net rate:** negative, zero or positive exactly as growth is below,
equal to or above one. Unlike the Ramsey rate, the OLG benchmark rate has no
parameter-free sign. -/
theorem olg_net_rate_sign (growth : ℝ) :
    (growth < 1 → olgNetRate growth < 0) ∧
      (growth = 1 → olgNetRate growth = 0) ∧
      (1 < growth → 0 < olgNetRate growth) := by
  unfold olgNetRate
  refine ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩
#print axioms BenchmarkEconomicModels.olg_net_rate_sign

/-- **Coincidence condition for the Ramsey and OLG rates:** the two net rates agree
exactly when growth is the inverse of patience, that is when the OLG return matches the
Ramsey gross return. -/
theorem ramsey_olg_rate_eq_iff (alpha prodA beta delta growth : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 ≤ delta) :
    (ramseyNetRate alpha prodA beta delta = olgNetRate growth) ↔
      (growth = beta⁻¹) := by
  rw [ramsey_net_rate_eq alpha prodA beta delta halpha halpha1 hA
    hbeta hbeta1 hdelta]
  unfold olgNetRate
  constructor
  · intro h
    have h1 : (1 - beta) / beta + 1 = growth := by linarith [h]
    have e : (1 - beta) / beta + 1 = beta⁻¹ := by
      field_simp [hbeta.ne']
      ring
    rw [e] at h1
    exact h1.symm
  · intro h
    rw [h]
    field_simp [hbeta.ne']
#print axioms BenchmarkEconomicModels.ramsey_olg_rate_eq_iff

/-- **Each household's tilted mean output lies strictly inside the output range** in the
incomplete-markets benchmark (Stage 366 `tilted_mem`, cited, with the state type supplied
by name). -/
theorem incomplete_tilted_between {S : Type*} [Fintype S]
    (pi Y : S → ℝ) (sigma : ℝ) (hpi : ∀ (s : S), 0 < pi s)
    (lo hi : S) (hlo : ∀ (s : S), Y lo ≤ Y s)
    (hhi : ∀ (s : S), Y s ≤ Y hi) (hlh : Y lo < Y hi)
    (hY0 : 0 < Y lo) :
    Y lo < IncompleteExistence.tm (S := S) pi Y sigma ∧
      IncompleteExistence.tm (S := S) pi Y sigma < Y hi :=
  IncompleteExistence.tilted_mem (S := S) pi Y sigma hpi lo hi hlo hhi hlh hY0
#print axioms BenchmarkEconomicModels.incomplete_tilted_between

/-- **Incomplete-markets equilibrium exists** (Stage 366 `exists_equilibrium`, cited,
with state and household types supplied by name): a bond gross return strictly between
the lowest and highest state output, affordable optimal portfolios, and both markets
clearing. Utilities and derivative conditions are supplied. -/
theorem incomplete_benchmark_exists {S : Type*} [Fintype S]
    {I : Type*} [Fintype I] [Nonempty I]
    (pi Y : S → ℝ) (hpi : ∀ (s : S), 0 < pi s)
    (lo hi : S) (hlo : ∀ (s : S), Y lo ≤ Y s)
    (hhi : ∀ (s : S), Y s ≤ Y hi) (hlh : Y lo < Y hi)
    (hY0 : 0 < Y lo) (w sigma : I → ℝ)
    (hw : ∀ (i : I), 0 < w i) (hsigma : ∀ (i : I), 0 < sigma i)
    (u : I → ℝ → ℝ)
    (hu : ∀ (i : I) (c : ℝ), 0 < c →
      HasDerivAt (u i) (c ^ (-sigma i)) c) :
    ∃ (R : ℝ) (theta b : I → ℝ), Y lo < R ∧ R < Y hi ∧
      (∀ (i : I), theta i + R⁻¹ * b i = w i) ∧
      (∀ (i : I) (s : S), 0 < theta i * Y s + b i) ∧
      (∀ (i : I) (theta' b' : ℝ), theta' + R⁻¹ * b' = w i →
        (∀ (s : S), 0 < theta' * Y s + b') →
        ∑ s, pi s * u i (theta' * Y s + b') ≤
          ∑ s, pi s * u i (theta i * Y s + b i)) ∧
      ∑ i, theta i = ∑ i, w i ∧ ∑ i, b i = 0 :=
  IncompleteExistence.exists_equilibrium (S := S) (I := I) pi Y hpi lo hi
    hlo hhi hlh hY0 w sigma hw hsigma u hu
#print axioms BenchmarkEconomicModels.incomplete_benchmark_exists

/-- **The incomplete-markets net bond rate is trapped by the output range:** some
equilibrium net rate lies strictly between `Y lo - 1` and `Y hi - 1`, with equity and
bond markets clearing. When the output range straddles one, this benchmark does not pin
the sign of the net rate. -/
theorem incomplete_net_rate_bounds {S : Type*} [Fintype S]
    {I : Type*} [Fintype I] [Nonempty I]
    (pi Y : S → ℝ) (hpi : ∀ (s : S), 0 < pi s)
    (lo hi : S) (hlo : ∀ (s : S), Y lo ≤ Y s)
    (hhi : ∀ (s : S), Y s ≤ Y hi) (hlh : Y lo < Y hi)
    (hY0 : 0 < Y lo) (w sigma : I → ℝ)
    (hw : ∀ (i : I), 0 < w i) (hsigma : ∀ (i : I), 0 < sigma i)
    (u : I → ℝ → ℝ)
    (hu : ∀ (i : I) (c : ℝ), 0 < c →
      HasDerivAt (u i) (c ^ (-sigma i)) c) :
    ∃ (R : ℝ) (theta b : I → ℝ),
      Y lo - 1 < netRate R ∧ netRate R < Y hi - 1 ∧
        ∑ i, theta i = ∑ i, w i ∧ ∑ i, b i = 0 := by
  obtain ⟨R, theta, b, hRlo, hRhi, -, -, -, hclearTheta, hclearB⟩ :=
    incomplete_benchmark_exists (S := S) (I := I) pi Y hpi lo hi hlo hhi
      hlh hY0 w sigma hw hsigma u hu
  exact ⟨R, theta, b, by unfold netRate; linarith,
    by unfold netRate; linarith, hclearTheta, hclearB⟩
#print axioms BenchmarkEconomicModels.incomplete_net_rate_bounds

/-- **Under spanning, the contract budget set is the Arrow-Debreu budget set** (Stage 320
`budget_eq`, cited, with contract and state types supplied by name). -/
theorem ad_budget_eq {J : Type*} [Fintype J] {S : Type*} [Fintype S]
    (q : S → ℝ) (D : J → S → ℝ) (omega : S → ℝ)
    (hD : InterestFreeImpl.Spans (J := J) (S := S) D) :
    InterestFreeImpl.Abudget (J := J) (S := S) q D omega =
      InterestFreeImpl.ADbudget (S := S) q omega :=
  InterestFreeImpl.budget_eq (J := J) (S := S) q D omega hD
#print axioms BenchmarkEconomicModels.ad_budget_eq

/-- **A fixed debt claim is replicated by spanning contracts** (Stage 320
`debt_redundant`, cited): the constant payoff is reached by an ownership portfolio at
exactly the state-price cost of the fixed claim. -/
theorem ad_debt_redundant {J : Type*} [Fintype J] {S : Type*} [Fintype S]
    (q : S → ℝ) (D : J → S → ℝ)
    (hD : InterestFreeImpl.Spans (J := J) (S := S) D) (d : ℝ) :
    ∃ (theta : J → ℝ),
      InterestFreeImpl.pay (J := J) (S := S) D theta = (fun _ => d) ∧
        InterestFreeImpl.pcost (J := J) (S := S) q D theta =
          d * ∑ s, q s :=
  InterestFreeImpl.debt_redundant (J := J) (S := S) q D hD d
#print axioms BenchmarkEconomicModels.ad_debt_redundant

/-- **Adding debt to spanning contracts enlarges no budget set** (Stage 320
`debt_adds_nothing`, cited). -/
theorem ad_debt_adds_nothing {J : Type*} [Fintype J] {S : Type*} [Fintype S]
    (q : S → ℝ) (D : J → S → ℝ) (omega : S → ℝ)
    (hD : InterestFreeImpl.Spans (J := J) (S := S) D) :
    {x | ∃ (theta : J → ℝ) (b : ℝ),
        x = omega + InterestFreeImpl.pay (J := J) (S := S) D theta +
          (fun _ => b) ∧
          InterestFreeImpl.pcost (J := J) (S := S) q D theta +
            b * ∑ s, q s ≤ 0} =
      InterestFreeImpl.Abudget (J := J) (S := S) q D omega :=
  InterestFreeImpl.debt_adds_nothing (J := J) (S := S) q D omega hD
#print axioms BenchmarkEconomicModels.ad_debt_adds_nothing

/-- **State-contingent ownership claims implement the Arrow-Debreu budget:** the arrow
claims span (Stage 320 `arrow_spans`, cited), so their budget set is the complete-markets
budget set, with no fixed obligation anywhere in the contract set. -/
theorem ad_arrow_budget_eq {S : Type*} [Fintype S] [DecidableEq S]
    (q omega : S → ℝ) :
    InterestFreeImpl.Abudget (J := S) (S := S) q
        (InterestFreeImpl.arrow (S := S)) omega =
      InterestFreeImpl.ADbudget (S := S) q omega :=
  ad_budget_eq (J := S) (S := S) q (InterestFreeImpl.arrow (S := S)) omega
    (InterestFreeImpl.arrow_spans (S := S))
#print axioms BenchmarkEconomicModels.ad_arrow_budget_eq

/-- **Ownership equals debt state by state exactly when output is state-independent:**
at a nonzero share, the ownership payoff matches a fixed claim of face value `d` in two
states exactly when the two state outputs agree and the share of that common output is
`d`. With genuinely risky output the finance primitives cannot be made to coincide by
any choice of face value. -/
theorem ownership_eq_debt_iff (share d Y1 Y2 : ℝ) (hshare : share ≠ 0) :
    (ownershipPayoff share Y1 = debtPayoff d Y1 ∧
        ownershipPayoff share Y2 = debtPayoff d Y2) ↔
      (Y1 = Y2 ∧ ownershipPayoff share Y2 = d) := by
  unfold ownershipPayoff debtPayoff
  constructor
  · rintro ⟨h1, h2⟩
    have h : share * Y1 = share * Y2 := by rw [h1, h2]
    exact ⟨mul_left_cancel₀ hshare h, h2⟩
  · rintro ⟨h, hd⟩
    rw [h]
    exact ⟨hd, hd⟩
#print axioms BenchmarkEconomicModels.ownership_eq_debt_iff

/-- **NEGATIVE: matched primitives do not pin a common rate.** At `beta = 1 / 2` and
`growth = 3 / 2`, with production primitives `alpha = 1 / 2`, `prodA = 2`,
`delta = 1 / 4`, the Ramsey net rate is `1`, the golden net rate is `0` and the OLG net
rate is `1 / 2`. -/
theorem matched_rates_distinct_NEGATIVE :
    ramseyNetRate (1 / 2) 2 (1 / 2) (1 / 4) = 1 ∧
      goldNetRate (1 / 2) 2 (1 / 4) = 0 ∧
      olgNetRate (3 / 2) = 1 / 2 ∧
      ramseyNetRate (1 / 2) 2 (1 / 2) (1 / 4) ≠
        goldNetRate (1 / 2) 2 (1 / 4) ∧
      ramseyNetRate (1 / 2) 2 (1 / 2) (1 / 4) ≠ olgNetRate (3 / 2) ∧
      goldNetRate (1 / 2) 2 (1 / 4) ≠ olgNetRate (3 / 2) := by
  have hR : ramseyNetRate (1 / 2) 2 (1 / 2) (1 / 4) = 1 := by
    rw [ramsey_net_rate_eq (1 / 2) 2 (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  have hG : goldNetRate (1 / 2) 2 (1 / 4) = 0 :=
    gold_net_rate_zero (1 / 2) 2 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hO : olgNetRate (3 / 2) = 1 / 2 := by
    unfold olgNetRate
    norm_num
  exact ⟨hR, hG, hO, by rw [hR, hG]; norm_num,
    by rw [hR, hO]; norm_num, by rw [hG, hO]; norm_num⟩
#print axioms BenchmarkEconomicModels.matched_rates_distinct_NEGATIVE

/-- **NEGATIVE: the Ramsey and golden benchmarks do not coincide under discounting.**
For `beta < 1` and `delta > 0` the stocks differ and the net rates differ; coincidence
needs the boundary `beta = 1` of `equivalence_condition`. -/
theorem ramsey_ne_gold_NEGATIVE (alpha prodA beta delta : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) (hA : 0 < prodA)
    (hbeta : 0 < beta) (hbeta1 : beta < 1) (hdelta : 0 < delta) :
    ramseyStock alpha prodA beta delta ≠ goldStock alpha prodA delta ∧
      ramseyNetRate alpha prodA beta delta ≠
        goldNetRate alpha prodA delta := by
  constructor
  · have h := ramsey_below_gold alpha prodA beta delta
      halpha halpha1 hA hbeta hbeta1 hdelta
    exact ne_of_lt h
  · rw [gold_net_rate_zero alpha prodA delta halpha halpha1 hA hdelta]
    exact ne_of_gt (ramsey_net_rate_pos alpha prodA beta delta
      halpha halpha1 hA hbeta hbeta1 hdelta.le)
#print axioms BenchmarkEconomicModels.ramsey_ne_gold_NEGATIVE

/-- **NEGATIVE: equal expected payoff is not state-by-state equality.** Outputs `2` and
`4` with equal weights, ownership share `1 / 2`, fixed claim `3 / 2`: expected payoffs
agree, and the payoffs differ in both states. -/
theorem expected_equality_not_statewise_NEGATIVE :
    (1 / 2) * ownershipPayoff (1 / 2) 2 +
        (1 / 2) * ownershipPayoff (1 / 2) 4 = 3 / 2 ∧
      ownershipPayoff (1 / 2) 2 ≠ debtPayoff (3 / 2) 2 ∧
      ownershipPayoff (1 / 2) 4 ≠ debtPayoff (3 / 2) 4 := by
  unfold ownershipPayoff debtPayoff
  norm_num
#print axioms BenchmarkEconomicModels.expected_equality_not_statewise_NEGATIVE

/-- **NEGATIVE: without spanning, the contract budget is strictly smaller.** One
constant-payoff contract over two states, unit state prices, zero endowment: the bundle
`(1, -1)` is affordable in the Arrow-Debreu budget and reached by no contract portfolio,
since every contract payoff is constant across states. -/
theorem nonspanning_budget_NEGATIVE :
    (![1, -1] : Fin 2 → ℝ) ∈
        InterestFreeImpl.ADbudget (S := Fin 2) (fun _ => 1) (fun _ => 0) ∧
      (![1, -1] : Fin 2 → ℝ) ∉
        InterestFreeImpl.Abudget (J := Fin 1) (S := Fin 2) (fun _ => 1)
          (fun _ _ => 1) (fun _ => 0) := by
  constructor
  · show InterestFreeImpl.val (S := Fin 2) (fun _ => 1) ![1, -1] ≤
      InterestFreeImpl.val (S := Fin 2) (fun _ => 1) (fun _ => 0)
    unfold InterestFreeImpl.val
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  · rintro ⟨theta, hx, -⟩
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.add_apply, Pi.zero_apply, zero_add] at h0 h1
    unfold InterestFreeImpl.pay at h0 h1
    rw [Fin.sum_univ_one] at h0 h1
    simp at h0 h1
    linarith [h0, h1]
#print axioms BenchmarkEconomicModels.nonspanning_budget_NEGATIVE

/-- **NEGATIVE: the finance primitives differ at matched everything else**, at the
original stub numbers: a fixed claim of `3` against an ownership payoff of `2` (share
`1 / 2` of output `4`), shortfall `1`. -/
theorem equivalence_fails_NEGATIVE :
    debtPayoff 3 4 = 3 ∧ ownershipPayoff (1 / 2) 4 = 2 ∧
      debtPayoff 3 4 - ownershipPayoff (1 / 2) 4 = 1 ∧
      ownershipPayoff (1 / 2) 4 ≠ debtPayoff 3 4 := by
  unfold ownershipPayoff debtPayoff
  norm_num
#print axioms BenchmarkEconomicModels.equivalence_fails_NEGATIVE

/-- **Headline package: Ramsey, golden, Solow and OLG benchmarks at one primitive
tuple.** At any tuple in the standing ranges, with the OLG utility supplied: the Ramsey
Euler condition and rate formula, Ramsey below golden in stock and at most golden in
stationary consumption, the golden rate zero, the Solow share comparisons, and OLG
existence exactly under the Samuelson condition. -/
theorem headline_benchmarks (par : Params) (u : ℝ → ℝ)
    (hu : ∀ (c : ℝ), 0 < c → HasDerivAt u (c ^ (-par.sigma)) c)
    (halpha : 0 < par.alpha) (halpha1 : par.alpha < 1)
    (hA : 0 < par.prodA) (hbeta : 0 < par.beta) (hbeta1 : par.beta < 1)
    (hdelta : 0 < par.delta) (hgrowth : 0 < par.growth)
    (heYoung : 0 < par.eYoung) (heOld : 0 < par.eOld)
    (hsigma : 0 < par.sigma) (hshare : 0 < par.saveShare) :
    par.beta * grossReturn par.alpha par.prodA par.delta
          (ramseyStock par.alpha par.prodA par.beta par.delta) = 1 ∧
      ramseyNetRate par.alpha par.prodA par.beta par.delta =
        (1 - par.beta) / par.beta ∧
      0 < ramseyNetRate par.alpha par.prodA par.beta par.delta ∧
      goldNetRate par.alpha par.prodA par.delta = 0 ∧
      ramseyStock par.alpha par.prodA par.beta par.delta <
        goldStock par.alpha par.prodA par.delta ∧
      stationaryCons par.alpha par.prodA par.delta
          (ramseyStock par.alpha par.prodA par.beta par.delta) ≤
        stationaryCons par.alpha par.prodA par.delta
          (goldStock par.alpha par.prodA par.delta) ∧
      solowStock par.alpha par.prodA par.delta (par.alpha * par.beta) <
        goldStock par.alpha par.prodA par.delta ∧
      solowStock par.alpha par.prodA 1 (par.alpha * par.beta) =
        ramseyStock par.alpha par.prodA par.beta 1 ∧
      ((∃ (m : ℝ),
          OLGMoney.IsMonEq u par.beta par.growth par.eYoung par.eOld m) ↔
        OLGMoney.Samuelson par.sigma par.beta par.growth
          par.eYoung par.eOld) ∧
      ramseyStock par.alpha par.prodA par.beta par.delta ≠
        goldStock par.alpha par.prodA par.delta := by
  refine ⟨ramsey_euler par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta.le,
    ramsey_net_rate_eq par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta.le,
    ramsey_net_rate_pos par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta.le,
    gold_net_rate_zero par.alpha par.prodA par.delta
      halpha halpha1 hA hdelta,
    ramsey_below_gold par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta,
    ramsey_cons_le_gold par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta,
    (solow_ramsey_share_below_gold par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta).2,
    solow_ramsey_bridge par.alpha par.prodA par.beta,
    olg_exists_iff par.sigma par.beta par.growth par.eYoung par.eOld u hu
      hsigma hbeta hgrowth heYoung heOld,
    (ramsey_ne_gold_NEGATIVE par.alpha par.prodA par.beta par.delta
      halpha halpha1 hA hbeta hbeta1 hdelta).1⟩
#print axioms BenchmarkEconomicModels.headline_benchmarks

/-- **Headline package: incomplete markets and Arrow-Debreu at supplied state data.**
An equilibrium bond net rate trapped by the output range with markets clearing, the
tilted mean inside the output range, the spanning contract budget equal to the
Arrow-Debreu budget, and debt adding nothing to it. -/
theorem headline_market_benchmarks {S : Type*} [Fintype S]
    {I : Type*} [Fintype I] [Nonempty I] {J : Type*} [Fintype J]
    (pi Y : S → ℝ) (hpi : ∀ (s : S), 0 < pi s)
    (lo hi : S) (hlo : ∀ (s : S), Y lo ≤ Y s)
    (hhi : ∀ (s : S), Y s ≤ Y hi) (hlh : Y lo < Y hi)
    (hY0 : 0 < Y lo) (w sigma : I → ℝ)
    (hw : ∀ (i : I), 0 < w i) (hsigma : ∀ (i : I), 0 < sigma i)
    (u : I → ℝ → ℝ)
    (hu : ∀ (i : I) (c : ℝ), 0 < c →
      HasDerivAt (u i) (c ^ (-sigma i)) c)
    (q : S → ℝ) (D : J → S → ℝ) (omega : S → ℝ)
    (hD : InterestFreeImpl.Spans (J := J) (S := S) D) :
    (∃ (R : ℝ) (theta b : I → ℝ),
        Y lo - 1 < netRate R ∧ netRate R < Y hi - 1 ∧
          ∑ i, theta i = ∑ i, w i ∧ ∑ i, b i = 0) ∧
      (∀ (i : I), Y lo <
          IncompleteExistence.tm (S := S) pi Y (sigma i) ∧
        IncompleteExistence.tm (S := S) pi Y (sigma i) < Y hi) ∧
      InterestFreeImpl.Abudget (J := J) (S := S) q D omega =
        InterestFreeImpl.ADbudget (S := S) q omega ∧
      {x | ∃ (theta : J → ℝ) (b : ℝ),
          x = omega + InterestFreeImpl.pay (J := J) (S := S) D theta +
            (fun _ => b) ∧
            InterestFreeImpl.pcost (J := J) (S := S) q D theta +
              b * ∑ s, q s ≤ 0} =
        InterestFreeImpl.Abudget (J := J) (S := S) q D omega := by
  refine ⟨incomplete_net_rate_bounds (S := S) (I := I) pi Y hpi lo hi hlo
      hhi hlh hY0 w sigma hw hsigma u hu, fun i =>
      incomplete_tilted_between (S := S) pi Y (sigma i) hpi lo hi hlo hhi
        hlh hY0,
    ad_budget_eq (J := J) (S := S) q D omega hD,
    ad_debt_adds_nothing (J := J) (S := S) q D omega hD⟩
#print axioms BenchmarkEconomicModels.headline_market_benchmarks

/-- The witness primitive tuple: `alpha = beta = saveShare = 1 / 2`, `prodA = eYoung = 2`,
`delta = 1 / 4`, `growth = 3 / 2`, `eOld = sigma = 1`. -/
noncomputable def witnessParams : Params where
  alpha := 1 / 2
  prodA := 2
  beta := 1 / 2
  delta := 1 / 4
  growth := 3 / 2
  eYoung := 2
  eOld := 1
  sigma := 1
  saveShare := 1 / 2
#print axioms BenchmarkEconomicModels.witnessParams

/-- **Non-vacuity witness at explicit numbers.** Every headline hypothesis holds at
`witnessParams` with logarithmic utility, and the benchmark objects evaluate: Ramsey
stock `16 / 25` and stationary consumption `36 / 25`, golden stock `16` and stationary
consumption `4`, Solow stock at the golden share `16`, Ramsey net rate `1`, golden net
rate `0`, OLG net rate `1 / 2`, the Samuelson condition holds so a monetary equilibrium
exists, an incomplete-markets equilibrium rate lies in `(-1 / 2, 1)` at outputs
`(1 / 2, 2)`, and arrow ownership claims implement the Arrow-Debreu budget over two
states. -/
theorem witness_1359 :
    ramseyStock (1 / 2) 2 (1 / 2) (1 / 4) = 16 / 25 ∧
      stationaryCons (1 / 2) 2 (1 / 4)
          (ramseyStock (1 / 2) 2 (1 / 2) (1 / 4)) = 36 / 25 ∧
      goldStock (1 / 2) 2 (1 / 4) = 16 ∧
      stationaryCons (1 / 2) 2 (1 / 4) (goldStock (1 / 2) 2 (1 / 4)) = 4 ∧
      solowStock (1 / 2) 2 (1 / 4) (1 / 2) = 16 ∧
      ramseyNetRate (1 / 2) 2 (1 / 2) (1 / 4) = 1 ∧
      goldNetRate (1 / 2) 2 (1 / 4) = 0 ∧
      olgNetRate (3 / 2) = 1 / 2 ∧
      OLGMoney.Samuelson 1 (1 / 2) (3 / 2) 2 1 ∧
      (∃ (m : ℝ), OLGMoney.IsMonEq Real.log (1 / 2) (3 / 2) 2 1 m) ∧
      (∃ (R : ℝ) (theta b : Fin 2 → ℝ),
        (1 / 2 : ℝ) - 1 < netRate R ∧ netRate R < 2 - 1 ∧
          ∑ i : Fin 2, theta i = ∑ i : Fin 2, (fun _ => (1 : ℝ)) i ∧
          ∑ i : Fin 2, b i = 0) ∧
      InterestFreeImpl.Abudget (J := Fin 2) (S := Fin 2) (fun _ => 1)
          (InterestFreeImpl.arrow (S := Fin 2)) (fun _ => 1) =
        InterestFreeImpl.ADbudget (S := Fin 2) (fun _ => 1)
          (fun _ => 1) ∧
      (witnessParams.beta * grossReturn witnessParams.alpha
          witnessParams.prodA witnessParams.delta
          (ramseyStock witnessParams.alpha witnessParams.prodA
            witnessParams.beta witnessParams.delta) = 1) := by
  have hramsey : ramseyStock (1 / 2) 2 (1 / 2) (1 / 4) = 16 / 25 := by
    unfold ramseyStock DepreciationGolden.kstar_d
    rw [show ((1 : ℝ) / 2 * 2 * (1 / 2)) / (1 - (1 / 2) * (1 - 1 / 4)) =
          4 / 5 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hgold : goldStock (1 / 2) 2 (1 / 4) = 16 := by
    unfold goldStock GoldenCompare.kgold
    rw [show (1 : ℝ) / 2 * 2 / (1 / 4) = 4 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hsqrtRamsey : ((16 : ℝ) / 25) ^ ((1 : ℝ) / 2) = 4 / 5 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 * 4 by norm_num,
          Real.sqrt_mul_self (by norm_num)],
      show Real.sqrt (25 : ℝ) = 5 by
        rw [show (25 : ℝ) = 5 * 5 by norm_num,
          Real.sqrt_mul_self (by norm_num)]]
  have hsqrtGold : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [← Real.sqrt_eq_rpow,
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 * 4 by norm_num,
          Real.sqrt_mul_self (by norm_num)]]
  have hsamuelson : OLGMoney.Samuelson 1 (1 / 2) (3 / 2) 2 1 := by
    rw [samuelson_unit_curvature (1 / 2) (3 / 2) 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have holg : ∃ (m : ℝ),
      OLGMoney.IsMonEq Real.log (1 / 2) (3 / 2) 2 1 m := by
    have hiff := olg_exists_iff 1 (1 / 2) (3 / 2) 2 1 Real.log
      (fun c hc => log_hasDeriv c hc)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hiff.mpr hsamuelson
  have hincomplete : ∃ (R : ℝ) (theta b : Fin 2 → ℝ),
      (1 / 2 : ℝ) - 1 < netRate R ∧ netRate R < 2 - 1 ∧
        ∑ i : Fin 2, theta i = ∑ i : Fin 2, (fun _ => (1 : ℝ)) i ∧ ∑ i : Fin 2, b i = 0 := by
    have h := incomplete_net_rate_bounds (S := Fin 2) (I := Fin 2)
      (fun _ => 1 / 2) ![1 / 2, 2]
      (fun s => by norm_num) 0 1
      (fun s => by fin_cases s <;> simp <;> norm_num)
      (fun s => by fin_cases s <;> simp <;> norm_num)
      (by simp) (by simp; norm_num)
      (fun _ => 1) (fun _ => 1)
      (fun i => by norm_num) (fun i => by norm_num)
      (fun _ => Real.log)
      (fun i c hc => log_hasDeriv c hc)
    obtain ⟨R, theta, b, h1, h2, h3, h4⟩ := h
    refine ⟨R, theta, b, ?_, ?_, h3, h4⟩
    · have h1' : (1 / 2 : ℝ) - 1 < netRate R := h1
      exact h1'
    · have h2' : netRate R < 2 - 1 := h2
      exact h2'
  have hheadline := headline_benchmarks witnessParams Real.log
    (fun c hc => log_hasDeriv c hc)
    (by norm_num [witnessParams]) (by norm_num [witnessParams])
    (by norm_num [witnessParams]) (by norm_num [witnessParams])
    (by norm_num [witnessParams]) (by norm_num [witnessParams])
    (by norm_num [witnessParams]) (by norm_num [witnessParams])
    (by norm_num [witnessParams]) (by norm_num [witnessParams])
    (by norm_num [witnessParams])
  refine ⟨hramsey, ?_, hgold, ?_, ?_,
    matched_rates_distinct_NEGATIVE.1,
    matched_rates_distinct_NEGATIVE.2.1,
    matched_rates_distinct_NEGATIVE.2.2.1,
    hsamuelson, holg, hincomplete,
    ad_arrow_budget_eq (S := Fin 2) (fun _ => 1) (fun _ => 1),
    hheadline.1⟩
  · unfold stationaryCons
    rw [hramsey, hsqrtRamsey]
    norm_num
  · unfold stationaryCons
    rw [hgold, hsqrtGold]
    norm_num
  · rw [solow_eq_gold_of_share_eq_alpha (1 / 2) 2 (1 / 4)]
    exact hgold
#print axioms BenchmarkEconomicModels.witness_1359

end BenchmarkEconomicModels
