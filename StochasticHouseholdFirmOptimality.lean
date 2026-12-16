/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticContextFromChoices
import StochasticWorkerOwnerGEPartialDepreciation
import StochasticComputeCapitalPolicy
import StochasticFiniteCRRA
import MaximumTheorem

/-!
# Stochastic household-firm optimality (Stage 1335)

Milestone 4, target 1335. The base has the pieces in separate
packages: Stage 1190 makes the firm replacement policy
state-contingent, Stage 1193 joins worker-owners pathwise under
shocks, Stage 1278 derives clearing state prices from CRRA
household choices over state-contingent budgets, and Stage 1279
derives the stochastic context state by state from Stage 1255
choices. The gap named for this stage is the join: joint
household-firm policies from state-contingent budgets in one
package, and the identification of the Stage 1278 state prices
with the Stage 1255 unit-cost slack price, which Stage 1279
explicitly left unidentified.

**Route.** Household optimality is Stage 1278 demand membership,
named `HouseholdOptimal`; from it the budget inequality, utility
maximality over the capped state-contingent budget, the aggregate
budget inequality and the Walras inequality are derived here, and
clearing selections are extracted from Stage 1278 existence as an
explicit family of household plans (`household_clearing_exists`),
not only as an aggregate excess vector. The firm leg is Stage
1190's Markov replacement policy packaged with its band bounds
(`FirmPolicyBounds`): admissibility, the invariant band on every
history and the replacement trichotomy are derived for any policy
in the package. Stage 1193's pathwise clearing and income
exhaustion are joined as the worker-owner leg. The headline
`joint_stochastic_optimality` puts one supplied package
(`JointPackage`) through all legs at once: household plans optimal
and clearing at derived state prices, derived context consistent
and clearing at unit cost in every state (Stage 1279), firm policy
in its band with the trichotomy on every history, and the Walras
inequality for the clearing plans.

**Price identification, exact form.** Stage 1278 prices lie on the
simplex (`∑ s, q s = 1`); the Stage 1255 slack price is the scalar
unit cost in every state. Literal identification `q s = unitCost`
is therefore the wrong statement, and with at least two states
`q s = 1` in every state is impossible on the simplex
(`negative_no_literal_unit_cost_identification`). The correct
notion is identification up to scale, `IdentifiedUpToScale`: it
holds if and only if the state price is constant across states and
positive somewhere (`identified_iff_constant`), and on the simplex
it forces `q s = 1 / card S` in every state with scale
`1 / (card S * unitCost)` (`simplex_identified_scale`). So the two
price objects agree exactly when state prices carry no
state-contingent variation, and then only after the simplex
normalisation is undone. Whether clearing state prices are in
fact constant is not derived; see Status.

**Supplied vs derived.** Supplied, packaged in `JointPackage` and
named field by field: the Stage 1278 economy and its validity,
the canonical parameters and validity, the governance menu, the
domain bounds, the per-state derived selection with per-state
domain membership (successor adequacy in every reachable state)
and per-state Stage 1255 regimes, the technology shock process,
the firm replacement policy and its band bounds. The coupling
between the Stage 1278 economy and the derived context is only
the shared state and type index sets: no identification of
endowments with derived expenditure, income or funds is supplied
or derived. Derived here: budget, maximality, aggregate budget
and Walras inequalities from household optimality; existence of
optimal clearing household plans with the floor regime split;
complementary slackness at exact Walras value; firm admissibility,
band invariance and trichotomy from the policy bounds; the
worker-owner clearing and exhaustion join; the exact
identification-up-to-scale characterisation and its simplex
consequence; and the headline join.

**Results.**

* `HouseholdOptimal`, `excessOf`, `JointHouseholdClearing`:
  household optimality as explicit plans, aggregate excess, and
  optimality plus statewise clearing.
* `household_optimal_budget`, `household_optimal_utility_max`,
  `aggregate_budget_of_household_optimal`,
  `walras_of_household_optimal`: budget, maximality, aggregate
  budget and Walras inequalities derived from optimality.
* `household_clearing_exists`: clearing state prices and an
  explicit optimal plan family clearing statewise, floor regime
  split retained. `clearing_complementary_slackness`: at exact
  Walras value, price times excess vanishes in every state.
* `FirmPolicyBounds`, `firm_policy_admissible`,
  `firm_policy_band`, `firm_policy_trichotomy`: the firm leg
  (Stage 1190); `worker_owner_pathwise`: Stage 1193 clearing and
  income exhaustion on every history.
* `IdentifiedUpToScale`, `identified_iff_constant`,
  `simplex_identified_scale`, `constant_simplex_price`: the
  price-identification characterisation above.
* `JointPackage`, `joint_stochastic_optimality` (headline): one
  supplied package, all legs derived together, including the
  conditional conclusion that identification up to scale with
  unit cost forces the uniform price `1 / card S`.
* NEGATIVEs: `negative_no_literal_unit_cost_identification`
  (simplex prices cannot equal `1` in every state with at least
  two states); `negative_no_statewise_joint_optimum` (flipped
  return ranking, no allocation optimal in both states, Stage
  1190); `negative_splits_not_pinned` (optimal clearing splits
  free, Stage 1278); `negative_expected_not_pathwise` (Stage
  1279); `negative_zero_price_no_extension` (Stage 1278).
* `joint_witness`: non-vacuity; see its doc comment.

**Built on.** Stage 1278 (`Economy`, `Valid`, `demandOf`,
`aggregateExcessDemand`, `walras_inequality`,
`stochastic_crra_equilibrium_exists`, `complementary_slackness`,
`existence_not_uniqueness`, `zero_price_no_extension`,
`witnessEconomy`, `crra_witness`), Stage 1279
(`StochasticDerivedSelection`, `ctxOfStochastic`,
`PathwiseConsistent`, `stochastic_consistency`,
`stochastic_derived_clearing`,
`expected_context_not_pathwise_context`,
`stochastic_context_witness`), Stage 1255 (`DerivedRegime` with
its `hucost` field, unit-cost clearing), Stage 1190 (`Policy`,
`stepKc`, `pathKc`, `grossReturnC`, `policy_admissible`,
`band_invariant_compute`, `replacement_policy_trichotomy`,
`no_statewise_return_equalisation`), Stage 1193 (`StochGE`,
`outPath`, `clearing_every_history`,
`incomes_exhaust_every_history`), Stage 257 `MaximumTheorem`
(`val`, `budget`, `demand`, `simplex`, `demand_subset`).

**Status: PARTIAL.** The join is proved for a supplied package,
but three things remain supplied or open, and they are the
stage. First, the coupling: the Stage 1278 economy and the
Stage 1255 derived context share only index sets here; deriving
endowments, budgets and funds from the canonical derived context
(so household optimality is optimality at canonical incomes) is
not done. Second, price identification: the exact condition is
characterised (constancy across states, scale forced by the
simplex), but constancy of clearing state prices is not derived
from choices, and the NEGATIVE shows the literal form is false;
a genuinely state-contingent clearing price is not identified
with unit cost. Third, firm optimality: the policy is supplied
with band bounds and its feasibility, admissibility and
trichotomy are derived, but the policy is not derived as a firm
best response to the clearing state prices, and the Stage 1190
NEGATIVE bounds what statewise joint optimality could mean.
Per-state domain membership and regimes remain supplied, as in
Stage 1279. Draft, not yet compiled; CI is the first compiler.
Manifest, lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** That separate household and firm optima are
jointly optimal statewise; that clearing state prices are
constant, equal unit cost, or are unique; that household plans
are unique; welfare optimality; any number about a real economy.
-/

noncomputable section

namespace StochasticHouseholdFirmOptimality

open Finset
open DynamicComputeEquilibriumState

variable {S I κ J P ι : Type*} [Fintype S] [Nonempty S] [Fintype I]
  [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  [Nonempty I] [Nonempty J] [Fintype ι]

/-- Household optimality at state prices `q`: every type's plan
is a Stage 1278 demand selection, utility-maximal over its capped
state-contingent budget. -/
def HouseholdOptimal (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ) : Prop :=
  ∀ i : I, c i ∈ StochasticFiniteCRRA.demandOf E i q

#print axioms StochasticHouseholdFirmOptimality.HouseholdOptimal

/-- Aggregate excess of a household plan family: total plans minus
total endowments, state by state. -/
def excessOf (E : StochasticFiniteCRRA.Economy S I)
    (c : I → S → ℝ) : S → ℝ :=
  (∑ i, c i) - ∑ i, E.ω i

#print axioms StochasticHouseholdFirmOptimality.excessOf

/-- Joint household clearing: every type optimal at `q` and
aggregate excess nonpositive in every state. Clearing is
statewise, not in expectation. -/
def JointHouseholdClearing (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ) : Prop :=
  HouseholdOptimal E q c ∧ ∀ s : S, excessOf E c s ≤ 0

#print axioms StochasticHouseholdFirmOptimality.JointHouseholdClearing

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Optimal plans respect the state-contingent budget.** Each
type's plan lies in the capped box and its value at state prices
does not exceed the value of its endowment. Derived from Stage
1278 demand membership via Stage 257 `demand_subset`. -/
theorem household_optimal_budget
    (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ)
    (hc : HouseholdOptimal E q c) (i : I) :
    (∀ s : S, 0 ≤ c i s ∧ c i s ≤ E.M)
      ∧ MaximumTheorem.val q.1 (c i)
        ≤ MaximumTheorem.val q.1 (E.ω i) :=
  MaximumTheorem.demand_subset (E.U i) E.M (E.ω i) q
    (show c i ∈ MaximumTheorem.demand (E.U i) E.M (E.ω i) q
      from hc i)

#print axioms StochasticHouseholdFirmOptimality.household_optimal_budget

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Optimal plans maximise utility over the budget.** No bundle
in the capped state-contingent budget gives any type higher
utility than its optimal plan. This is the argmax content of
Stage 1278 demand, stated at plan level. -/
theorem household_optimal_utility_max
    (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ)
    (hc : HouseholdOptimal E q c) (i : I) (y : S → ℝ)
    (hy : y ∈ MaximumTheorem.budget E.M (E.ω i) q.1) :
    E.U i y ≤ E.U i (c i) :=
  (hc i).2 y hy

#print axioms StochasticHouseholdFirmOptimality.household_optimal_utility_max

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Aggregate budget inequality.** Summing the per-type budget
inequalities: total plan value at state prices does not exceed
total endowment value. -/
theorem aggregate_budget_of_household_optimal
    (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ)
    (hc : HouseholdOptimal E q c) :
    (∑ i, MaximumTheorem.val q.1 (c i))
      ≤ ∑ i, MaximumTheorem.val q.1 (E.ω i) :=
  Finset.sum_le_sum fun i _ =>
    (household_optimal_budget E q c hc i).2

#print axioms StochasticHouseholdFirmOptimality.aggregate_budget_of_household_optimal

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Walras inequality for optimal plans.** The value of
aggregate excess at state prices is nonpositive. The plan family
is an aggregate excess demand selection in Stage 1278's sense, so
Stage 1278 `walras_inequality` applies. -/
theorem walras_of_household_optimal
    {E : StochasticFiniteCRRA.Economy S I}
    (hV : StochasticFiniteCRRA.Valid E)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ)
    (hc : HouseholdOptimal E q c) :
    (∑ s, q.1 s * excessOf E c s) ≤ 0 :=
  StochasticFiniteCRRA.walras_inequality (S := S) (I := I) hV q
    (excessOf E c) ⟨c, hc, rfl⟩

#print axioms StochasticHouseholdFirmOptimality.walras_of_household_optimal

omit [DecidableEq I] [Nonempty I] in
/-- **Optimal clearing household plans exist.** Stage 1278
existence, extracted at plan level: clearing state prices and an
explicit family of optimal plans clearing statewise, with the
floor regime split retained — either every price exceeds the
floor or some price is at most the floor and truncation binds. -/
theorem household_clearing_exists
    {E : StochasticFiniteCRRA.Economy S I}
    (hV : StochasticFiniteCRRA.Valid E) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ c : I → S → ℝ,
      JointHouseholdClearing E q c
        ∧ ((∀ s : S, E.qmin < q.1 s)
          ∨ (∃ s : S, q.1 s ≤ E.qmin)) := by
  obtain ⟨q, x, hx, hclear, hfloor⟩ :=
    StochasticFiniteCRRA.stochastic_crra_equilibrium_exists
      (S := S) (I := I) hV
  obtain ⟨c, hc, hxeq⟩ := hx
  refine ⟨q, c, ⟨hc, fun s => ?_⟩, hfloor⟩
  show ((∑ i, c i) - ∑ i, E.ω i) s ≤ 0
  rw [← hxeq]
  exact hclear s

#print axioms StochasticHouseholdFirmOptimality.household_clearing_exists

omit [Nonempty S] [DecidableEq I] [Nonempty I] in
/-- **Complementary slackness at exact Walras value.** If optimal
clearing plans have Walras value exactly zero, price times excess
vanishes in every state (Stage 1278). Budget exhaustion, which
would give the exact value, is not claimed in general. -/
theorem clearing_complementary_slackness
    (E : StochasticFiniteCRRA.Economy S I)
    (q : ↥(MaximumTheorem.simplex S)) (c : I → S → ℝ)
    (hclear : JointHouseholdClearing E q c)
    (hwal : (∑ s, q.1 s * excessOf E c s) = 0) :
    ∀ s : S, q.1 s * excessOf E c s = 0 :=
  StochasticFiniteCRRA.complementary_slackness (S := S) (I := I) (_E := E)
    q (excessOf E c) hclear.2 hwal

#print axioms StochasticHouseholdFirmOptimality.clearing_complementary_slackness

/-- Firm policy bounds, supplied: outflow rates in
`[δlo, δhi] ⊂ (0, 1)` in every state and policy investment in
`[Ilo, Ihi]` with `0 ≤ Ilo`. Each field carries its own type on
its own line. The policy itself is supplied, not derived as a
best response; see Status. -/
structure FirmPolicyBounds
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) where
  Ilo : ℝ
  Ihi : ℝ
  δlo : ℝ
  δhi : ℝ
  hδlo : 0 < δlo
  hδle : δlo ≤ δhi
  hδhi : δhi < 1
  hδ : ∀ s : S, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s
    ∧ ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi
  hIlo : 0 ≤ Ilo
  hIhi : Ilo ≤ Ihi
  hI : ∀ (s : S) (Kc : ℝ), Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi

#print axioms StochasticHouseholdFirmOptimality.FirmPolicyBounds

omit [Fintype S] [Nonempty S] in
/-- **Firm policies are admissible; future-peeking rules are
not.** A Markov policy composed with any admissible stock process
is admissible in Stage 1040's sense, and a rule whose date-`t`
choice differs on two histories agreeing up to `t` is not
admissible (Stage 1190). -/
theorem firm_policy_admissible
    (π : StochasticComputeCapitalPolicy.Policy S)
    (κstock : ℕ → (ℕ → S) → ℝ)
    (hκ : StochasticEconomy.Admissible κstock) :
    StochasticEconomy.Admissible
        (fun (t : ℕ) (h : ℕ → S) => π (h t) (κstock t h))
      ∧ ∀ (π' : ℕ → (ℕ → S) → ℝ) (t : ℕ) (h h' : ℕ → S),
          (∀ u : ℕ, u ≤ t → h u = h' u) → π' t h ≠ π' t h' →
          ¬ StochasticEconomy.Admissible π' :=
  StochasticComputeCapitalPolicy.policy_admissible (S := S)
    π κstock hκ

#print axioms StochasticHouseholdFirmOptimality.firm_policy_admissible

omit [Nonempty S] in
/-- **Invariant band for compute capital (pathwise).** Under the
supplied policy bounds, a stock starting in
`[Ilo / δhi, Ihi / δlo]` stays there on every history, and never
vanishes when `Ilo > 0` (Stage 1190). -/
theorem firm_policy_band
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (B : FirmPolicyBounds tech π) (h : ℕ → S) (Kc0 : ℝ)
    (hK0 : B.Ilo / B.δhi ≤ Kc0 ∧ Kc0 ≤ B.Ihi / B.δlo) :
    ∀ t : ℕ, B.Ilo / B.δhi
        ≤ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
      ∧ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
        ≤ B.Ihi / B.δlo
      ∧ (0 < B.Ilo
        → 0 < StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t) :=
  StochasticComputeCapitalPolicy.band_invariant_compute (S := S)
    tech π h Kc0 B.Ilo B.Ihi B.δlo B.δhi B.hδlo B.hδle B.hδhi
    B.hδ B.hIlo B.hIhi B.hI hK0

#print axioms StochasticHouseholdFirmOptimality.firm_policy_band

omit [Nonempty S] in
/-- **Replacement trichotomy under the firm policy (pathwise).**
At each date the stock is held, shrinks or grows exactly as
policy investment equals, falls short of, or exceeds the
state-contingent replacement requirement; a mean-depreciation
rule runs a shortfall of exactly `(δcS tech s - δbar) * Kc`,
positive exactly in above-mean states (Stage 1190). -/
theorem firm_policy_trichotomy
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (h : ℕ → S) (Kc0 : ℝ) (n : ℕ) :
    (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 (n + 1)
        = StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n ↔
      π (h n) (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
        = ComputeTechnologyMarkovShocks.requiredS tech
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
            (h n))
    ∧ (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 (n + 1)
        < StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n ↔
      0 < ComputeTechnologyMarkovShocks.requiredS tech
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
            (h n)
        - π (h n)
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n))
    ∧ (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n
        < StochasticComputeCapitalPolicy.pathKc tech π h Kc0
            (n + 1) ↔
      ComputeTechnologyMarkovShocks.requiredS tech
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
            (h n)
        - π (h n)
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
        < 0)
    ∧ (∀ δbar : ℝ,
        ComputeTechnologyMarkovShocks.requiredS tech
            (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
            (h n)
          - δbar
            * StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n
        = (ComputeTechnologyMarkovShocks.δcS tech (h n) - δbar)
          * StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
    ∧ (∀ δbar : ℝ,
        0 < StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n →
        δbar < ComputeTechnologyMarkovShocks.δcS tech (h n) →
        0 < ComputeTechnologyMarkovShocks.requiredS tech
              (StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n)
              (h n)
          - δbar
            * StochasticComputeCapitalPolicy.pathKc tech π h Kc0 n) :=
  StochasticComputeCapitalPolicy.replacement_policy_trichotomy
    (S := S) tech π h Kc0 n

#print axioms StochasticHouseholdFirmOptimality.firm_policy_trichotomy

omit [Nonempty S] in
/-- **Worker-owner leg (pathwise).** Rent, wage and compute
payments exhaust output in shares `α`, `1 - α - γ`, `γ` at every
date of every history, household compute demand clears in every
state, and capital, incomes and goods clear along the history
(Stage 1193). Clearing at mean demand is not claimed. -/
theorem worker_owner_pathwise
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ (h : ℕ → S) (t : ℕ), 0 < E.K h t)
    (hL : ∀ (h : ℕ → S) (t : ℕ), 0 < E.L h t)
    (hC : ∀ (h : ℕ → S) (t : ℕ), 0 < E.C h t)
    (hα : 0 < E.α) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h : ℕ → S) (t : ℕ) :
    ((∀ (h' : ℕ → S) (t' : ℕ),
      ComputeAugmentedProduction.rentC (E.tech.A (h' t')) E.α E.γ
          (E.K h' t') (E.L h' t') (E.C h' t') * E.K h' t'
        = E.α
          * StochasticWorkerOwnerGEPartialDepreciation.outPath
              E h' t' ∧
      ComputeAugmentedProduction.wageC (E.tech.A (h' t')) E.α E.γ
          (E.K h' t') (E.L h' t') (E.C h' t') * E.L h' t'
        = (1 - E.α - E.γ)
          * StochasticWorkerOwnerGEPartialDepreciation.outPath
              E h' t' ∧
      ComputeAugmentedProduction.rC (E.tech.A (h' t')) E.α E.γ
          (E.K h' t') (E.L h' t') (E.C h' t') * E.C h' t'
        = E.γ
          * StochasticWorkerOwnerGEPartialDepreciation.outPath
              E h' t' ∧
      ComputeAugmentedProduction.rentC (E.tech.A (h' t')) E.α E.γ
          (E.K h' t') (E.L h' t') (E.C h' t') * E.K h' t'
        + ComputeAugmentedProduction.wageC (E.tech.A (h' t')) E.α
            E.γ (E.K h' t') (E.L h' t') (E.C h' t') * E.L h' t'
        + ComputeAugmentedProduction.rC (E.tech.A (h' t')) E.α E.γ
            (E.K h' t') (E.L h' t') (E.C h' t') * E.C h' t'
        = StochasticWorkerOwnerGEPartialDepreciation.outPath
            E h' t') ∧
    ∀ s : S, HouseholdComputeDemand.HouseholdDemand θ p
        (E.demand.e s)
        (HouseholdComputeDemand.goodsDemand θ (E.demand.e s))
        (ComputeDemandMarkovProcess.qty θ p E.demand s) ∧
      p * ComputeDemandMarkovProcess.qty θ p E.demand s
        = ComputeDemandMarkovProcess.spend θ E.demand s)
    ∧ (∑ i, StochasticOwnerWorkerGE.kap E.tech.A E.α E.β E.K0 h
          E.H i t
        = StochasticOwnerWorkerGE.Kh E.tech.A E.α E.β E.K0 h t ∧
      ∑ i, StochasticOwnerWorkerGE.inc E.tech.A E.α E.β E.K0 h
          E.H i t
        = StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h t ∧
      ∑ i, StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h
          E.H i t
        + StochasticOwnerWorkerGE.Kh E.tech.A E.α E.β E.K0 h
            (t + 1)
        = StochasticOwnerWorkerGE.Yh E.tech.A E.α E.β E.K0 h t) :=
  ⟨StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
      (S := S) (ι := ι) (θ := θ) (p := p) E hθ0 hθ1 hp hK hL hC,
    StochasticWorkerOwnerGEPartialDepreciation.incomes_exhaust_every_history
      (S := S) (ι := ι) E hα hβ hK0 h t⟩

#print axioms StochasticHouseholdFirmOptimality.worker_owner_pathwise

/-- Identification of a state price with a scalar price `u` up to
scale: some positive scale `lam` with `q s = lam * u` in every
state. The scale absorbs the simplex normalisation of Stage 1278
prices against the Stage 1255 unit-cost slack price. -/
def IdentifiedUpToScale (q : S → ℝ) (u : ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ s : S, q s = lam * u

#print axioms StochasticHouseholdFirmOptimality.IdentifiedUpToScale

omit [Fintype S] in
/-- **Identification up to scale is constancy.** At a positive
scalar price, a state price is identified up to scale if and only
if it is constant across states and positive somewhere. Any
genuine state-contingent variation in clearing prices breaks the
identification with unit cost; nothing weaker suffices and
nothing stronger is needed. -/
theorem identified_iff_constant (q : S → ℝ) (u : ℝ) (hu : 0 < u) :
    IdentifiedUpToScale q u
      ↔ (∀ s t : S, q s = q t) ∧ ∃ s : S, 0 < q s := by
  constructor
  · rintro ⟨lam, hlam, hq⟩
    obtain ⟨s0⟩ := ‹Nonempty S›
    exact ⟨fun s t => by rw [hq s, hq t],
      s0, by rw [hq s0]; exact mul_pos hlam hu⟩
  · rintro ⟨hconst, s0, hs0⟩
    refine ⟨q s0 / u, div_pos hs0 hu, fun s => ?_⟩
    rw [hconst s s0, div_mul_cancel₀ _ hu.ne']

#print axioms StochasticHouseholdFirmOptimality.identified_iff_constant

/-- **Simplex identification forces the uniform price.** If a
simplex state price is identified up to scale with a positive
scalar price `u`, the scale is `1 / (card S * u)` and the price
is `1 / card S` in every state: the simplex normalisation leaves
no freedom once constancy holds. -/
theorem simplex_identified_scale (q : S → ℝ) (u : ℝ) (hu : 0 < u)
    (hq : q ∈ MaximumTheorem.simplex S)
    (hid : IdentifiedUpToScale q u) :
    (∀ s : S, q s = 1 / (Fintype.card S : ℝ))
      ∧ ∃ lam : ℝ, 0 < lam ∧ lam = 1 / ((Fintype.card S : ℝ) * u)
        ∧ ∀ s : S, q s = lam * u := by
  obtain ⟨lam, hlam, hqs⟩ := hid
  have hcard : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card S : ℝ) * (lam * u) = 1 := by
    have h1 : (∑ s, q s) = ∑ _s : S, lam * u :=
      Finset.sum_congr rfl fun s _ => hqs s
    rw [hq.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    exact h1.symm
  refine ⟨fun s => ?_, lam, hlam, ?_, hqs⟩
  · rw [hqs s, eq_div_iff hcard.ne']
    calc lam * u * (Fintype.card S : ℝ)
        = (Fintype.card S : ℝ) * (lam * u) := by ring
      _ = 1 := hsum
  · rw [eq_div_iff (mul_pos hcard hu).ne']
    calc lam * ((Fintype.card S : ℝ) * u)
        = (Fintype.card S : ℝ) * (lam * u) := by ring
      _ = 1 := hsum

#print axioms StochasticHouseholdFirmOptimality.simplex_identified_scale

/-- **Constant simplex prices are uniform.** A state price with
no state-contingent variation on the simplex is `1 / card S` in
every state. -/
theorem constant_simplex_price (q : S → ℝ)
    (hconst : ∀ s t : S, q s = q t)
    (hq : q ∈ MaximumTheorem.simplex S) :
    ∀ s : S, q s = 1 / (Fintype.card S : ℝ) := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  have hcard : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card S : ℝ) * q s0 = 1 := by
    have h1 : (∑ s, q s) = ∑ _s : S, q s0 :=
      Finset.sum_congr rfl fun s _ => hconst s s0
    rw [hq.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    exact h1.symm
  intro s
  rw [hconst s s0, eq_div_iff hcard.ne']
  calc q s0 * (Fintype.card S : ℝ)
      = (Fintype.card S : ℝ) * q s0 := by ring
    _ = 1 := hsum

#print axioms StochasticHouseholdFirmOptimality.constant_simplex_price

/-- The supplied joint package: Stage 1278 economy and validity,
canonical parameters and validity, menu, domain bounds, per-state
derived selection with domain membership and regimes, technology
process, firm policy and its bounds. Each field carries its own
type on its own line. The coupling between the economy and the
derived context is the shared index sets only; see Status. -/
structure JointPackage (S I κ J P : Type*) [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [DecidableEq J] [Nonempty I] [Nonempty J] where
  E : StochasticFiniteCRRA.Economy S I
  hV : StochasticFiniteCRRA.Valid E
  par : ComputeEquilibriumParams I κ J
  V : ParamsValid par
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  b : InvariantDomainAndTruncation.DomainBounds
  sd : StochasticContextFromChoices.StochasticDerivedSelection
    S I P J
  hs : ∀ s : S, sd.state s
    ∈ InvariantDomainAndTruncation.InvariantStates par menu b
  hbK : 0 < b.Kmin
  hbKc : 0 ≤ b.Kcmin
  hr : ∀ s : S, EndogenousDateConsistency.DerivedRegime par b
    (sd.state s) (sd.sel s)
  tech : ComputeTechnologyMarkovShocks.TechShock S
  π : StochasticComputeCapitalPolicy.Policy S
  bounds : FirmPolicyBounds tech π

#print axioms StochasticHouseholdFirmOptimality.JointPackage

/-- **Headline: joint stochastic household-firm optimality.**
For one supplied package: household plans optimal at derived
clearing state prices and clearing statewise, with the floor
regime split; the derived context consistent in every state and
clearing at unit cost in every state; the firm policy stock in
its invariant band on every history with the replacement
trichotomy at every date; the Walras inequality for the clearing
plans; and, conditionally, identification up to scale with unit
cost forces the uniform price. Constancy of the clearing price
is the supplied-or-open content isolated by
`identified_iff_constant`, not a conclusion. -/
theorem joint_stochastic_optimality (G : JointPackage S I κ J P) :
    ∃ q : ↥(MaximumTheorem.simplex S), ∃ c : I → S → ℝ,
      JointHouseholdClearing G.E q c
      ∧ ((∀ s : S, G.E.qmin < q.1 s)
        ∨ (∃ s : S, q.1 s ≤ G.E.qmin))
      ∧ StochasticContextFromChoices.PathwiseConsistent
          G.par G.b G.sd
      ∧ (∀ s : S,
          ComputeMarketClearingMap.ClearingSelection G.par
            (InvariantDomainAndTruncation.truncationOf G.par G.b)
            (StochasticContextFromChoices.ctxOfStochastic
              G.par G.sd s)
            (G.sd.state s).toDynamicState
            (JointComputeFactorChoice.unitCost G.par.q G.par.a))
      ∧ (∀ (h : ℕ → S) (Kc0 : ℝ),
          G.bounds.Ilo / G.bounds.δhi ≤ Kc0
            ∧ Kc0 ≤ G.bounds.Ihi / G.bounds.δlo →
          ∀ t : ℕ, G.bounds.Ilo / G.bounds.δhi
              ≤ StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 t
            ∧ StochasticComputeCapitalPolicy.pathKc
                G.tech G.π h Kc0 t
              ≤ G.bounds.Ihi / G.bounds.δlo
            ∧ (0 < G.bounds.Ilo
              → 0 < StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 t))
      ∧ (∀ (h : ℕ → S) (Kc0 : ℝ) (n : ℕ),
          (StochasticComputeCapitalPolicy.pathKc G.tech G.π h Kc0
              (n + 1)
            = StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                Kc0 n ↔
            G.π (h n)
                (StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h Kc0 n)
              = ComputeTechnologyMarkovShocks.requiredS G.tech
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n) (h n))
          ∧ (StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                Kc0 (n + 1)
              < StochasticComputeCapitalPolicy.pathKc G.tech G.π h
                  Kc0 n ↔
            0 < ComputeTechnologyMarkovShocks.requiredS G.tech
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n) (h n)
              - G.π (h n)
                  (StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h Kc0 n)))
      ∧ (∑ s, q.1 s * excessOf G.E c s) ≤ 0
      ∧ (IdentifiedUpToScale q.1
            (JointComputeFactorChoice.unitCost G.par.q G.par.a) →
          ∀ s : S, q.1 s = 1 / (Fintype.card S : ℝ)) := by
  obtain ⟨q, c, hclear, hfloor⟩ :=
    household_clearing_exists (S := S) (I := I) G.hV
  obtain ⟨s0⟩ := ‹Nonempty S›
  have hucost : 0
      < JointComputeFactorChoice.unitCost G.par.q G.par.a :=
    (G.hr s0).hucost
  refine ⟨q, c, hclear, hfloor,
    StochasticContextFromChoices.stochastic_consistency
      (S := S) (I := I) (κ := κ) (J := J) (P := P)
      G.par G.V G.menu G.b G.sd G.hs G.hbK G.hbKc G.hr,
    fun s => (StochasticContextFromChoices.stochastic_derived_clearing
      (S := S) (I := I) (κ := κ) (J := J) (P := P)
      G.par G.V G.menu G.b G.sd G.hs G.hbK G.hbKc G.hr s).1,
    fun h Kc0 hK0 => firm_policy_band G.tech G.π G.bounds h Kc0 hK0,
    fun h Kc0 n =>
      ⟨(firm_policy_trichotomy G.tech G.π h Kc0 n).1,
        (firm_policy_trichotomy G.tech G.π h Kc0 n).2.1⟩,
    walras_of_household_optimal (S := S) (I := I) G.hV q c
      hclear.1,
    fun hid => (simplex_identified_scale q.1
      (JointComputeFactorChoice.unitCost G.par.q G.par.a) hucost
      q.2 hid).1⟩

#print axioms StochasticHouseholdFirmOptimality.joint_stochastic_optimality

omit [Nonempty S] in
/-- **NEGATIVE: literal identification is false.** With at least
two states, no simplex state price equals `1` in every state:
the simplex sum would be the number of states. Identification
with unit cost can only be up to scale, and only under constancy
(`identified_iff_constant`). -/
theorem negative_no_literal_unit_cost_identification
    (q : S → ℝ) (hq : q ∈ MaximumTheorem.simplex S)
    (hcard : 2 ≤ Fintype.card S) :
    ¬ ∀ s : S, q s = 1 := by
  intro hq1
  have hsum : (∑ s, q s) = (Fintype.card S : ℝ) := by
    have h1 : (∑ s, q s) = ∑ _s : S, (1 : ℝ) :=
      Finset.sum_congr rfl fun s _ => hq1 s
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [hq.2] at hsum
  have hcard' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hcard
  linarith

#print axioms StochasticHouseholdFirmOptimality.negative_no_literal_unit_cost_identification

omit [Nonempty S] in
/-- **NEGATIVE: no statewise joint optimum across flipped
states.** When the compute return ranking flips across two
states, no single allocation is optimal in both: the all-goods
corner is forced in one state and the all-compute corner in the
other (Stage 1190). Joint household-firm optimality across
states survives only in expectation. -/
theorem negative_no_statewise_joint_optimum
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (p q Rg F : ℝ) (s₁ s₂ : S) (hF : 0 < F)
    (h1 : StochasticComputeCapitalPolicy.grossReturnC p q tech s₁
      < Rg)
    (h2 : Rg
      < StochasticComputeCapitalPolicy.grossReturnC p q tech s₂) :
    ¬ ∃ x : ℝ, 0 ≤ x ∧ x ≤ F ∧
      (∀ y : ℝ, 0 ≤ y → y ≤ F →
        HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (StochasticComputeCapitalPolicy.grossReturnC
              p q tech s₁) F y
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (StochasticComputeCapitalPolicy.grossReturnC
              p q tech s₁) F x) ∧
      (∀ y : ℝ, 0 ≤ y → y ≤ F →
        HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (StochasticComputeCapitalPolicy.grossReturnC
              p q tech s₂) F y
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
            Rg (StochasticComputeCapitalPolicy.grossReturnC
              p q tech s₂) F x) :=
  StochasticComputeCapitalPolicy.no_statewise_return_equalisation
    (S := S) tech p q Rg F s₁ s₂ hF h1 h2

#print axioms StochasticHouseholdFirmOptimality.negative_no_statewise_joint_optimum

/-- **NEGATIVE: optimal clearing splits are not pinned.** Two
identical types at uniform prices: aggregate excess demand is
exactly zero under two distinct optimal type splits (Stage
1278). Household optimality plus clearing does not select a
unique joint plan. -/
theorem negative_splits_not_pinned :
    ∃ E : StochasticFiniteCRRA.Economy (Fin 2) (Fin 2),
      StochasticFiniteCRRA.Valid E
      ∧ ∃ q : ↥(MaximumTheorem.simplex (Fin 2)),
        ∃ c d : Fin 2 → Fin 2 → ℝ, c ≠ d
          ∧ (∀ i : Fin 2, c i ∈ StochasticFiniteCRRA.demandOf E i q)
          ∧ (∀ i : Fin 2, d i ∈ StochasticFiniteCRRA.demandOf E i q)
          ∧ (∑ i, c i) - ∑ i, E.ω i = 0
          ∧ (∑ i, d i) - ∑ i, E.ω i = 0 :=
  StochasticFiniteCRRA.existence_not_uniqueness

#print axioms StochasticHouseholdFirmOptimality.negative_splits_not_pinned

/-- **NEGATIVE: expected consistency is not pathwise.** Two
states with equal weight: expected cash positive, insolvent mass
`1 / 2`, law and pathwise solvency false (Stage 1279). The
headline pathwise quantifiers cannot be weakened to expectation
hypotheses. -/
theorem negative_expected_not_pathwise :
    StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun s : Fin 2 => if s = 0 then 3 else -1)
      ∧ StochasticComputeSolvency.insolventMass
          (fun _ : Fin 2 => 1 / 2)
          (fun s : Fin 2 => if s = 0 then 3 else -1) = 1 / 2
      ∧ ¬ StochasticComputeSolvency.LawSolvent
          (fun _ : Fin 2 => 1 / 2)
          (fun s : Fin 2 => if s = 0 then 3 else -1)
      ∧ ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) (_t : ℕ) =>
            if h 0 = 0 then (3 : ℝ) else -1) :=
  StochasticContextFromChoices.expected_context_not_pathwise_context

#print axioms StochasticHouseholdFirmOptimality.negative_expected_not_pathwise

/-- **NEGATIVE: zero price and full taste are boundaries.**
Demand blows up as price tends to zero and the interior best
response is empty at full taste `θ = 1` (Stage 1278): the price
floor and taste interiority in supplied validity are essential
hypotheses for household optimality, not technicalities. -/
theorem negative_zero_price_no_extension {θ e : ℝ}
    (hθ : 0 < θ) (he : 0 < e) {p : ℝ} (hp : 0 < p) :
    (∀ B : ℝ, ∃ p' : ℝ, 0 < p' ∧
      B < HouseholdComputeDemand.computeDemand θ p' e)
      ∧ HouseholdBestResponseCorrespondence.householdDemandBR
          1 p e = ∅ :=
  StochasticFiniteCRRA.zero_price_no_extension
    (θ := θ) (e := e) (p := p) hθ he hp

#print axioms StochasticHouseholdFirmOptimality.negative_zero_price_no_extension

/-- **Non-vacuity witness.** The Stage 1278 witness economy and
the Stage 1279 witness context, joined with an explicit
two-state technology process (outflow rate `1 / 4` in each state)
and the constant replacement policy `π s Kc = 1` in its band
`[4, 4]`, form a `JointPackage`, and the headline applies to it:
optimal clearing household plans, pathwise consistent derived
context clearing at unit cost, firm stock in band. Numerically,
the uniform price on two states is identified up to scale with
unit cost `1` at scale `1 / 2`, equals `1 / card (Fin 2)`, and
literal identification fails. Every headline hypothesis holds
in the instance; nothing is vacuous. -/
theorem joint_witness :
    (∃ G : JointPackage (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit,
      ∃ q : ↥(MaximumTheorem.simplex (Fin 2)),
        ∃ c : Fin 1 → Fin 2 → ℝ,
          JointHouseholdClearing G.E q c
          ∧ StochasticContextFromChoices.PathwiseConsistent
              G.par G.b G.sd
          ∧ (∀ (h : ℕ → Fin 2) (t : ℕ),
              G.bounds.Ilo / G.bounds.δhi
                ≤ StochasticComputeCapitalPolicy.pathKc
                    G.tech G.π h 4 t
              ∧ StochasticComputeCapitalPolicy.pathKc
                  G.tech G.π h 4 t
                ≤ G.bounds.Ihi / G.bounds.δlo))
    ∧ IdentifiedUpToScale (S := Fin 2) (fun _ : Fin 2 => 1 / 2) 1
    ∧ (∀ _s : Fin 2, (1 / 2 : ℝ)
        = 1 / (Fintype.card (Fin 2) : ℝ))
    ∧ ¬ ∀ s : Fin 2, (fun _ : Fin 2 => (1 / 2 : ℝ)) s = 1 := by
  obtain ⟨par, V, menu, b, sd, hValidW, hs, hbK, hbKc, hr,
    _hcons, _hexp⟩ :=
    StochasticContextFromChoices.stochastic_context_witness
  let tech : ComputeTechnologyMarkovShocks.TechShock (Fin 2) :=
    { P := fun _ _ => 1 / 2
      hP := ⟨fun _ _ => by norm_num, fun s => by
        rw [Fin.sum_univ_two]; norm_num⟩
      A := fun _ => 1
      hA := fun _ => by norm_num
      δw := fun _ => 1 / 4
      δr := fun _ => 0
      δo := fun _ => 0
      hδ := fun _ => ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩ }
  let G : JointPackage (Fin 2) (Fin 1) (Fin 1) (Fin 1) Unit :=
    { E := StochasticFiniteCRRA.witnessEconomy
      hV := hValidW
      par := par
      V := V
      menu := menu
      b := b
      sd := sd
      hs := hs
      hbK := hbK
      hbKc := hbKc
      hr := hr
      tech := tech
      π := fun _ _ => 1
      bounds :=
        { Ilo := 1
          Ihi := 1
          δlo := 1 / 4
          δhi := 1 / 4
          hδlo := by norm_num
          hδle := by norm_num
          hδhi := by norm_num
          hδ := fun s => by
            show (1 : ℝ) / 4 ≤ 1 / 4 + 0 + 0
              ∧ 1 / 4 + 0 + 0 ≤ 1 / 4
            constructor <;> norm_num
          hIlo := by norm_num
          hIhi := by norm_num
          hI := fun s Kc => ⟨le_rfl, le_rfl⟩ } }
  obtain ⟨q, c, hclear, _hfloor, hcons, _hunit, hband, _htri,
    _hwal, _hid⟩ := joint_stochastic_optimality G
  refine ⟨⟨G, q, c, hclear, hcons, fun h t => ?_⟩,
    ⟨1 / 2, by norm_num, fun s => by norm_num⟩,
    fun s => by norm_num [Fintype.card_fin],
    fun h => by
      have h0 := h 0
      norm_num at h0⟩
  have hinit : G.bounds.Ilo / G.bounds.δhi ≤ (4 : ℝ)
      ∧ (4 : ℝ) ≤ G.bounds.Ihi / G.bounds.δlo := by
    show (1 : ℝ) / (1 / 4) ≤ 4 ∧ (4 : ℝ) ≤ 1 / (1 / 4)
    constructor <;> norm_num
  exact ⟨(hband h 4 hinit t).1, (hband h 4 hinit t).2.1⟩

#print axioms StochasticHouseholdFirmOptimality.joint_witness

end StochasticHouseholdFirmOptimality

end
