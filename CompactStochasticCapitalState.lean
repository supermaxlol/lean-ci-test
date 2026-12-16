/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticFiniteCRRA
import ComputeCapitalInvariantLaw

/-!
# Compact stochastic capital state space (Stage 1332)

Milestone 4, target 1332. The stochastic closure so far lives on
two truncated objects: Stage 1278 puts state prices on the
truncated simplex `StochasticFiniteCRRA.StatePriceDomain`, and
Stage 1281 puts compute capital on a finite grid
`ComputeCapitalInvariantLaw.CapitalGrid`, with the continuum
capital law on `ℝ` left OPEN and a NEGATIVE recording that
stationary grid laws alone give no refinement limit, because
grid points can escape to infinity. The gap named for this
stage is the missing middle object: a continuum capital state
space that is compact, so that escape is impossible by
construction, together with an exact account of what
compactness does and does not buy.

**Route.** Capital is capped: `capitalDomain c = [0, c.Kmax]`,
reserve likewise, and the stochastic state is the product
`stateDomain S c = S × [0, c.Kmax] × [0, c.Rmax]` with `S`
finite discrete. The cap is supplied data, never derived: no
theorem below produces `c.Kmax` from the economy, and
`negative_unbounded_not_compact` records that the uncapped
half-line is not compact, so some cap must be imposed from
outside. What is derived is everything that then follows.
The domain is compact and nonempty, every sequence of states
has a convergent subsequence with limit in the domain
(sequential compactness, the tightness substitute a fixed cap
provides), and continuous objectives attain their extrema on
it. Invariance of the capital interval under the Stage 1190
policy step is not a compactness gift
(`negative_compact_not_invariant`): it is derived here from a
supplied outflow floor `d ≤ δcS tech s` in every shock state
together with a supplied investment cap `π s K ≤ d * c.Kmax`,
the invariant-band mechanism Stage 1190 named as needing
supplied investment bounds. Under those two supplied bounds
every realised capital path stays in the domain at every date
on every shock history. Finite grids from Stage 1281 embed:
grid points under the cap lie in the domain, grid means under
any law lie in the domain, an invariant grid law exists with
mean capital in the domain, and a sequence of grid laws all
under one fixed cap has means with a convergent subsequence —
the exact point where Stage 1281's escaping-grid NEGATIVE is
blocked, and only there: `escaping_grids_boundary` transports
that NEGATIVE verbatim, so without a fixed cap nothing here
rescues refinement. Finally the capital interval joins the
Stage 1278 truncated state-price simplex in one compact
convex nonempty joint domain, so capital and state prices
live on a single compact set for the stochastic equilibrium
stages that follow.

**Results.**

* `capitalDomain`, `reserveDomain`, `stateDomain`,
  `capitalPriceDomain`: the capped capital interval, the
  capped reserve interval, the stochastic state space
  `S × capital × reserve`, and the joint capital / state-price
  domain. Definitions only; the caps are supplied.
* `capitalDomain_geometry`, `stateDomain_compact_nonempty`:
  the capital interval is compact, convex and nonempty, and
  so is the state space (compactness and nonemptiness; the
  shock factor is discrete, so no convexity is claimed for
  the product with `S`).
* `capitalPriceDomain_geometry`: the joint capital /
  state-price domain is compact, convex and nonempty,
  composing Stage 1278 `statePriceDomain_geometry`. The
  price floor must not exceed the uniform price, as there.
* `stateDomain_sequential`: every sequence of states in the
  domain has a subsequence converging to a state in the
  domain. Escape to infinity inside a fixed cap is
  impossible; this is the tightness the cap buys.
* `stateDomain_attains_max`, `stateDomain_attains_min`: a
  continuous objective on the state space attains its
  maximum and its minimum. Attainment only; no optimality
  of any economic objective is claimed.
* `Invariant`, `InvestmentBounded`,
  `invariant_of_investmentBounded`: invariance of the capital
  interval under the Stage 1190 step, the supplied outflow
  floor and investment cap, and the derivation of the first
  from the second. The bounds are hypotheses, scored as
  supplied; the implication is the derived content.
* `path_mem_capitalDomain`, `statePath_mem_stateDomain`:
  under invariance, the Stage 1190 capital path stays in the
  capital domain at every date on every shock history, and
  the realised state path stays in the state domain.
  Pathwise statements, in the Stage 1192 sense.
* `grid_points_mem`, `gridMean_mem_capitalDomain`,
  `grid_stationary_mean_mem`: Stage 1281 grids under the cap
  embed in the domain; the mean of grid capital under any
  law lies in the domain; and an invariant grid law exists
  (Stage 1281 `grid_stationary_exists`) whose mean capital
  lies in the domain. Stationary-law statements.
* `gridMean_subseq_of_fixed_cap`: grid laws whose points all
  lie under one fixed cap have means with a convergent
  subsequence, limit in the domain. Fixed-cap tightness for
  means; not convergence of the laws themselves.
* `compact_stochastic_capital_state` (headline): from
  supplied caps, outflow floor, investment cap, a grid under
  the cap and an admissible price floor, all of the above
  hold at once for one economy: compact nonempty state
  space, sequential compactness, pathwise invariance on
  every history, an invariant grid law with mean in the
  domain, and a compact convex nonempty joint capital /
  state-price domain.
* `negative_unbounded_not_compact` (NEGATIVE): the uncapped
  capital half-line `[0, ∞)` is not compact. A cap is
  necessary for compactness and cannot be derived from
  nonnegativity; it is supplied or the stage has no object.
* `negative_compact_not_invariant` (NEGATIVE): for every
  valid cap there is a policy whose step leaves the capital
  domain from zero capital. Compactness of the domain does
  not imply invariance under the transition; the investment
  cap in `InvestmentBounded` cannot be dropped.
* `negative_cap_choice_matters` (NEGATIVE): one step of one
  policy lands inside the domain at cap `2` and outside it
  at cap `1`. The cap is a modelling choice with
  consequences for which transitions are admissible, exactly
  as the Stage 1281 projection rule was; no canonical cap
  is derived or claimed.
* `escaping_grids_boundary` (NEGATIVE, transported): Stage
  1281 `refinement_boundary` verbatim — escaping singleton
  grids carry stationary laws whose means have no finite
  limit. A fixed cap blocks this for means
  (`gridMean_subseq_of_fixed_cap`); without one, compactness
  of each approximating domain separately gives nothing.
* `compact_state_witness` (non-vacuity witness): the Stage
  1281 two-state instance — kernel `p = 1 / 4`, `q = 1 / 2`,
  outflow rate `1 / 2`, constant investment `1 / 4`, grid
  `{0, 1}` — at caps `Kmax = Rmax = 1`, outflow floor
  `d = 1 / 2` and price floor `qmin = 1 / 4`. Every
  hypothesis of the headline holds with numbers, invariance
  is derived, the explicit invariant grid law has mean
  capital `1 / 2` in the domain, and an explicit state and
  capital / price pair lie in their domains.

**Built on.** Stage 1188 `ComputeTechnologyMarkovShocks.TechShock`
and `δcS` (shock kernel and state-contingent outflow); Stage
1190 `StochasticComputeCapitalPolicy.Policy`, `stepKc` and
`pathKc` (Markov replacement policy and its path); Stage 1278
`StochasticFiniteCRRA.StatePriceDomain` and
`statePriceDomain_geometry` (truncated state-price simplex);
Stage 1281 `ComputeCapitalInvariantLaw.CapitalGrid`,
`gridMean`, `grid_stationary_exists`, `refinement_boundary`
and the two-state witness `witnessTech`, `witnessPolicy`,
`witnessGrid`, `two_state_grid_witness`; Stage 1110
`MarkovStationary.Law` and Stage 1047
`InvariantLaws.Stationary`, reached through Stage 1281.
New content over Stages 1278 and 1281: the continuum capped
capital state space itself, its compactness and sequential
compactness, the invariant band derived from outflow floor
and investment cap, pathwise confinement on every history,
the embedding of grids and grid means, fixed-cap tightness
for grid means, and the joint capital / state-price domain.
Stage 1281 already had the finite grid and its invariant law;
that is composed, not repeated.

**Status: PARTIAL.** The continuum state space is formulated
and its compactness, sequential compactness, invariance band
and grid embedding are derived. The caps, the outflow floor,
the investment cap, the grid and the price floor are all
supplied: no cap is derived from economic or institutional
constraints (that is the Stage 1322 / 1323 domain gap, in
stochastic form), and whether an optimal or equilibrium
policy respects the investment cap is not proved. There is
still no invariant law on the continuum domain: existence
here is the Stage 1281 finite-grid law, and passing from
grid laws to a continuum law needs the tightness and Feller
control named for Stage 1333, of which fixed-cap tightness
for means is only the first, weakest piece. Draft, not yet
compiled; CI compiles the integrated library.

**Supplied:** the caps `c.Kmax` and `c.Rmax`; the technology
shocks and replacement policy; the outflow floor `d` and the
investment cap `π s K ≤ d * c.Kmax`; the finite grid and its
projection rule; the state-price floor `qmin`. **Derived:**
compactness, convexity and nonemptiness of the domains;
sequential compactness; attainment of continuous extrema;
invariance of the capital interval from the supplied bounds;
pathwise confinement; grid embedding and mean confinement;
fixed-cap subsequential convergence of grid means; the
boundaries.

**Not claimed.** A canonical or economically derived cap; an
invariant law on the continuum domain, or convergence of
grid laws to one; uniqueness or convergence of any law
without a supplied ergodicity hypothesis (Stage 1281
`grid_stationary_not_unique_not_convergent` stands);
invariance under policies violating the investment cap;
that equilibrium or optimal investment respects the cap;
pathwise solvency or reproduction from stationary-law mean
confinement; any number about a real economy.
-/

namespace CompactStochasticCapitalState

open Filter Topology

variable {S G : Type*} [Fintype S] [Nonempty S] [Fintype G]
  [TopologicalSpace S] [DiscreteTopology S]

/-- Supplied caps for the continuum state space: a capital
ceiling and a reserve ceiling. Both are modelling choices;
`negative_cap_choice_matters` records that different caps
allow different transitions, and no cap is derived below. -/
structure Caps where
  Kmax : ℝ
  Rmax : ℝ

#print axioms CompactStochasticCapitalState.Caps

/-- Valid caps are strictly positive, so both intervals below
are nondegenerate. Positivity is a hypothesis on supplied
data, scored as supplied. -/
structure CapsValid (c : Caps) : Prop where
  hK : 0 < c.Kmax
  hR : 0 < c.Rmax

#print axioms CompactStochasticCapitalState.CapsValid

/-- The capped capital domain: the continuum interval
`[0, c.Kmax]` replacing both the Stage 1281 finite grid
points and the uncapped half-line, which is not compact
(`negative_unbounded_not_compact`). -/
def capitalDomain (c : Caps) : Set ℝ :=
  Set.Icc 0 c.Kmax

#print axioms CompactStochasticCapitalState.capitalDomain

/-- The capped reserve domain `[0, c.Rmax]`. Reserve carries
no transition in this stage; it is capped so the joint state
is compact, and its dynamics belong to the solvency stages. -/
def reserveDomain (c : Caps) : Set ℝ :=
  Set.Icc 0 c.Rmax

#print axioms CompactStochasticCapitalState.reserveDomain

/-- The compact stochastic capital state space: shock state,
capped capital and capped reserve. The shock factor is
finite discrete, so the product is compact; convexity is
claimed only for the capital / reserve box and the joint
capital / price domain, never across shock states. -/
def stateDomain (S : Type*) [TopologicalSpace S] (c : Caps) :
    Set (S × ℝ × ℝ) :=
  Set.univ ×ˢ (capitalDomain c ×ˢ reserveDomain c)

#print axioms CompactStochasticCapitalState.stateDomain

/-- The joint capital / state-price domain: capped capital
times the Stage 1278 truncated state-price simplex. One
compact convex set carrying both the stock and its state
prices, for the stochastic equilibrium stages. -/
def capitalPriceDomain (S : Type*) [Fintype S] (c : Caps)
    (qmin : ℝ) : Set (ℝ × (S → ℝ)) :=
  capitalDomain c ×ˢ
    StochasticFiniteCRRA.StatePriceDomain (S := S) qmin

#print axioms CompactStochasticCapitalState.capitalPriceDomain

/-- **Capital interval geometry.** The capped capital domain
is compact, convex and nonempty. Compactness is the whole
point of the cap; convexity is what fixed-point arguments
on the interval will consume. -/
theorem capitalDomain_geometry (c : Caps) (hc : CapsValid c) :
    IsCompact (capitalDomain c) ∧ Convex ℝ (capitalDomain c) ∧
      (capitalDomain c).Nonempty := by
  refine ⟨isCompact_Icc, convex_Icc 0 c.Kmax, ⟨0, ?_⟩⟩
  exact ⟨le_refl 0, hc.hK.le⟩

#print axioms CompactStochasticCapitalState.capitalDomain_geometry

omit [DiscreteTopology S] in
/-- **State space geometry.** The stochastic state space is
compact and nonempty: finite discrete shocks, capped
capital, capped reserve. No convexity across shock states
is claimed. -/
theorem stateDomain_compact_nonempty (c : Caps)
    (hc : CapsValid c) :
    IsCompact (stateDomain S c) ∧ (stateDomain S c).Nonempty := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  refine ⟨isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc),
    ⟨(s0, 0, 0), Set.mem_univ s0, ⟨le_refl 0, hc.hK.le⟩,
      ⟨le_refl 0, hc.hR.le⟩⟩⟩

#print axioms CompactStochasticCapitalState.stateDomain_compact_nonempty

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- **Joint capital / price geometry.** Capped capital times
the Stage 1278 truncated state-price simplex is compact,
convex and nonempty, as soon as the price floor does not
exceed the uniform price. The price legs are Stage 1278
`statePriceDomain_geometry`, composed, not re-proved. -/
theorem capitalPriceDomain_geometry (c : Caps) (hc : CapsValid c)
    {qmin : ℝ} (hqmin : qmin ≤ 1 / (Fintype.card S : ℝ)) :
    IsCompact (capitalPriceDomain S c qmin) ∧
      Convex ℝ (capitalPriceDomain S c qmin) ∧
      (capitalPriceDomain S c qmin).Nonempty := by
  obtain ⟨hconv, hcomp, ⟨q, hq⟩⟩ :=
    StochasticFiniteCRRA.statePriceDomain_geometry (S := S) hqmin
  refine ⟨isCompact_Icc.prod hcomp,
    (convex_Icc 0 c.Kmax).prod hconv, ⟨(0, q), ?_, hq⟩⟩
  exact ⟨le_refl 0, hc.hK.le⟩

#print axioms CompactStochasticCapitalState.capitalPriceDomain_geometry

omit [DiscreteTopology S] in
/-- **Sequential compactness of the state space.** Every
sequence of stochastic states in the domain has a subsequence
converging to a state in the domain. This is the tightness a
fixed cap buys: mass cannot escape to infinity, so
subsequential limits exist. It is not convergence of the
whole sequence, and it says nothing about laws. -/
theorem stateDomain_sequential (c : Caps) (hc : CapsValid c)
    (x : ℕ → S × ℝ × ℝ)
    (hx : ∀ n : ℕ, x n ∈ stateDomain S c) :
    ∃ a : S × ℝ × ℝ, a ∈ stateDomain S c ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 a) := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (stateDomain_compact_nonempty (S := S) c hc).1.tendsto_subseq hx
  exact ⟨a, ha, φ, hφ, hlim⟩

#print axioms CompactStochasticCapitalState.stateDomain_sequential

omit [DiscreteTopology S] in
/-- **Attainment of maxima on the state space.** A continuous
objective on the compact state space attains its maximum at
some state in the domain. Attainment only: whether any
economic objective is continuous, and whether its maximiser
is an equilibrium object, are separate supplied questions. -/
theorem stateDomain_attains_max (c : Caps) (hc : CapsValid c)
    (f : S × ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∃ a : S × ℝ × ℝ, a ∈ stateDomain S c ∧
      ∀ x : S × ℝ × ℝ, x ∈ stateDomain S c → f x ≤ f a := by
  obtain ⟨a, ha, hmax⟩ :=
    (stateDomain_compact_nonempty (S := S) c hc).1.exists_isMaxOn
      (stateDomain_compact_nonempty (S := S) c hc).2 hf.continuousOn
  exact ⟨a, ha, fun x hx => hmax hx⟩

#print axioms CompactStochasticCapitalState.stateDomain_attains_max

omit [DiscreteTopology S] in
/-- **Attainment of minima on the state space.** The dual of
`stateDomain_attains_max`, for cost and shortfall objectives.
Same scope: attainment, not optimality of any named
economic objective. -/
theorem stateDomain_attains_min (c : Caps) (hc : CapsValid c)
    (f : S × ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∃ a : S × ℝ × ℝ, a ∈ stateDomain S c ∧
      ∀ x : S × ℝ × ℝ, x ∈ stateDomain S c → f a ≤ f x := by
  obtain ⟨a, ha, hmin⟩ :=
    (stateDomain_compact_nonempty (S := S) c hc).1.exists_isMinOn
      (stateDomain_compact_nonempty (S := S) c hc).2 hf.continuousOn
  exact ⟨a, ha, fun x hx => hmin hx⟩

#print axioms CompactStochasticCapitalState.stateDomain_attains_min

/-- Invariance of the capital domain under the Stage 1190
policy step: from every shock state and every capped stock,
the successor stock is capped. This is the property
compactness alone does not give
(`negative_compact_not_invariant`); below it is derived from
supplied bounds, never assumed silently. -/
def Invariant
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps) :
    Prop :=
  ∀ (s : S) (K : ℝ), K ∈ capitalDomain c →
    StochasticComputeCapitalPolicy.stepKc tech π s K
      ∈ capitalDomain c

#print axioms CompactStochasticCapitalState.Invariant

/-- The supplied bounds behind the invariant band: total
outflow is at least `d` in every shock state, and policy
investment is nonnegative and at most `d * c.Kmax` at every
capped stock. Both legs are hypotheses on supplied data.
Stage 1190 named exactly this dependence: the invariant band
needs supplied investment bounds, and whether an optimal
policy respects them is not proved here. -/
structure InvestmentBounded
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (d : ℝ) : Prop where
  outflow_floor : ∀ s : S,
    d ≤ ComputeTechnologyMarkovShocks.δcS tech s
  investment_nonneg : ∀ (s : S) (K : ℝ),
    K ∈ capitalDomain c → 0 ≤ π s K
  investment_cap : ∀ (s : S) (K : ℝ),
    K ∈ capitalDomain c → π s K ≤ d * c.Kmax

#print axioms CompactStochasticCapitalState.InvestmentBounded

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] in
/-- **The invariant band, derived.** An outflow floor `d`
together with the investment cap `d * c.Kmax` makes the
capital domain invariant under the Stage 1190 step: the
surviving stock is at most `(1 - d) * c.Kmax`, investment
adds at most `d * c.Kmax`, and the sum is the cap. The lower
bound uses outflow below one (Stage 1188) and nonnegative
investment. The bounds are supplied; the invariance is
derived. Dropping the investment cap breaks it
(`negative_compact_not_invariant`). -/
theorem invariant_of_investmentBounded
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (_hc : CapsValid c) {d : ℝ}
    (hb : InvestmentBounded tech π c d) :
    Invariant tech π c := by
  intro s K hK
  obtain ⟨hK0, hK1⟩ := hK
  have hδlt : ComputeTechnologyMarkovShocks.δcS tech s < 1 := by
    have hδ := tech.hδ s
    unfold ComputeTechnologyMarkovShocks.δcS
    linarith [hδ.2.2.2]
  have hdlt : d < 1 := lt_of_le_of_lt (hb.outflow_floor s) hδlt
  have hsurv : (1 - ComputeTechnologyMarkovShocks.δcS tech s) * K
      ≤ (1 - d) * c.Kmax := by
    apply mul_le_mul _ hK1 hK0 (by linarith)
    linarith [hb.outflow_floor s]
  have hsplit : (1 - d) * c.Kmax + d * c.Kmax = c.Kmax := by ring
  unfold StochasticComputeCapitalPolicy.stepKc
  constructor
  · exact add_nonneg
      (mul_nonneg (by linarith) hK0)
      (hb.investment_nonneg s K ⟨hK0, hK1⟩)
  · have hcap := hb.investment_cap s K ⟨hK0, hK1⟩
    linarith

#print axioms CompactStochasticCapitalState.invariant_of_investmentBounded

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] in
/-- **Pathwise confinement of capital.** Under invariance,
the Stage 1190 capital path starting in the domain stays in
the domain at every date, on every shock history. Pathwise
in the Stage 1192 sense: no law, no expectation, no
almost-sure qualifier. -/
theorem path_mem_capitalDomain
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (hinv : Invariant tech π c) (h : ℕ → S) {K0 : ℝ}
    (hK0 : K0 ∈ capitalDomain c) :
    ∀ n : ℕ,
      StochasticComputeCapitalPolicy.pathKc tech π h K0 n
        ∈ capitalDomain c := by
  intro n
  induction n with
  | zero => exact hK0
  | succ n ih =>
    rw [StochasticComputeCapitalPolicy.pathKc]
    exact hinv (h n) _ ih

#print axioms CompactStochasticCapitalState.path_mem_capitalDomain

/-- The realised state path: realised shock, Stage 1190
capital path, and reserve held at its initial level. Reserve
dynamics are not part of this stage; the path records that
capped capital plus capped reserve is a state in the domain
at every date. -/
def statePath
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (h : ℕ → S) (K0 R0 : ℝ) : ℕ → S × ℝ × ℝ :=
  fun n : ℕ =>
    (h n, StochasticComputeCapitalPolicy.pathKc tech π h K0 n, R0)

#print axioms CompactStochasticCapitalState.statePath

omit [Nonempty S] [DiscreteTopology S] in
/-- **Pathwise confinement of the state.** Under invariance,
a state path starting with capped capital and capped reserve
lies in the state domain at every date, on every shock
history. Combined with `stateDomain_sequential`, every such
path has a convergent subsequence of states; convergence of
the path itself is not claimed. -/
theorem statePath_mem_stateDomain
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (hinv : Invariant tech π c) (h : ℕ → S) {K0 R0 : ℝ}
    (hK0 : K0 ∈ capitalDomain c) (hR0 : R0 ∈ reserveDomain c) :
    ∀ n : ℕ, statePath tech π h K0 R0 n ∈ stateDomain S c := by
  intro n
  exact ⟨Set.mem_univ (h n),
    path_mem_capitalDomain tech π c hinv h hK0 n, hR0⟩

#print axioms CompactStochasticCapitalState.statePath_mem_stateDomain

omit [Fintype G] in
/-- **Grid points embed in the domain.** A Stage 1281 grid
whose points lie under the cap has every point in the
capital domain: grid nonnegativity is Stage 1281's
`point_nonneg`, the ceiling is the supplied cap bound. The
finite grid is a subset of the continuum domain, not a
replacement for it. -/
theorem grid_points_mem (c : Caps)
    (grid : ComputeCapitalInvariantLaw.CapitalGrid G)
    (hgrid : ∀ g : G, grid.point g ≤ c.Kmax) :
    ∀ g : G, grid.point g ∈ capitalDomain c :=
  fun g => ⟨grid.point_nonneg g, hgrid g⟩

#print axioms CompactStochasticCapitalState.grid_points_mem

/-- **Grid means are confined.** Under any law, the Stage
1281 mean of grid capital for a grid under the cap lies in
the capital domain. Stationary-law quantity: confinement of
the mean is not pathwise confinement and not solvency. -/
theorem gridMean_mem_capitalDomain (c : Caps)
    (grid : ComputeCapitalInvariantLaw.CapitalGrid G)
    (hgrid : ∀ g : G, grid.point g ≤ c.Kmax)
    (μ : G → ℝ) (hμ : MarkovStationary.Law μ) :
    ComputeCapitalInvariantLaw.gridMean μ grid
      ∈ capitalDomain c := by
  constructor
  · unfold ComputeCapitalInvariantLaw.gridMean
    exact Finset.sum_nonneg fun g _ =>
      mul_nonneg (hμ.1 g) (grid.point_nonneg g)
  · calc ComputeCapitalInvariantLaw.gridMean μ grid
        = ∑ g, μ g * grid.point g := rfl
      _ ≤ ∑ g, μ g * c.Kmax :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (hgrid g) (hμ.1 g)
      _ = c.Kmax := by rw [← Finset.sum_mul, hμ.2, one_mul]

#print axioms CompactStochasticCapitalState.gridMean_mem_capitalDomain

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- **An invariant grid law with confined mean.** Stage 1281
`grid_stationary_exists` composed with the cap: some law on
(shock, grid point) pairs is invariant for the induced grid
kernel, and its mean capital — summed over pairs — lies in
the capital domain. Existence is Stage 1281's finite-grid
result; a continuum invariant law is not claimed, and
uniqueness needs a supplied ergodicity hypothesis. -/
theorem grid_stationary_mean_mem [DecidableEq G] [Nonempty G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (grid : ComputeCapitalInvariantLaw.CapitalGrid G)
    (hgrid : ∀ g : G, grid.point g ≤ c.Kmax) :
    ∃ μ : S × G → ℝ, MarkovStationary.Law μ ∧
      InvariantLaws.Stationary
        (ComputeCapitalInvariantLaw.gridKernel tech π grid) μ ∧
      (∑ a, μ a * grid.point a.2) ∈ capitalDomain c := by
  obtain ⟨μ, hμ, hstat, hbound⟩ :=
    ComputeCapitalInvariantLaw.grid_stationary_exists
      (S := S) (G := G) tech π grid
  refine ⟨μ, hμ, hstat, ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hμ.1 a) (grid.point_nonneg a.2)
  · have habs := hbound c.Kmax fun g =>
      abs_le.mpr ⟨by linarith [grid.point_nonneg g, hgrid g], hgrid g⟩
    exact le_trans (le_abs_self _) habs

#print axioms CompactStochasticCapitalState.grid_stationary_mean_mem

/-- **Fixed-cap tightness for grid means.** A sequence of
grids and laws whose points all lie under one fixed cap has
means with a subsequence converging to a point of the
capital domain. This is exactly where Stage 1281's
escaping-grid NEGATIVE is blocked: the cap must be fixed
before the sequence is taken. Convergence of the laws
themselves, and any continuum limit law, need the tightness
and Feller control of Stage 1333 and are not claimed. -/
theorem gridMean_subseq_of_fixed_cap (c : Caps) (hc : CapsValid c)
    (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid G)
    (μ : ℕ → G → ℝ)
    (hgrid : ∀ (n : ℕ) (g : G), (grid n).point g ≤ c.Kmax)
    (hμ : ∀ n : ℕ, MarkovStationary.Law (μ n)) :
    ∃ L : ℝ, L ∈ capitalDomain c ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto
          (fun n : ℕ =>
            ComputeCapitalInvariantLaw.gridMean (μ (φ n))
              (grid (φ n)))
          atTop (𝓝 L) := by
  obtain ⟨L, hL, φ, hφ, hlim⟩ :=
    (capitalDomain_geometry c hc).1.tendsto_subseq
      (fun n : ℕ =>
        gridMean_mem_capitalDomain (G := G) c (grid n)
          (hgrid n) (μ n) (hμ n))
  exact ⟨L, hL, φ, hφ, hlim⟩

#print axioms CompactStochasticCapitalState.gridMean_subseq_of_fixed_cap

omit [DiscreteTopology S] in
/-- **Headline: the compact stochastic capital state space,
assembled.** From supplied caps, an outflow floor and
investment cap, a grid under the cap and an admissible
state-price floor, one economy carries all of: a compact
nonempty state space; sequential compactness of states;
pathwise confinement of capital on every shock history; an
invariant grid law with mean capital in the domain; and a
compact convex nonempty joint capital / state-price domain.
Every hypothesis is supplied data named in the statement;
every conclusion is derived above. No continuum invariant
law, no canonical cap and no equilibrium is claimed. -/
theorem compact_stochastic_capital_state
    [DecidableEq G] [Nonempty G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (c : Caps)
    (hc : CapsValid c) {d qmin : ℝ}
    (hb : InvestmentBounded tech π c d)
    (grid : ComputeCapitalInvariantLaw.CapitalGrid G)
    (hgrid : ∀ g : G, grid.point g ≤ c.Kmax)
    (hqmin : qmin ≤ 1 / (Fintype.card S : ℝ)) :
    (IsCompact (stateDomain S c) ∧ (stateDomain S c).Nonempty) ∧
    (∀ x : ℕ → S × ℝ × ℝ,
      (∀ n : ℕ, x n ∈ stateDomain S c) →
      ∃ a : S × ℝ × ℝ, a ∈ stateDomain S c ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n : ℕ => x (φ n)) atTop (𝓝 a)) ∧
    Invariant tech π c ∧
    (∀ (h : ℕ → S) (K0 : ℝ), K0 ∈ capitalDomain c →
      ∀ n : ℕ,
        StochasticComputeCapitalPolicy.pathKc tech π h K0 n
          ∈ capitalDomain c) ∧
    (∃ μ : S × G → ℝ, MarkovStationary.Law μ ∧
      InvariantLaws.Stationary
        (ComputeCapitalInvariantLaw.gridKernel tech π grid) μ ∧
      (∑ a, μ a * grid.point a.2) ∈ capitalDomain c) ∧
    (IsCompact (capitalPriceDomain S c qmin) ∧
      Convex ℝ (capitalPriceDomain S c qmin) ∧
      (capitalPriceDomain S c qmin).Nonempty) := by
  have hinv : Invariant tech π c :=
    invariant_of_investmentBounded tech π c hc hb
  exact ⟨stateDomain_compact_nonempty (S := S) c hc,
    fun x hx => stateDomain_sequential (S := S) c hc x hx,
    hinv,
    fun h K0 hK0 =>
      path_mem_capitalDomain tech π c hinv h hK0,
    grid_stationary_mean_mem tech π c grid hgrid,
    capitalPriceDomain_geometry (S := S) c hc hqmin⟩

#print axioms CompactStochasticCapitalState.compact_stochastic_capital_state

/-- **NEGATIVE: uncapped capital is not compact.** The
half-line `[0, ∞)` allows no compactness: the identity
would attain a maximum on it, and one unit above the
maximiser is still in the half-line. A cap is therefore
necessary for this stage's object and cannot be derived
from nonnegativity; it is supplied, or there is no compact
state space. -/
theorem negative_unbounded_not_compact :
    ¬ IsCompact (Set.Ici (0 : ℝ)) := by
  intro hcomp
  obtain ⟨a, ha, hmax⟩ :=
    hcomp.exists_isMaxOn ⟨0, Set.mem_Ici.mpr (le_refl 0)⟩
      continuousOn_id
  have hle : a + 1 ≤ a := hmax (by
    simp only [Set.mem_Ici] at ha ⊢
    linarith)
  linarith

#print axioms CompactStochasticCapitalState.negative_unbounded_not_compact

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- **NEGATIVE: compactness does not imply invariance.** For
every valid cap there is a policy — constant investment one
unit above the cap — whose step leaves the capital domain
from zero capital, in every shock state. The domain being
compact says nothing about where the transition sends it;
the investment cap in `InvestmentBounded` is load-bearing
and cannot be dropped from
`invariant_of_investmentBounded`. -/
theorem negative_compact_not_invariant
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (c : Caps) (hc : CapsValid c) :
    ∃ π : StochasticComputeCapitalPolicy.Policy S,
      ¬ Invariant tech π c := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  refine ⟨fun (_ : S) (_ : ℝ) => c.Kmax + 1, fun hinv => ?_⟩
  have hmem := hinv s0 0 ⟨le_refl 0, hc.hK.le⟩
  have hstep :
      StochasticComputeCapitalPolicy.stepKc tech
          (fun (_ : S) (_ : ℝ) => c.Kmax + 1) s0 0 = c.Kmax + 1 := by
    unfold StochasticComputeCapitalPolicy.stepKc
    ring
  rw [hstep] at hmem
  have hle : c.Kmax + 1 ≤ c.Kmax := hmem.2
  linarith

#print axioms CompactStochasticCapitalState.negative_compact_not_invariant

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] in
/-- **NEGATIVE: the cap choice matters.** At outflow rate
`1 / 2` and constant investment `3 / 2`, one step from unit
capital lands at `2`: inside the capital domain at cap `2`,
outside it at cap `1`. Which transitions are admissible
depends on the supplied cap, exactly as Stage 1281's grid
law depended on the supplied projection rule. No canonical
cap is derived in this stage, and results at one cap do not
transfer to another without re-checking the bounds. -/
theorem negative_cap_choice_matters
    (tech : ComputeTechnologyMarkovShocks.TechShock S) (s : S)
    (hδ : ComputeTechnologyMarkovShocks.δcS tech s = 1 / 2) :
    StochasticComputeCapitalPolicy.stepKc tech
        (fun (_ : S) (_ : ℝ) => 3 / 2) s 1 = 2 ∧
      (2 : ℝ) ∈ capitalDomain ⟨2, 1⟩ ∧
      (2 : ℝ) ∉ capitalDomain ⟨1, 1⟩ := by
  have hstep :
      StochasticComputeCapitalPolicy.stepKc tech
          (fun (_ : S) (_ : ℝ) => 3 / 2) s 1 = 2 := by
    unfold StochasticComputeCapitalPolicy.stepKc
    rw [hδ]
    norm_num
  refine ⟨hstep, ⟨by norm_num, by norm_num⟩, fun hmem => ?_⟩
  have hle : (2 : ℝ) ≤ 1 := hmem.2
  norm_num at hle

#print axioms CompactStochasticCapitalState.negative_cap_choice_matters

/-- **NEGATIVE, transported: escaping grids have no limit.**
Stage 1281 `refinement_boundary` verbatim: singleton grids
with points escaping to infinity carry stationary laws whose
mean capital has no finite limit. Each approximating grid
sits in its own compact domain, so compactness domain by
domain gives no refinement limit; the fixed cap in
`gridMean_subseq_of_fixed_cap` is the additional input, and
even with it only means are controlled, not laws. -/
theorem escaping_grids_boundary :
    ∃ (grid : ℕ → ComputeCapitalInvariantLaw.CapitalGrid (Fin 1))
      (μ : ℕ → Fin 1 → ℝ),
      (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
        InvariantLaws.Stationary (fun (_ : Fin 1) (_ : Fin 1) => 1) (μ n)) ∧
      (∀ n : ℕ,
        ComputeCapitalInvariantLaw.gridMean (μ n) (grid n) = n) ∧
      ¬ ∃ L : ℝ,
        Tendsto
          (fun n : ℕ =>
            ComputeCapitalInvariantLaw.gridMean (μ n) (grid n))
          atTop (𝓝 L) :=
  ComputeCapitalInvariantLaw.refinement_boundary

#print axioms CompactStochasticCapitalState.escaping_grids_boundary

/-- **Non-vacuity witness for the headline.** The Stage 1281
two-state instance at caps `Kmax = Rmax = 1`, outflow floor
`d = 1 / 2` and price floor `qmin = 1 / 4`: caps are valid,
the outflow floor and investment cap hold with numbers
(outflow `1 / 2`, investment `1 / 4 ≤ 1 / 2`), the witness
grid lies under the cap, the price floor is admissible, and
invariance is derived. The explicit Stage 1281 invariant
grid law has mean capital `1 / 2`, in the domain; an
explicit state and an explicit capital / price pair lie in
their domains. Every hypothesis of
`compact_stochastic_capital_state` holds on this instance,
so the headline is not vacuous. -/
theorem compact_state_witness :
    CapsValid ⟨1, 1⟩ ∧
    InvestmentBounded ComputeCapitalInvariantLaw.witnessTech
      ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩ (1 / 2) ∧
    (∀ g : Fin 2,
      ComputeCapitalInvariantLaw.witnessGrid.point g ≤ 1) ∧
    (1 / 4 : ℝ) ≤ 1 / (Fintype.card (Fin 2) : ℝ) ∧
    Invariant ComputeCapitalInvariantLaw.witnessTech
      ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩ ∧
    (∃ μ : Fin 2 × Fin 2 → ℝ, MarkovStationary.Law μ ∧
      InvariantLaws.Stationary
        (ComputeCapitalInvariantLaw.gridKernel
          ComputeCapitalInvariantLaw.witnessTech
          ComputeCapitalInvariantLaw.witnessPolicy
          ComputeCapitalInvariantLaw.witnessGrid) μ ∧
      (∑ a, μ a
        * ComputeCapitalInvariantLaw.witnessGrid.point a.2)
        = 1 / 2) ∧
    (1 / 2 : ℝ) ∈ capitalDomain ⟨1, 1⟩ ∧
    ((0 : Fin 2), (1 / 2 : ℝ), (1 / 2 : ℝ))
      ∈ stateDomain (Fin 2) ⟨1, 1⟩ ∧
    ((1 / 2 : ℝ), fun _ : Fin 2 => (1 / 2 : ℝ))
      ∈ capitalPriceDomain (Fin 2) ⟨1, 1⟩ (1 / 4) := by
  have hδ : ∀ s : Fin 2,
      ComputeTechnologyMarkovShocks.δcS
          ComputeCapitalInvariantLaw.witnessTech s = 1 / 2 := by
    intro s
    norm_num [ComputeTechnologyMarkovShocks.δcS,
      ComputeCapitalInvariantLaw.witnessTech]
  have hvalid : CapsValid ⟨1, 1⟩ :=
    ⟨by norm_num, by norm_num⟩
  have hbound : InvestmentBounded
      ComputeCapitalInvariantLaw.witnessTech
      ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩
      (1 / 2) := by
    refine ⟨fun s => le_of_eq (hδ s).symm, fun s K _ => ?_,
      fun s K _ => ?_⟩ <;>
      norm_num [ComputeCapitalInvariantLaw.witnessPolicy]
  have hgrid : ∀ g : Fin 2,
      ComputeCapitalInvariantLaw.witnessGrid.point g ≤ 1 := by
    intro g
    fin_cases g <;>
      norm_num [ComputeCapitalInvariantLaw.witnessGrid,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
  obtain ⟨-, μ, hμ, hstat, hmean, -⟩ :=
    ComputeCapitalInvariantLaw.two_state_grid_witness
  refine ⟨hvalid, hbound, hgrid, by norm_num,
    invariant_of_investmentBounded
      ComputeCapitalInvariantLaw.witnessTech
      ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩
      hvalid hbound,
    ⟨μ, hμ, hstat, hmean⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨Set.mem_univ 0, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨⟨fun (s : Fin 2) => by norm_num, ?_⟩,
      fun (s : Fin 2) => by norm_num⟩⟩⟩
  rw [Fin.sum_univ_two]
  norm_num

#print axioms CompactStochasticCapitalState.compact_state_witness

/-- **Headline witness.** Applying
`compact_stochastic_capital_state` at the two state witness
gives compactness of the state domain and invariance. The mean
capital value `1 / 2` lies in the capital domain. -/
theorem compact_stochastic_capital_state_witness :
    IsCompact (stateDomain (Fin 2) ⟨1, 1⟩) ∧
      Invariant ComputeCapitalInvariantLaw.witnessTech
        ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩ ∧
      (1 / 2 : ℝ) ∈ capitalDomain ⟨1, 1⟩ := by
  obtain ⟨hc, hb, hgrid, hqmin, -, -, hcapdom, -, -⟩ :=
    compact_state_witness
  have h := compact_stochastic_capital_state (S := Fin 2)
    (G := Fin 2) ComputeCapitalInvariantLaw.witnessTech
    ComputeCapitalInvariantLaw.witnessPolicy ⟨1, 1⟩ hc hb
    ComputeCapitalInvariantLaw.witnessGrid hgrid hqmin
  exact ⟨h.1.1, h.2.2.1, hcapdom⟩

#print axioms
  CompactStochasticCapitalState.compact_stochastic_capital_state_witness

end CompactStochasticCapitalState
