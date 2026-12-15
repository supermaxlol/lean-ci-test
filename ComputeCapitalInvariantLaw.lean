/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InvariantLaws
import StationaryDistributionComputeGE
import StochasticEconomy
import ComputeTechnologyMarkovShocks
import StochasticComputeCapitalPolicy
import MarkovStationary
import MarkovShocks

/-!
# Compute capital invariant law on a finite grid (Stage 1281)

Stage 1195 proved stationary aggregates for shock-state quantities and
named the capital invariant law on `ℝ` OPEN. This stage is the finite
grid version, not a restatement: compute capital is restricted to the
points of a finite grid, the one-step transition is induced by the
Stage 1190 Markov replacement policy and the Stage 1188 technology
shocks, and the successor stock is projected back to the grid by an
explicit supplied projection rule. The state is the pair
(shock state, grid point), so the shock component keeps its Stage 1188
kernel and the capital component moves deterministically given the
current state, up to projection. Rounding is a modelling choice with
consequences, and the rounding error is carried explicitly in every
identity rather than absorbed.

Quantifier discipline (Stage 1192): every claim here is tagged
stationary-law. Nothing here is pathwise, and nothing is an
in-expectation claim about a realised history.

**Results.**

* `CapitalGrid`, `gridKernel`, `roundingError`, `gridMean`: the grid,
  the induced kernel on (shock, grid point) pairs, the signed rounding
  error `point (project (step)) - step`, and the stationary-law mean
  of grid capital.
* `gridKernel_stochastic`: the induced kernel is stochastic in the
  Stage 1040 sense. Rows sum to one after projection because the
  projection selects exactly one successor grid point and the shock
  kernel rows already sum to one.
* `grid_stationary_exists` (main, stationary-law): an invariant law
  on the finite grid exists (Stage 1110 finite-kernel machinery via
  `MarkovStationary.exists_stationary`, the route Stage 1195 used;
  no second fixed-point argument), and stationary-law mean capital
  is bounded by any bound on the grid points.
* `grid_law_moments` (stationary-law): under an invariant law, mean
  projected successor capital equals mean capital, and mean policy
  investment equals mean depreciation requirement minus mean rounding
  error. Mean reproduction holds only up to the rounding term; the
  identity is an average identity, not statewise reproduction.
* `refinement_boundary` (NEGATIVE): stationary grid laws alone do not
  give a refinement limit. Singleton grids with points escaping to
  infinity carry stationary laws whose mean capital has no finite
  limit; tightness / Feller-type control is what a refinement theorem
  would need, and it is not supplied or claimed here.
* `grid_stationary_not_unique_not_convergent` (NEGATIVE): the Stage
  1195 boundary on the grid. Two absorbing grid points carry two
  invariant laws with mean capital `0` and `1`; the kernel is not an
  ergodic regime. "The" long-run capital distribution does not exist
  without an ergodicity hypothesis, which is supplied, never derived.
* `grid_mean_reproduction_not_solvency` (NEGATIVE): mean investment
  equals mean requirement under the uniform law while the bad state
  falls short, and the Stage 1192/1195 solvency legs transport:
  expected solvency with insolvent mass `1 / 2`, law solvency and
  pathwise solvency both failing. Stationary-law mean reproduction
  is not solvency.
* `two_state_grid_witness` (non-vacuity witness): explicit two-state
  shocks (kernel `p = 1 / 4`, `q = 1 / 2`), outflow rate `1 / 2`,
  constant investment `1 / 4`, grid points `{0, 1}` with projection
  at the midpoint. The joint law `![2 / 3, 1 / 3] × ![1 / 2, 1 / 2]`
  is a law, is invariant for the induced grid kernel, has mean
  capital `1 / 2`, and its shock marginal is the Stage 1047
  two-state stationary law. Every hypothesis of
  `grid_stationary_exists` holds on this instance with numbers.
* `grid_law_not_capital_law` (NEGATIVE): the witness grid law is
  invariant on the grid, but its continuum pushforward is not
  invariant under the unprojected transition: the test function
  `1_{0}` has stationary-law mean `1 / 2` at grid capital and mean
  `0` after one unprojected step (successor stocks `1 / 4` and
  `3 / 4`). A grid-invariant law is not a capital law on `ℝ`.

**Built on.** Stage 1040 `StochasticEconomy.Stochastic`; Stage 1041
`MarkovShocks.kernel` and Stage 1047 `InvariantLaws.Stationary` /
`two_state_law`; Stage 1110 `MarkovStationary.Law` /
`exists_stationary`; Stage 1188 `TechShock`, `δcS`, `meanUnder`;
Stage 1190 `Policy`, `stepKc`; Stage 1195
`StationaryDistributionComputeGE.StationaryAggregates`,
`ErgodicRegime`, `mean_reproduction_not_solvency` (transported, not
re-proved). New content over Stage 1195: the capital-state grid, the
kernel induced from policy and shocks, the rounding-error accounting,
and the grid boundaries. Stage 1195 already had stationary
aggregates over shock states; that is not repeated here.

**Status.** PARTIAL. Finite grid only; the continuum capital
invariant law on `ℝ` stays OPEN exactly as Stage 1195 left it.

**Supplied:** the grid and its projection rule, the replacement
policy, the technology shock kernel and outflow rates. **Derived:**
stochasticity of the induced kernel, existence of an invariant grid
law, the moment identities with rounding error, and the boundaries.

**Not claimed.** A continuum invariant law; convergence of grid laws
under refinement (tightness/Feller control named, not proved);
uniqueness or convergence to the grid law without an ergodicity
hypothesis; pathwise reproduction or solvency from stationary-law
mean identities; that the projection rule is canonical or that
rounding error vanishes at any grid size.
-/

namespace ComputeCapitalInvariantLaw

open Finset Filter Topology

variable {S G : Type*} [Fintype S] [Fintype G]

/-- A finite capital grid: finitely many capital points and an
explicit projection rule sending any successor stock back to a grid
point. Both are supplied modelling choices; the projection rule is
part of the model, not derived, and different rules give different
grid laws (`grid_law_not_capital_law`). -/
structure CapitalGrid (G : Type*) where
  point : G → ℝ
  project : ℝ → G
  point_nonneg : ∀ g, 0 ≤ point g

/-- The induced grid kernel on (shock state, grid point) pairs. From
`(s, g)` the successor stock is the Stage 1190 policy step
`stepKc tech π s (point g)`, projected to the grid; the shock
component moves by the Stage 1188 kernel. The capital successor is
deterministic given the current pair, so each row is the shock row
concentrated on one successor grid point. -/
def gridKernel [DecidableEq G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (grid : CapitalGrid G) : (S × G) → (S × G) → ℝ :=
  fun a b =>
    if grid.project
        (StochasticComputeCapitalPolicy.stepKc tech π a.1 (grid.point a.2))
        = b.2 then
      tech.P a.1 b.1
    else
      0

/-- Signed rounding error at a grid state: projected successor
capital minus the unprojected policy step. Carried explicitly in
the moment identities; it is not assumed small, mean-zero, or
vanishing under refinement. -/
def roundingError
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (grid : CapitalGrid G) (a : S × G) : ℝ :=
  grid.point
      (grid.project
        (StochasticComputeCapitalPolicy.stepKc tech π a.1 (grid.point a.2)))
    - StochasticComputeCapitalPolicy.stepKc tech π a.1 (grid.point a.2)

/-- Stationary-law mean of grid capital under a law on grid points.
A stationary-law quantity only: not a pathwise average and not an
expectation over a realised history. -/
def gridMean (μ : G → ℝ) (grid : CapitalGrid G) : ℝ :=
  ∑ g, μ g * grid.point g

/-- **The induced grid kernel is stochastic (Stage 1040 sense).**
Entries are shock-kernel entries or zero, and each row sums to one:
projection selects exactly one successor grid point, so summing
over successor grid points returns the shock row, which sums to
one by Stage 1188. -/
theorem gridKernel_stochastic [DecidableEq G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (grid : CapitalGrid G) :
    StochasticEconomy.Stochastic (gridKernel tech π grid) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · unfold gridKernel
    split_ifs
    · exact tech.hP.1 a.1 b.1
    · exact le_refl 0
  · calc ∑ b, gridKernel tech π grid a b
        = ∑ s', ∑ g', gridKernel tech π grid a (s', g') :=
          Fintype.sum_prod_type _
      _ = ∑ s', tech.P a.1 s' :=
          Finset.sum_congr rfl fun s' _ => by
            simp [gridKernel, Finset.sum_ite_eq']
      _ = 1 := tech.hP.2 a.1

/-- **Main theorem: an invariant law on the finite grid exists
(stationary-law).** Some law on (shock, grid point) pairs is
invariant for the induced kernel, by the Stage 1110 finite-kernel
existence theorem applied to `gridKernel_stochastic` — the same
route Stage 1195 used for stationary aggregates, no second
fixed-point argument. Stationary-law mean capital is bounded by
any bound on the grid points. Existence only: uniqueness and
convergence need an ergodicity hypothesis
(`grid_stationary_not_unique_not_convergent`), and the continuum
law on `ℝ` is not claimed. -/
theorem grid_stationary_exists [DecidableEq G] [Nonempty S] [Nonempty G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (grid : CapitalGrid G) :
    ∃ μ : S × G → ℝ, MarkovStationary.Law μ ∧
      InvariantLaws.Stationary (gridKernel tech π grid) μ ∧
      ∀ B : ℝ, (∀ g, |grid.point g| ≤ B) →
        |∑ a, μ a * grid.point a.2| ≤ B := by
  obtain ⟨μ, hμ, hstat⟩ :=
    MarkovStationary.exists_stationary
      (P := gridKernel tech π grid)
      (gridKernel_stochastic tech π grid).1
      (gridKernel_stochastic tech π grid).2
  refine ⟨μ, hμ, hstat, fun B hB => ?_⟩
  calc |∑ a, μ a * grid.point a.2|
      ≤ ∑ a, |μ a * grid.point a.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, μ a * |grid.point a.2| :=
        Finset.sum_congr rfl fun a _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 a)]
    _ ≤ ∑ a, μ a * B :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hB a.2) (hμ.1 a)
    _ = B := by rw [← Finset.sum_mul, hμ.2, one_mul]

/-- **Grid law moments (stationary-law).** Under an invariant grid
law, mean projected successor capital equals mean capital, and mean
policy investment equals mean depreciation requirement minus mean
rounding error. The second identity is mean reproduction only up to
the rounding term: projection can systematically add or remove
capital in mean, and the identity records exactly how much. Neither
identity holds statewise, and neither implies pathwise reproduction
or solvency (`grid_mean_reproduction_not_solvency`). -/
theorem grid_law_moments [DecidableEq G]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S)
    (grid : CapitalGrid G) (μ : S × G → ℝ)
    (hμ : MarkovStationary.Law μ)
    (hstat : InvariantLaws.Stationary (gridKernel tech π grid) μ) :
    (∑ a, μ a * grid.point
        (grid.project
          (StochasticComputeCapitalPolicy.stepKc tech π a.1
            (grid.point a.2))))
      = ∑ a, μ a * grid.point a.2 ∧
    (∑ a, μ a * π a.1 (grid.point a.2))
      = (∑ a, μ a
          * (ComputeTechnologyMarkovShocks.δcS tech a.1 * grid.point a.2))
        - ∑ a, μ a * roundingError tech π grid a := by
  have key : ∀ a : S × G,
      ∑ b, gridKernel tech π grid a b * grid.point b.2
        = grid.point
            (grid.project
              (StochasticComputeCapitalPolicy.stepKc tech π a.1
                (grid.point a.2))) := by
    intro a
    calc ∑ b, gridKernel tech π grid a b * grid.point b.2
        = ∑ s', ∑ g', gridKernel tech π grid a (s', g')
            * grid.point g' :=
          Fintype.sum_prod_type _
      _ = ∑ s', tech.P a.1 s'
            * grid.point
                (grid.project
                  (StochasticComputeCapitalPolicy.stepKc tech π a.1
                    (grid.point a.2))) :=
          Finset.sum_congr rfl fun s' _ => by
            simp [gridKernel, ite_mul, Finset.sum_ite_eq']
      _ = grid.point
            (grid.project
              (StochasticComputeCapitalPolicy.stepKc tech π a.1
                (grid.point a.2))) := by
          rw [← Finset.sum_mul, tech.hP.2, one_mul]
  have hnext :
      (∑ a, μ a * grid.point
          (grid.project
            (StochasticComputeCapitalPolicy.stepKc tech π a.1
              (grid.point a.2))))
        = ∑ a, μ a * grid.point a.2 := by
    calc (∑ a, μ a * grid.point
            (grid.project
              (StochasticComputeCapitalPolicy.stepKc tech π a.1
                (grid.point a.2))))
        = ∑ a, μ a * ∑ b, gridKernel tech π grid a b * grid.point b.2 :=
          Finset.sum_congr rfl fun a _ => by rw [key a]
      _ = ∑ b, (∑ a, μ a * gridKernel tech π grid a b)
            * grid.point b.2 := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b, μ b * grid.point b.2 :=
          Finset.sum_congr rfl fun b _ => by rw [hstat b]
  refine ⟨hnext, ?_⟩
  have hsplit :
      (∑ a, μ a * grid.point
          (grid.project
            (StochasticComputeCapitalPolicy.stepKc tech π a.1
              (grid.point a.2))))
        = (∑ a, μ a * grid.point a.2)
          - (∑ a, μ a
              * (ComputeTechnologyMarkovShocks.δcS tech a.1
                  * grid.point a.2))
          + (∑ a, μ a * π a.1 (grid.point a.2))
          + ∑ a, μ a * roundingError tech π grid a := by
    calc (∑ a, μ a * grid.point
            (grid.project
              (StochasticComputeCapitalPolicy.stepKc tech π a.1
                (grid.point a.2))))
        = ∑ a, (μ a * grid.point a.2
            - μ a * (ComputeTechnologyMarkovShocks.δcS tech a.1
                * grid.point a.2)
            + μ a * π a.1 (grid.point a.2)
            + μ a * roundingError tech π grid a) :=
          Finset.sum_congr rfl fun a _ => by
            unfold roundingError
              StochasticComputeCapitalPolicy.stepKc
            ring
      _ = (∑ a, μ a * grid.point a.2)
            - (∑ a, μ a
                * (ComputeTechnologyMarkovShocks.δcS tech a.1
                    * grid.point a.2))
            + (∑ a, μ a * π a.1 (grid.point a.2))
            + ∑ a, μ a * roundingError tech π grid a := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
  rw [hsplit] at hnext
  linarith

/-- **NEGATIVE: stationary grid laws alone give no refinement
limit.** Singleton grids whose single point escapes to infinity
carry stationary laws (for the trivial kernel) with mean capital
`n`, which has no finite limit. A grid-refinement convergence
theorem would need tightness / Feller-type control on the sequence
of grids, projections and laws; that control is named here as the
missing ingredient and is neither supplied nor claimed. The
continuum invariant law stays OPEN, as in Stage 1195. -/
theorem refinement_boundary :
    ∃ (grid : ℕ → CapitalGrid (Fin 1)) (μ : ℕ → Fin 1 → ℝ),
      (∀ n, MarkovStationary.Law (μ n) ∧
        InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧
      (∀ n, gridMean (μ n) (grid n) = n) ∧
      ¬ ∃ L : ℝ,
        Tendsto (fun n => gridMean (μ n) (grid n)) atTop (𝓝 L) := by
  have hmean :
      ∀ n : ℕ,
        gridMean (fun _ : Fin 1 => 1)
            (⟨fun _ => (n : ℝ), fun _ => 0,
              fun _ => (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))⟩ : CapitalGrid (Fin 1)) = n := by
    intro n
    simp [gridMean]
  refine ⟨fun n => (⟨fun _ => (n : ℝ), fun _ => 0,
      fun _ => (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))⟩ : CapitalGrid (Fin 1)),
    fun _ _ => 1, fun n => ⟨⟨fun s => by norm_num, by simp⟩, ?_⟩,
    hmean, ?_⟩
  · intro s'
    simp
  · rintro ⟨L, hL⟩
    have hfun :
        (fun n : ℕ => gridMean (fun _ : Fin 1 => 1)
            (⟨fun _ => (n : ℝ), fun _ => 0,
              fun _ => (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))⟩ : CapitalGrid (Fin 1)))
          = fun n : ℕ => (n : ℝ) :=
      funext hmean
    rw [hfun] at hL
    obtain ⟨n, hn1, hn2⟩ :=
      ((hL.eventually (Iio_mem_nhds (show L < L + 1 by linarith))).and
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
          (L + 1))).exists
    linarith

/-- **NEGATIVE: the grid law need not be unique, and stationarity
does not give convergence.** Two absorbing grid points (identity
kernel on the witness grid points `{0, 1}`) carry invariant laws
concentrated at each point, with mean capital `0` and `1`
respectively, and the kernel is not an ergodic regime in the Stage
1195 sense. This transports the Stage 1195
`stationary_not_unique_not_convergent` boundary to capital states:
existence in `grid_stationary_exists` cannot be upgraded to "the"
long-run capital distribution without a supplied ergodicity
hypothesis. -/
theorem grid_stationary_not_unique_not_convergent :
    MarkovStationary.Law ![1, 0] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![1, 0] ∧
      MarkovStationary.Law ![0, 1] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![0, 1] ∧
      gridMean ![1, 0]
          ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ = 0 ∧
      gridMean ![0, 1]
          ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ = 1 ∧
      ¬ StationaryDistributionComputeGE.ErgodicRegime
          ![![1, 0], ![0, 1]] := by
  have hlawμ : MarkovStationary.Law ![1, 0] := by
    refine ⟨fun s => by
      fin_cases s <;>
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons], ?_⟩
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have hlawν : MarkovStationary.Law ![0, 1] := by
    refine ⟨fun s => by
      fin_cases s <;>
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons], ?_⟩
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have hstatμ :
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![1, 0] := by
    intro s'
    fin_cases s' <;>
      norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
  have hstatν :
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![0, 1] := by
    intro s'
    fin_cases s' <;>
      norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨hlawμ, hstatμ, hlawν, hstatν, ?_, ?_, ?_⟩
  · simp [gridMean, Fin.sum_univ_two]
  · simp [gridMean, Fin.sum_univ_two]
  · rintro ⟨μ0, -, huniq⟩
    have e1 := huniq ![1, 0] ⟨hlawμ, hstatμ⟩
    have e2 := huniq ![0, 1] ⟨hlawν, hstatν⟩
    have heq : (![1, 0] : Fin 2 → ℝ) = ![0, 1] := e1.trans e2.symm
    have h0 := congrFun heq 0
    simp at h0

/-- **NEGATIVE: stationary-law mean reproduction is not solvency.**
Under the uniform law — stationary for the flip kernel — mean
investment `![2, 0]` equals mean requirement `![1, 1]` while
investment in the bad state falls short of requirement, and the
Stage 1192/1195 legs transport verbatim: expected solvency holds,
insolvent mass is `1 / 2`, law solvency fails and pathwise solvency
fails. The moment identity of `grid_law_moments` is an average
identity; it does not imply survival on the realised history. -/
theorem grid_mean_reproduction_not_solvency :
    InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
        (fun _ : Fin 2 => 1 / 2) ∧
      StationaryDistributionComputeGE.StationaryAggregates
          (fun _ : Fin 2 => 1 / 2) ![2, 0]
        = StationaryDistributionComputeGE.StationaryAggregates
            (fun _ : Fin 2 => 1 / 2) ![1, 1] ∧
      (![2, 0] : Fin 2 → ℝ) 1 < (![1, 1] : Fin 2 → ℝ) 1 ∧
      StochasticComputeSolvency.ExpectedSolvent
          (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 3 else -1) ∧
        StochasticComputeSolvency.insolventMass
            (fun _ : Fin 2 => 1 / 2)
            (fun s => if s = 0 then 3 else -1) = 1 / 2 ∧
        ¬ StochasticComputeSolvency.LawSolvent
            (fun _ : Fin 2 => 1 / 2)
            (fun s => if s = 0 then 3 else -1) ∧
        ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1) := by
  obtain ⟨-, -, -, hexp, hmass, hlaw, hpath⟩ :=
    StationaryDistributionComputeGE.mean_reproduction_not_solvency
  refine ⟨?_, ?_, by norm_num, hexp, hmass, hlaw, hpath⟩
  · intro s'
    fin_cases s' <;>
      norm_num [MarkovShocks.kernel, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold StationaryDistributionComputeGE.StationaryAggregates
      ComputeTechnologyMarkovShocks.meanUnder
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

/-- Witness technology shocks: two shock states with kernel
`p = 1 / 4`, `q = 1 / 2` (Stage 1041), unit productivity, wear rate
`1 / 2` in both states, no retirement or obsolescence. -/
noncomputable def witnessTech : ComputeTechnologyMarkovShocks.TechShock (Fin 2) where
  P := MarkovShocks.kernel (1 / 4) (1 / 2)
  hP := MarkovShocks.two_state_stochastic
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  A := fun _ => 1
  hA := fun _ => by norm_num
  δw := fun _ => 1 / 2
  δr := fun _ => 0
  δo := fun _ => 0
  hδ := fun _ => by norm_num

/-- Witness replacement policy: constant investment `1 / 4`,
independent of shock state and stock. Successor stocks at the grid
points are `1 / 4` (from `0`) and `3 / 4` (from `1`). -/
noncomputable def witnessPolicy : StochasticComputeCapitalPolicy.Policy (Fin 2) :=
  fun _ _ => 1 / 4

/-- Witness grid: points `{0, 1}`, projection to `0` below the
midpoint and to `1` at or above it. Both successor stocks project
back to their starting point, so the capital component is frozen
on the grid while the unprojected transition moves it. -/
noncomputable def witnessGrid : CapitalGrid (Fin 2) where
  point := ![0, 1]
  project := fun x => if x < 1 / 2 then 0 else 1
  point_nonneg := fun g => by fin_cases g <;> norm_num

/-- Witness joint law: shock marginal `![2 / 3, 1 / 3]` (the Stage
1047 stationary law at `p = 1 / 4`, `q = 1 / 2`) times capital
marginal `![1 / 2, 1 / 2]`. -/
noncomputable def witnessLaw : Fin 2 × Fin 2 → ℝ :=
  fun a => ![2 / 3, 1 / 3] a.1 * ![1 / 2, 1 / 2] a.2

/-- The witness joint law is a probability law. -/
theorem witnessLaw_law : MarkovStationary.Law witnessLaw := by
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨s, g⟩ := a
    fin_cases s <;> fin_cases g <;>
      norm_num [witnessLaw, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
  · simp [witnessLaw, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- The witness joint law is invariant for the induced grid
kernel: the shock component moves by its stationary kernel and the
capital component projects back to its starting grid point. -/
theorem witnessLaw_stationary :
    InvariantLaws.Stationary
      (gridKernel witnessTech witnessPolicy witnessGrid) witnessLaw := by
  intro b
  obtain ⟨s, g⟩ := b
  fin_cases s <;> fin_cases g <;>
    simp [witnessLaw, gridKernel, witnessTech, witnessPolicy,
      witnessGrid, StochasticComputeCapitalPolicy.stepKc,
      ComputeTechnologyMarkovShocks.δcS, MarkovShocks.kernel,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]

/-- **Non-vacuity witness for `grid_stationary_exists`.** On the
explicit instance — two shock states, kernel `p = 1 / 4`,
`q = 1 / 2`, outflow rate `1 / 2`, constant investment `1 / 4`,
grid `{0, 1}` with midpoint projection — every hypothesis of the
main theorem holds (finite nonempty shock and grid types, supplied
technology, policy and grid), the induced kernel is stochastic,
the explicit joint law `![2 / 3, 1 / 3] × ![1 / 2, 1 / 2]` is a
law invariant for it with mean capital `1 / 2`, and the shock
marginal is the Stage 1047 two-state stationary law in closed
form. The main theorem is not vacuous. -/
theorem two_state_grid_witness :
    StochasticEconomy.Stochastic
        (gridKernel witnessTech witnessPolicy witnessGrid) ∧
      ∃ μ : Fin 2 × Fin 2 → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (gridKernel witnessTech witnessPolicy witnessGrid) μ ∧
        (∑ a, μ a * witnessGrid.point a.2) = 1 / 2 ∧
        InvariantLaws.Stationary
          (MarkovShocks.kernel (1 / 4) (1 / 2)) ![2 / 3, 1 / 3] := by
  refine ⟨gridKernel_stochastic witnessTech witnessPolicy witnessGrid,
    witnessLaw, witnessLaw_law, witnessLaw_stationary, ?_, ?_⟩
  · simp [witnessLaw, witnessGrid, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  · have h := InvariantLaws.two_state_law
      (p := 1 / 4) (q := 1 / 2) (by norm_num)
    have heq :
        (![2 / 3, 1 / 3] : Fin 2 → ℝ)
          = ![(1 / 2) / (1 / 4 + 1 / 2), (1 / 4) / (1 / 4 + 1 / 2)] := by
      funext g
      fin_cases g <;> norm_num
    rw [heq]
    exact h

/-- **NEGATIVE: a grid-invariant law is not a capital law on
`ℝ`.** The witness law is invariant for the induced grid kernel,
but its continuum pushforward is not invariant under the
unprojected policy transition: for the test function `1_{0}`, the
stationary-law mean at grid capital is `1 / 2`, while after one
unprojected step (successor stocks `1 / 4` from `0` and `3 / 4`
from `1`, neither equal to `0`) the mean is `0`. Projection is
exactly what makes the grid law invariant; discretisation is a
modelling choice with consequences, and the grid law must not be
read as an invariant law for capital on `ℝ`. -/
theorem grid_law_not_capital_law :
    MarkovStationary.Law witnessLaw ∧
      InvariantLaws.Stationary
        (gridKernel witnessTech witnessPolicy witnessGrid) witnessLaw ∧
      (∑ a, witnessLaw a
          * (if StochasticComputeCapitalPolicy.stepKc
                witnessTech witnessPolicy a.1 (witnessGrid.point a.2)
              = 0 then 1 else 0)) = 0 ∧
      (∑ a, witnessLaw a
          * (if witnessGrid.point a.2 = 0 then 1 else 0)) = 1 / 2 ∧
      (∑ a, witnessLaw a
          * (if StochasticComputeCapitalPolicy.stepKc
                witnessTech witnessPolicy a.1 (witnessGrid.point a.2)
              = 0 then 1 else 0))
        ≠ ∑ a, witnessLaw a
            * (if witnessGrid.point a.2 = 0 then 1 else 0) := by
  have hstep :
      (∑ a, witnessLaw a
          * (if StochasticComputeCapitalPolicy.stepKc
                witnessTech witnessPolicy a.1 (witnessGrid.point a.2)
              = 0 then 1 else 0)) = 0 := by
    norm_num [witnessLaw, witnessTech, witnessPolicy, witnessGrid,
      StochasticComputeCapitalPolicy.stepKc,
      ComputeTechnologyMarkovShocks.δcS,
      Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hpoint :
      (∑ a, witnessLaw a
          * (if witnessGrid.point a.2 = 0 then 1 else 0)) = 1 / 2 := by
    simp [witnessLaw, witnessGrid, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  exact ⟨witnessLaw_law, witnessLaw_stationary, hstep, hpoint,
    by rw [hstep, hpoint]; norm_num⟩

end ComputeCapitalInvariantLaw

#print axioms ComputeCapitalInvariantLaw.gridKernel
#print axioms ComputeCapitalInvariantLaw.roundingError
#print axioms ComputeCapitalInvariantLaw.gridMean
#print axioms ComputeCapitalInvariantLaw.gridKernel_stochastic
#print axioms ComputeCapitalInvariantLaw.grid_stationary_exists
#print axioms ComputeCapitalInvariantLaw.grid_law_moments
#print axioms ComputeCapitalInvariantLaw.refinement_boundary
#print axioms ComputeCapitalInvariantLaw.grid_stationary_not_unique_not_convergent
#print axioms ComputeCapitalInvariantLaw.grid_mean_reproduction_not_solvency
#print axioms ComputeCapitalInvariantLaw.witnessTech
#print axioms ComputeCapitalInvariantLaw.witnessPolicy
#print axioms ComputeCapitalInvariantLaw.witnessGrid
#print axioms ComputeCapitalInvariantLaw.witnessLaw
#print axioms ComputeCapitalInvariantLaw.witnessLaw_law
#print axioms ComputeCapitalInvariantLaw.witnessLaw_stationary
#print axioms ComputeCapitalInvariantLaw.two_state_grid_witness
#print axioms ComputeCapitalInvariantLaw.grid_law_not_capital_law
