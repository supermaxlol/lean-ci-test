/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeCapitalInvariantLaw
import StationaryDistributionComputeGE

/-!
# Invariant law refinement limit (Stage 1333)

Milestone 4, target 1333. Stage 1281 landed an invariant law on each finite capital grid,
moment identities with signed rounding error carried explicitly, and the NEGATIVE that
stationary grid laws alone give no refinement limit: singleton grids escaping to infinity carry
stationary laws whose mean capital diverges; tightness / Feller-type control was named as the
missing ingredient. Stage 1195 landed band tightness: outflow in `[δlo, δhi] ⊂ (0, 1)` and
investment in `[Ilo, Ihi]` keep compute capital in `[Ilo / δhi, Ihi / δlo]` on every history.
This stage joins the two: it names exactly which control on a grid sequence turns per-grid laws
into a refinement limit, derives its consequences, and states where the limit stops.

**The control, named.** A `GridSequence` is a sequence of finite grids (grid type may grow with
`n`, each carrying its own finiteness data) for one shock process and policy, with three
supplied controls: all grid points in one band `[lo, hi]`, `0 ≤ lo` (support tightness, uniform
in `n`); rounding error at every grid state of grid `n` at most `eps n` (mesh control); `eps n
→ 0` (refinement). No law, limit object or convergence is supplied. `ofGridSequence` constructs
invariant laws at every `n` from Stage 1281 `grid_stationary_exists`; the choice of law per
grid is data, and `negative_selection_matters` shows it matters.

**What tightness buys.** Mean grid capital lies in `[lo, hi]` at every `n` (`mean_in_band`), so
a subsequence of means converges in the band (`mean_subseq_converges`). Escaping grids fail
exactly here: no band, means `n`, no convergent subsequence (`negative_escaping_no_tightness`).
When the band is the Stage 1190/1195 invariant band, tightness is derived from the policy
itself (`band_tightness_refinement`): the unprojected successor of a band stock stays in the
band; only projection can move capital, and mesh control bounds that.

**What mesh control buys.** Grid invariance is exact for the projected successor for every test
function `f` (`expect_projected_step`, generalising Stage 1281 `grid_law_moments` from `f =
id`). The continuum successor differs by the rounding error, so for `f` with Lipschitz bound
`L` the invariance defect is at most `L * eps n` (`defect_bound`), hence vanishes under
refinement (`defect_tendsto_zero`); along a subsequence, means of `f` and of `f` at the
successor converge to one limit (`expect_subseq_limit`). The step map is Lipschitz in the stock
when the policy is (`step_lipschitz`); that policy regularity is the Feller-type hypothesis,
supplied and named. Mean investment differs from mean depreciation requirement by at most `eps
n` (`mean_reproduction_bound`): exact mean reproduction is a refinement-limit statement.

**Results.** `gridExpect`, `LipschitzBound`; `expect_mem_Icc`, `expect_abs_le`;
`expect_projected_step`; `defect_bound`, `mean_reproduction_bound`; `step_lipschitz`;
`GridSequence`, `RefinementData`, `ofGridSequence`; `meanSeq`, `testExpect`, `stepExpect`,
`defectSeq`; `mean_in_band`, `mean_subseq_converges`; `defect_bound_seq`,
`defect_tendsto_zero`; `mean_reproduction_seq`; `expect_subseq_limit`;
`band_tightness_refinement`; `invariant_law_refinement_limit` (headline: every tight refining
grid sequence carries invariant laws whose means subconverge in the band, defect vanishes for
every Lipschitz `f`, test-function and successor means subconverge jointly, mean reproduction
error at most `eps n`); NEGATIVEs `negative_escaping_no_tightness`,
`negative_tight_without_mesh` (tight witness grid, defect exactly `1 / 4` for `|x - 1 / 4|`),
`negative_selection_matters` (two invariant laws, means `0` and `1`, alternating selection has
no limit); `refinement_witness` (non-vacuity: one shock state, outflow `1 / 2`, investment `1 /
4`, points `1 / 2 ± 1 / (n + 2)` in band `[0, 2]`, mesh `1 / (n + 1) → 0`, all hypotheses with
numbers).

**Built on.** Stage 1281 (`CapitalGrid`, `gridKernel`, `roundingError`,
`grid_stationary_exists`, `grid_law_moments`, `refinement_boundary`,
`grid_stationary_not_unique_not_convergent`, `witnessTech`, `witnessPolicy`, `witnessGrid`,
`witnessLaw`, `witnessLaw_stationary`, `grid_law_not_capital_law`), Stage 1195
(`band_tightness`), Stage 1190 (`Policy`, `stepKc`), Stage 1188 (`TechShock`, `δcS`), Stage
1110 (`MarkovStationary.Law`), Stage 1047 (`InvariantLaws.Stationary`). Stage 1332 is a
neighbouring draft, not imported; the band here is the tightness input such a state space would
need, stated directly.

**Status: PARTIAL.** Supplied: grid sequence in a uniform band, mesh bound `eps n → 0`, policy
and shock process, Lipschitz policy regularity for the Feller leg. Derived: invariant laws per
grid, means in band with convergent subsequence, exact projected invariance, defect and
mean-reproduction bounds vanishing under refinement, joint subsequential limits, three NEGATIVE
boundaries. Draft, not yet compiled; CI is the first compiler.

**Not claimed.** A limit law as a probability measure on `ℝ`, weak convergence, or invariance
of a limit measure: the limit is at expectation level for Lipschitz test functions along
subsequences; assembling one measure invariant for all bounded continuous `f` (Prokhorov plus
Feller in measure topology) is not in the base. Uniqueness or full-sequence convergence without
ergodicity. Mesh control at general parameters (verified only at the witness). Pathwise
solvency from stationary-law identities. Any number about a real economy.
-/

noncomputable section

namespace InvariantLawRefinementLimit

open Finset Filter Topology
open ComputeCapitalInvariantLaw StochasticComputeCapitalPolicy
open ComputeTechnologyMarkovShocks StationaryDistributionComputeGE

variable {S : Type*} [Fintype S]

/-- Stationary-law expectation of a test function of grid capital. The grid's finiteness
data is an explicit argument, not an instance, so that a sequence of grids whose types vary
with `n` can state expectations at every term. A stationary-law quantity only: not a
pathwise average. -/
def gridExpect {G : Type*} (finG : Fintype G) (μ : S × G → ℝ) (grid : CapitalGrid G) (f : ℝ → ℝ) : ℝ :=
  letI := finG
  ∑ a, μ a * f (grid.point a.2)

#print axioms InvariantLawRefinementLimit.gridExpect

/-- Lipschitz bound as a hypothesis form: `|f x - f y|` is at most `L * |x - y|` for all
stocks `x y`. Stated directly rather than through a normed-space Lipschitz class, since the
defect bound spends exactly this inequality. -/
def LipschitzBound (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|

#print axioms InvariantLawRefinementLimit.LipschitzBound

/-- **Stationary means of band-bounded test functions lie in the band.** If `f` at every
grid point lies in `[lo, hi]`, its stationary mean lies in `[lo, hi]`. This is the tightness
mechanism: a uniform band on grid points bounds every stationary mean, uniformly in the
grid. -/
theorem expect_mem_Icc {G : Type*} [Fintype G] (μ : S × G → ℝ) (hμ : MarkovStationary.Law μ)
    (grid : CapitalGrid G)
    (f : ℝ → ℝ) (lo hi : ℝ)
    (hf : ∀ g : G, lo ≤ f (grid.point g) ∧ f (grid.point g) ≤ hi) :
    lo ≤ (∑ a, μ a * f (grid.point a.2)) ∧ (∑ a, μ a * f (grid.point a.2)) ≤ hi := by
  constructor
  · calc lo = ∑ a, μ a * lo := by
          rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ a, μ a * f (grid.point a.2) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hf a.2).1 (hμ.1 a)
  · calc (∑ a, μ a * f (grid.point a.2)) ≤ ∑ a, μ a * hi :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hf a.2).2 (hμ.1 a)
      _ = hi := by rw [← Finset.sum_mul, hμ.2, one_mul]

#print axioms InvariantLawRefinementLimit.expect_mem_Icc

/-- **Stationary means of Lipschitz test functions are uniformly bounded on a tight grid.**
Grid points in `[lo, hi]` with `0 ≤ lo` and `f` of Lipschitz bound `L` give `|mean of f| ≤
|f 0| + L * hi`, a bound independent of the grid: exactly what subsequential convergence of
test-function means spends. -/
theorem expect_abs_le {G : Type*} [Fintype G] (μ : S × G → ℝ) (hμ : MarkovStationary.Law μ)
    (grid : CapitalGrid G)
    (f : ℝ → ℝ) (L lo hi : ℝ)
    (hL : 0 ≤ L) (hlo : 0 ≤ lo)
    (hf : LipschitzBound f L)
    (hband : ∀ g : G, lo ≤ grid.point g ∧ grid.point g ≤ hi) :
    |(∑ a, μ a * f (grid.point a.2))| ≤ |f 0| + L * hi := by
  have hpoint : ∀ g : G, |f (grid.point g)| ≤ |f 0| + L * hi := by
    intro g
    have h1 : |f (grid.point g)| ≤ |f 0| + |f (grid.point g) - f 0| := by
      have h := abs_add_le (f 0) (f (grid.point g) - f 0)
      rwa [add_sub_cancel] at h
    have h2 : |f (grid.point g) - f 0| ≤ L * hi := by
      calc |f (grid.point g) - f 0| ≤ L * |grid.point g - 0| := hf (grid.point g) 0
        _ = L * grid.point g := by
            rw [sub_zero, abs_of_nonneg (le_trans hlo (hband g).1)]
        _ ≤ L * hi :=
            mul_le_mul_of_nonneg_left (hband g).2 hL
    linarith
  calc |(∑ a, μ a * f (grid.point a.2))| ≤ ∑ a, |μ a * f (grid.point a.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, μ a * |f (grid.point a.2)| :=
        Finset.sum_congr rfl fun a _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 a)]
    _ ≤ ∑ a, μ a * (|f 0| + L * hi) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hpoint a.2) (hμ.1 a)
    _ = |f 0| + L * hi := by
        rw [← Finset.sum_mul, hμ.2, one_mul]

#print axioms InvariantLawRefinementLimit.expect_abs_le

/-- **Exact invariance for every test function at the projected successor.** Under an
invariant grid law, the stationary mean of `f` at the projected successor stock equals the
stationary mean of `f` at grid capital, for every `f`. Stage 1281 `grid_law_moments` is the
case `f = id`; the general case is what the defect bound spends, since the continuum
successor differs from the projected successor only by the rounding error. -/
theorem expect_projected_step {G : Type*} [Fintype G] [DecidableEq G] (tech : TechShock S) (pol : Policy S)
    (grid : CapitalGrid G)
    (μ : S × G → ℝ) (hμ : MarkovStationary.Law μ)
    (hstat : InvariantLaws.Stationary (gridKernel tech pol grid) μ)
    (f : ℝ → ℝ) :
    (∑ a, μ a * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2)))))
      = ∑ a, μ a * f (grid.point a.2) := by
  have key : ∀ a : S × G, (∑ b, gridKernel tech pol grid a b * f (grid.point b.2))
        = f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2)))) := by
    intro a
    calc (∑ b, gridKernel tech pol grid a b * f (grid.point b.2))
        = ∑ s', ∑ g', gridKernel tech pol grid a (s', g') * f (grid.point g') :=
          Fintype.sum_prod_type _
      _ = ∑ s', tech.P a.1 s' * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2)))) :=
          Finset.sum_congr rfl fun s' _ => by
            simp [gridKernel, ite_mul, Finset.sum_ite_eq']
      _ = f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2)))) := by
          rw [← Finset.sum_mul, tech.hP.2, one_mul]
  calc (∑ a, μ a * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2)))))
      = ∑ a, μ a * ∑ b, gridKernel tech pol grid a b * f (grid.point b.2) :=
        Finset.sum_congr rfl fun a _ => by rw [key a]
    _ = ∑ b, (∑ a, μ a * gridKernel tech pol grid a b) * f (grid.point b.2) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b, μ b * f (grid.point b.2) :=
        Finset.sum_congr rfl fun b _ => by rw [hstat b]

#print axioms InvariantLawRefinementLimit.expect_projected_step

/-- **Invariance defect bound.** For `f` of Lipschitz bound `L`, the stationary mean of `f`
at the unprojected (continuum) successor stock differs from its mean at grid capital by at
most `L * eps`, where `eps` bounds the rounding error at every grid state. The defect is
exactly the price of projection: exact invariance holds at the projected successor
(`expect_projected_step`), and the Lipschitz bound converts rounding error in stock into
error in the test function. Without a Lipschitz bound there is no such conversion (Stage
1281 `grid_law_not_capital_law` is the indicator case). -/
theorem defect_bound {G : Type*} [Fintype G] [DecidableEq G] (tech : TechShock S) (pol : Policy S)
    (grid : CapitalGrid G)
    (μ : S × G → ℝ) (hμ : MarkovStationary.Law μ)
    (hstat : InvariantLaws.Stationary (gridKernel tech pol grid) μ)
    (f : ℝ → ℝ) (L eps : ℝ)
    (hf : LipschitzBound f L)
    (hmesh : ∀ a : S × G,
      |roundingError tech pol grid a| ≤ eps) :
    |(∑ a, μ a * f (stepKc tech pol a.1 (grid.point a.2))) - ∑ a, μ a * f (grid.point a.2)| ≤ L * eps := by
  have hexact := expect_projected_step tech pol grid μ hμ hstat f
  rw [← hexact, ← Finset.sum_sub_distrib]
  calc |(∑ a, (μ a * f (stepKc tech pol a.1 (grid.point a.2))
          - μ a * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2))))))|
      ≤ ∑ a, |μ a * f (stepKc tech pol a.1 (grid.point a.2))
          - μ a * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, μ a * (L * eps) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hterm : μ a * f (stepKc tech pol a.1 (grid.point a.2))
            - μ a * f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2))))
            = μ a * (f (stepKc tech pol a.1 (grid.point a.2))
              - f (grid.point (grid.project (stepKc tech pol a.1 (grid.point a.2))))) := by ring
        rw [hterm, abs_mul, abs_of_nonneg (hμ.1 a)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ.1 a)
        calc |f (stepKc tech pol a.1 (grid.point a.2)) - f (grid.point (grid.project
                    (stepKc tech pol a.1 (grid.point a.2))))|
            ≤ L * |stepKc tech pol a.1 (grid.point a.2) - grid.point (grid.project
                      (stepKc tech pol a.1 (grid.point a.2)))| :=
              hf _ _
          _ = L * |roundingError tech pol grid a| := by
              unfold roundingError
              rw [abs_sub_comm]
          _ ≤ L * eps := by
              refine mul_le_mul_of_nonneg_left (hmesh a) ?_
              by_contra hL
              push_neg at hL
              have h := hf 0 1
              norm_num at h
              linarith [abs_nonneg (f 0 - f 1)]
    _ = L * eps := by
        rw [← Finset.sum_mul, hμ.2, one_mul]

#print axioms InvariantLawRefinementLimit.defect_bound

/-- **Mean reproduction up to mesh error.** Mean policy investment differs from mean
depreciation requirement by at most `eps`, where `eps` bounds the rounding error. Stage 1281
`grid_law_moments` gives the exact identity with the mean rounding error as the discrepancy;
the mesh bound controls that term. Exact mean reproduction is therefore a refinement-limit
statement, not a finite-grid one. -/
theorem mean_reproduction_bound {G : Type*} [Fintype G] [DecidableEq G] (tech : TechShock S)
    (pol : Policy S)
    (grid : CapitalGrid G)
    (μ : S × G → ℝ) (hμ : MarkovStationary.Law μ)
    (hstat : InvariantLaws.Stationary (gridKernel tech pol grid) μ)
    (eps : ℝ)
    (hmesh : ∀ a : S × G,
      |roundingError tech pol grid a| ≤ eps) :
    |(∑ a, μ a * pol a.1 (grid.point a.2)) - ∑ a, μ a * (δcS tech a.1 * grid.point a.2)| ≤ eps := by
  have hmom := (grid_law_moments tech pol grid μ hμ hstat).2
  have hdiff : (∑ a, μ a * pol a.1 (grid.point a.2)) - ∑ a, μ a * (δcS tech a.1 * grid.point a.2)
      = -∑ a, μ a * roundingError tech pol grid a := by
    rw [hmom]
    ring
  rw [hdiff, abs_neg]
  calc |(∑ a, μ a * roundingError tech pol grid a)| ≤ ∑ a, |μ a * roundingError tech pol grid a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, μ a * |roundingError tech pol grid a| :=
        Finset.sum_congr rfl fun a _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 a)]
    _ ≤ ∑ a, μ a * eps :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hmesh a) (hμ.1 a)
    _ = eps := by rw [← Finset.sum_mul, hμ.2, one_mul]

#print axioms InvariantLawRefinementLimit.mean_reproduction_bound

/-- **Feller leg: the policy step is Lipschitz in the stock when the policy is.** If policy
investment has Lipschitz bound `Lp` in the stock in every shock state and outflow rates lie
in `[0, 1]`, the one-step stock map has Lipschitz bound `1 + Lp`, and `f` composed with the
step has bound `L * (1 + Lp)` when `f` has bound `L`. Policy regularity is supplied and
named here; it is the Feller-type hypothesis a measure-level invariance limit would spend,
and it is not derived from optimality anywhere in the base. -/
theorem step_lipschitz (tech : TechShock S) (pol : Policy S) (Lp : ℝ) (hLp : 0 ≤ Lp)
    (hpol : ∀ (s : S) (x y : ℝ), |pol s x - pol s y| ≤ Lp * |x - y|)
    (hδ : ∀ s : S, 0 ≤ δcS tech s ∧ δcS tech s ≤ 1)
    (f : ℝ → ℝ) (L : ℝ) (hf : LipschitzBound f L) :
    (∀ (s : S) (x y : ℝ),
      |stepKc tech pol s x - stepKc tech pol s y| ≤ (1 + Lp) * |x - y|) ∧ ∀ (s : S) (x y : ℝ),
      |f (stepKc tech pol s x) - f (stepKc tech pol s y)| ≤ (L * (1 + Lp)) * |x - y| := by
  have hstep : ∀ (s : S) (x y : ℝ),
      |stepKc tech pol s x - stepKc tech pol s y| ≤ (1 + Lp) * |x - y| := by
    intro s x y
    have hdiff : stepKc tech pol s x - stepKc tech pol s y
        = (1 - δcS tech s) * (x - y) + (pol s x - pol s y) := by
      unfold stepKc
      ring
    have hcoef : |(1 - δcS tech s) * (x - y)| ≤ |x - y| := by
      rw [abs_mul]
      calc |1 - δcS tech s| * |x - y| ≤ 1 * |x - y| :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hδ s).2],
                by linarith [(hδ s).1]⟩) (abs_nonneg _)
        _ = |x - y| := one_mul _
    calc |stepKc tech pol s x - stepKc tech pol s y|
        ≤ |(1 - δcS tech s) * (x - y)| + |pol s x - pol s y| := by
          rw [hdiff]
          exact abs_add_le _ _
      _ ≤ |x - y| + Lp * |x - y| :=
          add_le_add hcoef (hpol s x y)
      _ = (1 + Lp) * |x - y| := by ring
  refine ⟨hstep, fun s x y => ?_⟩
  calc |f (stepKc tech pol s x) - f (stepKc tech pol s y)|
      ≤ L * |stepKc tech pol s x - stepKc tech pol s y| :=
        hf _ _
    _ ≤ L * ((1 + Lp) * |x - y|) := by
        refine mul_le_mul_of_nonneg_left (hstep s x y) ?_
        by_contra hL
        push_neg at hL
        have h := hf 0 1
        norm_num at h
        linarith [abs_nonneg (f 0 - f 1)]
    _ = (L * (1 + Lp)) * |x - y| := by ring

#print axioms InvariantLawRefinementLimit.step_lipschitz

/-- **A tight, refining sequence of capital grids.** One shock process and one policy; at
each `n` a finite grid, whose type may grow with `n` and which carries its own finiteness,
decidable-equality and nonemptiness data. The supplied controls are exactly the ones Stage
1281 named as missing: all grid points lie in one band `[lo, hi]` with `0 ≤ lo` (support
tightness, uniform in `n`), the rounding error at every grid state of grid `n` is at most
`eps n` (mesh control), and `eps n → 0` (refinement). No law and no convergence is supplied.
Each field carries its own type on its own line. -/
structure GridSequence (S : Type*) [Fintype S] where
  tech : TechShock S
  pol : Policy S
  G : ℕ → Type
  finG : ∀ n : ℕ, Fintype (G n)
  decG : ∀ n : ℕ, DecidableEq (G n)
  neG : ∀ n : ℕ, Nonempty (G n)
  grid : ∀ n : ℕ, CapitalGrid (G n)
  lo : ℝ
  hi : ℝ
  eps : ℕ → ℝ
  lo_nonneg : 0 ≤ lo
  lo_le_hi : lo ≤ hi
  points_in_band : ∀ (n : ℕ) (g : G n), lo ≤ (grid n).point g ∧ (grid n).point g ≤ hi
  mesh_le : ∀ (n : ℕ) (a : S × G n),
    letI := finG n
    |roundingError tech pol (grid n) a| ≤ eps n
  eps_nonneg : ∀ n : ℕ, 0 ≤ eps n
  eps_tendsto : Tendsto eps atTop (𝓝 0)

#print axioms InvariantLawRefinementLimit.GridSequence

/-- **A grid sequence with invariant laws chosen per grid.** The law at each `n` is a law on
(shock, grid point) pairs, invariant for the Stage 1281 induced grid kernel. Existence is
`ofGridSequence`; the choice per grid is part of the data, and `negative_selection_matters`
shows different choices can give different limit means. -/
structure RefinementData (S : Type*) [Fintype S] where
  seq : GridSequence S
  μ : ∀ n : ℕ, S × seq.G n → ℝ
  law : ∀ n : ℕ,
    letI := seq.finG n
    MarkovStationary.Law (μ n)
  stationary : ∀ n : ℕ,
    letI := seq.finG n
    letI := seq.decG n
    InvariantLaws.Stationary (gridKernel seq.tech seq.pol (seq.grid n)) (μ n)

#print axioms InvariantLawRefinementLimit.RefinementData

/-- **Invariant laws exist at every grid of the sequence.** Stage 1281
`grid_stationary_exists` at each `n`, with the grid's own finiteness data installed; the
laws are then chosen once and for all. Tightness and mesh control are not spent here:
existence per grid was already Stage 1281. What they buy is the limit behaviour below. -/
noncomputable def ofGridSequence (Q : GridSequence S) [Nonempty S] : RefinementData S := by
  have hex : ∀ n : ℕ, ∃ μ : S × Q.G n → ℝ, (letI := Q.finG n; MarkovStationary.Law μ) ∧
      (letI := Q.finG n; letI := Q.decG n;
       InvariantLaws.Stationary (gridKernel Q.tech Q.pol (Q.grid n)) μ) := by
    intro n
    letI := Q.finG n
    letI := Q.decG n
    letI := Q.neG n
    obtain ⟨μ, hμ, hstat, -⟩ :=
      grid_stationary_exists Q.tech Q.pol (Q.grid n)
    exact ⟨μ, hμ, hstat⟩
  choose μ hlaw hstat using hex
  exact ⟨Q, μ, hlaw, hstat⟩

#print axioms InvariantLawRefinementLimit.ofGridSequence

/-- Mean grid capital along the sequence: the stationary-law mean of the identity test
function at each grid. -/
def meanSeq (R : RefinementData S) : ℕ → ℝ :=
  fun n => gridExpect (R.seq.finG n) (R.μ n) (R.seq.grid n) (fun x : ℝ => x)

#print axioms InvariantLawRefinementLimit.meanSeq

/-- Stationary mean of a test function of grid capital along the sequence. -/
def testExpect (R : RefinementData S) (f : ℝ → ℝ) : ℕ → ℝ :=
  fun n => gridExpect (R.seq.finG n) (R.μ n) (R.seq.grid n) f

#print axioms InvariantLawRefinementLimit.testExpect

/-- Stationary mean of a test function at the unprojected (continuum) successor stock along
the sequence. The gap between this and `testExpect` is the invariance defect. -/
def stepExpect (R : RefinementData S) (f : ℝ → ℝ) : ℕ → ℝ :=
  fun n =>
    letI := R.seq.finG n
    ∑ a, R.μ n a * f (stepKc R.seq.tech R.seq.pol a.1 ((R.seq.grid n).point a.2))

#print axioms InvariantLawRefinementLimit.stepExpect

/-- The invariance defect along the sequence: successor mean minus grid mean of the test
function. Exact invariance would make it zero; projection makes it small only under mesh
control and a Lipschitz bound. -/
def defectSeq (R : RefinementData S) (f : ℝ → ℝ) : ℕ → ℝ :=
  fun n => stepExpect R f n - testExpect R f n

#print axioms InvariantLawRefinementLimit.defectSeq

/-- **Means lie in the band at every grid.** Tightness spent once: `expect_mem_Icc` for the
identity test function, with the grid's own finiteness data installed. The bound is uniform
in `n`, which is exactly what Stage 1281's escaping grids lack. -/
theorem mean_in_band (R : RefinementData S) (n : ℕ) : R.seq.lo ≤ meanSeq R n ∧ meanSeq R n ≤ R.seq.hi := by
  letI := R.seq.finG n
  have hlaw : MarkovStationary.Law (R.μ n) := R.law n
  show R.seq.lo ≤ (∑ a, R.μ n a * (R.seq.grid n).point a.2) ∧
    (∑ a, R.μ n a * (R.seq.grid n).point a.2) ≤ R.seq.hi
  exact expect_mem_Icc (R.μ n) hlaw (R.seq.grid n) (fun x : ℝ => x) R.seq.lo R.seq.hi
    (fun g => R.seq.points_in_band n g)

#print axioms InvariantLawRefinementLimit.mean_in_band

/-- **A subsequence of means converges inside the band.** Compactness of `[lo, hi]` applied
to `mean_in_band`. The limit mean is a number in the band, not yet a limit law; which
subsequence and which limit depend on the chosen laws (`negative_selection_matters`). -/
theorem mean_subseq_converges (R : RefinementData S) : ∃ (Lstar : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => meanSeq R (φ n)) atTop (𝓝 Lstar) ∧ R.seq.lo ≤ Lstar ∧ Lstar ≤ R.seq.hi := by
  obtain ⟨Lstar, hmem, φ, hφ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := meanSeq R) (fun n => mean_in_band R n)
  exact ⟨Lstar, φ, hφ, hlim, hmem.1, hmem.2⟩

#print axioms InvariantLawRefinementLimit.mean_subseq_converges

/-- **Defect bound along the sequence.** At grid `n` the invariance defect for `f` of
Lipschitz bound `L` is at most `L * eps n`: `defect_bound` with the grid's own data
installed and the supplied mesh control spent. -/
theorem defect_bound_seq (R : RefinementData S) (f : ℝ → ℝ) (L : ℝ) (hf : LipschitzBound f L) (n : ℕ) :
    |defectSeq R f n| ≤ L * R.seq.eps n := by
  letI := R.seq.finG n
  letI := R.seq.decG n
  have hlaw : MarkovStationary.Law (R.μ n) := R.law n
  have hstat : InvariantLaws.Stationary (gridKernel R.seq.tech
        R.seq.pol (R.seq.grid n)) (R.μ n) := R.stationary n
  have hmesh : ∀ a : S × R.seq.G n,
      |roundingError R.seq.tech R.seq.pol (R.seq.grid n) a| ≤ R.seq.eps n :=
    fun a => R.seq.mesh_le n a
  show |(∑ a, R.μ n a * f (stepKc R.seq.tech R.seq.pol a.1 ((R.seq.grid n).point a.2)))
        - ∑ a, R.μ n a * f ((R.seq.grid n).point a.2)|
      ≤ L * R.seq.eps n
  exact defect_bound R.seq.tech R.seq.pol (R.seq.grid n) (R.μ n) hlaw hstat f L (R.seq.eps n) hf hmesh

#print axioms InvariantLawRefinementLimit.defect_bound_seq

/-- **The defect vanishes under refinement.** Mesh control `eps n → 0` and the defect bound
give defect tending to zero for every Lipschitz test function: invariance holds in the
refinement limit at expectation level. -/
theorem defect_tendsto_zero (R : RefinementData S) (f : ℝ → ℝ) (L : ℝ) (hf : LipschitzBound f L) :
    Tendsto (defectSeq R f) atTop (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero (defectSeq R f)).mpr (squeeze_zero
    (fun n => abs_nonneg _)
    (fun n => defect_bound_seq R f L hf n) ?_)
  have h := R.seq.eps_tendsto.const_mul L
  simpa using h

#print axioms InvariantLawRefinementLimit.defect_tendsto_zero

/-- **Mean reproduction error along the sequence.** At grid `n`, mean policy investment
differs from mean depreciation requirement by at most `eps n`, hence the discrepancy tends
to zero under refinement: exact mean reproduction in the limit, approximate with explicit
error at every finite grid. -/
theorem mean_reproduction_seq (R : RefinementData S) : (∀ n : ℕ,
      letI := R.seq.finG n
      |(∑ a, R.μ n a * R.seq.pol a.1 ((R.seq.grid n).point a.2)) - ∑ a, R.μ n a
              * (δcS R.seq.tech a.1 * (R.seq.grid n).point a.2)| ≤ R.seq.eps n) ∧
    Tendsto R.seq.eps atTop (𝓝 0) := by
  refine ⟨fun n => ?_, R.seq.eps_tendsto⟩
  letI := R.seq.finG n
  letI := R.seq.decG n
  have hlaw : MarkovStationary.Law (R.μ n) := R.law n
  have hstat : InvariantLaws.Stationary (gridKernel R.seq.tech
        R.seq.pol (R.seq.grid n)) (R.μ n) := R.stationary n
  have hmesh : ∀ a : S × R.seq.G n,
      |roundingError R.seq.tech R.seq.pol (R.seq.grid n) a| ≤ R.seq.eps n :=
    fun a => R.seq.mesh_le n a
  show |(∑ a, R.μ n a * R.seq.pol a.1 ((R.seq.grid n).point a.2)) - ∑ a, R.μ n a
            * (δcS R.seq.tech a.1 * (R.seq.grid n).point a.2)| ≤ R.seq.eps n
  exact mean_reproduction_bound R.seq.tech R.seq.pol (R.seq.grid n) (R.μ n) hlaw hstat (R.seq.eps n) hmesh

#print axioms InvariantLawRefinementLimit.mean_reproduction_seq

/-- **Joint subsequential limit of test-function means.** For `f` of Lipschitz bound `L`,
stationary means of `f` are uniformly bounded by tightness (`expect_abs_le`), so a
subsequence converges; along the same subsequence the means of `f` at the unprojected
successor converge to the same limit, because the defect between them tends to zero. This is
invariance in the limit for this `f`, stated without assembling a limit measure. -/
theorem expect_subseq_limit (R : RefinementData S) (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzBound f L) :
    ∃ (A : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => testExpect R f (φ n)) atTop (𝓝 A) ∧
      Tendsto (fun n => stepExpect R f (φ n)) atTop (𝓝 A) := by
  have hbound : ∀ n : ℕ, testExpect R f n ∈ Set.Icc (-(|f 0| + L * R.seq.hi)) (|f 0| + L * R.seq.hi) := by
    intro n
    letI := R.seq.finG n
    have hlaw : MarkovStationary.Law (R.μ n) := R.law n
    have habs : |(∑ a, R.μ n a * f ((R.seq.grid n).point a.2))| ≤ |f 0| + L * R.seq.hi :=
      expect_abs_le (R.μ n) hlaw (R.seq.grid n) f L R.seq.lo R.seq.hi hL R.seq.lo_nonneg hf
        (fun g => R.seq.points_in_band n g)
    have hshow : testExpect R f n = ∑ a, R.μ n a * f ((R.seq.grid n).point a.2) := rfl
    rw [hshow]
    exact abs_le.mp habs
  obtain ⟨A, -, φ, hφ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := testExpect R f) hbound
  refine ⟨A, φ, hφ, hlim, ?_⟩
  have hdef : Tendsto (fun n => defectSeq R f (φ n)) atTop (𝓝 0) :=
    (defect_tendsto_zero R f L hf).comp hφ.tendsto_atTop
  have hEq : (fun n => stepExpect R f (φ n)) = fun n => testExpect R f (φ n) + defectSeq R f (φ n) :=
    funext fun n => by
      unfold defectSeq
      ring
  rw [hEq]
  simpa using hlim.add hdef

#print axioms InvariantLawRefinementLimit.expect_subseq_limit

/-- **The invariant band as the economic source of tightness.** When the grid band is the
Stage 1190/1195 invariant band `[Ilo / δhi, Ihi / δlo]` — outflow rates in `[δlo, δhi] ⊂ (0,
1)`, policy investment in `[Ilo, Ihi]` — Stage 1195 `band_tightness` derives that the
unprojected successor of any band stock stays in the band on every shock realisation, and
every mean of the refinement data lies in the band. Tightness is then a property of the
policy, not an assumption about the grids beyond their points lying where the economy itself
stays; only projection can move capital out of line, and mesh control bounds it. -/
theorem band_tightness_refinement (Q : GridSequence S) (Ilo Ihi δlo δhi : ℝ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s : S, δlo ≤ δcS Q.tech s ∧ δcS Q.tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ (s : S) (Kc : ℝ), Ilo ≤ Q.pol s Kc ∧ Q.pol s Kc ≤ Ihi)
    (hlo : Q.lo = Ilo / δhi) (hhi : Q.hi = Ihi / δlo) :
    (∀ (s : S) (x : ℝ), Ilo / δhi ≤ x → x ≤ Ihi / δlo → Ilo / δhi ≤ stepKc
          Q.tech Q.pol s x ∧ stepKc Q.tech Q.pol s x
          ≤ Ihi / δlo) ∧ ∀ (R : RefinementData S), R.seq = Q → ∀ n : ℕ,
      Ilo / δhi ≤ meanSeq R n ∧ meanSeq R n ≤ Ihi / δlo := by
  refine ⟨fun s x hxlo hxhi => ?_, fun R hRQ n => ?_⟩
  · have hband := (band_tightness Q.tech Q.pol x Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo
      hIhi hI ⟨hxlo, hxhi⟩).1 (fun _ => s) 1
    have hstep : pathKc Q.tech Q.pol (fun _ => s) x 1 = stepKc Q.tech Q.pol s x :=
      rfl
    rwa [hstep] at hband
  · have h := mean_in_band R n
    rw [hRQ, hlo, hhi] at h
    exact h

#print axioms InvariantLawRefinementLimit.band_tightness_refinement

/-- **Headline: invariant law refinement limit.** Every tight, refining grid sequence
carries invariant laws at every grid (constructed, Stage 1281) whose mean capital lies in
the band and subconverges inside it, whose invariance defect vanishes for every Lipschitz
test function, whose stationary test-function means subconverge jointly with successor means
to one limit, and whose mean reproduction error is at most `eps n` at grid `n`. The limit is
at expectation level along subsequences; no limit measure is assembled and no uniqueness is
claimed. -/
theorem invariant_law_refinement_limit (Q : GridSequence S) [Nonempty S] :
    ∃ R : RefinementData S, R.seq = Q ∧ (∀ n : ℕ, R.seq.lo ≤ meanSeq R n ∧ meanSeq R n ≤ R.seq.hi) ∧
      (∃ (Lstar : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => meanSeq R (φ n)) atTop (𝓝 Lstar) ∧ R.seq.lo ≤ Lstar ∧ Lstar ≤ R.seq.hi) ∧
      (∀ (f : ℝ → ℝ) (L : ℝ), LipschitzBound f L → Tendsto (defectSeq R f) atTop (𝓝 0)) ∧
      (∀ (f : ℝ → ℝ) (L : ℝ), 0 ≤ L → LipschitzBound f L → ∃ (A : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun n => testExpect R f (φ n)) atTop (𝓝 A) ∧
          Tendsto (fun n => stepExpect R f (φ n)) atTop (𝓝 A)) ∧ (∀ n : ℕ,
        letI := R.seq.finG n
        |(∑ a, R.μ n a * R.seq.pol a.1 ((R.seq.grid n).point a.2)) - ∑ a, R.μ n a * (δcS R.seq.tech
                    a.1 * (R.seq.grid n).point a.2)|
          ≤ R.seq.eps n) := by
  refine ⟨ofGridSequence Q, rfl, fun n => mean_in_band _ n, mean_subseq_converges _, fun f L hf =>
      defect_tendsto_zero _ f L hf,
    fun f L hL hf => expect_subseq_limit _ f L hL hf, (mean_reproduction_seq _).1⟩

#print axioms InvariantLawRefinementLimit.invariant_law_refinement_limit


/-- The test function `|x - 1 / 4|` has Lipschitz bound `1`. Used in the mesh NEGATIVE and
at the witness. -/
theorem lip_abs_sub_quarter : LipschitzBound (fun x : ℝ => |x - 1 / 4|) 1 := by
  intro x y
  calc |(fun x : ℝ => |x - 1 / 4|) x - (fun x : ℝ => |x - 1 / 4|) y| = |(|x - 1 / 4| - |y - 1 / 4|)| := rfl
    _ ≤ |(x - 1 / 4) - (y - 1 / 4)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = 1 * |x - y| := by
        rw [show (x - 1 / 4) - (y - 1 / 4) = x - y by ring, one_mul]

#print axioms InvariantLawRefinementLimit.lip_abs_sub_quarter

/-- Auxiliary: a strictly monotone map `ℕ → ℕ` dominates the identity, so means along any
subsequence of an escaping sequence still escape. -/
theorem strictMono_nat_le {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∀ n : ℕ, n ≤ φ n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have h := hφ (show n < n + 1 by omega)
      omega

#print axioms InvariantLawRefinementLimit.strictMono_nat_le

/-- **NEGATIVE: without tightness there is no refinement limit.** Stage 1281
`refinement_boundary` transported: singleton grids with points escaping to infinity carry
stationary laws at every `n`, mean capital is `n`, no uniform band bounds the means, and no
subsequence of means converges. The band hypothesis in `GridSequence` therefore cannot be
dropped or derived from per-grid invariance. -/
theorem negative_escaping_no_tightness : ∃ (grid : ℕ → CapitalGrid (Fin 1))
        (μ : ℕ → Fin 1 → ℝ), (∀ n : ℕ, MarkovStationary.Law (μ n) ∧
        InvariantLaws.Stationary (fun _ _ => 1) (μ n)) ∧ (∀ n : ℕ,
        gridMean (μ n) (grid n) = n) ∧ (¬ ∃ B : ℝ, ∀ n : ℕ,
        gridMean (μ n) (grid n) ≤ B) ∧ ¬ ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n =>
          gridMean (μ (φ n)) (grid (φ n))) atTop (𝓝 L) := by
  obtain ⟨grid, μ, hlaw, hmean, -⟩ :=
    refinement_boundary
  refine ⟨grid, μ, hlaw, hmean, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h := hB n
    rw [hmean n] at h
    linarith
  · rintro ⟨L, φ, hφ, hlim⟩
    have hfun : (fun n =>
          gridMean (μ (φ n)) (grid (φ n))) = fun n => (φ n : ℝ) :=
      funext fun n => hmean (φ n)
    rw [hfun] at hlim
    obtain ⟨n, hn1, hn2⟩ :=
      ((hlim.eventually (Iio_mem_nhds (show L < L + 1 by linarith))).and
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (L + 1))).exists
    have hle : (n : ℝ) ≤ (φ n : ℝ) := by
      exact_mod_cast strictMono_nat_le hφ n
    linarith

#print axioms InvariantLawRefinementLimit.negative_escaping_no_tightness

/-- **NEGATIVE: tightness without mesh control does not give continuum invariance.** The
Stage 1281 witness grid has points `{0, 1}` in the band `[0, 1]` and carries the invariant
law `witnessLaw`, yet for the 1-Lipschitz test function `|x - 1 / 4|` the invariance defect
is exactly `1 / 4`: stationary mean `1 / 2` at grid capital, `1 / 4` at the unprojected
successor. On the constant sequence the defect does not tend to zero. Mesh control `eps n →
0` cannot be dropped; compare Stage 1281 `grid_law_not_capital_law`, the indicator case. -/
theorem negative_tight_without_mesh : MarkovStationary.Law witnessLaw ∧ InvariantLaws.Stationary
        (gridKernel witnessTech witnessPolicy witnessGrid)
        witnessLaw ∧ (∀ g : Fin 2, 0 ≤ witnessGrid.point g ∧ witnessGrid.point g ≤ 1) ∧
      LipschitzBound (fun x : ℝ => |x - 1 / 4|) 1 ∧
      |((∑ a, witnessLaw a * |stepKc witnessTech witnessPolicy a.1 (witnessGrid.point a.2) - 1 / 4|)
          - ∑ a, witnessLaw a * |witnessGrid.point a.2 - 1 / 4|)| = 1 / 4 ∧ ¬ Tendsto (fun _ : ℕ =>
          |((∑ a, witnessLaw a * |stepKc witnessTech witnessPolicy a.1 (witnessGrid.point a.2) - 1 / 4|)
              - ∑ a, witnessLaw a * |witnessGrid.point a.2 - 1 / 4|)|) atTop (𝓝 0) := by
  have hpoint : (∑ a, witnessLaw a * |witnessGrid.point a.2 - 1 / 4|) = 1 / 2 := by
    simp [witnessLaw, witnessGrid, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hstep : (∑ a, witnessLaw a * |stepKc witnessTech witnessPolicy a.1 (witnessGrid.point a.2)
            - 1 / 4|) = 1 / 4 := by
    norm_num [witnessLaw, witnessTech, witnessPolicy, witnessGrid, stepKc, δcS, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hdefect : |((∑ a, witnessLaw a * |stepKc witnessTech witnessPolicy a.1
                (witnessGrid.point a.2) - 1 / 4|)
          - ∑ a, witnessLaw a * |witnessGrid.point a.2 - 1 / 4|)| = 1 / 4 := by
    rw [hstep, hpoint]
    norm_num
  refine ⟨witnessLaw_law, witnessLaw_stationary,
    fun g => by
      fin_cases g <;>
        norm_num [witnessGrid, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons], lip_abs_sub_quarter, hdefect, ?_⟩
  intro hlim
  have hconst : Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hfun : (fun _ : ℕ =>
          |((∑ a, witnessLaw a * |stepKc witnessTech witnessPolicy a.1 (witnessGrid.point a.2) - 1 / 4|)
              - ∑ a, witnessLaw a * |witnessGrid.point a.2 - 1 / 4|)|)
        = fun _ : ℕ => (1 / 4 : ℝ) :=
      funext fun _ => hdefect
    rwa [hfun] at hlim
  have hEq := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at hEq

#print axioms InvariantLawRefinementLimit.negative_tight_without_mesh

/-- **NEGATIVE: tightness and invariance do not select a limit.** Two invariant laws on one
tight grid (points `{0, 1}`, identity kernel, Stage 1281 non-uniqueness) have mean capital
`0` and `1`; alternating the selection between them gives a sequence of stationary means
with no limit. The headline's subsequence and limit therefore depend on the chosen laws, and
a unique limit law needs an ergodicity hypothesis supplied from outside. -/
theorem negative_selection_matters : MarkovStationary.Law ![1, 0] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![1, 0] ∧ MarkovStationary.Law ![0, 1] ∧
      InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![0, 1] ∧
      gridMean (![1, 0] : Fin 2 → ℝ)
          (⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ :
            CapitalGrid (Fin 2)) = 0 ∧
      gridMean (![0, 1] : Fin 2 → ℝ)
          (⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩ :
            CapitalGrid (Fin 2)) = 1 ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ =>
          gridMean (if Even n then (![1, 0] : Fin 2 → ℝ)
            else ![0, 1])
            (⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
              fun g => by fin_cases g <;> norm_num⟩ :
              CapitalGrid (Fin 2)))
          atTop (𝓝 L) := by
  obtain ⟨hlaw0, hstat0, hlaw1, hstat1, hm0, hm1, -⟩ :=
    grid_stationary_not_unique_not_convergent
  refine ⟨hlaw0, hstat0, hlaw1, hstat1, hm0, hm1, ?_⟩
  rintro ⟨L, hL⟩
  have hmean : ∀ n : ℕ, gridMean (if Even n then ![1, 0] else ![0, 1])
          ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
            fun g => by fin_cases g <;> norm_num⟩
        = if Even n then (0 : ℝ) else 1 := by
    intro n
    by_cases h : Even n
    · rw [if_pos h, if_pos h]
      exact hm0
    · rw [if_neg h, if_neg h]
      exact hm1
  have htop : ∀ c : ℕ, 0 < c → Tendsto (fun n : ℕ => c * n) atTop atTop :=
    fun c hc => tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id
  have heven : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    have h : Tendsto (fun n : ℕ =>
          gridMean (if Even (2 * n) then ![1, 0] else ![0, 1])
            ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
              fun g => by fin_cases g <;> norm_num⟩) atTop (𝓝 L) :=
      hL.comp (htop 2 (by norm_num))
    have hfun : (fun n : ℕ =>
          gridMean (if Even (2 * n) then ![1, 0] else ![0, 1])
            ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
              fun g => by fin_cases g <;> norm_num⟩)
        = fun _ : ℕ => (0 : ℝ) :=
      funext fun n => by
        rw [hmean (2 * n), if_pos ⟨n, by ring⟩]
    rwa [hfun] at h
  have hodd : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    have h : Tendsto (fun n : ℕ =>
          gridMean (if Even (2 * n + 1) then ![1, 0] else ![0, 1])
            ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
              fun g => by fin_cases g <;> norm_num⟩) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_mono (fun n : ℕ => by omega : ∀ n : ℕ, n ≤ 2 * n + 1) tendsto_id)
    have hfun : (fun n : ℕ =>
          gridMean (if Even (2 * n + 1) then ![1, 0] else ![0, 1])
            ⟨![0, 1], fun x => if x < 1 / 2 then 0 else 1,
              fun g => by fin_cases g <;> norm_num⟩)
        = fun _ : ℕ => (1 : ℝ) :=
      funext fun n => by
        rw [hmean (2 * n + 1), if_neg]
        rintro ⟨r, hr⟩
        omega
    rwa [hfun] at h
  have h0 : L = 0 :=
    tendsto_nhds_unique heven tendsto_const_nhds
  have h1 : L = 1 :=
    tendsto_nhds_unique hodd tendsto_const_nhds
  rw [h0] at h1
  norm_num at h1

#print axioms InvariantLawRefinementLimit.negative_selection_matters

/-- Witness shock process: one shock state, outflow rate `1 / 2`, unit productivity. -/
noncomputable def witnessTech1 : TechShock (Fin 1) where
  P := fun _ _ => 1
  hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
  A := fun _ => 1
  hA := fun _ => by norm_num
  δw := fun _ => 1 / 2
  δr := fun _ => 0
  δo := fun _ => 0
  hδ := fun _ => by norm_num

#print axioms InvariantLawRefinementLimit.witnessTech1

/-- Witness policy: constant investment `1 / 4`. The unprojected successor of stock `x` is
`x / 2 + 1 / 4`, with fixed point `1 / 2`. -/
def witnessPol1 : Policy (Fin 1) :=
  fun _ _ => 1 / 4

#print axioms InvariantLawRefinementLimit.witnessPol1

/-- Witness grid at refinement level `n`: points `1 / 2 ± 1 / (n + 2)`, projection at the
midpoint `1 / 2`. The points close in on the fixed point `1 / 2` as `n` grows; this is
refinement around the stationary stock. -/
noncomputable def witnessGridAt (n : ℕ) : CapitalGrid (Fin 2) where
  point := ![1 / 2 - 1 / ((n : ℝ) + 2), 1 / 2 + 1 / ((n : ℝ) + 2)]
  project := fun x => if x < 1 / 2 then 0 else 1
  point_nonneg := by
    intro g
    have hdpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hdle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    fin_cases g
    · show (0 : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 2)
      linarith
    · show (0 : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 2)
      linarith

#print axioms InvariantLawRefinementLimit.witnessGridAt

/-- **Witness mesh bound, with numbers.** At grid `n` the rounding error at either point is
`1 / (2 * (n + 2))` in absolute value — the successor of `1 / 2 ± 1 / (n + 2)` is `1 / 2 ± 1
/ (2 * (n + 2))`, projecting back to its starting point — hence at most `eps n = 1 / (n +
1)`. Mesh control is verified here, not supplied. -/
theorem witness_mesh (n : ℕ) (a : Fin 1 × Fin 2) :
    |roundingError witnessTech1 witnessPol1 (witnessGridAt n) a| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨s, g⟩ := a
  have hdpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hdle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  fin_cases g
  · have hstep : stepKc witnessTech1 witnessPol1 s ((witnessGridAt n).point 0)
        = 1 / 2 - (1 / ((n : ℝ) + 2)) / 2 := by
      show (1 - (1 / 2 + 0 + 0)) * (1 / 2 - 1 / ((n : ℝ) + 2)) + 1 / 4 = 1 / 2 - (1 / ((n : ℝ) + 2)) / 2
      ring
    have hproj : (witnessGridAt n).project (1 / 2 - (1 / ((n : ℝ) + 2)) / 2) = 0 := by
      show (if 1 / 2 - (1 / ((n : ℝ) + 2)) / 2 < 1 / 2
          then (0 : Fin 2) else 1) = 0
      rw [if_pos (by linarith)]
    have hpoint : (witnessGridAt n).point 0 = 1 / 2 - 1 / ((n : ℝ) + 2) := rfl
    show |roundingError witnessTech1 witnessPol1 (witnessGridAt n) (s, 0)|
      ≤ 1 / ((n : ℝ) + 1)
    unfold roundingError
    rw [hstep, hproj, hpoint,
      show (1 / 2 - 1 / ((n : ℝ) + 2)) - (1 / 2 - (1 / ((n : ℝ) + 2)) / 2)
          = -((1 / ((n : ℝ) + 2)) / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  · have hstep : stepKc witnessTech1 witnessPol1 s ((witnessGridAt n).point 1)
        = 1 / 2 + (1 / ((n : ℝ) + 2)) / 2 := by
      show (1 - (1 / 2 + 0 + 0)) * (1 / 2 + 1 / ((n : ℝ) + 2)) + 1 / 4 = 1 / 2 + (1 / ((n : ℝ) + 2)) / 2
      ring
    have hproj : (witnessGridAt n).project (1 / 2 + (1 / ((n : ℝ) + 2)) / 2) = 1 := by
      show (if 1 / 2 + (1 / ((n : ℝ) + 2)) / 2 < 1 / 2
          then (0 : Fin 2) else 1) = 1
      rw [if_neg (by linarith)]
    have hpoint : (witnessGridAt n).point 1 = 1 / 2 + 1 / ((n : ℝ) + 2) := by
      simp only [witnessGridAt, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
    show |roundingError witnessTech1 witnessPol1 (witnessGridAt n) (s, 1)|
      ≤ 1 / ((n : ℝ) + 1)
    unfold roundingError
    rw [hstep, hproj, hpoint,
      show (1 / 2 + 1 / ((n : ℝ) + 2)) - (1 / 2 + (1 / ((n : ℝ) + 2)) / 2)
          = (1 / ((n : ℝ) + 2)) / 2 by ring, abs_of_pos (by linarith)]
    linarith

#print axioms InvariantLawRefinementLimit.witness_mesh

/-- **Witness grid sequence.** One shock state, outflow `1 / 2`, constant investment `1 /
4`, grids with points `1 / 2 ± 1 / (n + 2)` in the band `[0, 2]`, mesh `eps n = 1 / (n + 1)
→ 0` by `witness_mesh`. The band is the invariant band for `Ilo = 0`, `Ihi = 1 / 2`, `δlo =
1 / 4`, `δhi = 3 / 4`. -/
noncomputable def witnessGridSeq : GridSequence (Fin 1) where
  tech := witnessTech1
  pol := witnessPol1
  G := fun _ => Fin 2
  finG := fun _ => inferInstance
  decG := fun _ => inferInstance
  neG := fun _ => ⟨0⟩
  grid := witnessGridAt
  lo := 0
  hi := 2
  eps := fun n => 1 / ((n : ℝ) + 1)
  lo_nonneg := le_refl 0
  lo_le_hi := by norm_num
  points_in_band := by
    intro n g
    have hdpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hdle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    fin_cases g
    · show (0 : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 2) ∧
        1 / 2 - 1 / ((n : ℝ) + 2) ≤ 2
      constructor <;> linarith
    · show (0 : ℝ) ≤ 1 / 2 + 1 / ((n : ℝ) + 2) ∧
        1 / 2 + 1 / ((n : ℝ) + 2) ≤ 2
      constructor <;> linarith
  mesh_le := fun n a => witness_mesh n a
  eps_nonneg := fun n =>
    div_nonneg zero_le_one (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  eps_tendsto := tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms InvariantLawRefinementLimit.witnessGridSeq

/-- **Non-vacuity witness.** Every hypothesis of the headline holds at `witnessGridSeq` with
numbers: invariant laws exist at every grid, mean capital lies in `[0, 2]` and a subsequence
of means converges inside `[0, 2]`, the invariance defect for `|x - 1 / 4|` tends to zero,
mesh `1 / (n + 1)` tends to zero, and the band leg applies — the unprojected successor of
any stock in `[0, 2]` stays in `[0, 2]`, since `[0, 2]` is the invariant band at `Ilo = 0`,
`Ihi = 1 / 2`, `δlo = 1 / 4`, `δhi = 3 / 4`. Nothing is proved vacuously. -/
theorem refinement_witness : ∃ R : RefinementData (Fin 1), R.seq = witnessGridSeq ∧
      (∀ n : ℕ, 0 ≤ meanSeq R n ∧ meanSeq R n ≤ 2) ∧ (∃ (Lstar : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => meanSeq R (φ n)) atTop (𝓝 Lstar) ∧ 0 ≤ Lstar ∧ Lstar ≤ 2) ∧
      Tendsto (defectSeq R (fun x : ℝ => |x - 1 / 4|)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧ ∀ (s : Fin 1) (x : ℝ), 0 ≤ x → x ≤ 2 →
        0 ≤ stepKc witnessTech1 witnessPol1 s x ∧ stepKc witnessTech1 witnessPol1 s x ≤ 2 := by
  obtain ⟨R, hRseq, hband, hsub, hdefect, -, -⟩ :=
    invariant_law_refinement_limit witnessGridSeq
  obtain ⟨Lstar, φ, hφ, hlim, hLlo, hLhi⟩ := hsub
  have hbandleg := (band_tightness_refinement witnessGridSeq
    0 (1 / 2) (1 / 4) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
    (fun s => by
      show (1 / 4 : ℝ) ≤ 1 / 2 + 0 + 0 ∧ 1 / 2 + 0 + 0 ≤ 3 / 4
      norm_num)
    (le_refl 0) (by norm_num)
    (fun s Kc => by
      show (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 2
      norm_num)
    (by show (0 : ℝ) = 0 / (3 / 4); norm_num)
    (by show (2 : ℝ) = (1 / 2) / (1 / 4); norm_num)).1
  refine ⟨R, hRseq, fun n => ?_, ⟨Lstar, φ, hφ, hlim, ?_, ?_⟩,
    hdefect (fun x : ℝ => |x - 1 / 4|) 1 lip_abs_sub_quarter,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun s x hx0 hx2 => ?_⟩
  · have h := hband n
    rw [hRseq] at h
    exact h
  · rw [hRseq] at hLlo
    exact hLlo
  · rw [hRseq] at hLhi
    exact hLhi
  · have h := hbandleg s x (by
      show (0 : ℝ) / (3 / 4) ≤ x
      simpa using hx0) (by
      show x ≤ (1 / 2 : ℝ) / (1 / 4)
      norm_num at hx2 ⊢
      linarith)
    refine ⟨?_, ?_⟩
    · have h1 := h.1
      norm_num at h1
      exact h1
    · have h2 := h.2
      norm_num at h2
      show stepKc witnessGridSeq.tech witnessGridSeq.pol s x ≤ 2
      linarith

#print axioms InvariantLawRefinementLimit.refinement_witness

end InvariantLawRefinementLimit
