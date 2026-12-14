/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import MarkovStationary
import InvariantLaws
import MarkovShocks
import StochasticBoundaries
import ErgodicShares
import ComputeTechnologyMarkovShocks
import StochasticComputeCapitalPolicy
import StochasticComputeSolvency
import UnequalPatienceComputeGE

/-!
# Stationary distribution of the stochastic compute economy (Stage 1195)

Wave 5 puts the Stage 1186 reproducing economy under finite-state
shocks. This stage is its long-run leg: a stationary law over shock
states (Stage 1110) joined to state-contingent aggregates, giving
stationary means of output, rent, wages, the compute bill, investment
and depreciation requirement; the two-state closed form; the long-run
ownership share; tightness of compute capital from the Stage 1190
invariant band; and the boundaries — non-uniqueness and
non-convergence without ergodicity, and mean reproduction without
solvency.

Quantifier discipline (wave rule): stationary means are
*stationary-law* statements under a law from Stage 1110/1047, the band
is *pathwise* (every history), solvency comparisons use the Stage 1192
quantifiers, and almost-sure language appears only in
`share_long_run`, where an ergodic measure on histories is supplied as
in the Stage 638 family — Wave 5 constructs no such measure.
Ergodicity, where claimed, is supplied, never derived.

**Supplied:** the kernel and its stochasticity, the state-contingent
aggregate processes (output, rent, wage, compute bill, investment,
stock; the Stage 1193 equilibrium generating them is not yet landed,
so they enter as supplied processes and every result is conditional on
them, as in Stage 1194), the replacement policy and band data, the
ergodic measure and return process in `share_long_run`, patience
weights and initial shares. **Derived:** existence of a stationary law
and of stationary means with the resource identity in mean,
reproduction in mean from mean stationarity, the two-state closed
form with gap and convergence, the share long run, band tightness with
bounded means, affinity of means in the law, and the two NEGATIVE
boundaries. Nothing about the shock law is derived beyond stationary
laws and means.

* `stationary_aggregates_exist` (stationary-law): some stationary law
  exists (Stage 1110 `exists_stationary`); under it the statewise
  resource identity (rent + wage + compute bill = output, the Stage
  1193 `incomes_exhaust` form, supplied statewise) averages to the
  same identity in mean; bounded aggregates have bounded means;
  constant aggregates are their own mean (the deterministic Stage 1186
  economy is the degenerate case); and one kernel step does not move
  any stationary mean.
* `stationary_reproduction_mean` (stationary-law): if the
  state-contingent stock is stationary in mean under the Stage 1188
  outflow rates, mean investment equals mean depreciation
  requirement, `E[I] = E[δcS * Kc]`. Reproduction in mean is strictly
  weaker than Stage 1186 pathwise reproduction and Stage 1192
  pathwise solvency; the three are ordered, not identified (see the
  second NEGATIVE).
* `two_state_closed_form` (stationary-law): the two-state stationary
  law is `![q / (p + q), p / (p + q)]` (Stage 1047 `two_state_law`),
  every stationary mean is the `q / (p + q), p / (p + q)` weighted
  average, the good-state probability is unique (Stage 1041
  `stationary_unique`), the gap decays as `(1 - p - q)^n` (Stage 1041
  `iterate_gap`), and `0 < p + q < 2` gives convergence from any
  start (Stage 1041 `converges`).
* `share_long_run` (almost surely, supplied ergodic measure): the
  unique highest long-run log return takes the whole ownership share
  without contributions (Stage 638 `share_one_ae`), and a
  non-contributor with lower long-run log return vanishes relative to
  a higher-return holder even when others contribute (Stage 638
  `contrib_ratio_zero_ae`).
* `share_concentration_floor` (pathwise): unequal patience
  concentrates ownership on the most patient type and has no
  interior stationary division under full sale (Stage 1181
  `patient_concentration`, `no_interior_stationary_unequal`), while
  equal-grant issuance below full sale holds every type above a
  positive floor (Stage 1181 `stationary_distribution`). The
  stationary share distribution is degenerate except under
  contribution/issuance floors.
* `band_tightness` (pathwise + stationary-law): compute capital stays
  in the Stage 1190 invariant band on every history
  (`band_invariant_compute`), stationary means of band-bounded
  aggregates lie in the band, and the mean of the stock itself lies
  in the band at every date: the capital process is tight, stated as
  band plus bounded means.
* `mixture_stationary` (stationary-law): convex mixtures of
  stationary laws are laws and stationary (Stage 1047
  `stationary_convex`), and stationary aggregates are affine in the
  law — non-uniqueness propagates linearly to means.
* `stationary_not_unique_not_convergent` (NEGATIVE): the flip kernel
  (`p = q = 1`) has a stationary law but no convergence from any
  start off `1 / 2` (Stage 1049 `flip_boundary`), and a reducible
  kernel has two stationary laws giving different aggregate means, so
  it is not an ergodic regime: "the" long-run distribution does not
  exist without an ergodicity hypothesis.
* `mean_reproduction_not_solvency` (NEGATIVE): stationary-mean
  reproduction coexists with positive insolvent mass — mean
  investment equals mean requirement while the bad state underinvests
  and is insolvent with mass `1 / 2` (Stage 1192
  `expected_solvent_not_pathwise` lifted). Long-run average balance
  does not imply survival.

**Built on.** Stage 1110 (`Law`, `step`, `exists_stationary`), Stage
1047 (`Stationary`, `stationary_convex`, `two_state_law`), Stage 1041
(`kernel`, `step`, `stationary_unique`, `iterate_gap`, `converges`),
Stage 1049 (`flip_boundary`), Stage 638 (`share_one_ae`,
`contrib_ratio_zero_ae`), Stage 1188 (`TechShock`, `δcS`, `meanUnder`
— `StationaryAggregates` is Stage 1188's mean under a law, not a new
sum), Stage 1190 (`Policy`, `pathKc`, `band_invariant_compute`),
Stage 1192 (`ExpectedSolvent`, `LawSolvent`, `PathwiseSolvent`,
`insolventMass`, `expected_solvent_not_pathwise`), Stage 1181
(`sharePath`, `aggPatience`, `patient_concentration`,
`no_interior_stationary_unequal`, `stationary_distribution`). The
Stage 1193 aggregates are supplied, not imported: that stage had not
landed when this module was drafted.

**Status: PARTIAL.** Stationary means over shock states are proved,
but there is no invariant law for compute capital `Kc` on `ℝ`: band
tightness is not an invariant distribution, and constructing one needs
Feller/continuity machinery not in the repo (named open, as in Stage
1132). Uniqueness and convergence hold only under supplied ergodicity
hypotheses; no convergence rates beyond the two-state gap; the
aggregate processes are conditional on the unlanded Stage 1193
equilibrium.

**Not claimed.** A capital invariant law on a continuum; uniqueness or
convergence of the long-run distribution in general; that mean
reproduction implies solvency or survival; that dividends insure
wages; any number about a real economy.
-/

namespace StationaryDistributionComputeGE

open Finset MeasureTheory Filter Topology

variable {S : Type*} [Fintype S]

/-- Stationary mean of a state-contingent aggregate `f` under the law
`μ`: Stage 1188's `meanUnder`, `∑ s, μ s * f s`. Output, wage,
dividend, shortfall and capital services all enter through this one
mean; no second averaging operator is introduced. -/
def StationaryAggregates (μ : S → ℝ) (f : S → ℝ) : ℝ :=
  ComputeTechnologyMarkovShocks.meanUnder μ f

/-- An ergodic regime: exactly one stationary law. This is a supplied
hypothesis wherever it is used, never a derived property of a kernel;
`stationary_not_unique_not_convergent` shows it can fail. -/
def ErgodicRegime (P : S → S → ℝ) : Prop :=
  ∃! μ, MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ

/-- **Stationary aggregates exist, with the resource identity in mean
(stationary-law).** Some stationary law exists (Stage 1110); under it,
rent + wage + compute bill exhaust output in mean exactly as they do
statewise (the supplied Stage 1193 `incomes_exhaust` form averaged),
bounded aggregates have means within the bound, a constant aggregate
is its own mean (deterministic regression), and one kernel step moves
no stationary mean. -/
theorem stationary_aggregates_exist [Nonempty S] (P : S → S → ℝ)
    (hP : StochasticEconomy.Stochastic P) (rent wage bill Y : S → ℝ)
    (hexhaust : ∀ s, rent s + wage s + bill s = Y s) :
    ∃ μ : S → ℝ, MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
      StationaryAggregates μ rent + StationaryAggregates μ wage
          + StationaryAggregates μ bill
        = StationaryAggregates μ Y ∧
      (∀ (f : S → ℝ) (B : ℝ), (∀ s, |f s| ≤ B) →
        |StationaryAggregates μ f| ≤ B) ∧
      (∀ c : ℝ, StationaryAggregates μ (fun _ => c) = c) ∧
      (∀ f : S → ℝ, StationaryAggregates (MarkovStationary.step P μ) f
        = StationaryAggregates μ f) := by
  obtain ⟨μ, hμ, hstat⟩ :=
    MarkovStationary.exists_stationary (P := P) hP.1 hP.2
  refine ⟨μ, hμ, hstat, ?_, ?_, ?_, ?_⟩
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← hexhaust s]; ring
  · intro f B hf
    unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    calc |∑ s, μ s * f s| ≤ ∑ s, |μ s * f s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, μ s * |f s| := Finset.sum_congr rfl fun s _ => by
          rw [abs_mul, abs_of_nonneg (hμ.1 s)]
      _ ≤ ∑ s, μ s * B := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hf s) (hμ.1 s)
      _ = B := by rw [← Finset.sum_mul, hμ.2, one_mul]
  · intro c
    unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    rw [← Finset.sum_mul, hμ.2, one_mul]
  · intro f
    have hstep : MarkovStationary.step P μ = μ :=
      funext fun s' => hstat s'
    rw [hstep]

/-- **Reproduction in mean (stationary-law).** If the state-contingent
compute stock is stationary in mean under the Stage 1188 outflow
rates — mean next stock equals mean stock — then mean investment
equals mean depreciation requirement. This is an average identity
only: it does not hold statewise, and it implies neither Stage 1186
pathwise reproduction nor Stage 1192 pathwise solvency. -/
theorem stationary_reproduction_mean
    (tech : ComputeTechnologyMarkovShocks.TechShock S) (μ Kc I : S → ℝ)
    (hmeanstat : StationaryAggregates μ
        (fun s => (1 - ComputeTechnologyMarkovShocks.δcS tech s) * Kc s
          + I s)
      = StationaryAggregates μ Kc) :
    StationaryAggregates μ I
      = StationaryAggregates μ
          (fun s => ComputeTechnologyMarkovShocks.δcS tech s * Kc s) := by
  unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    at hmeanstat ⊢
  have hsplit : (∑ s, μ s
        * ((1 - ComputeTechnologyMarkovShocks.δcS tech s) * Kc s + I s))
      = (∑ s, μ s * Kc s)
        - (∑ s, μ s
            * (ComputeTechnologyMarkovShocks.δcS tech s * Kc s))
        + ∑ s, μ s * I s := by
    calc (∑ s, μ s
          * ((1 - ComputeTechnologyMarkovShocks.δcS tech s) * Kc s + I s))
        = ∑ s, (μ s * Kc s
            - μ s * (ComputeTechnologyMarkovShocks.δcS tech s * Kc s)
            + μ s * I s) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s, μ s * Kc s)
            - (∑ s, μ s
                * (ComputeTechnologyMarkovShocks.δcS tech s * Kc s))
            + ∑ s, μ s * I s := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit] at hmeanstat
  linarith

/-- **Two-state closed form (stationary-law).** The stationary law is
`![q / (p + q), p / (p + q)]` (Stage 1047 `two_state_law`), every
aggregate mean is that weighted average, the stationary good-state
probability is unique (Stage 1041 `stationary_unique`), the gap to it
decays as `(1 - p - q)^n` (Stage 1041 `iterate_gap`), and
`0 < p + q < 2` gives convergence from any start (Stage 1041
`converges`). The endpoint `p + q = 2` is the flip NEGATIVE below. -/
theorem two_state_closed_form {p q : ℝ} (h : 0 < p + q) (f : Fin 2 → ℝ) :
    InvariantLaws.Stationary (MarkovShocks.kernel p q)
        ![q / (p + q), p / (p + q)] ∧
      StationaryAggregates ![q / (p + q), p / (p + q)] f
        = (q * f 0 + p * f 1) / (p + q) ∧
      (∀ x : ℝ, MarkovShocks.step p q x = x → x = q / (p + q)) ∧
      (∀ (x : ℝ) (n : ℕ), (MarkovShocks.step p q)^[n] x - q / (p + q)
        = (1 - p - q) ^ n * (x - q / (p + q))) ∧
      (p + q < 2 → ∀ x : ℝ,
        Tendsto (fun n => (MarkovShocks.step p q)^[n] x) atTop
          (𝓝 (q / (p + q)))) := by
  refine ⟨InvariantLaws.two_state_law (p := p) (q := q) h, ?_, ?_, ?_, ?_⟩
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  · intro x hx
    have huniq := MarkovShocks.stationary_unique (p := p) (q := q)
      (x := x) h hx
    unfold MarkovShocks.pstar at huniq
    exact huniq
  · intro x n
    have hgap := MarkovShocks.iterate_gap (p := p) (q := q) h x n
    unfold MarkovShocks.pstar at hgap
    exact hgap
  · intro h2 x
    have hconv := MarkovShocks.converges (p := p) (q := q) h h2 x
    unfold MarkovShocks.pstar at hconv
    exact hconv

/-- **Ownership share in the long run (almost surely, supplied
ergodic measure).** Under a supplied ergodic measure on histories —
the Stage 638 interface, not constructed here — the unique highest
long-run log return takes the whole share without contributions
(`share_one_ae`), and a non-contributor `k` with lower long-run log
return than `h` vanishes relative to `h` even when other types
contribute (`contrib_ratio_zero_ae`). Contributions by others do not
rescue a non-contributor; the floor that does is Stage 1181's
issuance floor, in `share_concentration_floor`. -/
theorem share_long_run {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]
    [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
    {ν : Measure (ℕ → Sx)} [IsProbabilityMeasure ν]
    (hν : Ergodic ErgodicShares.shift ν)
    {g : Hh → Sx → ℝ} (hg : ∀ h s, 0 < g h s) {i h k : Hh}
    (hgap : ∀ j, j ≠ i →
      ∫ y, Real.log (g j (y 0)) ∂ν < ∫ y, Real.log (g i (y 0)) ∂ν)
    {x : (ℕ → Sx) → ℕ → Hh → ℝ} (hx : ∀ y t j, 0 < x y t j)
    (hstep : ∀ y t j, x y (t + 1) i / x y (t + 1) j
      = x y t i / x y t j * (g i (y t) / g j (y t)))
    (hgapk : ∫ y, Real.log (g k (y 0)) ∂ν
      < ∫ y, Real.log (g h (y 0)) ∂ν)
    {e : ℕ → Hh → ℝ} (he : ∀ t j, 0 ≤ e t j) (hek : ∀ t, e t k = 0)
    {x' : (ℕ → Sx) → ℕ → Hh → ℝ} (hx' : ∀ y t j, 0 ≤ x' y t j)
    (hxh : ∀ y t, 0 < x' y t h)
    (hnext : ∀ y t, x' y (t + 1)
      = ShareDynamics.next (x' y t) (fun j => g j (y t)) (e t))
    (hx0 : ∀ y, 0 < x' y 0 k) :
    (∀ᵐ y ∂ν, Tendsto (fun n => x y n i / ∑ j, x y n j) atTop (𝓝 1)) ∧
      (∀ᵐ y ∂ν, Tendsto (fun n => x' y n k / x' y n h) atTop (𝓝 0)) :=
  ⟨ErgodicShares.share_one_ae (ν := ν) (g := g) (h := i) (x := x)
      hν hg hgap hx hstep,
    ErgodicShares.contrib_ratio_zero_ae (ν := ν) (g := g) (h := h)
      (k := k) (e := e) (x := x') hν hg hgapk he hek hx' hxh hnext hx0⟩

/-- **Concentration, and the floor that survives it (pathwise).**
Unequal patience concentrates ownership on the uniquely most patient
type under full sale, and no interior division is stationary there
(Stage 1181); equal-grant issuance below full sale instead holds
every type's next share above the positive issuance floor (Stage 1181
`stationary_distribution`). The stationary share distribution is
degenerate except under such floors. -/
theorem share_concentration_floor {I : Type*} [Fintype I] [Nonempty I]
    {γ lam : ℝ} {β x0 x : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (hx : VotedOwnership.Simplex x) (hxpos : ∀ j, 0 < x j) :
    (Monotone (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
        atTop (𝓝 0)) ∧
      Tendsto (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
        atTop (𝓝 1)) ∧
    ((∀ j k, β j ≠ β k → ConstrainedShares.stepK γ 1 β x ≠ x) ∧
      (∀ j, UnequalPatienceComputeGE.aggPatience β x < β j →
        x j < ConstrainedShares.stepK γ 1 β x j)) ∧
    (0 ≤ lam → lam < 1 → 0 < γ → ∀ j,
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ConstrainedShares.stepK γ lam β x j ∧
        0 < ConstrainedShares.stepK γ lam β x j) :=
  ⟨UnequalPatienceComputeGE.patient_concentration (γ := γ) (β := β)
      (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax,
    UnequalPatienceComputeGE.no_interior_stationary_unequal (γ := γ)
      (β := β) (x := x) hγ hβ hx hxpos,
    fun hl0 hl1 hγ' =>
      (UnequalPatienceComputeGE.stationary_distribution (γ := γ)
        (lam := lam) (β := β) (x := x) hγ hl0 hl1.le hβ hx).2.1 hγ' hl1⟩

/-- **Band tightness (pathwise + stationary-law).** Compute capital
stays in the Stage 1190 invariant band on every history
(`band_invariant_compute`); under any law, the stationary mean of a
band-bounded aggregate lies in the band, and in particular the mean
of the stock itself lies in the band at every date. This is tightness
stated as band plus bounded means — explicitly not an invariant law
for `Kc` on `ℝ`, which remains open. -/
theorem band_tightness
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (pol : StochasticComputeCapitalPolicy.Policy S)
    (Kc0 Ilo Ihi δlo δhi : ℝ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
      ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ pol s Kc ∧ pol s Kc ≤ Ihi)
    (hK0 : Ilo / δhi ≤ Kc0 ∧ Kc0 ≤ Ihi / δlo) :
    (∀ (h : ℕ → S) (t : ℕ),
      Ilo / δhi ≤ StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t
          ≤ Ihi / δlo) ∧
    (∀ (μ : S → ℝ), MarkovStationary.Law μ → ∀ (f : S → ℝ) (a b : ℝ),
      (∀ s, a ≤ f s ∧ f s ≤ b) →
        a ≤ StationaryAggregates μ f ∧ StationaryAggregates μ f ≤ b) ∧
    (∀ (μ : S → ℝ), MarkovStationary.Law μ → ∀ (h : ℕ → S) (t : ℕ),
      Ilo / δhi ≤ StationaryAggregates μ
          (fun _ => StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t) ∧
        StationaryAggregates μ
            (fun _ => StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t)
          ≤ Ihi / δlo) := by
  have hband : ∀ (h : ℕ → S) (t : ℕ),
      Ilo / δhi ≤ StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t
          ≤ Ihi / δlo ∧
        (0 < Ilo →
          0 < StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t) :=
    fun h t => StochasticComputeCapitalPolicy.band_invariant_compute
      (tech := tech) (π := pol) (h := h) (Kc0 := Kc0) (Ilo := Ilo)
      (Ihi := Ihi) (δlo := δlo) (δhi := δhi)
      hδlo hδle hδhi hδ hIlo hIhi hI hK0 t
  refine ⟨fun h t => ⟨(hband h t).1, (hband h t).2.1⟩, ?_, ?_⟩
  · intro μ hμ f a b hf
    unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    constructor
    · calc a = ∑ s, μ s * a := by
            rw [← Finset.sum_mul, hμ.2, one_mul]
        _ ≤ ∑ s, μ s * f s := Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hf s).1 (hμ.1 s)
    · calc (∑ s, μ s * f s) ≤ ∑ s, μ s * b :=
            Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hf s).2 (hμ.1 s)
        _ = b := by rw [← Finset.sum_mul, hμ.2, one_mul]
  · intro μ hμ h t
    have hmean : StationaryAggregates μ
        (fun _ => StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t)
        = StochasticComputeCapitalPolicy.pathKc tech pol h Kc0 t := by
      unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
      rw [← Finset.sum_mul, hμ.2, one_mul]
    rw [hmean]
    exact ⟨(hband h t).1, (hband h t).2.1⟩

/-- **Mixtures of stationary laws (stationary-law).** A convex
mixture of two stationary laws is a law and is stationary (Stage 1047
`stationary_convex`), and stationary aggregates are affine in the
law: where the stationary law is not unique, the means move linearly
with the mixture, so non-uniqueness of the law is non-uniqueness of
every aggregate mean that separates the two laws. -/
theorem mixture_stationary (P : S → S → ℝ) (μ ν : S → ℝ)
    (hμ : MarkovStationary.Law μ) (hν : MarkovStationary.Law ν)
    (hμs : InvariantLaws.Stationary P μ)
    (hνs : InvariantLaws.Stationary P ν)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (f : S → ℝ) :
    MarkovStationary.Law (fun s => a * μ s + (1 - a) * ν s) ∧
      InvariantLaws.Stationary P (fun s => a * μ s + (1 - a) * ν s) ∧
      StationaryAggregates (fun s => a * μ s + (1 - a) * ν s) f
        = a * StationaryAggregates μ f
          + (1 - a) * StationaryAggregates ν f := by
  refine ⟨⟨fun s => add_nonneg (mul_nonneg ha0 (hμ.1 s))
      (mul_nonneg (by linarith) (hν.1 s)), ?_⟩,
    InvariantLaws.stationary_convex (P := P) (μ := μ) (ν := ν)
      hμs hνs a, ?_⟩
  · calc (∑ s, (a * μ s + (1 - a) * ν s))
        = a * (∑ s, μ s) + (1 - a) * (∑ s, ν s) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = 1 := by rw [hμ.2, hν.2]; ring
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    calc (∑ s, (a * μ s + (1 - a) * ν s) * f s)
        = a * (∑ s, μ s * f s) + (1 - a) * (∑ s, ν s * f s) := by
          rw [Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = a * (∑ s, μ s * f s) + (1 - a) * (∑ s, ν s * f s) := rfl

/-- **NEGATIVE: stationary need not be unique, and need not be
convergent.** The flip kernel (`p = q = 1`) has the stationary law
`![1 / (1 + 1), 1 / (1 + 1)]` yet the good-state probability converges
from no start off `1 / 2` (Stage 1049 `flip_boundary`). A reducible
kernel — the identity on two states — has two stationary laws whose
means of the same aggregate are `0` and `1`, so it is not an ergodic
regime. "The" long-run distribution does not exist without an
ergodicity hypothesis, which is supplied, never derived. -/
theorem stationary_not_unique_not_convergent :
    (InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
        ![1 / (1 + 1), 1 / (1 + 1)] ∧
      ∀ x : ℝ, x ≠ 1 / 2 → ¬ ∃ L : ℝ,
        Tendsto (fun n => (MarkovShocks.step 1 1)^[n] x) atTop (𝓝 L)) ∧
    ∃ (P : Fin 2 → Fin 2 → ℝ) (μ ν f : Fin 2 → ℝ),
      MarkovStationary.Law μ ∧ InvariantLaws.Stationary P μ ∧
        MarkovStationary.Law ν ∧ InvariantLaws.Stationary P ν ∧
        StationaryAggregates μ f = 0 ∧ StationaryAggregates ν f = 1 ∧
        ¬ ErgodicRegime P := by
  have hlawμ : MarkovStationary.Law ![1, 0] := by
    refine ⟨fun s => by fin_cases s <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons], ?_⟩
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have hlawν : MarkovStationary.Law ![0, 1] := by
    refine ⟨fun s => by fin_cases s <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons], ?_⟩
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have hstatμ : InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![1, 0] := by
    intro s'
    fin_cases s' <;> norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have hstatν : InvariantLaws.Stationary ![![1, 0], ![0, 1]] ![0, 1] := by
    intro s'
    fin_cases s' <;> norm_num [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨⟨InvariantLaws.two_state_law (p := 1) (q := 1) (by norm_num),
      fun x hx => StochasticBoundaries.flip_boundary (x := x) hx⟩,
    ![![1, 0], ![0, 1]], ![1, 0], ![0, 1], ![0, 1],
    hlawμ, hstatμ, hlawν, hstatν, ?_, ?_, ?_⟩
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  · rintro ⟨μ0, -, huniq⟩
    have e1 := huniq ![1, 0] ⟨hlawμ, hstatμ⟩
    have e2 := huniq ![0, 1] ⟨hlawν, hstatν⟩
    have heq : (![1, 0] : Fin 2 → ℝ) = ![0, 1] := e1.trans e2.symm
    have h0 := congrFun heq 0
    simp at h0

/-- **NEGATIVE: mean reproduction is not solvency (stationary-law vs
pathwise).** Under the uniform law — stationary for the flip kernel —
mean investment equals mean depreciation requirement while investment
in the bad state falls short of requirement, expected cash is
positive, yet insolvent mass is `1 / 2`, law solvency fails and
pathwise solvency fails (Stage 1192 `expected_solvent_not_pathwise`).
Long-run average balance does not imply survival on the realised
history. -/
theorem mean_reproduction_not_solvency :
    InvariantLaws.Stationary (MarkovShocks.kernel 1 1)
        (fun _ : Fin 2 => 1 / 2) ∧
      StationaryAggregates (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 2 else 0)
        = StationaryAggregates (fun _ : Fin 2 => 1 / 2) (fun _ => 1) ∧
      (fun s : Fin 2 => if s = 0 then (2 : ℝ) else 0) 1
        < (fun _ : Fin 2 => (1 : ℝ)) 1 ∧
      StochasticComputeSolvency.ExpectedSolvent (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then 3 else -1) ∧
        StochasticComputeSolvency.insolventMass (fun _ : Fin 2 => 1 / 2)
            (fun s => if s = 0 then 3 else -1) = 1 / 2 ∧
        ¬ StochasticComputeSolvency.LawSolvent (fun _ : Fin 2 => 1 / 2)
            (fun s => if s = 0 then 3 else -1) ∧
        ¬ StochasticComputeSolvency.PathwiseSolvent
            (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1) := by
  obtain ⟨hexp, -, hmass, hlaw, hpath⟩ :=
    StochasticComputeSolvency.expected_solvent_not_pathwise
  refine ⟨?_, ?_, by norm_num, hexp, hmass, hlaw, hpath⟩
  · intro s'
    fin_cases s' <;>
      norm_num [MarkovShocks.kernel, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · unfold StationaryAggregates ComputeTechnologyMarkovShocks.meanUnder
    norm_num [Fin.sum_univ_two]

end StationaryDistributionComputeGE

#print axioms StationaryDistributionComputeGE.stationary_aggregates_exist
#print axioms StationaryDistributionComputeGE.stationary_reproduction_mean
#print axioms StationaryDistributionComputeGE.two_state_closed_form
#print axioms StationaryDistributionComputeGE.share_long_run
#print axioms StationaryDistributionComputeGE.share_concentration_floor
#print axioms StationaryDistributionComputeGE.band_tightness
#print axioms StationaryDistributionComputeGE.mixture_stationary
#print axioms StationaryDistributionComputeGE.stationary_not_unique_not_convergent
#print axioms StationaryDistributionComputeGE.mean_reproduction_not_solvency
