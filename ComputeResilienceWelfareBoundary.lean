/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentComputeClaims
import VoluntaryComputeRiskPool
import ComputeReserveOptimization
import IncompleteMarketsComputeGE
import ComputeLossIncidence
import CommonModeComputeFailures
import ComputeNetworkShockPropagation
import ComputeSystemViability
import PostShockComputeRecovery
import StochasticProductiveComputeGE
import ComputeIncomeRiskSharing
import RiskWelfare

/-!
# Compute resilience and the welfare boundary (Stage 1206)

Wave 6 assembly. Stages 1197–1205 priced state-contingent claims,
formed voluntary pools, optimised reserves, built the
incomplete-markets equilibrium, exhausted loss incidence, bounded
common-mode failure, propagated network shocks, lifted viability to
the system and characterised post-shock recovery. This stage states
what those instruments jointly buy and what they cannot: a resilience
policy — reserve, pool premium, claim-span size, redundancy — moves
three objectives (expected consumption, insolvent mass, worst-state
shortfall) along a frontier; welfare rankings are asserted only
where convex-order/Jensen machinery licenses them; and every
improvement is paid for, by premium, holding cost, redundancy cost or
redistribution, unless it expands the claim span or reduces the
common component.

**Supplied:** the policy space, income and loss processes, the law,
the holding cost, utility where a ranking is claimed. **Derived:**
the frontier monotonicities and consumption identity, the rankings
that are valid and the correlation point where they vanish, the
acceptance bundle, the bundled boundaries, the worked example and
the payment identity.

* `resilience_frontier`: raising the reserve weakly lowers insolvent
  mass (Stage 1192) and worst-state shortfall, weakly raises holding
  cost, and expected consumption is exactly mean income minus
  holding cost, premium and expected shortfall. Once losses are
  already fully covered, a larger reserve strictly lowers expected
  consumption when holding is costly: past full cover the frontier
  is pure cost. The design's "weakly decreases expected consumption"
  is not monotone in general — below full cover the shortfall term
  falls — so the identity, not a false monotonicity, is the theorem.
  Worst-state *consumption* is likewise not monotone in the reserve
  (covered states lose the holding cost); the monotone worst-state
  object is the shortfall, and that is what the frontier carries.
* `welfare_ranking_where_valid`: pooling at a fair premium raises
  expected utility for concave utility (Jensen,
  `RiskWelfare.pooling_gain`); pooled variance share is strictly
  below the unpooled variance iff correlation is below one (Stage
  1198), and equals it at `ρ = 1` (Stage 1202) — resilience spending
  has zero variance return against purely common risk. Span
  expansion weakly raises attainable value and the expansion can be
  strict (Stage 1200). No scalar ranking across the three frontier
  objectives is claimed.
* `acceptance_tests_wave6`: the wave's nine legs bundled — span
  criterion (1197), voluntary participation at the fair premium
  (1198), reserve quantile rule (1199), span expansion (1200),
  incidence exhaustion (1201), common-mode floor (1202),
  propagation multiplier (1203), system viability criterion (1204),
  recovery criterion (1205).
* `boundaries_wave6`: the bundled NEGATIVEs — unspanned wage risk,
  adverse-selection exclusion, optimal reserve not solvent,
  incidence not elimination, redundancy floor at full correlation,
  network amplification, expected viability not viability, viability
  not welfare, recovery not restoration. Retained opens, not closed
  here or in the wave: general CRRA stochastic equilibrium
  existence, the capital invariant law, almost-sure ruin, dynamic
  reserve control, endogenous claim supply.
* `worked_example_resilience`: Stage 1196's two-state numbers
  (law `(2/3, 1/3)`, income `(16, 8)`) with loss `(0, 3)` and
  holding cost `1/4`: reserve `3` is optimal with cost `3/4` against
  `1` at zero reserve; insolvent mass falls from `1/3` to `0`; the
  fair pool premium for the loss claim is `1` and raises expected
  quadratic utility by exactly `21`; frontier points at both
  reserves are exact rationals.
* `regressions`: `ρ = 0` recovers the independent pooling formula;
  complete span makes the wage-floor claim tradeable and recovers
  the Stage 1194 Borch condition; one state collapses the frontier
  to the deterministic consumption and a zero-one insolvent mass;
  zero reserve and no pool leave consumption at income minus the
  uncovered loss, with wage risk unspanned by share claims.
* `no_free_resilience` (NEGATIVE): the payment identity. Any policy
  change that weakly raises consumption in every state pays for the
  shortfall reduction it achieves: extra holding cost plus extra
  premium is at most the statewise shortfall reduction, in every
  state. With reserve and premium unchanged consumption is unchanged;
  past full cover, extra reserve at positive holding cost strictly
  lowers consumption everywhere. Incidence exhaustion (Stage 1201)
  is the aggregate form: total incidence cannot fall below the loss.
  The two genuine free parameters remain span expansion and
  reduction of the common component, which change the loss or the
  feasible set rather than reallocating a fixed one.

**Status: PARTIAL.** Assembly and boundary statement for Wave 6.
Every leg cites a Wave 6 stage; rankings hold only under the stated
utility and correlation; the frontier is characterised by its
monotonicities and identity, not enumerated. No publish gate is
named for this stage; it is the wave boundary.

**Not claimed:** a scalar welfare ranking of frontier points; that
resilience spending helps against purely common risk beyond
reserving; closure of any retained open listed above; any number
about a real compute market.
-/

noncomputable section
open scoped BigOperators

namespace ComputeResilienceWelfareBoundary

variable {S J ι : Type*} [Fintype S] [Fintype J] [Fintype ι]
  [Nonempty S] [DecidableEq S] [DecidableEq J]

/-- A resilience policy: reserve held, pool premium paid, size of
the tradeable claim span, and operator redundancy. Span size and
redundancy enter through Stages 1200 and 1202 respectively; the
consumption accounting below prices reserve and premium directly. -/
structure ResiliencePolicy where
  reserve : ℝ
  poolPrem : ℝ
  spanSize : ℕ
  redundancy : ℕ

/-- Consumption in state `s` under a policy: income minus holding
cost on the reserve, minus the pool premium, minus the loss the
reserve does not cover. -/
def consAt (Y L : S → ℝ) (κ : ℝ) (pol : ResiliencePolicy) (s : S) : ℝ :=
  Y s - κ * pol.reserve - pol.poolPrem - max (L s - pol.reserve) 0

/-- The resilience frontier point of a policy: expected consumption,
insolvent mass (Stage 1192, cash `reserve - L`), and worst-state
shortfall. Three objectives, no scalarisation. -/
def frontier (μ Y L : S → ℝ) (κ : ℝ) (pol : ResiliencePolicy) :
    ℝ × ℝ × ℝ :=
  (∑ s, μ s * consAt Y L κ pol s,
   StochasticComputeSolvency.insolventMass μ (fun s => pol.reserve - L s),
   ⨆ s, max (L s - pol.reserve) 0)

omit [Nonempty S] [DecidableEq S] in
/-- Expected consumption identity: mean income minus holding cost,
premium and expected uncovered shortfall, for any law `μ`. -/
theorem expected_cons_identity (μ Y L : S → ℝ) (hμ : ∑ s, μ s = 1)
    (κ : ℝ) (pol : ResiliencePolicy) :
    (∑ s, μ s * consAt Y L κ pol s)
      = (∑ s, μ s * Y s) - κ * pol.reserve - pol.poolPrem
        - ∑ s, μ s * max (L s - pol.reserve) 0 := by
  have hterm : ∀ s : S, μ s * consAt Y L κ pol s
      = μ s * Y s - κ * pol.reserve * μ s - pol.poolPrem * μ s
        - μ s * max (L s - pol.reserve) 0 := by
    intro s
    unfold consAt
    ring
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hμ]
  ring

omit [Nonempty S] [DecidableEq S] in
/-- **The resilience frontier.** Raising the reserve (premium, span
and redundancy fixed) weakly lowers insolvent mass and worst-state
shortfall, weakly raises holding cost, and expected consumption
obeys the identity above. Past full cover, extra reserve at
positive holding cost strictly lowers expected consumption while
insolvent mass is already zero at both reserves: that segment of
the frontier is pure cost, the degenerate case in which no
objective improves. -/
theorem resilience_frontier (μ Y L : S → ℝ)
    (hμnn : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (pol pol' : ResiliencePolicy)
    (hprem : pol'.poolPrem = pol.poolPrem)
    (hR : pol.reserve ≤ pol'.reserve) :
    (frontier μ Y L κ pol').2.1 ≤ (frontier μ Y L κ pol).2.1 ∧
    (frontier μ Y L κ pol').2.2 ≤ (frontier μ Y L κ pol).2.2 ∧
    κ * pol.reserve ≤ κ * pol'.reserve ∧
    (frontier μ Y L κ pol).1
      = (∑ s, μ s * Y s) - κ * pol.reserve - pol.poolPrem
        - ∑ s, μ s * max (L s - pol.reserve) 0 ∧
    (0 < κ → pol.reserve < pol'.reserve →
      (∀ s, L s ≤ pol.reserve) →
      (frontier μ Y L κ pol').1 < (frontier μ Y L κ pol).1 ∧
      (frontier μ Y L κ pol).2.1 = 0 ∧
      (frontier μ Y L κ pol').2.1 = 0) := by
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left hR hκ,
    expected_cons_identity μ Y L hμ1 κ pol, ?_⟩
  · unfold frontier StochasticComputeSolvency.insolventMass
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : pol'.reserve - L s < 0
    · rw [ite_eq_left hs, ite_eq_left (by linarith)]
    · rw [ite_eq_right hs]
      split_ifs with hs'
      · exact hμnn s
      · exact le_refl 0
  · unfold frontier
    apply ciSup_mono (Set.Finite.bddAbove (Set.finite_range _))
    intro s
    exact max_le_max (by linarith) (le_refl 0)
  · intro hκpos hRlt hcover
    have hshort : ∀ (R : ℝ), pol.reserve ≤ R →
        (∑ s, μ s * max (L s - R) 0) = 0 := by
      intro R hRR
      apply Finset.sum_eq_zero
      intro s _
      have : L s - R ≤ 0 := by linarith [hcover s]
      rw [max_eq_right this, mul_zero]
    have hmass : ∀ (R : ℝ), pol.reserve ≤ R →
        StochasticComputeSolvency.insolventMass μ (fun s => R - L s) = 0 := by
      intro R hRR
      unfold StochasticComputeSolvency.insolventMass
      apply Finset.sum_eq_zero
      intro s _
      rw [ite_eq_right (by linarith [hcover s] : ¬ R - L s < 0)]
    refine ⟨?_, hmass pol.reserve (le_refl _), hmass pol'.reserve hR⟩
    unfold frontier
    rw [expected_cons_identity μ Y L hμ1 κ pol',
      expected_cons_identity μ Y L hμ1 κ pol,
      hshort pol'.reserve hR, hshort pol.reserve (le_refl _), hprem]
    have : κ * pol.reserve < κ * pol'.reserve :=
      mul_lt_mul_of_pos_left hRlt hκpos
    linarith

omit [Nonempty S] [DecidableEq S] in
/-- **Welfare ranking where valid.** Jensen: full pooling at the
mean weakly raises expected utility for concave utility. Pooled
variance share is strictly below unpooled variance exactly in the
regime `ρ < 1` (with more than one member and positive variance),
and equals it at `ρ = 1`: against purely common risk, pooling and
redundancy buy no variance reduction, only reserving remains.
Span expansion weakly raises attainable value and can be strict.
Outside these comparisons no ranking is asserted. -/
theorem welfare_ranking_where_valid (u : ℝ → ℝ)
    (hu : ConcaveOn ℝ Set.univ u) (μ c : S → ℝ)
    (hμnn : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    {n : ℕ} (hn : 1 < n) {σ2 ρ : ℝ} (hσ : 0 < σ2) (hρ : ρ < 1)
    (d : ℕ → S → ℝ) {A A' : Finset ℕ} (hA : A ⊆ A') :
    (∑ s, μ s * u (c s)) ≤ u (∑ s, μ s * c s) ∧
    CorrelatedPool.share n σ2 ρ < σ2 ∧
    CorrelatedPool.share n σ2 1 = σ2 ∧
    DynamicIncomplete.span d A ⊆ DynamicIncomplete.span d A' ∧
    (∃ (d' : ℕ → Fin 2 → ℝ),
      d' 1 ∈ DynamicIncomplete.span d' {0, 1} ∧
      d' 1 ∉ DynamicIncomplete.span d' {0}) := by
  have hpool := VoluntaryComputeRiskPool.pooling_gain_correlation
    (n := n) (by omega) σ2 ρ hσ.le hρ.le
  have hshare : CorrelatedPool.share n σ2 ρ < σ2 := by
    rw [hpool.1]
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hpos : 0 < (1 - ρ) * σ2 := mul_pos (by linarith) hσ
    have hdiv : (1 - ρ) * σ2 / n < (1 - ρ) * σ2 := by
      rw [div_lt_iff₀ hn0]
      nlinarith [hpos, hn1]
    linarith
  have hspan := IncompleteMarketsComputeGE.span_expansion_value
    (S := S) d hA (fun _ => 0)
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact le_refl 0⟩
  exact ⟨RiskWelfare.pooling_gain u hu μ c hμnn hμ1, hshare,
    hpool.2.2.1, hspan.1, hspan.2.2⟩

omit [DecidableEq S] [DecidableEq J] in
/-- **Acceptance tests, Wave 6.** The nine legs: span criterion
(1197), voluntary participation at the actuarially fair premium
(1198), reserve quantile rule (1199), span expansion (1200),
incidence exhaustion in levels and expectation (1201), common-mode
variance floor (1202), propagation multiplier (1203), system
viability criterion (1204), post-shock recovery criterion (1205).
Each leg is the cited stage's statement, quantified. -/
theorem acceptance_tests_wave6 :
    (∀ (d : J → StateContingentComputeClaims.Claim S)
        (τ : StateContingentComputeClaims.Claim S),
      τ ∈ StateContingentComputeClaims.Span d ↔
        ∃ θ : J → ℝ, ∀ s, τ s = IncompleteNegishi.pay d θ s) ∧
    (∀ (u : ℝ → ℝ) (μ y pay : S → ℝ) (F prem : ℝ),
      (∀ s, y s + pay s = F) → (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
      prem = ∑ s, μ s * pay s → ConcaveOn ℝ Set.univ u →
      VoluntaryComputeRiskPool.Participates u μ y prem pay) ∧
    (∀ (μ L : S → ℝ) (κ B Rstar : ℝ), MarkovStationary.Law μ →
      (∀ s, 0 ≤ L s) → (∀ s, L s ≤ B) →
      (∀ R, ComputeReserveOptimization.reserveCost μ L κ Rstar
        ≤ ComputeReserveOptimization.reserveCost μ L κ R) →
      (0 < Rstar → LossReserve.tailp μ L Rstar ≤ κ) ∧
      ∀ R1, R1 < Rstar → κ ≤ LossReserve.tailp μ L R1) ∧
    (∀ (d : ℕ → S → ℝ) (A A' : Finset ℕ), A ⊆ A' →
      DynamicIncomplete.span d A ⊆ DynamicIncomplete.span d A') ∧
    (∀ (L : S → ℝ) (inc : ComputeLossIncidence.Incidence S ι),
      ComputeLossIncidence.Exhausts L inc → ∀ π : S → ℝ,
      (∀ s, ∑ k, inc k s = L s) ∧
      (∑ s, π s * ∑ k, inc k s) = ∑ s, π s * L s) ∧
    (∀ (n : ℕ) (σ2 ρ : ℝ), 0 < n → 0 ≤ σ2 → ρ ≤ 1 →
      ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ) ∧
    (∀ (A : J → J → ℝ) (f Δf x x' : J → ℝ),
      (∀ g j, 0 ≤ A g j) → SelfReproduction.Productive A →
      (∀ j, 0 ≤ Δf j) →
      ComputeNetworkShockPropagation.Serves A f x →
      ComputeNetworkShockPropagation.Serves A (fun j => f j + Δf j) x' →
      ∀ j, Δf j ≤ x' j - x j) ∧
    (∀ (b : J → ComputeFirmBudgetPath.Budget)
        (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (B R : ℝ),
      (∀ t, Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
      ∀ T : ℕ,
      ComputeSystemViability.SystemViable b Kc I δw δr δo Clearing B R T ↔
        (∀ t < T, Clearing t) ∧
        (∀ t ≤ T, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall Kc I δw δr δo s
          ≤ Kc 0 - B) ∧
        (∀ t ≤ T, 0 ≤ ((∑ j, (b j).cash0) + R)
          + ∑ s ∈ Finset.range t, ∑ j, (b j).net s) ∧
        ∀ t ≤ T, R + ∑ j, (b j).reserve t
          ≤ R + ∑ j, (b j).cash t) ∧
    (∀ (tech : ComputeTechnologyMarkovShocks.TechShock S)
        (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S)
        (Kc0 Ilo Ihi δlo δhi : ℝ),
      0 < δlo → δlo ≤ δhi → δhi < 1 →
      (∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
        ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi) →
      0 ≤ Ilo → Ilo ≤ Ihi →
      (∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi) →
      0 ≤ Kc0 → Kc0 ≤ Ilo / δhi →
      ∀ ε : ℝ, 0 < ε → ∃ t,
        Ilo / δhi - ε
          ≤ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ≤ Ihi / δlo) := by
  refine ⟨fun d τ =>
      (StateContingentComputeClaims.span_characterisation (S := S) (J := J)
        d τ).1,
    fun u μ y pay F prem hfull hμnn hμ1 hprem hu =>
      (VoluntaryComputeRiskPool.participation_iff_premium_bound (S := S)
        u μ y pay F prem hfull hμnn hμ1).2.1 hprem hu,
    fun μ L κ B Rstar hμ hL0 hLB hmin =>
      ⟨(ComputeReserveOptimization.quantile_rule (S := S) hμ hL0 hLB
          hmin).1,
       (ComputeReserveOptimization.quantile_rule (S := S) hμ hL0 hLB
          hmin).2.1⟩,
    fun d A A' hA =>
      (IncompleteMarketsComputeGE.span_expansion_value (S := S) d hA
        (fun _ => 0)
        ⟨0, by rintro _ ⟨x, -, rfl⟩; exact le_refl 0⟩).1,
    fun L inc hexh π =>
      ⟨(ComputeLossIncidence.incidence_exhausts L inc hexh π).1,
       (ComputeLossIncidence.incidence_exhausts L inc hexh π).2.1⟩,
    fun n σ2 ρ hn hσ hρ =>
      (CommonModeComputeFailures.redundancy_bounded_by_correlation
        (S := S) (J := J) hn hσ hρ).1,
    fun A f Δf x x' hA hP hΔ hx hx' =>
      (ComputeNetworkShockPropagation.propagation_multiplier
        (J := J) hA hP hΔ hx hx').1,
    fun b Kc I δw δr δo Clearing B R hKc T =>
      ComputeSystemViability.system_viable_iff_cumulative b hKc T,
    fun tech π h Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
        hK0 hbelow =>
      (PostShockComputeRecovery.capital_recovery_path (S := S)
        tech π h Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
        hK0 hbelow).2⟩

omit [Nonempty S] [DecidableEq S] [DecidableEq J] in
/-- **Boundaries, Wave 6.** The bundled NEGATIVEs, each the cited
stage's statement quantified: wage risk unspanned by share claims
(1197); voluntary pooling excludes the worst risks at a pooled
premium (1198); the expected-cost optimal reserve deliberately
leaves positive insolvent mass and is not law-solvent (1199);
incidence cannot fall below the loss (1201); at full correlation
redundancy does not change pooled variance share (1202); network
amplification is unbounded near the productivity boundary (1203);
expected viability is not viability and viability is not welfare
(1204); recovery is not restoration of the original ownership
distribution (1205). Retained opens are listed in the module
header; none is closed by this bundle. -/
theorem boundaries_wave6 :
    (∀ (β : J → ℝ) (Y w : S → ℝ) (F : ℝ) (s₁ s₂ : S),
      Y s₁ = Y s₂ → w s₁ < F → F ≤ w s₂ → ∀ _μ : S → ℝ,
      StateContingentComputeClaims.wageClaim w F ∉
        StateContingentComputeClaims.Span (fun j s => β j * Y s)) ∧
    (∀ (μ : S → ℝ) (a b : ℝ), (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → a < b →
      ¬ VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
          ((a + b) / 2) (fun _ => a) ∧
      VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
          ((a + b) / 2) (fun _ => b)) ∧
    (∀ (μ L : S → ℝ) (κ Rstar : ℝ), MarkovStationary.Law μ →
      0 < κ → 0 < Rstar →
      (∀ R, ComputeReserveOptimization.reserveCost μ L κ Rstar
        ≤ ComputeReserveOptimization.reserveCost μ L κ R) →
      0 < LossReserve.tailp μ L Rstar →
      0 < StochasticComputeSolvency.insolventMass μ
          (fun s => Rstar - L s) ∧
      ¬ StochasticComputeSolvency.LawSolvent μ
          (fun s => Rstar - L s)) ∧
    (∀ (L : S → ℝ) (inc : ComputeLossIncidence.Incidence S ι),
      ComputeLossIncidence.Exhausts L inc →
      ∀ (_y : ComputeIncomeRiskSharing.Income S ι)
        (τ : ComputeIncomeRiskSharing.Transfer S ι),
      ComputeIncomeRiskSharing.Balanced τ →
      ∀ s, ¬ ∑ k, inc k s < L s) ∧
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ σ2 : ℝ,
      CorrelatedPool.share n σ2 1 = CorrelatedPool.share m σ2 1) ∧
    ((∀ B : ℝ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        SelfReproduction.Productive (fun _ _ : Unit => r) ∧
        ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
          ComputeNetworkShockPropagation.Serves
            (fun _ _ : Unit => r) (fun _ => 1) x ∧ B < x Unit.unit) ∧
      ¬ ∃ x : Unit → ℝ, (∀ j, 0 ≤ x j) ∧
        ComputeNetworkShockPropagation.Serves
          (fun _ _ : Unit => 1) (fun _ => 1) x) ∧
    (∃ μ cashS : Fin 2 → ℝ,
      StochasticComputeSolvency.ExpectedSolvent μ cashS ∧
      StochasticComputeSolvency.insolventMass μ cashS = 1 / 2 ∧
      ¬ StochasticComputeSolvency.LawSolvent μ cashS ∧
      ¬ StochasticComputeSolvency.PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (b : Unit → ComputeFirmBudgetPath.Budget)
        (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable b (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < ε) ∧
    (∀ (γ : ℝ) (β x0 : ι → ℝ) (i j : ι), Nonempty ι →
      0 ≤ γ → (∀ k, 0 < β k) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ k, k ≠ i → β k < β i) → j ≠ i → 0 < x0 j →
      ∀ (_tech : ComputeTechnologyMarkovShocks.TechShock S)
        (c : S → ℝ) (_q u δh ρ : ℝ), 0 < δh + ρ →
      ∀ (μ : S → ℝ), MarkovStationary.Law μ →
      ∀ s : S, c s < u → 0 < μ s →
      ¬ Filter.Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
          Filter.atTop (nhds (x0 j)) ∧
      0 < ComputeTechnologyMarkovShocks.scrapMass μ c u) := by
  refine ⟨fun β Y w F s₁ s₂ hY hw₁ hw₂ μ =>
      (StateContingentComputeClaims.unspanned_wage_risk (S := S) (J := J)
        β Y w F hY hw₁ hw₂ μ).1,
    fun μ a b hμnn hμ1 hab =>
      ⟨(VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
          (S := S) μ hμnn hμ1 hab).1,
       (VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
          (S := S) μ hμnn hμ1 hab).2.1⟩,
    fun μ L κ Rstar hμ hκ hRstar hmin htail =>
      ⟨(ComputeReserveOptimization.expected_cost_optimum_not_solvent
          (S := S) hμ hκ hRstar hmin htail).1,
       (ComputeReserveOptimization.expected_cost_optimum_not_solvent
          (S := S) hμ hκ hRstar hmin htail).2.2.1⟩,
    fun L inc hexh y τ hτ =>
      (ComputeLossIncidence.incidence_not_elimination L inc hexh y τ
        hτ).1,
    (CommonModeComputeFailures.more_operators_not_more_safety
      (S := S) (J := J) (cap := fun _ => 0) (g := fun _ => 0)).1,
    ComputeNetworkShockPropagation.network_amplification,
    ComputeSystemViability.expected_viability_not_viability.1,
    ComputeSystemViability.viability_not_welfare,
    fun γ β x0 i j hne hγ hβ hx0 hi0 hmax hj hxj tech c q u δh ρ hr
        μ hμ s hs hμs => by
      let := hne
      have hrec := PostShockComputeRecovery.recovery_not_restoration
        (S := S) (I := ι) hγ hβ hx0 hi0 hmax hj hxj tech c q u δh ρ
        hr μ hμ s hs hμs
      exact ⟨hrec.1, hrec.2.1⟩⟩

/-- **Worked example.** Stage 1196's two-state economy: law
`(2/3, 1/3)`, income `(16, 8)`, mean income `40/3`. Add loss
`(0, 3)` and holding cost `1/4`. Reserve `3` minimises reserve cost
at `3/4`, against cost `1` at zero reserve; insolvent mass falls
from `1/3` to `0`; the fair premium for the loss claim is `1`, and
full insurance at that premium raises expected utility
`u c = -(20 - c)^2` by exactly `21`; frontier points at zero
reserve and at reserve `3` are `(37/3, 1/3, 3)` and
`(151/12, 0, 0)`. All exact rational arithmetic. -/
theorem worked_example_resilience :
    (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * (if s = 0 then 16 else 8)) = 40 / 3 ∧
    (∀ R : ℝ,
      ComputeReserveOptimization.reserveCost
          (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
          (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4) 3
        ≤ ComputeReserveOptimization.reserveCost
          (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
          (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4) R) ∧
    ComputeReserveOptimization.reserveCost
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4) 3 = 3 / 4 ∧
    ComputeReserveOptimization.reserveCost
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4) 0 = 1 ∧
    StochasticComputeSolvency.insolventMass
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => 0 - (if s = 0 then 0 else 3)) = 1 / 3 ∧
    StochasticComputeSolvency.insolventMass
        (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => 3 - (if s = 0 then 0 else 3)) = 0 ∧
    (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * (if s = 0 then 0 else 3)) = 1 ∧
    ((∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * (-(20 - (if s = 0 then 15 else 8)) ^ 2))
      - (∑ s : Fin 2, (if s = 0 then (2 / 3 : ℝ) else 1 / 3)
        * (-(20 - (if s = 0 then 16 else 5)) ^ 2))) = 21 ∧
    frontier (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 16 else 8)
        (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4)
        ⟨0, 0, 0, 0⟩ = (37 / 3, 1 / 3, 3) ∧
    frontier (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
        (fun s : Fin 2 => if s = 0 then 16 else 8)
        (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4)
        ⟨3, 0, 0, 0⟩ = (151 / 12, 0, 0) := by
  have hcost : ∀ R : ℝ,
      ComputeReserveOptimization.reserveCost
          (fun s : Fin 2 => if s = 0 then 2 / 3 else 1 / 3)
          (fun s : Fin 2 => if s = 0 then 0 else 3) (1 / 4) R
        = R / 4 + (2 / 3) * max (-R) 0 + (1 / 3) * max (3 - R) 0 := by
    intro R
    unfold ComputeReserveOptimization.reserveCost
      ComputeReserveOptimization.shortfallAt
    rw [Fin.sum_univ_two]
    norm_num; ring
  have hworst0 : (⨆ s : Fin 2,
      max ((if s = 0 then (0 : ℝ) else 3) - 0) 0) = 3 := by
    apply le_antisymm
    · apply ciSup_le
      intro s
      fin_cases s <;> norm_num
    · have h := le_ciSup
          (f := fun s : Fin 2 =>
            max ((if s = 0 then (0 : ℝ) else 3) - 0) 0)
          (Set.Finite.bddAbove (Set.finite_range _)) (1 : Fin 2)
      simpa using h
  have hworst3 : (⨆ s : Fin 2,
      max ((if s = 0 then (0 : ℝ) else 3) - 3) 0) = 0 := by
    apply le_antisymm
    · apply ciSup_le
      intro s
      fin_cases s <;> norm_num
    · have h := le_ciSup
          (f := fun s : Fin 2 =>
            max ((if s = 0 then (0 : ℝ) else 3) - 3) 0)
          (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin 2)
      simpa using h
  refine ⟨by norm_num [Fin.sum_univ_two], ?_,
    by rw [hcost]; norm_num, by rw [hcost]; norm_num,
    by norm_num [StochasticComputeSolvency.insolventMass,
        Fin.sum_univ_two],
    by norm_num [StochasticComputeSolvency.insolventMass,
        Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two],
    by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro R
    rw [hcost 3, hcost R]
    have h1 : (0 : ℝ) ≤ max (-R) 0 := le_max_right _ _
    have h2 : -R ≤ max (-R) 0 := le_max_left _ _
    have h3 : (0 : ℝ) ≤ max (3 - R) 0 := le_max_right _ _
    have h4 : 3 - R ≤ max (3 - R) 0 := le_max_left _ _
    norm_num
    linarith
  · unfold frontier consAt
    rw [hworst0]
    norm_num [StochasticComputeSolvency.insolventMass, Fin.sum_univ_two]
  · unfold frontier consAt
    rw [hworst3]
    norm_num [StochasticComputeSolvency.insolventMass, Fin.sum_univ_two]

omit [Nonempty S] [DecidableEq J] in
/-- **Regressions.** `ρ = 0` recovers independent pooling,
`σ2 / n`. Complete span makes the wage-floor claim tradeable and
the Stage 1194 Borch first-order condition applies. One state
collapses the frontier to deterministic consumption with zero-one
insolvent mass. Zero reserve and no pool leave consumption at
income minus the uncovered loss. -/
theorem regressions :
    (∀ (n : ℕ) (σ2 : ℝ), 0 < n →
      CorrelatedPool.share n σ2 0 = σ2 / n) ∧
    (∀ (d : J → StateContingentComputeClaims.Claim S),
      StateContingentComputeClaims.Span d = Set.univ →
      ∀ (wage : S → ℝ) (F : ℝ),
      StateContingentComputeClaims.wageClaim wage F ∈
        StateContingentComputeClaims.Span d) ∧
    (∀ (π Y φ : S → ℝ) (uI mI uO mO : ℝ → ℝ) (wI wO lw : ℝ),
      (∀ φ' : S → ℝ,
        RiskSharingContracts.IsDefaultFree Finset.univ Y φ' →
        RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ' r)
            + lw * RiskSharingContracts.EU Finset.univ π uO
                (fun r => wO + Y r - φ' r)
          ≤ RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ r)
            + lw * RiskSharingContracts.EU Finset.univ π uO
                (fun r => wO + Y r - φ r)) →
      RiskSharingContracts.IsDefaultFree Finset.univ Y φ →
      ∀ s : S, 0 < π s → 0 < φ s → φ s < Y s →
      HasDerivAt uI (mI (wI + φ s)) (wI + φ s) →
      HasDerivAt uO (mO (wO + Y s - φ s)) (wO + Y s - φ s) →
      mI (wI + φ s) = lw * mO (wO + Y s - φ s)) ∧
    (∀ (Y L : Unit → ℝ) (κ : ℝ) (pol : ResiliencePolicy),
      frontier (fun _ => 1) Y L κ pol
        = (consAt Y L κ pol Unit.unit,
           if pol.reserve - L Unit.unit < 0 then 1 else 0,
           max (L Unit.unit - pol.reserve) 0)) ∧
    (∀ (Y L : S → ℝ) (κ : ℝ) (a b : ℕ) (s : S),
      consAt Y L κ ⟨0, 0, a, b⟩ s = Y s - max (L s) 0) := by
  refine ⟨fun n σ2 hn => CorrelatedPool.independent (n := n) hn σ2,
    fun d hspan wage F => by
      rw [hspan]
      exact Set.mem_univ _,
    fun π Y φ uI mI uO mO wI wO lw hopt hφ s hπs hlo hhi huI huO =>
      ComputeIncomeRiskSharing.borch_compute_income (S := S) π Y φ
        uI mI uO mO wI wO lw hopt hφ hπs hlo hhi huI huO,
    fun Y L κ pol => ?_,
    fun Y L κ a b s => by simp [consAt]⟩
  unfold frontier StochasticComputeSolvency.insolventMass
  simp only [Finset.univ_unique, Finset.sum_singleton]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · by_cases h : pol.reserve - L Unit.unit < 0 <;> simp [h]
  · apply le_antisymm
    · apply ciSup_le
      intro s
      cases s
      exact le_refl _
    · exact le_ciSup
        (f := fun s : Unit => max (L s - pol.reserve) 0)
        (Set.Finite.bddAbove (Set.finite_range _)) Unit.unit

omit [Nonempty S] [DecidableEq S] in
/-- **NEGATIVE: no free resilience.** The payment identity: if a
policy change weakly raises consumption in every state, then in
every state the extra holding cost plus extra premium is at most
the shortfall reduction achieved — improvement is bought, state by
state. With reserve and premium unchanged, consumption is
unchanged. Past full cover, extra reserve at positive holding cost
with no premium reduction strictly lowers consumption in every
state. Aggregate form: total incidence of an exhausting allocation
cannot fall below the loss (Stage 1201). A claimed simultaneous
improvement in expected welfare, insolvent mass and worst-state
consumption with no payment therefore requires changing the loss
or the feasible set — reducing the common component or expanding
the span — not reallocating a fixed loss. -/
theorem no_free_resilience (Y L : S → ℝ) (κ : ℝ)
    (pol pol' : ResiliencePolicy)
    (himprove : ∀ s, consAt Y L κ pol s ≤ consAt Y L κ pol' s) :
    (∀ s, κ * (pol'.reserve - pol.reserve)
        + (pol'.poolPrem - pol.poolPrem)
      ≤ max (L s - pol.reserve) 0 - max (L s - pol'.reserve) 0) ∧
    (pol'.reserve = pol.reserve → pol'.poolPrem = pol.poolPrem →
      ∀ s, consAt Y L κ pol' s = consAt Y L κ pol s) ∧
    (0 < κ → pol.reserve < pol'.reserve →
      pol.poolPrem ≤ pol'.poolPrem → (∀ s, L s ≤ pol.reserve) →
      ∀ s, consAt Y L κ pol' s < consAt Y L κ pol s) ∧
    (∀ (inc : ComputeLossIncidence.Incidence S ι),
      ComputeLossIncidence.Exhausts L inc →
      ∀ (_y : ComputeIncomeRiskSharing.Income S ι)
        (τ : ComputeIncomeRiskSharing.Transfer S ι),
      ComputeIncomeRiskSharing.Balanced τ →
      ∀ s, ¬ ∑ k, inc k s < L s) := by
  refine ⟨fun s => ?_, fun hR hprem s => ?_, fun hκ hR hprem hcover s => ?_,
    fun inc hexh y τ hτ =>
      (ComputeLossIncidence.incidence_not_elimination L inc hexh y τ
        hτ).1⟩
  · have h := himprove s
    unfold consAt at h
    linarith
  · unfold consAt
    rw [hR, hprem]
  · unfold consAt
    have h1 : max (L s - pol.reserve) 0 = 0 :=
      max_eq_right (by linarith [hcover s])
    have h2 : max (L s - pol'.reserve) 0 = 0 :=
      max_eq_right (by linarith [hcover s])
    rw [h1, h2]
    have : κ * pol.reserve < κ * pol'.reserve :=
      mul_lt_mul_of_pos_left hR hκ
    linarith

end ComputeResilienceWelfareBoundary

#print axioms ComputeResilienceWelfareBoundary.ResiliencePolicy
#print axioms ComputeResilienceWelfareBoundary.consAt
#print axioms ComputeResilienceWelfareBoundary.frontier
#print axioms ComputeResilienceWelfareBoundary.expected_cons_identity
#print axioms ComputeResilienceWelfareBoundary.resilience_frontier
#print axioms ComputeResilienceWelfareBoundary.welfare_ranking_where_valid
#print axioms ComputeResilienceWelfareBoundary.acceptance_tests_wave6
#print axioms ComputeResilienceWelfareBoundary.boundaries_wave6
#print axioms ComputeResilienceWelfareBoundary.worked_example_resilience
#print axioms ComputeResilienceWelfareBoundary.regressions
#print axioms ComputeResilienceWelfareBoundary.no_free_resilience
