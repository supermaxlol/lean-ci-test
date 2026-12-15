/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import LossReserve
import ReserveChoice
import RepeatedShocks
import StochasticComputeSolvency
import ObsolescenceReserve
import ComputeTechnologyMarkovShocks
import CorrelatedComputeShockLaw

/-!
# Compute reserve optimisation (Stage 1199)

Stage 1192 sized reserves by feasibility under three quantifiers: pathwise,
stationary-law, in expectation. Feasibility is not optimality. A reserve held
against compute losses (replacement shortfall, obsolescence jumps, dispatch
shortfall) costs something to hold — foregone distributions and investment —
and a reserve not held costs the expected shortfall when losses arrive. This
stage prices that trade-off. For a finite-state loss `L` under a law `μ` and a
holding cost `κ` per unit of reserve, the reserve `R` costs

`reserveCost μ L κ R = κ * R + ∑ s, μ s * max (L s - R) 0`,

holding cost plus expected shortfall (Stage 806 `LossReserve.excess` is the
statewise shortfall). The cost is piecewise linear in `R` with slope
`κ - tailp μ L R` between loss levels, where `tailp` is the law mass on states
whose loss exceeds the reserve. Everything below is that slope read at
different quantifiers and prices.

**Supplied:** the loss process `L`, the law `μ`, the holding cost `κ`, the
loss bound `B`, correlation structure where stated. **Derived:** the optimal
reserve and its quantile characterisation, the price of the pathwise
quantifier, the effect of correlation on optimal cost, the honesty gap of
moment-based sizing, and the insolvent mass the optimum deliberately leaves.

* `optimal_reserve_exists`: for `0 ≤ κ ≤ 1` and losses in `[0, B]` a global
  minimiser of `reserveCost` exists inside `[0, B]` (compactness, the Stage
  853-era `ReserveCover.opt_exists` pattern; outside the interval the cost is
  worse than at the nearer endpoint, by direct computation).
* `quantile_rule`: any global minimiser `Rstar` satisfies the finite-state
  quantile bracket `tailp μ L Rstar ≤ κ ≤ tailp μ L R1` for every
  `R1 < Rstar`, and `tailp μ L R2 ≤ κ` for every `R2 > Rstar`: the reserve is
  held up to the point where the tail mass beyond it falls to the holding
  cost. The extremes are recovered as optimality, not uniqueness: at
  `κ ≥ 1` the zero reserve is optimal, at `κ = 0` the full reserve `B` is
  optimal, and full cover is Stage 806 `full_iff` (`tstar L 0 ≤ Rstar`).
  Flat stretches of the cost make minimisers non-unique in general, so the
  design's "`κ ≥ 1` recovers `Rstar = 0`" is stated in the only form that is
  true: `0` is *an* optimum.
* `worst_run_vs_quantile`: the pathwise reserve of Stage 1192 /
  `RepeatedShocks.least_dynamic_reserve` dominates any quantile reserve when
  the worst loss state is realised on the path, and strictly exceeds the
  one-period worst loss on a repeated-loss path: the signed gap is the price
  of the pathwise quantifier. Reserve alone never covers repeated worst-case
  claims (`ReserveChoice.covers_iff` at capacity `0`): covering needs
  capacity, not just a stock.
* `correlation_raises_cost_not_reserve`: adverse correlation (Stage 1189
  diagonal mass shift) weakly raises expected shortfall at *every* reserve,
  hence raises the optimal cost. But it need not raise the optimal reserve:
  at equal mean `5` and `κ = 3/5`, a constant loss has optimal reserve `5`
  while the spread loss `![0, 10]` has optimal reserve `0`. The design's
  "correlation raises `Rstar`" is false as stated — a mean-preserving spread
  raises the cost of the optimum while the quantile itself can fall when
  holding is expensive. Recorded as a correction, with the counterexample
  proved.
* `chebyshev_bound_honest`: mean/variance sizing (Stage 806 `cover_eps`)
  gives a reserve whose tail mass is at most `κ`, hence a sufficient
  quantile, but its cost is at least the optimum and it can strictly
  over-reserve beyond the largest possible loss (`![0, 10]` at `κ = 1/4`:
  Chebyshev reserve `15 > 10`). Moment rules are sufficient, not optimal.
* `obsolescence_reserve_leg`: the obsolescence component of the Stage 1188
  replacement requirement is part of `requiredS`; a buffer share at least the
  obsolescence rate covers the jump (Stage 812 `jump_covered`); the Stage
  1188 scrap mass is Stage 1192 insolvent mass of the scrap margin; and the
  retention rate `rstar = δb / y` feasibility (`rstar_feasible`, `own_floor`)
  is the flow form of the stock reserve.
* `expected_cost_optimum_not_solvent` (NEGATIVE): at `κ > 0` the
  cost-optimal reserve with positive tail beyond it leaves positive insolvent
  mass (at most `κ`, by the quantile bracket) and is not law-solvent.
  Optimality and solvency are different objectives; the optimum *chooses* a
  controlled failure mass. And optimisation does not repeal Stage 1150/1192:
  no finite reserve funds persistent negative net cash flow
  (`persistent_shortfall_any_quantifier`, retained verbatim).
* `paid_plus_shortfall`: expected paid plus expected shortfall is the mean
  loss (Stage 806 `paid_mean`): the reserve reallocates the loss between
  paid and shortfall, it does not destroy it.
* `degenerate_recovers`: constant loss collapses the cost to
  `κ * R + max (c - R) 0`, minimised at `R = c`, with tail mass the step
  function at `c`: the deterministic reserve problem is contained, not
  approximated.

**Built on.** Stage 806 `LossReserve` (`excess`, `tstar`, `tailp`, `full_iff`,
`paid_mean`, `chebyshev`, `cover_eps`), `ReserveChoice` (`covers_iff`,
`best_worst_case`, `drains`, `d_const`), `RepeatedShocks`
(`least_dynamic_reserve`, `one_date_needed`), Stage 1192
`StochasticComputeSolvency` (`insolventMass`, `LawSolvent`, `PathwiseSolvent`,
`reserve_sizing_worst_run`, `implication_chain`,
`persistent_shortfall_any_quantifier`), Stage 812 `ObsolescenceReserve`
(`own_floor`, `rstar_feasible`, `jump_covered`), Stage 1188
`ComputeTechnologyMarkovShocks` (`TechShock`, `requiredS`, `scrapMass`),
Stage 1189 `CorrelatedComputeShockLaw` (`adverse_correlation`). Stage 1195's
stationary aggregates are not needed here: the law `μ` is supplied, and a
stationary law from Stage 1195 can be substituted for `μ` without restating
any theorem.

**Status: PARTIAL.** One-period / stationary sizing against a supplied loss
law. Dynamic reserve control (refill rules as a stochastic control problem,
cf. `AverageRewardReserveControl`), reserve sizing under an estimated rather
than supplied law, and the joint optimisation of reserve with the Stage 1198
pool are named open. The holding cost `κ` is supplied, not derived from
household optimisation (Stage 1190's Euler leg prices it in equilibrium;
joining the two is Wave 7 work).

**Not claimed.** Any number about a real economy; that the expected-cost
optimum is the right objective for a reserve whose failure is borne by
others (the NEGATIVE is precisely that it leaves failure mass by design).
-/

namespace ComputeReserveOptimization

open Finset

variable {S : Type*} [Fintype S]

/-- Statewise shortfall of reserve `R` against loss `L`: Stage 806
`LossReserve.excess` with capacity read as the reserve. -/
def shortfallAt (L : S → ℝ) (R : ℝ) (s : S) : ℝ := max (L s - R) 0

/-- Total cost of reserve `R`: holding cost `κ * R` plus expected shortfall
under the law `μ`. -/
def reserveCost (μ L : S → ℝ) (κ R : ℝ) : ℝ :=
  κ * R + ∑ s, μ s * shortfallAt L R s

/-- The slope of the reserve cost between two reserve levels is bracketed by
the tail masses at the endpoints: raising the reserve from `R1` to `R2`
saves expected shortfall at a rate between `tailp μ L R2` and
`tailp μ L R1` per unit. This one lemma is the quantile rule, the extremes,
and the insolvent-mass bound. -/
private lemma cost_slope {μ L : S → ℝ} (hμ : MarkovStationary.Law μ) (κ : ℝ)
    {R1 R2 : ℝ} (h : R1 ≤ R2) :
    (R2 - R1) * (κ - LossReserve.tailp μ L R1)
      ≤ reserveCost μ L κ R2 - reserveCost μ L κ R1 ∧
    reserveCost μ L κ R2 - reserveCost μ L κ R1
      ≤ (R2 - R1) * (κ - LossReserve.tailp μ L R2) := by
  have htail : ∀ R : ℝ,
      (∑ s, μ s * (if R < L s then (1 : ℝ) else 0)) = LossReserve.tailp μ L R := by
    intro R
    unfold LossReserve.tailp
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases hs : R < L s <;> simp [hs]
  have hpoint : ∀ s : S,
      -(R2 - R1) * (if R1 < L s then (1 : ℝ) else 0)
        ≤ shortfallAt L R2 s - shortfallAt L R1 s ∧
      shortfallAt L R2 s - shortfallAt L R1 s
        ≤ -(R2 - R1) * (if R2 < L s then (1 : ℝ) else 0) := by
    intro s
    unfold shortfallAt
    by_cases h2 : R2 < L s
    · have h1 : R1 < L s := lt_of_le_of_lt h h2
      rw [max_eq_left (sub_pos.mpr h2).le, max_eq_left (sub_pos.mpr h1).le,
        ite_eq_left h1, ite_eq_left h2]
      constructor <;> linarith
    · by_cases h1 : R1 < L s
      · rw [max_eq_right (by linarith [not_lt.mp h2]), max_eq_left (sub_pos.mpr h1).le,
          ite_eq_left h1, ite_eq_right h2]
        constructor <;> linarith [not_lt.mp h2]
      · rw [max_eq_right (by linarith [not_lt.mp h1]), max_eq_right (by linarith [not_lt.mp h1]),
          ite_eq_right h1, ite_eq_right h2]
        constructor <;> linarith
  have hdiff : reserveCost μ L κ R2 - reserveCost μ L κ R1
      = κ * (R2 - R1)
        + ∑ s, μ s * (shortfallAt L R2 s - shortfallAt L R1 s) := by
    have hsumdiff : (∑ s, μ s * (shortfallAt L R2 s - shortfallAt L R1 s))
        = (∑ s, μ s * shortfallAt L R2 s)
          - ∑ s, μ s * shortfallAt L R1 s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    unfold reserveCost
    linarith [hsumdiff]
  have hsum : ∀ R : ℝ, (∑ s, μ s * (-(R2 - R1) * (if R < L s then (1 : ℝ) else 0)))
      = -(R2 - R1) * LossReserve.tailp μ L R := by
    intro R
    rw [← htail R, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hlo : -(R2 - R1) * LossReserve.tailp μ L R1
      ≤ ∑ s, μ s * (shortfallAt L R2 s - shortfallAt L R1 s) := by
    rw [← hsum R1]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hpoint s).1 (hμ.1 s)
  have hhi : (∑ s, μ s * (shortfallAt L R2 s - shortfallAt L R1 s))
      ≤ -(R2 - R1) * LossReserve.tailp μ L R2 := by
    rw [← hsum R2]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hpoint s).2 (hμ.1 s)
  have hexp : ∀ t : ℝ, (R2 - R1) * (κ - t)
      = κ * (R2 - R1) - (R2 - R1) * t := fun t => by ring
  constructor <;> rw [hdiff, hexp] <;> linarith

private lemma tailp_le_one {μ L : S → ℝ} (hμ : MarkovStationary.Law μ) (R : ℝ) :
    LossReserve.tailp μ L R ≤ 1 := by
  unfold LossReserve.tailp
  calc (∑ s ∈ Finset.univ.filter (fun s => R < L s), μ s)
      ≤ ∑ s, μ s := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun s _ _ => hμ.1 s
    _ = 1 := hμ.2

/-- The tail mass is right-continuous at every reserve level in the
finite-state case: some strictly larger reserve has exactly the same
tail mass, since no loss value lies immediately above the level. -/
private lemma tailp_eq_right {L : S → ℝ} (Rstar : ℝ) :
    ∃ R2, Rstar < R2 ∧ ∀ μ : S → ℝ,
      LossReserve.tailp μ L R2 = LossReserve.tailp μ L Rstar := by
  by_cases hA : (Finset.univ.filter (fun s => Rstar < L s)).Nonempty
  · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun s => Rstar < L s)) L hA
    rw [Finset.mem_filter] at hs0
    refine ⟨(Rstar + L s0) / 2, by linarith [hs0.2], fun μ => ?_⟩
    unfold LossReserve.tailp
    congr 1
    apply Finset.filter_congr
    intro s _
    constructor
    · intro hs
      linarith
    · intro hs
      have hsA : s ∈ Finset.univ.filter (fun s => Rstar < L s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      have := hmin s hsA
      linarith [hs0.2]
  · refine ⟨Rstar + 1, by linarith, fun μ => ?_⟩
    have hempty : Finset.univ.filter (fun s => Rstar < L s) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hA
    have hempty2 : Finset.univ.filter (fun s => Rstar + 1 < L s) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro s hs
      rw [Finset.mem_filter] at hs
      have : s ∈ Finset.univ.filter (fun s => Rstar < L s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, by linarith [hs.2]⟩
      rw [hempty] at this
      exact Finset.notMem_empty s this
    unfold LossReserve.tailp
    rw [hempty, hempty2]

/-- **Existence of an optimal reserve.** For holding cost in `[0, 1]` and
losses in `[0, B]`, `reserveCost` attains a global minimum at some
`Rstar ∈ [0, B]`: continuity on the compact interval gives a minimiser
there, and outside the interval the cost exceeds the nearer endpoint
(below `0` the shortfall pays even zero losses; above `B` the shortfall is
already zero and only holding cost grows). -/
theorem optimal_reserve_exists {μ L : S → ℝ} (hμ : MarkovStationary.Law μ)
    {κ B : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hL0 : ∀ s, 0 ≤ L s)
    (hLB : ∀ s, L s ≤ B) (hB : 0 ≤ B) :
    ∃ Rstar, 0 ≤ Rstar ∧ Rstar ≤ B ∧
      ∀ R, reserveCost μ L κ Rstar ≤ reserveCost μ L κ R := by
  have hcont : Continuous (reserveCost μ L κ) := by
    show Continuous fun R => κ * R + ∑ s, μ s * max (L s - R) 0
    refine Continuous.add (continuous_const.mul continuous_id) ?_
    exact continuous_finsetSum _ fun s _ =>
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
  obtain ⟨Rstar, hRmem, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hB) hcont.continuousOn
  refine ⟨Rstar, hRmem.1, hRmem.2, fun R => ?_⟩
  rcases le_total R 0 with hR | hR
  · refine le_trans (hmin ⟨le_rfl, hB⟩) ?_
    have hcost : ∀ r : ℝ, r ≤ 0 →
        reserveCost μ L κ r = κ * r + (∑ s, μ s * L s) - r := by
      intro r hr
      unfold reserveCost shortfallAt
      have h1 : (∑ s, μ s * max (L s - r) 0) = (∑ s, μ s * L s) - r := by
        calc (∑ s, μ s * max (L s - r) 0)
            = ∑ s, (μ s * L s - μ s * r) := Finset.sum_congr rfl fun s _ => by
              rw [max_eq_left (by linarith [hL0 s])]; ring
          _ = (∑ s, μ s * L s) - ∑ s, μ s * r := Finset.sum_sub_distrib _ _
          _ = (∑ s, μ s * L s) - r := by
              have hsumr : (∑ s, μ s * r) = r := by
                rw [← Finset.sum_mul, hμ.2, one_mul]
              rw [hsumr]
      rw [h1]; ring
    rw [hcost 0 le_rfl, hcost R hR]
    have : 0 ≤ R * (κ - 1) :=
      mul_nonneg_of_nonpos_of_nonpos hR (by linarith [hκ1] : κ - 1 ≤ 0)
    linarith
  · rcases le_total R B with hRB | hRB
    · exact hmin ⟨hR, hRB⟩
    · refine le_trans (hmin ⟨hB, le_rfl⟩) ?_
      have hcostB : reserveCost μ L κ B = κ * B := by
        unfold reserveCost shortfallAt
        rw [Finset.sum_eq_zero (fun s _ => by
          rw [max_eq_right (by linarith [hLB s]), mul_zero]), add_zero]
      have hcostR : reserveCost μ L κ R = κ * R := by
        unfold reserveCost shortfallAt
        rw [Finset.sum_eq_zero (fun s _ => by
          rw [max_eq_right (by linarith [hLB s]), mul_zero]), add_zero]
      rw [hcostB, hcostR]
      exact mul_le_mul_of_nonneg_left hRB hκ0

/-- **The quantile rule.** A global minimiser holds reserve up to the point
where the tail mass beyond it falls to the holding cost: the bracket
`tailp μ L Rstar ≤ κ ≤ tailp μ L R1` for all `R1 < Rstar`, in finite-state
form. Extremes: at `κ ≥ 1` zero reserve is optimal; at `κ = 0` full reserve
`B` is optimal; full cover of every state is `tstar L 0 ≤ Rstar`
(Stage 806 `full_iff`). Optimality of the extreme reserve is claimed, not
uniqueness of the minimiser — flat cost stretches make minimisers
non-unique. -/
theorem quantile_rule [Nonempty S] {μ L : S → ℝ} (hμ : MarkovStationary.Law μ)
    {κ B Rstar : ℝ} (hL0 : ∀ s, 0 ≤ L s) (hLB : ∀ s, L s ≤ B)
    (hmin : ∀ R, reserveCost μ L κ Rstar ≤ reserveCost μ L κ R) :
    (0 < Rstar → LossReserve.tailp μ L Rstar ≤ κ) ∧
    (∀ R1, R1 < Rstar → κ ≤ LossReserve.tailp μ L R1) ∧
    (∀ R2, Rstar < R2 → LossReserve.tailp μ L R2 ≤ κ) ∧
    (1 ≤ κ → reserveCost μ L κ 0 ≤ reserveCost μ L κ Rstar) ∧
    (κ = 0 → reserveCost μ L κ B ≤ reserveCost μ L κ Rstar) ∧
    ((∀ s, shortfallAt L Rstar s = 0) ↔ LossReserve.tstar L 0 ≤ Rstar) := by
  refine ⟨fun _hpos => ?_, fun R1 hR1 => ?_, fun R2 hR2 => ?_, fun hκ => ?_,
    fun hκ => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨R2, hR2, htail⟩ := tailp_eq_right (L := L) Rstar
    have hslope := (cost_slope (μ := μ) (L := L) hμ κ (R1 := Rstar) (R2 := R2) hR2.le).2
    rw [htail μ] at hslope
    have hprod : (R2 - Rstar) * (κ - LossReserve.tailp μ L Rstar) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hR2) (by linarith)
    linarith [hmin R2]
  · by_contra hcon
    push Not at hcon
    have hslope := (cost_slope (μ := μ) (L := L) hμ κ (R1 := R1) (R2 := Rstar) hR1.le).1
    have hprod : 0 < (Rstar - R1) * (κ - LossReserve.tailp μ L R1) :=
      mul_pos (sub_pos.mpr hR1) (by linarith)
    linarith [hmin R1]
  · by_contra hcon
    push Not at hcon
    have hslope := (cost_slope (μ := μ) (L := L) hμ κ (R1 := Rstar) (R2 := R2) hR2.le).2
    have hprod : (R2 - Rstar) * (κ - LossReserve.tailp μ L R2) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hR2) (by linarith)
    linarith [hmin R2]
  · rcases le_total Rstar 0 with hR | hR
    · -- Rstar ≤ 0: direct computation, shortfall pays even zero losses
      have hcost : ∀ r : ℝ, r ≤ 0 →
          reserveCost μ L κ r = κ * r + (∑ s, μ s * L s) - r := by
        intro r hr
        unfold reserveCost shortfallAt
        have h1 : (∑ s, μ s * max (L s - r) 0) = (∑ s, μ s * L s) - r := by
          calc (∑ s, μ s * max (L s - r) 0)
              = ∑ s, (μ s * L s - μ s * r) := Finset.sum_congr rfl fun s _ => by
                rw [max_eq_left (by linarith [hL0 s])]; ring
            _ = (∑ s, μ s * L s) - ∑ s, μ s * r := Finset.sum_sub_distrib _ _
            _ = (∑ s, μ s * L s) - r := by
                have hsumr : (∑ s, μ s * r) = r := by
                  rw [← Finset.sum_mul, hμ.2, one_mul]
                rw [hsumr]
        rw [h1]; ring
      rw [hcost 0 le_rfl, hcost Rstar hR]
      have hmin' := hmin (Rstar - 1)
      rw [hcost (Rstar - 1) (by linarith), hcost Rstar hR] at hmin'
      have hprod : 0 ≤ Rstar * (κ - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hR (by linarith)
      linarith
    · have hslope := (cost_slope (μ := μ) (L := L) hμ κ (R1 := (0 : ℝ)) (R2 := Rstar) hR).1
      rw [sub_zero] at hslope
      have htail0 : LossReserve.tailp μ L 0 ≤ 1 := tailp_le_one hμ 0
      have hprod : 0 ≤ Rstar * (κ - LossReserve.tailp μ L 0) :=
        mul_nonneg hR (by linarith)
      linarith
  · subst hκ
    unfold reserveCost shortfallAt
    simp only [zero_mul, zero_add]
    have hB0 : (∑ s, μ s * max (L s - B) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [max_eq_right (by linarith [hLB s]), mul_zero]
    rw [hB0]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hμ.1 s) (le_max_right _ _)
  · constructor
    · intro h
      rw [← LossReserve.full_iff (L := L) (C := (0 : ℝ)) (T := Rstar)]
      intro s
      have hs := h s
      unfold shortfallAt at hs
      unfold LossReserve.excess
      rw [sub_zero]
      have hle : L s ≤ Rstar := by
        have := le_max_left (L s - Rstar) 0
        linarith
      exact max_le hle (le_trans (hL0 s) hle)
    · intro h s
      have hfull := (LossReserve.full_iff (L := L) (C := (0 : ℝ))
        (T := Rstar)).mpr h s
      unfold shortfallAt
      unfold LossReserve.excess at hfull
      rw [sub_zero] at hfull
      exact le_antisymm
        (max_le (by linarith [le_max_left (L s) 0]) le_rfl) (le_max_right _ _)

/-- **The price of the pathwise quantifier.** A reserve `T` that pays every
date of a realised loss path (the Stage 1192 / `least_dynamic_reserve`
refill sense) dominates any quantile reserve bounded by the worst loss `B`
when the worst state is realised; the worst-run requirement strictly
exceeds the one-period worst loss under repetition; and reserve alone, at
zero capacity, covers repeated worst-case claims only if the worst claim is
zero (`ReserveChoice.covers_iff`) — covering is a capacity property, not a
stock property. -/
theorem worst_run_vs_quantile {μ L : S → ℝ} (_hμ : MarkovStationary.Law μ)
    {B Rstar T : ℝ} (hB : 0 ≤ B) (hRstarB : Rstar ≤ B) (hT : 0 ≤ T)
    (h : ℕ → S) (N t0 : ℕ) (ht0 : t0 < N) (hreal : L (h t0) = B)
    (hpay : ∀ t, t < N →
      max (L (h t)) 0 ≤ T - RepeatedShocks.d (fun s => L (h s)) t) :
    Rstar ≤ T ∧
    (∀ t, t ≤ N → RepeatedShocks.d (fun s => L (h s)) t ≤ T) ∧
    (ReserveChoice.covers B 0 T ↔ B ≤ 0) ∧
    (∃ N : ℕ, (10 : ℝ) < RepeatedShocks.d (fun _ => (10 : ℝ)) N) := by
  refine ⟨?_, ?_, ReserveChoice.covers_iff (Lmax := B) (C := (0 : ℝ))
    (T := T) hT hB, ⟨2, ?_⟩⟩
  · have hone := RepeatedShocks.one_date_needed (fun s => L (h s))
      (T := T) hT ht0 hpay
    linarith
  · exact (RepeatedShocks.least_dynamic_reserve (fun s => L (h s)) N hT).mp hpay
  · rw [ReserveChoice.d_const (a := (10 : ℝ)) (by norm_num) 2]
    norm_num

/-- **Correlation raises the optimal cost, not necessarily the optimal
reserve.** Shifting mass `ρ` onto the diagonal of the two-state law
(Stage 1189 `adverse_correlation`, marginals unchanged) weakly raises the
reserve cost at every reserve level, hence raises the minimum cost. But the
minimiser itself can fall: at equal mean `5` and holding cost `3/5` the
constant loss is optimally reserved at `5`, the spread loss `![0, 10]` at
`0`. The design claim that correlation raises the optimal reserve is false
in this form; what rises is the cost of being optimally reserved. -/
theorem correlation_raises_cost_not_reserve {μS μT f g : Fin 2 → ℝ}
    {ρ κ : ℝ} (hμS : MarkovStationary.Law μS) (hμT : MarkovStationary.Law μT)
    (hρ : 0 ≤ ρ) (hf : f 0 ≤ f 1) (hg : g 0 ≤ g 1) :
    (∀ R, reserveCost (fun x : Fin 2 × Fin 2 => μS x.1 * μT x.2)
        (fun x => f x.1 + g x.2) κ R
      ≤ reserveCost
        (fun x : Fin 2 × Fin 2 =>
          μS x.1 * μT x.2 + if x.1 = x.2 then ρ else -ρ)
        (fun x => f x.1 + g x.2) κ R) ∧
    (∀ R, reserveCost (fun _ : Fin 2 => (1 : ℝ) / 2) (fun _ => (5 : ℝ))
        (3 / 5) 5
      ≤ reserveCost (fun _ : Fin 2 => (1 : ℝ) / 2) (fun _ => (5 : ℝ))
        (3 / 5) R) ∧
    (∀ R, reserveCost (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10] (3 / 5) 0
      ≤ reserveCost (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10] (3 / 5) R) ∧
    (0 : ℝ) < 5 := by
  refine ⟨fun R => ?_, fun R => ?_, fun R => ?_, by norm_num⟩
  · have hadv := (CorrelatedComputeShockLaw.adverse_correlation
      (μS := μS) (μT := μT) (f := f) (g := g) (κ := ρ) (D := R)
      hμS hμT hρ hf hg).2.2
    unfold reserveCost shortfallAt
    linarith
  · unfold reserveCost shortfallAt
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    show (3 / 5 : ℝ) * 5
        + ((1 / 2) * max (5 - 5) 0 + (1 / 2) * max (5 - 5) 0)
      ≤ (3 / 5 : ℝ) * R
        + ((1 / 2) * max (5 - R) 0 + (1 / 2) * max (5 - R) 0)
    have hmax1 : (5 : ℝ) - R ≤ max (5 - R) 0 := le_max_left _ _
    have hmax2 : (0 : ℝ) ≤ max (5 - R) 0 := le_max_right _ _
    have h55 : max ((5 : ℝ) - 5) 0 = 0 := by norm_num
    rw [h55]
    rcases le_total R 5 with hR | hR <;> linarith
  · unfold reserveCost shortfallAt
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    show (3 / 5 : ℝ) * 0
        + ((1 / 2) * max (0 - 0) 0 + (1 / 2) * max (10 - 0) 0)
      ≤ (3 / 5 : ℝ) * R
        + ((1 / 2) * max (0 - R) 0 + (1 / 2) * max (10 - R) 0)
    have hmax1 : (0 : ℝ) - R ≤ max (0 - R) 0 := le_max_left _ _
    have hmax2 : (10 : ℝ) - R ≤ max (10 - R) 0 := le_max_left _ _
    have hmax3 : (0 : ℝ) ≤ max (0 - R) 0 := le_max_right _ _
    have hmax4 : (0 : ℝ) ≤ max (10 - R) 0 := le_max_right _ _
    have h00 : max ((0 : ℝ) - 0) 0 = 0 := by norm_num
    have h100 : max ((10 : ℝ) - 0) 0 = 10 := by norm_num
    rw [h00, h100]
    rcases le_total R 0 with hR | hR <;> linarith

/-- **Moment-based sizing is sufficient, not optimal.** The Chebyshev
reserve `mean + √(var / κ)` has tail mass at most `κ` (Stage 806
`cover_eps`), so it is a sufficient quantile; its cost is at least the
optimal cost; and it can exceed the largest possible loss — for `![0, 10]`
at `κ = 1/4` it is `15`, against a worst loss of `10`. Mean and variance do
not know the support. -/
theorem chebyshev_bound_honest {μ L : S → ℝ} (hμ : MarkovStationary.Law μ)
    {κ Rstar : ℝ} (hκ : 0 < κ) (hv : 0 < LossReserve.var μ L)
    (hmin : ∀ R, reserveCost μ L κ Rstar ≤ reserveCost μ L κ R) :
    LossReserve.tailp μ L
        (LossReserve.mean μ L + Real.sqrt (LossReserve.var μ L / κ)) ≤ κ ∧
    reserveCost μ L κ Rstar
      ≤ reserveCost μ L κ
        (LossReserve.mean μ L + Real.sqrt (LossReserve.var μ L / κ)) ∧
    (10 : ℝ) < LossReserve.mean (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10]
      + Real.sqrt (LossReserve.var (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10]
        / (1 / 4)) := by
  refine ⟨LossReserve.cover_eps (π := μ) (L := L) (ε := κ) hμ.1 hκ hv,
    hmin _, ?_⟩
  have hmean : LossReserve.mean (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10] = 5 := by
    unfold LossReserve.mean
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hvar : LossReserve.var (fun _ : Fin 2 => (1 : ℝ) / 2) ![0, 10] = 25 := by
    unfold LossReserve.var
    rw [hmean, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hmean, hvar]
  have hsqrt : Real.sqrt (25 / (1 / 4 : ℝ)) = 10 := by
    rw [show (25 / (1 / 4 : ℝ)) = (10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- **The obsolescence leg.** The obsolescence component of the Stage 1188
replacement requirement sits inside `requiredS`; a buffer share at least
the obsolescence rate covers the jump in value (Stage 812 `jump_covered`);
the Stage 1188 scrap mass is the Stage 1192 insolvent mass of the scrap
margin; and the retention rate `δb / y` is feasible exactly when the
obsolescence bound is below yield, with the capacity floor it protects
(Stage 812 `rstar_feasible`, `own_floor`) — the flow form of the stock
reserve. -/
theorem obsolescence_reserve_leg
    (tech : ComputeTechnologyMarkovShocks.TechShock S) (μ : S → ℝ)
    {Kc : ℝ} (hKc : 0 ≤ Kc) (s : S) :
    tech.δo s * Kc
      ≤ ComputeTechnologyMarkovShocks.requiredS tech Kc s ∧
    (∀ b : ℝ, tech.δo s ≤ b → Kc ≤ (1 - tech.δo s) * Kc + b * Kc) ∧
    (∀ (c : S → ℝ) (u : ℝ),
      ComputeTechnologyMarkovShocks.scrapMass μ c u
        = StochasticComputeSolvency.insolventMass μ (fun s => c s - u)) ∧
    (∀ {y δb : ℝ}, 0 < y → (δb / y ≤ 1 ↔ δb ≤ y)) ∧
    (∀ {y r δb K0 : ℝ} {δ : ℕ → ℝ}, 0 ≤ K0 → (∀ t, δ t ≤ δb) →
      δb ≤ r * y → ∀ t, K0 ≤ ObsolescenceReserve.Kown y r δ K0 t) := by
  obtain ⟨hδw, hδr, _hδo, _hsum⟩ := tech.hδ s
  refine ⟨?_, fun b hb => ObsolescenceReserve.jump_covered
      (j := tech.δo s) (b := b) (K := Kc) hKc hb, fun c u => ?_,
    fun {y δb} hy => ObsolescenceReserve.rstar_feasible (y := y)
      (δb := δb) hy,
    fun {y r δb K0 δ} hK0 hδ hr =>
      ObsolescenceReserve.own_floor (y := y) (r := r) (δb := δb)
        (K0 := K0) (δ := δ) hK0 hδ hr⟩
  · unfold ComputeTechnologyMarkovShocks.requiredS
      ComputeTechnologyMarkovShocks.δcS
    nlinarith [mul_nonneg (add_nonneg hδw hδr) hKc]
  · unfold ComputeTechnologyMarkovShocks.scrapMass
      StochasticComputeSolvency.insolventMass
    exact Finset.sum_congr rfl fun s _ => by
      by_cases hs : c s < u
      · rw [ite_eq_left hs, ite_eq_left (sub_neg.mpr hs)]
      · rw [ite_eq_right hs, ite_eq_right (by linarith [not_lt.mp hs])]

/-- **NEGATIVE: the expected-cost optimum is not solvent.** At positive
holding cost, an optimal reserve with positive tail beyond it leaves
positive insolvent mass — at most `κ`, by the quantile bracket, but
positive — and fails law-solvency. The optimum chooses a controlled
failure mass; solvency at the pathwise or law quantifier is a different,
more expensive objective (Stage 1192). Retained boundary: no reserve,
optimal or otherwise, funds persistent negative net cash flow
(`persistent_shortfall_any_quantifier`). -/
theorem expected_cost_optimum_not_solvent {μ L : S → ℝ}
    (hμ : MarkovStationary.Law μ) {κ Rstar : ℝ} (_hκ : 0 < κ)
    (_hRstar : 0 < Rstar)
    (hmin : ∀ R, reserveCost μ L κ Rstar ≤ reserveCost μ L κ R)
    (htail : 0 < LossReserve.tailp μ L Rstar) :
    0 < StochasticComputeSolvency.insolventMass μ (fun s => Rstar - L s) ∧
    StochasticComputeSolvency.insolventMass μ (fun s => Rstar - L s) ≤ κ ∧
    ¬ StochasticComputeSolvency.LawSolvent μ (fun s => Rstar - L s) ∧
    (∀ {F g I δw δr δo : (ℕ → S) → ℕ → ℝ} {q B s : ℝ}, 0 < s →
      ∀ _h0 : ℕ → S,
      (∀ h t, F h (t + 1) = F h t + g h t - q * I h t) →
      (∀ h t, I h t = (δw h t + δr h t + δo h t) * B) →
      (∀ h t, s ≤ q * (δw h t + δr h t + δo h t) * B - g h t) →
      ¬ StochasticComputeSolvency.PathwiseSolvent (fun h t => F h t)) := by
  have hmass : StochasticComputeSolvency.insolventMass μ (fun s => Rstar - L s)
      = LossReserve.tailp μ L Rstar := by
    unfold StochasticComputeSolvency.insolventMass LossReserve.tailp
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases hs : Rstar < L s
      · rw [ite_eq_left (sub_neg.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (by linarith [not_lt.mp hs]), ite_eq_right hs]
  have htailκ : LossReserve.tailp μ L Rstar ≤ κ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨R2, hR2, htail⟩ := tailp_eq_right (L := L) Rstar
    have hslope := (cost_slope (μ := μ) (L := L) hμ κ (R1 := Rstar) (R2 := R2) hR2.le).2
    rw [htail μ] at hslope
    have hprod : (R2 - Rstar) * (κ - LossReserve.tailp μ L Rstar) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hR2) (by linarith)
    linarith [hmin R2]
  refine ⟨by rw [hmass]; exact htail, by rw [hmass]; exact htailκ, ?_,
    fun {F g I δw δr δo q B s} hs h0 hF hpreserve hgap =>
      (StochasticComputeSolvency.persistent_shortfall_any_quantifier
        (F := F) (g := g) (I := I) (δw := δw) (δr := δr) (δo := δo)
        (q := q) (B := B) (s := s) hs h0 hF hpreserve hgap).2⟩
  intro hlaw
  have hzero : LossReserve.tailp μ L Rstar = 0 := by
    unfold LossReserve.tailp
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    by_contra hne
    exact absurd (hlaw s hne) (not_le_of_gt (sub_neg.mpr hs.2))
  linarith

/-- **Accounting: paid plus shortfall is the mean loss.** Expected paid
(capped at the reserve) plus expected shortfall equals the mean loss
(Stage 806 `paid_mean`): sizing the reserve reallocates the loss between
the paid and shortfall columns; it does not reduce the loss itself. -/
theorem paid_plus_shortfall (μ L : S → ℝ) (R : ℝ) :
    (∑ s, μ s * min (L s) R) + (∑ s, μ s * shortfallAt L R s)
      = LossReserve.mean μ L ∧
    shortfallAt L R = LossReserve.excess L R := by
  refine ⟨?_, funext fun s => rfl⟩
  have hpaid := LossReserve.paid_mean (π := μ) (L := L) R
  rw [← hpaid, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    unfold shortfallAt LossReserve.excess
    ring

/-- **Degenerate regression.** Constant loss `c` collapses the reserve cost
to `κ * R + max (c - R) 0`, minimised at the full reserve `R = c` for
`κ ≤ 1`, with tail mass the step function at `c`. The deterministic reserve
problem is contained in the stochastic one. -/
theorem degenerate_recovers {μ : S → ℝ} (hμ : MarkovStationary.Law μ)
    {c κ : ℝ} (_hc : 0 ≤ c) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (∀ R, reserveCost μ (fun _ => c) κ R = κ * R + max (c - R) 0) ∧
    (∀ R, reserveCost μ (fun _ => c) κ c
      ≤ reserveCost μ (fun _ => c) κ R) ∧
    (∀ R, LossReserve.tailp μ (fun _ => c) R = if R < c then 1 else 0) := by
  have hcost : ∀ R : ℝ, reserveCost μ (fun _ => c) κ R
      = κ * R + max (c - R) 0 := by
    intro R
    unfold reserveCost shortfallAt
    rw [← Finset.sum_mul, hμ.2, one_mul]
  refine ⟨hcost, fun R => ?_, fun R => ?_⟩
  · rw [hcost c, hcost R, sub_self, max_eq_right le_rfl, add_zero]
    rcases le_total R c with hR | hR
    · rw [max_eq_left (sub_nonneg.mpr hR)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) (sub_nonneg.mpr hR)]
    · rw [max_eq_right (by linarith)]
      have := mul_le_mul_of_nonneg_left hR hκ0
      linarith
  · unfold LossReserve.tailp
    by_cases hR : R < c
    · rw [ite_eq_left hR, Finset.filter_true_of_mem (fun s _ => hR)]
      exact hμ.2
    · rw [ite_eq_right hR, Finset.filter_false_of_mem (fun s _ => hR)]
      exact Finset.sum_empty

#print axioms ComputeReserveOptimization.optimal_reserve_exists
#print axioms ComputeReserveOptimization.quantile_rule
#print axioms ComputeReserveOptimization.worst_run_vs_quantile
#print axioms ComputeReserveOptimization.correlation_raises_cost_not_reserve
#print axioms ComputeReserveOptimization.chebyshev_bound_honest
#print axioms ComputeReserveOptimization.obsolescence_reserve_leg
#print axioms ComputeReserveOptimization.expected_cost_optimum_not_solvent
#print axioms ComputeReserveOptimization.paid_plus_shortfall
#print axioms ComputeReserveOptimization.degenerate_recovers

end ComputeReserveOptimization
