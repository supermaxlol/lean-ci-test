/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import MarkovStationary
import CostBasedComputeDispatch
import HeterogeneousComputeOperators
import ComputeCapacityRationing
import ComputeCapacityUtilisation
import DynamicOperatorMarketClearing
import ComputeWorkloadScheduling
import ComputeTechnologyMarkovShocks
import CorrelatedComputeShockLaw

/-!
# Stochastic compute dispatch (Stage 1191)

Stage 1154 dispatched a given demand across heterogeneous operators at
least cost, one date at a time. Stages 1187–1189 put demand, technology
and their joint law under finite-state Markov shocks. This stage joins
them: costs, capacities and demand are state-contingent, the merit order
is chosen state by state, and the objects of interest are expected
dispatch cost, the stationary mass of capacity-shortfall states, the
value of state-contingent (flexible) dispatch over any fixed priority,
and the split of expected idle capacity by cause.

Quantifiers are kept separate, per wave discipline. Statewise claims
hold in every shock state; expectation claims are one-step Stage 1040
`expect` or means under a supplied law; stationary-law claims are means
under a law supplied from Stages 1110/1189. No almost-sure claim is
made anywhere, and no new kernel, expectation or admissibility
definition is introduced. Capacity does not carry over between states:
idle capacity in one state cannot serve demand in another (Stage 1152
`idle_capacity_cannot_be_banked`), so there is no intertemporal
trade-off to optimise and statewise optimality is the whole story.

**Supplied:** the joint law / kernel (Stage 1189; correlation is an
assumption about the world), costs `c j s` and capacities `cap j s` by
operator and state, demand `M s` by state (the Stage 1187 spending leg
read in quantity units), the marginal-cost threshold `lam s` by state.
**Derived:** statewise and expected cost optimality, the covariance
decomposition of expected revenue and cost, served quantity and
expected shortfall mass, statewise price clearing and its limit in
shortfall states, the flexibility gap, the expected idle split.

* `dispatchS`, `capTot`, `meanS`, `shortfallMass`: state-contingent
  merit-order dispatch serving `min (M s) (capTot cap s)`, total
  capacity by state, mean under a supplied law, stationary expected
  shortfall.
* `dispatch_optimal_statewise` (statewise, in expectation,
  stationary-law): merit order minimises dispatch cost in every state
  (Stage 1154 `merit_order_optimal` per state), hence in one-step
  expectation under any kernel (Stage 1040 `expect_mono`) and in mean
  under any non-negative law. Idle capacity cannot be banked across
  dates (Stage 1152), so no cross-state substitution is being assumed
  away; it does not exist.
* `expected_cost_decomposition` (stationary-law): expected dispatch
  cost is expected revenue at the marginal price minus expected
  infra-marginal rents (Stage 1154 `aggregate_identities` per state),
  and expected revenue splits as mean price times mean served quantity
  plus the Stage 1189 covariance term. Non-negative price–quantity
  covariance raises expected revenue above the product of means at
  equal marginals; adverse demand–capacity correlation enters exactly
  through that signed term, never by assumption.
* `shortfall_states` (statewise, stationary-law): served quantity is
  `min (M s) (capTot cap s)`, unserved demand is
  `max (M s - capTot cap s) 0`, expected shortfall is `shortfallMass`,
  and it is positive exactly when some positive-mass state has demand
  above total capacity. Unserved work is conserved: it enters the
  backlog (Stage 1152 `backlog_accounting`) and class rationing
  conserves the same `max (demand - capacity) 0` shortfall (Stage 1159
  `shortfall_conservation`). Rationing changes who is served, not how
  much is short.
* `price_state_contingent` (statewise): at spending `Mspend s` and
  price `lam s > 0` with served quantity `Mspend s / lam s`, revenue
  exhausts spending and aggregate rent is spending minus dispatch
  cost, non-negative, in every state (Stage 1154
  `marginal_price_clearing`). In shortfall states no price clears
  demand above total capacity (Stage 1155
  `price_cannot_create_capacity`): price rations, it does not create
  capacity.
* `flexibility_value` (stationary-law): expected cost under
  state-contingent dispatch is at most expected cost under any fixed
  dispatch serving the same quantity in every state, and strictly less
  when the fixed dispatch is strictly costlier in some positive-mass
  state. When the operator cost order flips across states neither
  operator is cheapest in both (Stage 1188 `frontier_shifts`), which
  is the generic source of that strict gap; the gap itself is derived,
  not supplied.
* `idle_decomposition_stochastic` (stationary-law): expected total
  idle capacity splits into expected bottleneck idle plus expected
  demand idle (Stage 1151 `idle_decomposition_aggregate` per state,
  averaged). The two idles are distinct causes; which states each
  peaks in depends on the supplied joint law and is not claimed here.
* `degenerate_recovers` (regression): with state-independent costs,
  capacities, demand, threshold and dispatch, `dispatchS` is Stage
  1154's `MeritOrder` and mean cost under any law is the deterministic
  dispatch cost. The stochastic layer contains Stage 1154, it does not
  merely resemble it.
* `expected_dispatch_not_feasible_dispatch` (NEGATIVE): dispatching the
  expected quantities is strictly suboptimal in every realised state
  in the two-operator, two-state example: the cost order flips, the
  mean dispatch `(5, 5)` costs `50` in both states against the
  statewise optimum `10`. Merit order is nonlinear in the state, so
  planning on averages misallocates exactly when it matters.
* `ties_unpinned_statewise` (NEGATIVE, retained): ties at the marginal
  cost remain unpinned in each state (Stage 1154 `ties_not_pinned`);
  shocks do not pin what cost minimisation leaves free.

**Built on.** Stage 1154 (`MeritOrder`, `merit_order_optimal`,
`aggregate_identities`, `marginal_price_clearing`, `ties_not_pinned`),
Stage 1153 (`unitCostOp`, `frontier_cost`,
`cheapest_cannot_serve_all` via Stage 1188), Stage 1159
(`shortfall_conservation`, `priority_protection`,
`dispatch_consistency` — the rationing side of the same capacity),
Stage 1151 (`idle_decomposition`, `idle_decomposition_aggregate`,
`demand_bound_idle`, `bottleneck_bound_idle`), Stage 1155
(`clearing_identities`, `price_cannot_create_capacity`), Stage 1152
(`backlog_accounting`, `idle_capacity_cannot_be_banked`), Stage 1187
(demand states; demand enters here as the supplied quantity `M s`),
Stage 1188 (`frontier_shifts`), Stage 1189 (`cov`,
`cov_decomposition`, joint law), Stage 1040 (`Stochastic`, `expect`,
`expect_mono`), Stage 1110 (`Law`).

**Status: PARTIAL.** Dispatch is characterised given the supplied
joint law, state-contingent costs, capacities and demand; existence of
a merit-order dispatch in each state is assumed through `dispatchS`,
not constructed from primitives, and the law itself is supplied
(Stage 1189), with uniqueness and convergence not claimed. Shared-input
constraints enter only through the Stage 1154 feasibility form with
zero requirements in the price and tie results; binding shared inputs
need the effective-cost ordering of Stage 1154
`shadow_price_sufficient`, state by state, which is not redone here.
Solvency of the dispatched project under shocks is Stage 1192;
equilibrium formation is Stage 1193.

**Not claimed.** Any almost-sure statement; that correlation helps or
hurts in general (its sign is the covariance term, supplied by the
joint law); that expected dispatch is feasible or optimal; any number
about a real economy.
-/

namespace StochasticComputeDispatch

open scoped BigOperators
open Finset

variable {J S ι : Type*} [Fintype J] [Fintype S] [Fintype ι]
  [DecidableEq J] [Nonempty ι]

/-- State-contingent merit-order dispatch: in every shock state the
dispatch is Stage 1154 merit order at threshold `lam s` and serves the
smaller of demand and total capacity. -/
def dispatchS (c cap : J → S → ℝ) (M : S → ℝ) (x : J → S → ℝ)
    (lam : S → ℝ) : Prop :=
  ∀ s, CostBasedComputeDispatch.MeritOrder (fun j => c j s)
      (fun j => cap j s) (fun j => x j s) (lam s) ∧
    ∑ j, x j s = min (M s) (∑ j, cap j s)

/-- Total installed capacity in state `s`. -/
def capTot (cap : J → S → ℝ) (s : S) : ℝ := ∑ j, cap j s

/-- Mean of a state-contingent quantity under a supplied law `μ`. -/
def meanS (μ : S → ℝ) (f : S → ℝ) : ℝ := ∑ s, μ s * f s

/-- Stationary expected shortfall: mean unserved demand
`max (M s - capTot s) 0` under the law `μ`. -/
def shortfallMass (μ : S → ℝ) (capTot M : S → ℝ) : ℝ :=
  ∑ s, μ s * max (M s - capTot s) 0

omit [DecidableEq J] in
/-- **Statewise optimality lifts to expectation (statewise, in
expectation, stationary-law).** A state-contingent merit-order dispatch
minimises cost in every state against any dispatch within bounds
serving the same quantity (Stage 1154 `merit_order_optimal` per state,
all section-implicit arguments supplied by name), hence minimises
one-step expected cost under any stochastic kernel (Stage 1040
`expect_mono`) and mean cost under any non-negative law. Idle capacity
cannot be banked across dates (Stage 1152
`idle_capacity_cannot_be_banked`), so there is no intertemporal
trade-off being assumed away. -/
theorem dispatch_optimal_statewise {c cap : J → S → ℝ} {M : S → ℝ}
    {x y : J → S → ℝ} {lam : S → ℝ}
    (hx : dispatchS c cap M x lam)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s)
    (hyb : ∀ s j, 0 ≤ y j s ∧ y j s ≤ cap j s)
    (hyD : ∀ s, ∑ j, y j s = min (M s) (∑ j, cap j s)) :
    (∀ s, CostBasedComputeDispatch.dispatchCost (fun j => c j s)
        (fun j => x j s)
      ≤ CostBasedComputeDispatch.dispatchCost (fun j => c j s)
        (fun j => y j s)) ∧
    (∀ (P : S → S → ℝ), StochasticEconomy.Stochastic P → ∀ s₀,
      StochasticEconomy.expect P
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => c j s) (fun j => x j s)) s₀
        ≤ StochasticEconomy.expect P
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => c j s) (fun j => y j s)) s₀) ∧
    (∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) →
      meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => x j s))
        ≤ meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => y j s))) ∧
    (∀ W Ccap Srv B : ℕ → ℝ,
      ComputeWorkloadScheduling.Schedule W Ccap Srv B →
      ∀ {t₀ t : ℕ}, t₀ < t →
        ∑ s ∈ Finset.range t, Srv s
          ≤ ∑ s ∈ Finset.range t, Ccap s - (Ccap t₀ - Srv t₀)) := by
  have hstate : ∀ s, CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => x j s)
      ≤ CostBasedComputeDispatch.dispatchCost (fun j => c j s)
        (fun j => y j s) := by
    intro s
    exact CostBasedComputeDispatch.merit_order_optimal
      (J := J) (c := fun j => c j s)
      (cap := fun j => cap j s)
      (D := min (M s) (∑ j, cap j s))
      (x := fun j => x j s) (y := fun j => y j s)
      (hx s).1 (fun j => hxb s j) (hx s).2 (fun j => hyb s j) (hyD s)
  refine ⟨hstate, fun P hP s₀ =>
    StochasticEconomy.expect_mono (P := P) hP hstate s₀,
    fun μ hμ => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hstate s) (hμ s),
    fun W Ccap Srv B hSched t₀ t ht =>
      ComputeWorkloadScheduling.idle_capacity_cannot_be_banked
        (W := W) (C := Ccap) (S := Srv) (B := B) hSched ht⟩

omit [DecidableEq J] in
/-- **Expected cost decomposition (stationary-law).** Mean dispatch
cost is mean revenue at the marginal price minus mean infra-marginal
rent (Stage 1154 `aggregate_identities` in every state), and mean
revenue is mean price times mean served quantity plus the Stage 1189
covariance term. Non-negative price–quantity covariance raises mean
revenue above the product of the means at equal marginals: adverse
demand–capacity correlation acts through this signed term. -/
theorem expected_cost_decomposition {c cap : J → S → ℝ} {M : S → ℝ}
    {x : J → S → ℝ} {lam μ : S → ℝ}
    (hx : dispatchS c cap M x lam)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s) :
    meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => x j s))
      = meanS μ lam * meanS μ (fun s => ∑ j, x j s)
        + CorrelatedComputeShockLaw.cov μ lam (fun s => ∑ j, x j s)
        - meanS μ (fun s => ∑ j, (lam s - c j s) * x j s) ∧
    (0 ≤ CorrelatedComputeShockLaw.cov μ lam (fun s => ∑ j, x j s) →
      meanS μ lam * meanS μ (fun s => ∑ j, x j s)
        ≤ meanS μ (fun s => lam s * ∑ j, x j s)) := by
  have hpoint : ∀ s, CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => x j s)
      = lam s * (∑ j, x j s) - ∑ j, (lam s - c j s) * x j s := by
    intro s
    have hfeas : CostBasedComputeDispatch.FeasibleDispatch (ι := Fin 1)
        (fun j => cap j s) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ))
        (∑ j, x j s) (fun j => x j s) :=
      ⟨fun j => hxb s j, rfl, fun k => by simp⟩
    have h := (CostBasedComputeDispatch.aggregate_identities
      (J := J) (ι := Fin 1) (c := fun j => c j s)
      (cap := fun j => cap j s) (a := fun _ _ => (0 : ℝ))
      (X := fun _ => (0 : ℝ)) (D := ∑ j, x j s)
      (x := fun j => x j s) hfeas (hx s).1).2.2.1
    rw [h]
  have hmean : meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => x j s))
      = meanS μ (fun s => lam s * ∑ j, x j s)
        - meanS μ (fun s => ∑ j, (lam s - c j s) * x j s) := by
    unfold meanS
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by linear_combination μ s * hpoint s
  have hcov := CorrelatedComputeShockLaw.cov_decomposition
    (S := S) μ lam (fun s => ∑ j, x j s)
  refine ⟨?_, fun hnn => by
    have : meanS μ (fun s => lam s * ∑ j, x j s)
        = meanS μ lam * meanS μ (fun s => ∑ j, x j s)
          + CorrelatedComputeShockLaw.cov μ lam
            (fun s => ∑ j, x j s) := hcov
    linarith⟩
  rw [hmean]
  have hrev : meanS μ (fun s => lam s * ∑ j, x j s)
      = meanS μ lam * meanS μ (fun s => ∑ j, x j s)
        + CorrelatedComputeShockLaw.cov μ lam (fun s => ∑ j, x j s) :=
    hcov
  rw [hrev]

omit [DecidableEq J] in
/-- **Shortfall states (statewise, stationary-law).** Served quantity
is the smaller of demand and total capacity; unserved demand is
`max (M s - capTot cap s) 0`; expected shortfall is `shortfallMass`,
positive exactly when some positive-mass state has demand above total
capacity. Unserved work is conserved into the backlog (Stage 1152
`backlog_accounting`), and class rationing conserves the same shortfall
form (Stage 1159 `shortfall_conservation`). -/
theorem shortfall_states {c cap : J → S → ℝ} {M : S → ℝ}
    {x : J → S → ℝ} {lam μ : S → ℝ}
    (hx : dispatchS c cap M x lam) (hμ : ∀ s, 0 ≤ μ s) :
    (∀ s, ∑ j, x j s = min (M s) (capTot cap s) ∧
      M s - ∑ j, x j s = max (M s - capTot cap s) 0) ∧
    shortfallMass μ (capTot cap) M
      = meanS μ (fun s => M s - ∑ j, x j s) ∧
    (0 < shortfallMass μ (capTot cap) M ↔
      ∃ s, 0 < μ s ∧ capTot cap s < M s) ∧
    (∀ W Ccap Srv B : ℕ → ℝ,
      ComputeWorkloadScheduling.Schedule W Ccap Srv B → ∀ t,
        B t + ∑ s ∈ Finset.range t, Srv s
          = B 0 + ∑ s ∈ Finset.range t, W s) ∧
    (∀ (n : ℕ) (d y : ℕ → ℝ) (C : ℝ), (∀ i, 0 ≤ d i) →
      (∀ i, 0 ≤ y i ∧ y i ≤ d i) →
      ∑ i ∈ Finset.range n, y i ≤ C →
      (∑ i ∈ Finset.range n, y i < C → ∀ i, i < n → y i = d i) →
      ∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y i
        = max (ComputeCapacityRationing.cumDemand d n - C) 0) := by
  have hserved : ∀ s, ∑ j, x j s = min (M s) (capTot cap s) :=
    fun s => (hx s).2
  have hunserved : ∀ s, M s - ∑ j, x j s
      = max (M s - capTot cap s) 0 := by
    intro s
    rw [hserved s]
    rcases le_or_gt (M s) (capTot cap s) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : M s - capTot cap s ≤ 0)]
      ring
    · rw [min_eq_right h.le, max_eq_left (by linarith : (0 : ℝ) ≤ M s - capTot cap s)]
  refine ⟨fun s => ⟨hserved s, hunserved s⟩, ?_, ?_,
    fun W Ccap Srv B hSched t =>
      ComputeWorkloadScheduling.backlog_accounting
        (W := W) (C := Ccap) (S := Srv) (B := B) hSched t,
    fun n d y C hd hb htot hwork =>
      (ComputeCapacityRationing.shortfall_conservation
        (n := n) (d := d) (y := y) (C := C) hd hb htot hwork).1⟩
  · unfold shortfallMass meanS
    exact Finset.sum_congr rfl fun s _ => by rw [← hunserved s]
  · constructor
    · intro hpos
      by_contra hnone
      have hzero : shortfallMass μ (capTot cap) M = 0 := by
        unfold shortfallMass
        refine Finset.sum_eq_zero fun s _ => ?_
        rcases eq_or_lt_of_le (hμ s) with h0 | h0
        · rw [← h0]; ring
        · have hle : M s ≤ capTot cap s :=
            le_of_not_gt (fun hlt => hnone ⟨s, h0, hlt⟩)
          rw [max_eq_right (by linarith : M s - capTot cap s ≤ 0)]
          ring
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨s, hμs, hshort⟩
      unfold shortfallMass
      have hmax : (0 : ℝ) < max (M s - capTot cap s) 0 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ M s - capTot cap s)]
        linarith
      refine lt_of_lt_of_le (mul_pos hμs hmax) ?_
      exact Finset.single_le_sum
        (f := fun s' => μ s' * max (M s' - capTot cap s') 0)
        (fun s' _ => mul_nonneg (hμ s') (le_max_right _ _))
        (Finset.mem_univ s)

omit [Fintype S] [DecidableEq J] in
/-- **Price is state-contingent (statewise).** At spending `Mspend s`
and price `lam s > 0` serving `Mspend s / lam s`, revenue exhausts
spending and aggregate rent is spending minus dispatch cost,
non-negative, in every state (Stage 1154 `marginal_price_clearing`).
In shortfall states no price clears demand above total capacity
(Stage 1155 `price_cannot_create_capacity`): price rations, it does
not create capacity. -/
theorem price_state_contingent {c cap : J → S → ℝ} {M Mspend : S → ℝ}
    {x : J → S → ℝ} {lam : S → ℝ}
    (hx : dispatchS c cap M x lam)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s)
    (hlam : ∀ s, 0 < lam s)
    (hD : ∀ s, ∑ j, x j s = Mspend s / lam s) :
    (∀ s, lam s * (∑ j, x j s) = Mspend s ∧
      ∑ j, (lam s - c j s) * x j s
        = Mspend s - CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => x j s) ∧
      0 ≤ ∑ j, (lam s - c j s) * x j s) ∧
    (∀ s, capTot cap s < M s → ∀ (p : ℝ) (z : J → ℝ),
      ¬ DynamicOperatorMarketClearing.ClearsAt (ι := Fin 1) (fun j => c j s)
        (fun j => cap j s) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ))
        (Mspend s) p (M s) z) := by
  refine ⟨fun s => ?_, fun s hshort p z => ?_⟩
  · have hfeas : CostBasedComputeDispatch.FeasibleDispatch (ι := Fin 1)
        (fun j => cap j s) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ))
        (∑ j, x j s) (fun j => x j s) :=
      ⟨fun j => hxb s j, rfl, fun k => by simp⟩
    have h := CostBasedComputeDispatch.marginal_price_clearing
      (J := J) (ι := Fin 1) (c := fun j => c j s)
      (cap := fun j => cap j s) (a := fun _ _ => (0 : ℝ))
      (X := fun _ => (0 : ℝ)) (D := ∑ j, x j s)
      (x := fun j => x j s) (hlam s) (hD s) hfeas (hx s).1
    exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact (DynamicOperatorMarketClearing.price_cannot_create_capacity
      (J := J) (ι := Fin 1) (fun j => c j s) (fun j => cap j s)
      (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (Mspend s) (M s)
      hshort).1 p z

omit [Nonempty ι] [DecidableEq J] in
/-- **Value of flexibility (stationary-law).** Mean cost under
state-contingent dispatch is at most mean cost under any fixed dispatch
serving the same quantity in every state, and strictly less when the
fixed dispatch is strictly costlier in some positive-mass state. When
the cost order of two operators flips across states, neither is
cheapest in both (Stage 1188 `frontier_shifts`): a fixed priority is
then wrong somewhere, which is the generic source of the strict gap.
The gap is derived, not supplied. -/
theorem flexibility_value {c cap : J → S → ℝ} {M : S → ℝ}
    {x y : J → S → ℝ} {lam μ : S → ℝ}
    (hx : dispatchS c cap M x lam)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s)
    (hyb : ∀ s j, 0 ≤ y j s ∧ y j s ≤ cap j s)
    (hyD : ∀ s, ∑ j, y j s = min (M s) (∑ j, cap j s))
    (hμ : ∀ s, 0 ≤ μ s) :
    meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => x j s))
      ≤ meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
        (fun j => c j s) (fun j => y j s)) ∧
    ((∃ s₀, 0 < μ s₀ ∧
        CostBasedComputeDispatch.dispatchCost (fun j => c j s₀)
            (fun j => x j s₀)
          < CostBasedComputeDispatch.dispatchCost (fun j => c j s₀)
            (fun j => y j s₀)) →
      meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => x j s))
        < meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => y j s))) ∧
    (∀ (a : J → ι → ℝ) (qS : S → ι → ℝ) (j₁ j₂ : J) (s₁ s₂ : S),
      (∀ j s, c j s
        = HeterogeneousComputeOperators.unitCostOp (qS s) a j) →
      c j₁ s₁ < c j₂ s₁ → c j₂ s₂ < c j₁ s₂ →
      (¬ ∀ k, c j₁ s₂ ≤ c k s₂) ∧ ¬ ∀ k, c j₂ s₁ ≤ c k s₁) := by
  have hstate := (dispatch_optimal_statewise hx hxb hyb hyD).1
  refine ⟨(dispatch_optimal_statewise hx hxb hyb hyD).2.2.1 μ hμ,
    fun hgap => ?_, fun a qS j₁ j₂ s₁ s₂ hcost hflip₁ hflip₂ => ?_⟩
  · obtain ⟨s₀, hμ₀, hlt⟩ := hgap
    have hdiff : (0 : ℝ) < ∑ s, μ s *
        (CostBasedComputeDispatch.dispatchCost (fun j => c j s)
            (fun j => y j s)
          - CostBasedComputeDispatch.dispatchCost (fun j => c j s)
            (fun j => x j s)) := by
      refine Finset.sum_pos' (fun s _ =>
        mul_nonneg (hμ s) (by linarith [hstate s]))
        ⟨s₀, Finset.mem_univ s₀, mul_pos hμ₀ (by linarith)⟩
    have hsub : meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => y j s))
        - meanS μ (fun s => CostBasedComputeDispatch.dispatchCost
          (fun j => c j s) (fun j => x j s))
        = ∑ s, μ s *
          (CostBasedComputeDispatch.dispatchCost (fun j => c j s)
              (fun j => y j s)
            - CostBasedComputeDispatch.dispatchCost (fun j => c j s)
              (fun j => x j s)) := by
      unfold meanS
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  · have h := ComputeTechnologyMarkovShocks.frontier_shifts
      (S := S) (J := J) (ι := ι) a (fun j _ => cap j s₁) qS j₁ j₂ s₁ s₂
      (by rw [← hcost j₁ s₁, ← hcost j₂ s₁]; exact hflip₁)
      (by rw [← hcost j₂ s₂, ← hcost j₁ s₂]; exact hflip₂)
    refine ⟨fun hcheap => h.1 fun k => ?_, fun hcheap => h.2.1 fun k => ?_⟩
    · rw [← hcost j₁ s₂, ← hcost k s₂]; exact hcheap k
    · rw [← hcost j₂ s₁, ← hcost k s₁]; exact hcheap k

omit [DecidableEq J] in
/-- **Expected idle splits by cause (stationary-law).** Mean total
idle capacity is mean bottleneck idle plus mean demand idle, where the
dated register quantities are read at the date `t s` attached to each
state (Stage 1151 `idle_decomposition_aggregate` in every state,
averaged under the supplied law). Which states each idle peaks in is a
property of the supplied joint law and is not claimed. -/
theorem idle_decomposition_stochastic
    {a : ι → ℝ} {r : ComputeAssetRegister.Register J}
    {X : J → ι → ℕ → ℝ} {Q : J → ℕ → ℝ} {t : S → ℕ} {μ : S → ℝ}
    (hQ : ∀ s j, Q j (t s)
      ≤ ComputeCapacityUtilisation.available a r X j (t s)) :
    meanS μ (fun s => ∑ j, (r.serviceable j (t s) - Q j (t s)))
      = meanS μ (fun s => ∑ j,
          ComputeCapacityUtilisation.bottleneckIdle a r X j (t s))
        + meanS μ (fun s => ∑ j,
          ComputeCapacityUtilisation.demandIdle a Q r X j (t s)) := by
  unfold meanS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := ComputeCapacityUtilisation.idle_decomposition_aggregate
    (J := J) (ι := ι) (a := a) (r := r) (X := X) (Q := Q)
    (t := t s) (fun j => hQ s j)
  linear_combination μ s * h

omit [DecidableEq J] in
/-- **Degenerate-kernel regression.** With state-independent costs,
capacities, demand, threshold and dispatch, state-contingent dispatch
is Stage 1154 merit order serving `min M₀ (∑ j, cap₀ j)`, and mean
cost under any law is the deterministic dispatch cost: the stochastic
layer contains Stage 1154 exactly. -/
theorem degenerate_recovers [Nonempty S] {c₀ cap₀ x₀ : J → ℝ} {M₀ lam₀ : ℝ}
    {μ : S → ℝ} (hμ : MarkovStationary.Law μ)
    (hx : dispatchS (J := J) (S := S) (fun j _ => c₀ j) (fun j _ => cap₀ j)
      (fun _ => M₀) (fun j _ => x₀ j) (fun _ => lam₀)) :
    CostBasedComputeDispatch.MeritOrder c₀ cap₀ x₀ lam₀ ∧
    ∑ j, x₀ j = min M₀ (∑ j, cap₀ j) ∧
    meanS μ (fun _s => CostBasedComputeDispatch.dispatchCost
        (fun j => c₀ j) (fun j => x₀ j))
      = CostBasedComputeDispatch.dispatchCost c₀ x₀ := by
  obtain ⟨hmerit, hserved⟩ := hx (Classical.arbitrary S)
  refine ⟨hmerit, hserved, ?_⟩
  unfold meanS
  rw [← Finset.sum_mul, hμ.2, one_mul]

/-- **NEGATIVE: expected dispatch is not a feasible plan.** Two
operators, two states, cost order flipped across states, demand `10`
and capacity `10` each in both states. Statewise merit-order dispatch
costs `10` in each state; the expected dispatch under the uniform law
is `(5, 5)`, which costs `50` in *every* realised state. Merit order
is nonlinear in the state, so dispatching the average misallocates
exactly when the state matters. -/
theorem expected_dispatch_not_feasible_dispatch :
    let c : Fin 2 → Fin 2 → ℝ := ![![1, 9], ![9, 1]]
    let cap : Fin 2 → Fin 2 → ℝ := ![![10, 10], ![10, 10]]
    let M : Fin 2 → ℝ := ![10, 10]
    let x : Fin 2 → Fin 2 → ℝ := ![![10, 0], ![0, 10]]
    let lam : Fin 2 → ℝ := ![5, 5]
    let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    dispatchS c cap M x lam ∧
    (∀ s, CostBasedComputeDispatch.dispatchCost (fun j => c j s)
      (fun j => x j s) = 10) ∧
    (∀ j, ∑ s, μ s * x j s = 5) ∧
    ∀ s, CostBasedComputeDispatch.dispatchCost (fun j => c j s)
        (fun j => ∑ s', μ s' * x j s') = 50 ∧
      CostBasedComputeDispatch.dispatchCost (fun j => c j s)
          (fun j => x j s)
        < CostBasedComputeDispatch.dispatchCost (fun j => c j s)
          (fun j => ∑ s', μ s' * x j s') := by
  refine ⟨fun s => ⟨?_, ?_⟩, fun s => ?_, fun j => ?_, fun s => ?_⟩
  · fin_cases s <;> intro j <;> fin_cases j <;>
      norm_num [CostBasedComputeDispatch.MeritOrder]
  · fin_cases s <;> norm_num [Fin.sum_univ_two]
  · fin_cases s <;>
      norm_num [CostBasedComputeDispatch.dispatchCost, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [Fin.sum_univ_two]
  · fin_cases s <;> refine ⟨?_, ?_⟩ <;>
      norm_num [CostBasedComputeDispatch.dispatchCost, Fin.sum_univ_two]

omit [Fintype S] in
/-- **NEGATIVE (retained): ties remain unpinned statewise.** Two
operators tied at the same cost in a state, with room to swap `ε`
between them, give a distinct dispatch in that state with the same
served quantity, the same cost, and the same optimality (Stage 1154
`ties_not_pinned`). Shocks do not pin what cost minimisation leaves
free. -/
theorem ties_unpinned_statewise {c cap : J → S → ℝ} {M : S → ℝ}
    {x : J → S → ℝ} {lam : S → ℝ} {s₀ : S} {i j : J} {ε : ℝ}
    (hx : dispatchS c cap M x lam)
    (hxb : ∀ s j, 0 ≤ x j s ∧ x j s ≤ cap j s)
    (hij : i ≠ j) (hcost : c i s₀ = c j s₀)
    (hi : x i s₀ + ε ≤ cap i s₀) (hj : ε ≤ x j s₀) (hε : 0 < ε) :
    ∃ z : J → ℝ, z ≠ (fun j => x j s₀) ∧
      (∀ l, 0 ≤ z l ∧ z l ≤ cap l s₀) ∧
      ∑ l, z l = ∑ l, x l s₀ ∧
      CostBasedComputeDispatch.dispatchCost (fun j => c j s₀) z
        = CostBasedComputeDispatch.dispatchCost (fun j => c j s₀)
          (fun j => x j s₀) ∧
      ∀ y : J → ℝ, (∀ l, 0 ≤ y l ∧ y l ≤ cap l s₀) →
        ∑ l, y l = ∑ l, x l s₀ →
        CostBasedComputeDispatch.dispatchCost (fun j => c j s₀) z
          ≤ CostBasedComputeDispatch.dispatchCost (fun j => c j s₀) y := by
  have hfeas : CostBasedComputeDispatch.FeasibleDispatch (ι := Fin 1)
      (fun j => cap j s₀) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ))
      (∑ j, x j s₀) (fun j => x j s₀) :=
    ⟨fun j => hxb s₀ j, rfl, fun k => by simp⟩
  have h := CostBasedComputeDispatch.ties_not_pinned
    (J := J) (ι := Fin 1) (c := fun j => c j s₀)
    (cap := fun j => cap j s₀) (a := fun _ _ => (0 : ℝ))
    (X := fun _ => (0 : ℝ)) (D := ∑ j, x j s₀)
    (x := fun j => x j s₀) hij hcost rfl hfeas (hx s₀).1 hi hj hε
  obtain ⟨hne, hfeas', hcost', hopt⟩ := h
  exact ⟨Function.update (Function.update (fun j => x j s₀) i
      (x i s₀ + ε)) j (x j s₀ - ε),
    hne, hfeas'.1, hfeas'.2.1, hcost',
    fun y hy hsum => hopt y hy hsum⟩

end StochasticComputeDispatch

#print axioms StochasticComputeDispatch.dispatchS
#print axioms StochasticComputeDispatch.capTot
#print axioms StochasticComputeDispatch.meanS
#print axioms StochasticComputeDispatch.shortfallMass
#print axioms StochasticComputeDispatch.dispatch_optimal_statewise
#print axioms StochasticComputeDispatch.expected_cost_decomposition
#print axioms StochasticComputeDispatch.shortfall_states
#print axioms StochasticComputeDispatch.price_state_contingent
#print axioms StochasticComputeDispatch.flexibility_value
#print axioms StochasticComputeDispatch.idle_decomposition_stochastic
#print axioms StochasticComputeDispatch.degenerate_recovers
#print axioms StochasticComputeDispatch.expected_dispatch_not_feasible_dispatch
#print axioms StochasticComputeDispatch.ties_unpinned_statewise
