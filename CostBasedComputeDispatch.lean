/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HeterogeneousComputeOperators
import GridCapacityInvestment
import ComputeDemandClearing
import ComputeIndustryGE

/-!
# Merit-order dispatch across heterogeneous operators (Stage 1154)

Stage 1137 cleared the industry with one technology: every operator has the same unit
cost, shares are supplied, every operator earns zero profit, and `split_free` records
that the division among operators is not pinned at all. Stage 1153 made operators
heterogeneous — own requirements `a j k`, own dated capacity, own unit cost
`unitCostOp q a j`. This stage answers the question 1137 could not: which operators
actually run, and how much, when demand `D` must be met at least cost?

The answer is merit order: cheapest first, up to capacity, with a marginal operator
whose cost `lam` sets the price, infra-marginal operators earning rents
`(lam - c j) * x j`, and the split pinned exactly up to ties in unit cost. The dispatch
core is stated for abstract costs `c` and capacities `cap` at one date;
`dispatch_cost_is_input_bill` binds it to Stage 1153's `unitCostOp` and dated
capacities. Two regimes are kept separate throughout. In the **unconstrained regime**
(shared input constraints absent or slack) the threshold characterisation is an iff:
optimal dispatch is merit-order (`merit_order_of_optimal`) and merit-order dispatch is
optimal (`merit_order_optimal`). In the **shared-input regime** only sufficiency is
proved, via shadow prices on effective cost (`shadow_price_sufficient`); existence of
shadow prices for an optimal dispatch is LP strong duality, which the programme does
not have, and is named as the gap rather than assumed. Pure merit order by unit cost
can be infeasible when the cheap operator eats the scarce input
(`merit_order_can_be_infeasible`, NEGATIVE), and equal marginal costs leave shares
unpinned (`ties_not_pinned`, NEGATIVE), recovering Stage 1137 as the all-tied case.

**Supplied:** operator costs and requirements (1153), capacities at the dispatch date
(1151 available capacity), shared input capacities `X k` (1135), demand `D` (1152
workload, or spending `M` in `marginal_price_clearing`), shadow prices `μ` where
invoked. **Derived:** the merit-order characterisation, threshold `lam`, aggregate
output/input/cost identities, infra-marginal rents, uniqueness under distinct costs,
multiplicity under ties, infeasibility above capacity.

* `exchange_improves`: moving output from a dearer to a cheaper operator with spare
  capacity keeps total output, respects bounds, and strictly lowers cost; shared-input
  use moves by `(a i k - a j k) * ε`, which is why shared constraints can block it.
* `merit_order_of_optimal`, `merit_order_optimal`: the threshold iff, unconstrained.
* `dispatch_unique_of_distinct_costs`: distinct costs pin the dispatch exactly — the
  precise sense in which heterogeneity resolves 1137's `split_free`.
* `aggregate_identities`, `marginal_price_clearing`: cost decomposes as
  `lam * D - ∑ j, (lam - c j) * x j`; at price `lam` revenue is spending, marginal operators
  earn zero, infra-marginal operators earn rents, nobody dispatched at a loss. Stage
  1133's `long_run_iff` does not apply with a single `c`; what survives is demand
  `D = M / p` at `p = lam`.
* `shadow_price_sufficient`: merit order in effective cost `c j + ∑ k, μ k * a j k`
  with complementary slackness (the shape of 1135 `slack_free`) is optimal among all
  feasible dispatches. Weak duality, proved directly; necessity not claimed.
* `merit_order_can_be_infeasible` (NEGATIVE): cheapest-first dispatch can violate a
  shared grid constraint while a feasible dispatch exists at higher cost. The scarce
  input, not the cheap hardware, decides who runs.
* `ties_not_pinned` (NEGATIVE), `identical_costs_recover_1137`: equal marginal costs
  leave shares undetermined; all costs equal recovers 1137's zero-profit, split-free
  industry. Heterogeneity pins the split exactly where costs differ and nowhere else.
* `infeasible_above_capacity`: demand above total capacity, or above what a shared
  input can support, admits no feasible dispatch — the hand-off to rationing (1159).

**Built on:** Stage 1153 (`unitCostOp`, `aggregate_cost`, `equal_cost_split_free`
boundary), Stage 1135 (shared capacities, `slack_free` shape), Stage 1133 (demand
shape `D = M / p`), Stage 1137 (recovered as the all-tied case, not restated).

**Status: PARTIAL.** The merit-order characterisation is exact in the unconstrained
regime and sufficiency, identities, rents, ties and infeasibility are exact in
general; but shadow-price existence under binding shared inputs is LP duality the
programme does not have, demand/capacities/costs are supplied, existence of a
minimiser is taken as given where stated, and dispatch is cost-minimising rather than
strategic or market-clearing across dates.

**Not claimed:** shadow-price existence, rationing under excess demand (1159),
tied bottleneck rent split (1160), entry or capacity choice (1157/1163), strategic
bidding (1158), multi-date clearing (1155), real-economy numbers.
-/

namespace CostBasedComputeDispatch

open scoped BigOperators
open Finset

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]
variable {c cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {D : ℝ}

/-- A feasible dispatch: per-operator bounds, demand met, shared inputs respected. -/
def FeasibleDispatch (cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (D : ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧ ∑ j, x j = D ∧
    ∀ k, ∑ j, a j k * x j ≤ X k

/-- Total dispatch cost at unit costs `c`. -/
def dispatchCost (c x : J → ℝ) : ℝ := ∑ j, c j * x j

/-- Merit-order (threshold) form at marginal cost `lam`: cheaper operators run at
capacity, dearer operators do not run. -/
def MeritOrder (c cap x : J → ℝ) (lam : ℝ) : Prop :=
  ∀ j, (c j < lam → x j = cap j) ∧ (lam < c j → x j = 0)

/-- Pairwise merit order: a dearer operator producing implies every cheaper operator
is at capacity. -/
def PairwiseMerit (c cap x : J → ℝ) : Prop :=
  ∀ i j, c i < c j → 0 < x j → x i = cap i

omit [Fintype ι] in
/-- **The exchange engine.** Moving `ε` of output from dearer `j` to cheaper `i` with
spare capacity keeps total output, respects bounds, strictly lowers cost by
`(c j - c i) * ε`, and moves shared-input use by `(a i k - a j k) * ε` per input. -/
theorem exchange_improves {x : J → ℝ} {i j : J} {ε : ℝ}
    (hij : i ≠ j) (hc : c i ≤ c j)
    (hxb : ∀ l, 0 ≤ x l ∧ x l ≤ cap l)
    (hi : x i + ε ≤ cap i) (hj : ε ≤ x j) (hε : 0 < ε) :
    let x' := Function.update (Function.update x i (x i + ε)) j (x j - ε)
    (∀ l, 0 ≤ x' l ∧ x' l ≤ cap l) ∧ ∑ l, x' l = ∑ l, x l ∧
    dispatchCost c x' = dispatchCost c x - (c j - c i) * ε ∧
    ∀ k, ∑ l, a l k * x' l = ∑ l, a l k * x l + (a i k - a j k) * ε := by
  intro x'
  have hval : ∀ l, x' l = x l + (if l = i then ε else 0) - (if l = j then ε else 0) := by
    intro l
    by_cases hli : l = i
    · subst hli
      simp [x', hij]
    · by_cases hlj : l = j
      · subst hlj
        simp [x', hli]
      · simp [x', hli, hlj]
  have hsum : ∀ f : J → ℝ, ∑ l, f l * x' l
      = ∑ l, f l * x l + (f i - f j) * ε := by
    intro f
    have : ∀ l, f l * x' l
        = f l * x l + ε * (if l = i then f l else 0) - ε * (if l = j then f l else 0) := by
      intro l
      rw [hval l]
      by_cases hli : l = i <;> by_cases hlj : l = j <;> simp [hli, hlj, hij, Ne.symm hij] <;> ring
    rw [sum_congr rfl fun l _ => this l, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
    ring
  refine ⟨fun l => ?_, ?_, ?_, fun k => hsum (fun l => a l k)⟩
  · rw [hval l]
    by_cases hli : l = i
    · subst hli
      simp [hij]
      exact ⟨by linarith [(hxb l).1], hi⟩
    · by_cases hlj : l = j
      · subst hlj
        simp [Ne.symm hij]
        exact ⟨by linarith, by linarith [(hxb l).2]⟩
      · simp [hli, hlj]
        exact hxb l
  · have h := hsum (fun _ => 1)
    simpa using h
  · unfold dispatchCost
    rw [hsum c]
    ring

omit [DecidableEq J] in
/-- **Merit order is optimal (sufficiency, both regimes).** A merit-order dispatch
meeting demand within bounds is cost-minimal among all such dispatches; shared-input
constraints only shrink the comparison set, so sufficiency survives them. -/
theorem merit_order_optimal {x y : J → ℝ} {lam : ℝ}
    (hx : MeritOrder c cap x lam)
    (_hxb : ∀ j, 0 ≤ x j ∧ x j ≤ cap j) (hxD : ∑ j, x j = D)
    (hyb : ∀ j, 0 ≤ y j ∧ y j ≤ cap j) (hyD : ∑ j, y j = D) :
    dispatchCost c x ≤ dispatchCost c y := by
  have hterm : ∀ j, (c j - lam) * (x j - y j) ≤ 0 := by
    intro j
    rcases lt_trichotomy (c j) lam with h | h | h
    · have hxi : x j = cap j := (hx j).1 h
      have : x j - y j ≥ 0 := by rw [hxi]; linarith [(hyb j).2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this
    · simp [h]
    · have hxj : x j = 0 := (hx j).2 h
      have : x j - y j ≤ 0 := by rw [hxj]; linarith [(hyb j).1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) this
  have hsum : ∑ j, (c j - lam) * (x j - y j) ≤ 0 :=
    Finset.sum_nonpos fun j _ => hterm j
  have hexp : ∑ j, (c j - lam) * (x j - y j)
      = dispatchCost c x - dispatchCost c y := by
    have h1 : ∀ j, (c j - lam) * (x j - y j)
        = (c j * x j - c j * y j) - lam * (x j - y j) := fun j => by ring
    rw [sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxD, hyD]
    unfold dispatchCost
    ring
  rw [hexp] at hsum
  linarith

/-- **Optimal dispatch is pairwise merit-order (necessity, unconstrained regime).**
If a cheaper operator has spare capacity while a dearer operator produces, the
exchange strictly improves cost, contradicting optimality. Shared-input constraints
are dropped here; with them binding the exchange may be infeasible, which is exactly
the shared-input qualification. -/
theorem pairwise_merit_of_optimal {x : J → ℝ}
    (hxb : ∀ j, 0 ≤ x j ∧ x j ≤ cap j) (hxD : ∑ j, x j = D)
    (hopt : ∀ y, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) → ∑ j, y j = D →
      dispatchCost c x ≤ dispatchCost c y) :
    PairwiseMerit c cap x := by
  intro i j hc hj
  by_contra hi
  have hlt : x i < cap i := lt_of_le_of_ne (hxb i).2 hi
  have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hc
  set ε := min (cap i - x i) (x j) with hεdef
  have hε : 0 < ε := lt_min (by linarith) hj
  obtain ⟨hb, hsum, hcost, -⟩ := exchange_improves (ι := J) (a := fun _ _ => 0)
    hij hc.le hxb
    (by have h1 := min_le_left (cap i - x i) (x j); linarith)
    (min_le_right _ _) hε
  have hle := hopt _ hb (by rw [hsum]; exact hxD)
  rw [hcost] at hle
  have : 0 < (c j - c i) * ε := mul_pos (by linarith) hε
  linarith

/-- **Optimal dispatch is merit-order at some threshold.** The threshold is the
dearest cost among dispatched operators; if nothing is dispatched it is the cheapest
cost, and the threshold conditions hold vacuously on the dispatched side. -/
theorem merit_order_of_optimal {x : J → ℝ}
    (hxb : ∀ j, 0 ≤ x j ∧ x j ≤ cap j) (hxD : ∑ j, x j = D)
    (hopt : ∀ y, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) → ∑ j, y j = D →
      dispatchCost c x ≤ dispatchCost c y) :
    ∃ lam, MeritOrder c cap x lam := by
  have hpair := pairwise_merit_of_optimal hxb hxD hopt
  by_cases hdisp : ∃ j, 0 < x j
  · obtain ⟨j₀, hj₀⟩ := hdisp
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun j => 0 < x j) c ⟨j₀, by simp [hj₀]⟩
    refine ⟨c m, fun j => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · have hmpos : 0 < x m := (Finset.mem_filter.mp hm).2
      exact hpair j m hc hmpos
    · by_contra hxj
      have hpos : 0 < x j := lt_of_le_of_ne (hxb j).1 (Ne.symm hxj)
      have hle := hmax j (by simp [hpos])
      linarith
  · push Not at hdisp
    have hx0 : ∀ j, x j = 0 := fun j => le_antisymm (hdisp j) (hxb j).1
    by_cases hJ : Nonempty J
    · obtain ⟨j₀⟩ := hJ
      obtain ⟨m, -, hmin⟩ := Finset.exists_min_image Finset.univ c ⟨j₀, mem_univ j₀⟩
      refine ⟨c m, fun j => ⟨fun hc => ?_, fun _ => hx0 j⟩⟩
      have hle := hmin j (mem_univ j)
      linarith
    · refine ⟨0, fun j => absurd ⟨j⟩ hJ⟩

omit [DecidableEq J] in
/-- **Distinct costs pin the dispatch.** Two pairwise merit-order dispatches meeting
the same demand agree everywhere when all unit costs differ: an operator producing
less in one dispatch than the other would force an equal-cost pair. This is the exact
sense in which heterogeneity resolves Stage 1137's `split_free`. -/
theorem dispatch_unique_of_distinct_costs {x y : J → ℝ}
    (hdist : ∀ i j, i ≠ j → c i ≠ c j)
    (hxb : ∀ j, 0 ≤ x j ∧ x j ≤ cap j) (hxD : ∑ j, x j = D)
    (hyb : ∀ j, 0 ≤ y j ∧ y j ≤ cap j) (hyD : ∑ j, y j = D)
    (hx : PairwiseMerit c cap x) (hy : PairwiseMerit c cap y) :
    x = y := by
  funext i
  by_contra hne
  wlog hlt : x i < y i generalizing x y i with H
  · exact H hyb hyD hxb hxD hy hx i (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hex : ∃ j, y j < x j := by
    by_contra h
    push Not at h
    have hsum : ∑ j, x j < ∑ j, y j :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hlt⟩
    rw [hxD, hyD] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨j, hj⟩ := hex
  have hij : i ≠ j := fun h => by subst h; linarith
  have hxi : x i < cap i := lt_of_lt_of_le hlt (hyb i).2
  have hyj : y j < cap j := lt_of_lt_of_le hj (hxb j).2
  have h1 : c j ≤ c i := by
    by_contra h
    push Not at h
    have := hx i j h (by linarith [(hyb j).1])
    linarith
  have h2 : c i ≤ c j := by
    by_contra h
    push Not at h
    have := hy j i h (by linarith [(hxb i).1])
    linarith
  exact hdist i j hij (le_antisymm h2 h1)

omit [Fintype J] [DecidableEq J] in
/-- **At most one partial operator under distinct costs.** Two operators strictly
between zero and capacity in a pairwise merit-order dispatch have equal cost. -/
theorem partial_unique {x : J → ℝ} (hx : PairwiseMerit c cap x)
    {i j : J} (hi : 0 < x i ∧ x i < cap i) (hj : 0 < x j ∧ x j < cap j) :
    c i = c j := by
  rcases lt_trichotomy (c i) (c j) with h | h | h
  · have := hx i j h hj.1; linarith
  · exact h
  · have := hx j i h hi.1; linarith

omit [Fintype ι] [DecidableEq J] in
/-- **Aggregate identities.** A feasible merit-order dispatch meets demand, respects
shared inputs with non-negative slack, and its cost is threshold revenue minus
infra-marginal rents. With common requirements, input use is requirement times
demand — Stage 1137's `inputs_clear` with derived rather than supplied shares. -/
theorem aggregate_identities {x : J → ℝ} {lam : ℝ}
    (hfeas : FeasibleDispatch cap a X D x) (_hx : MeritOrder c cap x lam) :
    ∑ j, x j = D ∧ (∀ k, 0 ≤ X k - ∑ j, a j k * x j) ∧
    dispatchCost c x = lam * D - ∑ j, (lam - c j) * x j ∧
    (∀ a₀ : ι → ℝ, (∀ j k, a j k = a₀ k) →
      ∀ k, ∑ j, a j k * x j = a₀ k * D) := by
  obtain ⟨-, hxD, hX⟩ := hfeas
  refine ⟨hxD, fun k => by linarith [hX k], ?_, fun a₀ ha k => ?_⟩
  · have h1 : ∀ j, c j * x j = lam * x j - (lam - c j) * x j := fun j => by ring
    unfold dispatchCost
    rw [sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum, hxD]
  · calc ∑ j, a j k * x j = ∑ j, a₀ k * x j :=
        sum_congr rfl fun j _ => by rw [ha j k]
      _ = a₀ k * D := by rw [← Finset.mul_sum, hxD]

omit [Fintype ι] [DecidableEq J] in
/-- **Price is marginal cost; rents are infra-marginal.** At price `lam > 0` and
spending `M` with demand `D = M / lam` (Stage 1133's demand shape; its `long_run_iff`
needs a single cost and does not apply here), revenue is spending, marginal
operators earn zero, dispatched infra-marginal operators earn positive rent, no
operator is dispatched at a loss, and aggregate rent is spending minus dispatch
cost. Stage 1137's `zero_profits` is the equality case where every dispatched
operator is marginal. -/
theorem marginal_price_clearing {x : J → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hD : D = M / lam)
    (hfeas : FeasibleDispatch cap a X D x) (hx : MeritOrder c cap x lam) :
    lam * D = M ∧
    (∀ j, c j = lam → (lam - c j) * x j = 0) ∧
    (∀ j, c j < lam → 0 < cap j → 0 < (lam - c j) * x j) ∧
    (∀ j, lam < c j → x j = 0) ∧
    ∑ j, (lam - c j) * x j = M - dispatchCost c x ∧
    0 ≤ ∑ j, (lam - c j) * x j := by
  have hcost := (aggregate_identities hfeas hx).2.2.1
  obtain ⟨hxb, hxD, -⟩ := hfeas
  have hrev : lam * D = M := by rw [hD]; field_simp
  refine ⟨hrev, fun j hj => by rw [hj]; ring, fun j hj hcap => ?_,
    fun j hj => (hx j).2 hj, by linarith, ?_⟩
  · have hxi : x j = cap j := (hx j).1 hj
    rw [hxi]
    exact mul_pos (by linarith) hcap
  · have hterm : ∀ j, 0 ≤ (lam - c j) * x j := by
      intro j
      rcases le_or_gt (c j) lam with h | h
      · exact mul_nonneg (by linarith) (hxb j).1
      · rw [(hx j).2 h]; ring_nf; exact le_rfl
    exact Finset.sum_nonneg fun j _ => hterm j

omit [DecidableEq J] in
/-- **Shadow prices suffice (shared-input regime).** Merit order in effective cost
`c j + ∑ k, μ k * a j k`, with non-negative multipliers and complementary slackness
(the shape of Stage 1135 `slack_free`), is cost-minimal among all feasible
dispatches. Weak duality proved directly; existence of `μ` for an optimal dispatch
is LP strong duality and is not claimed. -/
theorem shadow_price_sufficient {x : J → ℝ} {μ : ι → ℝ} {lam : ℝ}
    (hμ : ∀ k, 0 ≤ μ k)
    (hfeas : FeasibleDispatch cap a X D x)
    (hcs : ∀ k, μ k * (X k - ∑ j, a j k * x j) = 0)
    (hx : MeritOrder (fun j => c j + ∑ k, μ k * a j k) cap x lam) :
    ∀ y, FeasibleDispatch cap a X D y → dispatchCost c x ≤ dispatchCost c y := by
  intro y hy
  obtain ⟨hxb, hxD, hXx⟩ := hfeas
  obtain ⟨hyb, hyD, hXy⟩ := hy
  have heff := merit_order_optimal (c := fun j => c j + ∑ k, μ k * a j k)
    hx hxb hxD hyb hyD
  have hexpand : ∀ z : J → ℝ, dispatchCost (fun j => c j + ∑ k, μ k * a j k) z
      = dispatchCost c z + ∑ k, μ k * (∑ j, a j k * z j) := by
    intro z
    unfold dispatchCost
    simp only [add_mul, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hexpand x, hexpand y] at heff
  have hμx : ∑ k, μ k * (∑ j, a j k * x j) = ∑ k, μ k * X k := by
    refine sum_congr rfl fun k _ => ?_
    have := hcs k
    have h := mul_sub (μ k) (X k) (∑ j, a j k * x j)
    linarith [this]
  have hμy : ∑ k, μ k * (∑ j, a j k * y j) ≤ ∑ k, μ k * X k :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hXy k) (hμ k)
  linarith

/-- **NEGATIVE: merit order by unit cost can be infeasible.** Two operators, one
shared grid input: operator `0` is cheaper (`c = 1`) but grid-hungry (requirement
`2`), operator `1` dearer (`c = 2`) but grid-light (requirement `1`). Demand `10`,
grid capacity `15`. Cheapest-first dispatch `(10, 0)` uses `20` of grid and is
infeasible; dispatch `(5, 5)` is feasible at cost `15`, strictly above the
unconstrained merit-order cost `10`. Any rule looking only at `c j` and `cap j` can
be infeasible; effective cost is the correct ordering when inputs bind. -/
theorem merit_order_can_be_infeasible :
    let c' : Fin 2 → ℝ := ![1, 2]
    let cap' : Fin 2 → ℝ := ![10, 10]
    let a' : Fin 2 → Fin 1 → ℝ := ![![2], ![1]]
    let X' : Fin 1 → ℝ := ![15]
    MeritOrder c' cap' ![10, 0] 1 ∧
    ¬ FeasibleDispatch cap' a' X' 10 ![10, 0] ∧
    FeasibleDispatch cap' a' X' 10 ![5, 5] ∧
    dispatchCost c' ![10, 0] = 10 ∧ dispatchCost c' ![5, 5] = 15 := by
  refine ⟨?_, ?_, ?_, by norm_num [dispatchCost, Fin.sum_univ_two], ?_⟩
  · intro j
    fin_cases j <;> simp
  · intro h
    have := h.2.2 0
    norm_num [Fin.sum_univ_two] at this
  · refine ⟨fun j => by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two],
      fun k => by fin_cases k; norm_num [Fin.sum_univ_two]⟩
  · norm_num [dispatchCost, Fin.sum_univ_two]

omit [Fintype ι] in
/-- **NEGATIVE: ties are not pinned.** Two operators at the same marginal cost with
room to swap `ε` between them give distinct feasible dispatches of identical cost
(and identical input use when requirements agree), both optimal by merit-order
sufficiency. Shares are not determined by cost minimisation. -/
theorem ties_not_pinned {x : J → ℝ} {i j : J} {ε lam : ℝ}
    (hij : i ≠ j) (hcost : c i = c j) (ha : a i = a j)
    (hfeas : FeasibleDispatch cap a X D x) (hx : MeritOrder c cap x lam)
    (hi : x i + ε ≤ cap i) (hj : ε ≤ x j) (hε : 0 < ε) :
    let x' := Function.update (Function.update x i (x i + ε)) j (x j - ε)
    x' ≠ x ∧ FeasibleDispatch cap a X D x' ∧
    dispatchCost c x' = dispatchCost c x ∧
    ∀ y, (∀ l, 0 ≤ y l ∧ y l ≤ cap l) → ∑ l, y l = D →
      dispatchCost c x' ≤ dispatchCost c y := by
  intro x'
  obtain ⟨hxb, hxD, hX⟩ := hfeas
  obtain ⟨hb, hsum, hcost', hinput⟩ :=
    exchange_improves (c := c) (a := a) hij hcost.le hxb hi hj hε
  have hcost'' : dispatchCost c x' = dispatchCost c x := by
    rw [hcost', hcost]; ring
  refine ⟨?_, ⟨hb, by rw [hsum]; exact hxD, fun k => ?_⟩, hcost'', fun y hyb hyD => ?_⟩
  · intro h
    have hi' : x' i = x i + ε := by simp [x', Function.update_of_ne hij]
    rw [h] at hi'
    linarith
  · rw [hinput k]
    have hai : a i k = a j k := by rw [ha]
    rw [hai]
    simp [hX k]
  · rw [hcost'']
    exact merit_order_optimal hx hxb hxD hyb hyD

omit [DecidableEq J] in
/-- **Identical costs recover Stage 1137.** With one unit cost for all operators,
every feasible dispatch is optimal, cost is cost times demand, aggregate rent at
price equal to cost is zero, and the split is free — Stage 1137's `zero_profits` and
`split_free` as the all-tied special case. Heterogeneity pins the split exactly
where costs differ and nowhere else. -/
theorem identical_costs_recover_1137 {x y : J → ℝ} {c₀ : ℝ}
    (hc : ∀ j, c j = c₀)
    (_hxb : ∀ j, 0 ≤ x j ∧ x j ≤ cap j) (hxD : ∑ j, x j = D)
    (_hyb : ∀ j, 0 ≤ y j ∧ y j ≤ cap j) (hyD : ∑ j, y j = D) :
    dispatchCost c x = c₀ * D ∧ dispatchCost c x = dispatchCost c y ∧
    ∑ j, (c₀ - c j) * x j = 0 := by
  have hcost : ∀ z : J → ℝ, ∑ j, z j = D → dispatchCost c z = c₀ * D := by
    intro z hz
    unfold dispatchCost
    rw [← hz, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [hc j]
  refine ⟨hcost x hxD, by rw [hcost x hxD, hcost y hyD], ?_⟩
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hc j]; ring

omit [Fintype ι] [DecidableEq J] in
/-- **Infeasibility above capacity.** Demand above total capacity admits no feasible
dispatch, and neither does demand whose minimum shared-input requirement exceeds
that input's capacity. This stage characterises dispatch when demand can be met and
proves it cannot be met here; who goes short is rationing (1159). -/
theorem infeasible_above_capacity :
    (∑ j, cap j < D → ∀ x, ¬ FeasibleDispatch cap a X D x) ∧
    (∀ k m, (∀ j, m ≤ a j k) → 0 ≤ D → X k < m * D →
      ∀ x, ¬ FeasibleDispatch cap a X D x) := by
  constructor
  · intro hcap x hfeas
    obtain ⟨hxb, hxD, -⟩ := hfeas
    have hsum : ∑ j, x j ≤ ∑ j, cap j :=
      Finset.sum_le_sum fun j _ => (hxb j).2
    linarith
  · intro k m hm hD hX x hfeas
    obtain ⟨hxb, hxD, hXx⟩ := hfeas
    have hge : m * D ≤ ∑ j, a j k * x j := by
      rw [← hxD, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hm j) (hxb j).1
    have := hXx k
    linarith

omit [DecidableEq J] in
/-- **Binding to Stage 1153.** At dated capacities `cap j t` and unit costs
`unitCostOp q a j`, dispatch cost is exactly the input bill at common prices `q`
(Stage 1153 `aggregate_cost`): who produces matters for input use, and the bill
accounts for all of it. -/
theorem dispatch_cost_is_input_bill {q : ι → ℝ} {x : J → ℝ} :
    dispatchCost (fun j => HeterogeneousComputeOperators.unitCostOp q a j) x
      = ∑ k, q k * (∑ j, a j k * x j) :=
  HeterogeneousComputeOperators.aggregate_cost

end CostBasedComputeDispatch

#print axioms CostBasedComputeDispatch.exchange_improves
#print axioms CostBasedComputeDispatch.merit_order_optimal
#print axioms CostBasedComputeDispatch.pairwise_merit_of_optimal
#print axioms CostBasedComputeDispatch.merit_order_of_optimal
#print axioms CostBasedComputeDispatch.dispatch_unique_of_distinct_costs
#print axioms CostBasedComputeDispatch.partial_unique
#print axioms CostBasedComputeDispatch.aggregate_identities
#print axioms CostBasedComputeDispatch.marginal_price_clearing
#print axioms CostBasedComputeDispatch.shadow_price_sufficient
#print axioms CostBasedComputeDispatch.merit_order_can_be_infeasible
#print axioms CostBasedComputeDispatch.ties_not_pinned
#print axioms CostBasedComputeDispatch.identical_costs_recover_1137
#print axioms CostBasedComputeDispatch.infeasible_above_capacity
#print axioms CostBasedComputeDispatch.dispatch_cost_is_input_bill
