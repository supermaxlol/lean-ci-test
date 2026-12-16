/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeWorkloadScheduling
import CostBasedComputeDispatch
import ComputeDemandClearing

/-!
# Compute capacity rationing (Stage 1159)

Stage 1155 proved that when physical demand exceeds total capacity someone
waits at any price (`price_cannot_create_capacity`), and Stage 1152 queues
the excess in aggregate. Neither says whose work waits. This stage allocates
a given capacity `C` — available capacity in Stage 1151's sense, total
operator capacity `∑ j, cap j` in Stage 1155's — among priority classes of
demand, class `0` highest. Classes are indexed by `ℕ` with `n` classes
present, so cumulative demand through a class is a `Finset.range` sum.

The priority clause is stated in its service form: a class receives service
only if every higher class is fully served. (The dual form — a short class
implies higher classes full — does not pin the allocation: it permits a
lower class to be served in full while a higher class is short, provided
capacity is exhausted. The service form excludes exactly that.)

**Supplied:** the priority order and class demands or arrivals (who is
critical is a governance and contract input, not derived here), the capacity
path (Stages 1147/1151/1155), operator dispatch behind capacity (Stage
1154), and demand reports in the incentive boundary. **Derived:** the
priority allocation and its water-filling characterisation, shortfall
conservation and concentration, the protection bound, dispatch consistency,
the dated class backlog recovering Stage 1152 in aggregate, starvation, and
the misreport boundary.

* `priority_alloc_exists`, `priority_alloc_unique`: the water-filling
  allocation `y i = min (d i) (max (C - ∑ k < i, d k) 0)` is a priority
  allocation, and every priority allocation equals it. At most one class is
  partial (`at_most_one_partial`).
* `shortfall_conservation`: under any work-conserving allocation total
  shortfall is `max (∑ i, d i - C) 0`. The rule distributes the shortfall;
  it cannot reduce it. Under priority the shortfall is concentrated: every
  class below a short class is served zero and bears its full demand.
* `priority_protection`: if cumulative demand through class `i` fits
  capacity, class `i` is fully served whatever lower classes demand;
  cumulative shortfall through `i` is at least cumulative demand through
  `i` minus `C`. Protection is exactly as strong as cumulative capacity
  allows.
* `dispatch_consistency`: served demand equals dispatched supply at the
  same total (Stage 1154), and demand above total operator capacity admits
  no feasible dispatch at all (Stage 1154 `infeasible_above_capacity`,
  Stage 1155 `price_cannot_create_capacity`). Rationing changes who is
  served, not how much is dispatched or what dispatch costs at a given
  total.
* `dated_backlog_by_class`: per-date priority allocation against work
  present, summed over classes, is a Stage 1152 work-conserving schedule;
  Stage 1152 is the one-class aggregate of this stage.
* `priority_starvation` (NEGATIVE): if higher-class work present alone
  meets capacity every date, a lower class is served zero every date and
  its backlog grows by its full arrivals — even when total arrivals never
  exceed capacity. Priority protection for the top is starvation risk for
  the bottom; the rule has no fairness floor. This is strictly stronger
  than Stage 1152 `persistent_overload_diverges`, where the aggregate
  itself overloads.
* `proportional_misreport` (NEGATIVE): under proportional rationing with
  capacity binding, overstating demand strictly increases a class's
  allocation. Under priority rationing a class can never receive more than
  the residual capacity after higher classes, and receives zero however
  much it reports once higher cumulative demand exhausts capacity
  (`priority_residual_bound`). Neither rule elicits true demand in
  general; demand verification is an evidence question (Wave 8).
* `price_vs_quantity_rationing`: the same shortfall, three responses —
  price (Stage 1133 `short_run_full`, quantity `C` at price `M / C`),
  queue (Stage 1152, shortfall delayed), priority (here, shortfall
  concentrated on low classes). Total served is `C` in each when demand
  exceeds capacity.

**Built on.** Stage 1155 (`price_cannot_create_capacity`), Stage 1152
(`Schedule`, `WorkConserving`, `backlog_accounting`), Stage 1154
(`FeasibleDispatch`, `infeasible_above_capacity`), Stage 1133
(`ShortRunEq`, `short_run_full`). Capacity `C` is bottleneck available
capacity (Stages 1135/1151); adding non-bottleneck capacity does not
reduce shortfall, and bottleneck idle capacity is not rationable.

**Status: PARTIAL.** Allocation theory is exact for the stated rule, but
priority order, class demands and capacity are supplied, and incentive
analysis covers reported demand only.

**Not claimed.** Optimal priority assignment or welfare ranking of rules
(Stage 1166), quality differentiation behind classes (Stage 1162),
multi-workload production technology (Stage 1161 — classes here are demand
categories, not production processes), contract or payment consequences of
shortfall (Wave 8; Stage 1142 recognition of served work is the boundary),
stochastic arrivals, fairness floors or aging rules that would prevent
starvation. Any number about a real economy.
-/

namespace ComputeCapacityRationing

open scoped BigOperators
open Finset

variable {n : ℕ} {d y : ℕ → ℝ} {C : ℝ}

/-- Cumulative demand of classes strictly above class `i`. -/
def cumDemand (d : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, d k

/-- The water-filling allocation: class `i` receives the increase in
cumulative demand through `i`, capped at capacity. Equal to
`min (d i) (max (C - cumDemand d i) 0)` when `0 ≤ d i`
(`waterfill_eq`). -/
def waterfill (d : ℕ → ℝ) (C : ℝ) (i : ℕ) : ℝ :=
  min (cumDemand d (i + 1)) C - min (cumDemand d i) C

/-- Priority allocation of capacity `C` among the first `n` classes:
each class served at most its demand, total at most capacity, a class
receives service only if every higher class is fully served, and capacity
is not left idle while any class is short. -/
def PriorityAlloc (n : ℕ) (d : ℕ → ℝ) (C : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ d i) ∧
  ∑ i ∈ Finset.range n, y i ≤ C ∧
  (∀ i k, k < i → 0 < y i → y k = d k) ∧
  (∑ i ∈ Finset.range n, y i < C → ∀ i, i < n → y i = d i)

/-- Shortfall of a class under an allocation. -/
def shortfall (d y : ℕ → ℝ) (i : ℕ) : ℝ := d i - y i

/-- Proportional allocation: every class receives the same fraction of
its demand, the fraction capped at one. -/
noncomputable def propAlloc (n : ℕ) (d : ℕ → ℝ) (C : ℝ) (i : ℕ) : ℝ :=
  d i * min 1 (C / ∑ k ∈ Finset.range n, d k)

theorem cumDemand_succ (d : ℕ → ℝ) (i : ℕ) :
    cumDemand d (i + 1) = cumDemand d i + d i :=
  Finset.sum_range_succ d i

theorem cumDemand_mono {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {i j : ℕ}
    (h : i ≤ j) : cumDemand d i ≤ cumDemand d j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    fun k _ _ => hd k

/-- The water-filling formula in residual-capacity form. -/
theorem waterfill_eq {d : ℕ → ℝ} {C : ℝ} {i : ℕ} (hd : 0 ≤ d i) :
    waterfill d C i = min (d i) (max (C - cumDemand d i) 0) := by
  unfold waterfill
  rw [cumDemand_succ]
  rcases le_total (cumDemand d i) C with h1 | h1
  · rw [min_eq_left h1, max_eq_left (by linarith)]
    rcases le_total (cumDemand d i + d i) C with h2 | h2
    · rw [min_eq_left h2, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h2, min_eq_right (by linarith)]
  · rw [min_eq_right h1, max_eq_right (by linarith),
      min_eq_right (by linarith),
      min_eq_right hd]
    ring

/-- Total water-filling service telescopes to capped cumulative demand. -/
theorem sum_waterfill (d : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, waterfill d C i =
      min (cumDemand d n) C - min (cumDemand d 0) C := by
  induction n with
  | zero => simp [cumDemand]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold waterfill
    abel

/-- **Existence by formula.** The water-filling allocation is a priority
allocation. Explicit witness, no compactness. -/
theorem priority_alloc_exists (hd : ∀ i, 0 ≤ d i) (hC : 0 ≤ C) :
    PriorityAlloc n d C (waterfill d C) := by
  have hsum : ∑ i ∈ Finset.range n, waterfill d C i = min (cumDemand d n) C := by
    rw [sum_waterfill]
    simp [cumDemand, min_eq_left hC]
  refine ⟨fun i => ?_, by rw [hsum]; exact min_le_right _ _, fun i k hki hi => ?_,
    fun hlt i hi => ?_⟩
  · rw [waterfill_eq (hd i)]
    constructor
    · exact le_min (hd i) (le_max_right _ _)
    · exact min_le_left _ _
  · -- positive service at `i` means cumulative demand above `i` fits `C`,
    -- hence cumulative demand through any higher class fits `C`
    have hci : cumDemand d i < C := by
      by_contra h
      push Not at h
      rw [waterfill_eq (hd i), max_eq_right (by linarith),
        min_eq_right (hd i)] at hi
      exact lt_irrefl 0 hi
    have hk1 : cumDemand d (k + 1) ≤ cumDemand d i :=
      cumDemand_mono hd hki
    have hsucc := cumDemand_succ d k
    rw [waterfill_eq (hd k), max_eq_left (by
      have hle := cumDemand_mono hd (Nat.le_of_lt hki)
      linarith),
      min_eq_left (by linarith : d k ≤ C - cumDemand d k)]
  · have hcn : cumDemand d n < C := by
      rw [hsum] at hlt
      by_contra h
      push Not at h
      rw [min_eq_right h] at hlt
      exact lt_irrefl C hlt
    have hi1 : cumDemand d (i + 1) ≤ cumDemand d n :=
      cumDemand_mono hd hi
    rw [waterfill_eq (hd i), max_eq_left (by
      have hle := cumDemand_mono hd (Nat.le_of_lt hi)
      linarith),
      min_eq_left (by
        rw [cumDemand_succ] at hi1
        linarith : d i ≤ C - cumDemand d i)]

/-- **Uniqueness and characterisation.** Every priority allocation is the
water-filling allocation, pointwise on the classes present. -/
theorem priority_alloc_unique (hd : ∀ i, 0 ≤ d i)
    (hy : PriorityAlloc n d C y) {i : ℕ} (hi : i < n) :
    y i = min (d i) (max (C - cumDemand d i) 0) := by
  obtain ⟨hb, htot, hprio, hwork⟩ := hy
  by_cases hshort : ∃ k, k < i ∧ y k < d k
  · -- a short higher class: every lower class is served zero, and
    -- cumulative demand above `i` already exceeds capacity
    obtain ⟨k, hki, hk⟩ := hshort
    have hyi : y i = 0 := by
      by_contra hne
      have hpos : 0 < y i := lt_of_le_of_ne (hb i).1 (Ne.symm hne)
      rw [hprio i k hki hpos] at hk
      exact lt_irrefl _ hk
    have htotC : ∑ j ∈ Finset.range n, y j = C := by
      rcases eq_or_lt_of_le htot with h | h
      · exact h
      · have := hwork h k (lt_trans hki hi)
        rw [this] at hk
        exact absurd hk (lt_irrefl _)
    have hgt : C < cumDemand d i := by
      have h1 : ∑ j ∈ Finset.range n, y j ≤
          ∑ j ∈ Finset.range i, d j - (d k - y k) := by
        have hsplit : ∑ j ∈ Finset.range n, y j =
            ∑ j ∈ Finset.range i, y j := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_of_lt hi))
          intro j _ hji
          simp only [Finset.mem_range, not_lt] at hji
          by_contra hne
          have hpos : 0 < y j := lt_of_le_of_ne (hb j).1 (Ne.symm hne)
          rw [hprio j k (lt_of_lt_of_le hki hji) hpos] at hk
          exact lt_irrefl _ hk
        rw [hsplit]
        -- the subtracted term is the single shortfall at `k`
        have h3 : ∑ j ∈ Finset.range i, (if j = k then d k - y k else 0) =
            d k - y k := by
          rw [Finset.sum_ite_eq' (Finset.range i) k (fun _ => d k - y k)]
          simp [Finset.mem_range.mpr hki]
        have h2 : ∑ j ∈ Finset.range i, y j ≤
            ∑ j ∈ Finset.range i, d j - (d k - y k) := by
          rw [← h3, ← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum
          intro j _
          by_cases hjk : j = k
          · subst hjk
            simp
          · simp only [ite_eq_right hjk, sub_zero]
            exact (hb j).2
        exact h2
      unfold cumDemand
      linarith
    rw [hyi, max_eq_right (by linarith),
      min_eq_right (hd i)]
  · -- every higher class full: service at `i` is exactly residual capacity
    push Not at hshort
    have hfull : ∀ k, k < i → y k = d k := fun k hk =>
      le_antisymm (hb k).2 (hshort k hk)
    have hcum : ∑ j ∈ Finset.range i, y j = cumDemand d i :=
      Finset.sum_congr rfl fun j hj =>
        hfull j (Finset.mem_range.mp hj)
    have hle : cumDemand d i + y i ≤ C := by
      have h1 : ∑ j ∈ Finset.range (i + 1), y j ≤
          ∑ j ∈ Finset.range n, y j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hi) fun j _ _ => (hb j).1
      rw [Finset.sum_range_succ, hcum] at h1
      linarith
    have hge : min (d i) (max (C - cumDemand d i) 0) ≤ y i := by
      by_contra hlt
      push Not at hlt
      have hdi : y i < d i := lt_of_lt_of_le hlt (min_le_left _ _)
      have hres : y i < C - cumDemand d i := by
        have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
        rcases le_total 0 (C - cumDemand d i) with h3 | h3
        · rwa [max_eq_left h3] at h2
        · rw [max_eq_right h3] at h2
          linarith [(hb i).1]
      have htotC : ∑ j ∈ Finset.range n, y j = C := by
        rcases eq_or_lt_of_le htot with h | h
        · exact h
        · have := hwork h i hi
          rw [this] at hdi
          exact absurd hdi (lt_irrefl _)
      have hsplit : ∑ j ∈ Finset.range n, y j =
          ∑ j ∈ Finset.range (i + 1), y j := by
        apply Eq.symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr hi)
        intro j _ hji
        simp only [Finset.mem_range, not_lt] at hji
        by_contra hne
        have hpos : 0 < y j := lt_of_le_of_ne (hb j).1 (Ne.symm hne)
        have hij : i < j := by omega
        rw [hprio j i hij hpos] at hdi
        exact lt_irrefl _ hdi
      rw [hsplit, Finset.sum_range_succ, hcum] at htotC
      linarith
    apply le_antisymm _ hge
    apply le_min (hb i).2
    rw [max_eq_left (by linarith [(hb i).1])]
    linarith [(hb i).1]

/-- At most one class is partially served: a partial class blocks every
lower class, and is itself fully served if any lower class receives
service. -/
theorem at_most_one_partial (hy : PriorityAlloc n d C y)
    {i j : ℕ} (hij : i < j) (hi : 0 < y i ∧ y i < d i) :
    ¬ (0 < y j ∧ y j < d j) := by
  intro hj
  have := hy.2.2.1 j i hij hj.1
  rw [this] at hi
  exact lt_irrefl _ hi.2

/-- **Shortfall conservation.** Under any work-conserving allocation the
total shortfall is demand minus capacity, floored at zero: the rule
distributes the shortfall, it cannot reduce it. Under priority the
shortfall is concentrated — every class below a short class bears its
full demand as shortfall. This is Stage 1155
`price_cannot_create_capacity` in allocation form. -/
theorem shortfall_conservation (_hd : ∀ i, 0 ≤ d i)
    (hb : ∀ i, 0 ≤ y i ∧ y i ≤ d i)
    (htot : ∑ i ∈ Finset.range n, y i ≤ C)
    (hwork : ∑ i ∈ Finset.range n, y i < C → ∀ i, i < n → y i = d i) :
    ∑ i ∈ Finset.range n, shortfall d y i =
      max (cumDemand d n - C) 0 ∧
    (PriorityAlloc n d C y → ∀ i j, i < j → y i < d i →
      shortfall d y j = d j) := by
  have hsum : ∑ i ∈ Finset.range n, shortfall d y i =
      cumDemand d n - ∑ i ∈ Finset.range n, y i := by
    unfold shortfall cumDemand
    rw [Finset.sum_sub_distrib]
  constructor
  · rcases eq_or_lt_of_le htot with h | h
    · have hle : C ≤ cumDemand d n := by
        rw [← h]
        exact Finset.sum_le_sum fun i _ => (hb i).2
      rw [hsum, ← h, max_eq_left (by linarith)]
    · have hfull : ∑ i ∈ Finset.range n, y i = cumDemand d n :=
        Finset.sum_congr rfl fun i hi => hwork h i (Finset.mem_range.mp hi)
      rw [hsum, hfull, max_eq_right (by linarith)]
      ring
  · intro hy i j hij hshort
    have hyj : y j = 0 := by
      by_contra hne
      have hpos : 0 < y j := lt_of_le_of_ne (hb j).1 (Ne.symm hne)
      rw [hy.2.2.1 j i hij hpos] at hshort
      exact lt_irrefl _ hshort
    unfold shortfall
    rw [hyj, sub_zero]

/-- **Priority protection.** If cumulative demand through class `i` fits
capacity, class `i` is fully served regardless of lower-class demand:
lower classes cannot crowd out higher classes. Conversely, cumulative
shortfall through `i` is at least cumulative demand through `i` minus
capacity — protection is exactly as strong as cumulative capacity
allows, no stronger. -/
theorem priority_protection (hd : ∀ i, 0 ≤ d i)
    (hy : PriorityAlloc n d C y) {i : ℕ} (hi : i < n) :
    (cumDemand d (i + 1) ≤ C → y i = d i) ∧
    cumDemand d (i + 1) - C ≤
      ∑ k ∈ Finset.range (i + 1), shortfall d y k := by
  constructor
  · intro hfit
    rw [cumDemand_succ] at hfit
    rw [priority_alloc_unique hd hy hi,
      min_eq_left (le_trans (by linarith : d i ≤ C - cumDemand d i)
        (le_max_left _ _))]
  · have h1 : ∑ k ∈ Finset.range (i + 1), y k ≤ C := by
      have h2 : ∑ k ∈ Finset.range (i + 1), y k ≤
          ∑ k ∈ Finset.range n, y k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hi) fun k _ _ => (hy.1 k).1
      linarith [hy.2.1]
    have hsum : ∑ k ∈ Finset.range (i + 1), shortfall d y k =
        cumDemand d (i + 1) - ∑ k ∈ Finset.range (i + 1), y k := by
      unfold shortfall cumDemand
      rw [Finset.sum_sub_distrib]
    rw [hsum]
    linarith

/-- **Dispatch consistency.** Rationing over demand classes and dispatch
over operators (Stage 1154) are the two sides of the same capacity:
served demand equals dispatched supply, input requirements are Stage
1154's, unserved demand is exactly the conserved shortfall, and demand
above total operator capacity admits no feasible dispatch at any price
(Stage 1155 `price_cannot_create_capacity`). Rationing changes who is
served, not how much is dispatched. -/
theorem dispatch_consistency {J ι : Type*} [Fintype J] [Fintype ι]
    {cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {x : J → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hy : PriorityAlloc n d C y)
    (hcap : ∑ j, cap j = C)
    (hfeas : CostBasedComputeDispatch.FeasibleDispatch cap a X
      (∑ i ∈ Finset.range n, y i) x) :
    ∑ j, x j = ∑ i ∈ Finset.range n, y i ∧
    (∀ k, ∑ j, a j k * x j ≤ X k) ∧
    ∑ i ∈ Finset.range n, shortfall d y i =
      max (cumDemand d n - C) 0 ∧
    (C < cumDemand d n → ∀ z,
      ¬ CostBasedComputeDispatch.FeasibleDispatch cap a X
        (cumDemand d n) z) := by
  obtain ⟨-, hxD, hX⟩ := hfeas
  refine ⟨hxD, hX, ?_, fun hgt z => ?_⟩
  · exact (shortfall_conservation hd hy.1 hy.2.1 hy.2.2.2).1
  · exact CostBasedComputeDispatch.infeasible_above_capacity.1
      (by rw [hcap]; exact hgt) z

/-- **Dated backlog by class.** Per-date priority allocation of capacity
against work present (backlog plus arrivals), summed over classes, is a
Stage 1152 work-conserving schedule: aggregate served is the minimum of
aggregate work present and capacity, and aggregate backlog accounting
holds. Stage 1152 is the one-class aggregate of this stage. -/
theorem dated_backlog_by_class {W B S : ℕ → ℕ → ℝ} {C : ℕ → ℝ}
    (hW : ∀ i t, 0 ≤ W i t) (hC : ∀ t, 0 ≤ C t)
    (hB0 : ∀ i, 0 ≤ B i 0)
    (halloc : ∀ t, PriorityAlloc n (fun i => B i t + W i t) (C t)
      (fun i => S i t))
    (hupd : ∀ i t, B i (t + 1) = B i t + W i t - S i t) :
    ComputeWorkloadScheduling.WorkConserving
        (fun t => ∑ i ∈ Finset.range n, W i t) C
        (fun t => ∑ i ∈ Finset.range n, S i t)
        (fun t => ∑ i ∈ Finset.range n, B i t) ∧
      ∀ t, (∑ i ∈ Finset.range n, B i t) +
          ∑ s ∈ Finset.range t, ∑ i ∈ Finset.range n, S i s =
        (∑ i ∈ Finset.range n, B i 0) +
          ∑ s ∈ Finset.range t, ∑ i ∈ Finset.range n, W i s := by
  have hB : ∀ i t, 0 ≤ B i t := by
    intro i t
    induction t with
    | zero => exact hB0 i
    | succ m ih =>
      rw [hupd i m]
      have hle := ((halloc m).1 i).2
      change S i m ≤ B i m + W i m at hle
      linarith
  have hserved : ∀ t, ∑ i ∈ Finset.range n, S i t =
      min ((∑ i ∈ Finset.range n, B i t) +
        ∑ i ∈ Finset.range n, W i t) (C t) := by
    intro t
    have hd : ∀ i, 0 ≤ (fun i => B i t + W i t) i :=
      fun i => add_nonneg (hB i t) (hW i t)
    have hcons := (shortfall_conservation (d := fun i => B i t + W i t)
      (y := fun i => S i t) hd (halloc t).1 (halloc t).2.1
      (halloc t).2.2.2).1
    have hcum : cumDemand (fun i => B i t + W i t) n =
        (∑ i ∈ Finset.range n, B i t) + ∑ i ∈ Finset.range n, W i t := by
      unfold cumDemand
      rw [Finset.sum_add_distrib]
    have hshort : ∑ i ∈ Finset.range n,
        shortfall (fun i => B i t + W i t) (fun i => S i t) i =
        ((∑ i ∈ Finset.range n, B i t) + ∑ i ∈ Finset.range n, W i t) -
          ∑ i ∈ Finset.range n, S i t := by
      have hrw : (∑ i ∈ Finset.range n,
            shortfall (fun i => B i t + W i t) (fun i => S i t) i) =
          ∑ i ∈ Finset.range n, ((B i t + W i t) - S i t) := rfl
      rw [hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hcum, hshort] at hcons
    rcases le_total ((∑ i ∈ Finset.range n, B i t) +
        ∑ i ∈ Finset.range n, W i t) (C t) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)] at hcons
      rw [min_eq_left h]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h)] at hcons
      rw [min_eq_right h]
      linarith
  have hsched : ComputeWorkloadScheduling.Schedule
      (fun t => ∑ i ∈ Finset.range n, W i t) C
      (fun t => ∑ i ∈ Finset.range n, S i t)
      (fun t => ∑ i ∈ Finset.range n, B i t) := by
    refine ⟨fun t => ⟨Finset.sum_nonneg fun i _ => hW i t, hC t,
      Finset.sum_nonneg fun i _ => ((halloc t).1 i).1,
      Finset.sum_nonneg fun i _ => hB i t⟩, fun t => ?_, fun t => ?_,
      fun t => ?_⟩
    · exact (halloc t).2.1
    · change (∑ i ∈ Finset.range n, S i t) ≤
          (∑ i ∈ Finset.range n, B i t) + ∑ i ∈ Finset.range n, W i t
      rw [hserved t]
      exact min_le_left _ _
    · show (∑ i ∈ Finset.range n, B i (t + 1)) =
          (∑ i ∈ Finset.range n, B i t) + (∑ i ∈ Finset.range n, W i t) -
            ∑ i ∈ Finset.range n, S i t
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hupd i t
  refine ⟨⟨hsched, fun t => hserved t⟩, fun t => ?_⟩
  exact ComputeWorkloadScheduling.backlog_accounting hsched t

/-- **NEGATIVE: priority starvation.** If higher-class work present alone
meets capacity every date, class `i` is served zero every date and its
backlog grows by its full arrivals, diverging under a positive arrival
floor — even when total arrivals never exceed capacity, so the aggregate
is sustainable under a different rule. The priority rule has no fairness
floor. Compare Stage 1152 `persistent_overload_diverges`: there the
aggregate overloads; here it need not. -/
theorem priority_starvation {W B S : ℕ → ℕ → ℝ} {C : ℕ → ℝ}
    {i : ℕ} {ε : ℝ} (hi : i < n) (_hε : 0 < ε)
    (hW : ∀ i t, 0 ≤ W i t) (hB0 : ∀ i, 0 ≤ B i 0)
    (halloc : ∀ t, PriorityAlloc n (fun i => B i t + W i t) (C t)
      (fun i => S i t))
    (hupd : ∀ i t, B i (t + 1) = B i t + W i t - S i t)
    (habsorb : ∀ t, C t ≤ cumDemand (fun k => B k t + W k t) i)
    (hfloor : ∀ t, ε ≤ W i t)
    (_hagg : ∀ t, ∑ k ∈ Finset.range n, W k t ≤ C t) :
    (∀ t, S i t = 0) ∧ ∀ t, B i 0 + ε * t ≤ B i t := by
  have hB : ∀ i t, 0 ≤ B i t := by
    intro i t
    induction t with
    | zero => exact hB0 i
    | succ m ih =>
      rw [hupd i m]
      have hle := ((halloc m).1 i).2
      change S i m ≤ B i m + W i m at hle
      linarith
  have hzero : ∀ t, S i t = 0 := by
    intro t
    have hd : ∀ k, 0 ≤ (fun k => B k t + W k t) k :=
      fun k => add_nonneg (hB k t) (hW k t)
    have h := priority_alloc_unique (d := fun k => B k t + W k t)
      (y := fun k => S k t) hd (halloc t) hi
    change S i t = min (B i t + W i t)
      (max (C t - cumDemand (fun k => B k t + W k t) i) 0) at h
    rw [h, max_eq_right (by linarith [habsorb t] :
      C t - cumDemand (fun k => B k t + W k t) i ≤ 0),
      min_eq_right (add_nonneg (hB i t) (hW i t))]
  refine ⟨hzero, fun t => ?_⟩
  induction t with
  | zero => simp
  | succ m ih =>
    rw [hupd i m, hzero m]
    have hcast : ε * ((m + 1 : ℕ) : ℝ) = ε * (m : ℝ) + ε := by
      push_cast
      ring
    rw [hcast]
    linarith [hfloor m]

/-- **NEGATIVE: proportional rationing rewards overstated demand.** With
capacity binding and other classes demanding a positive amount, a class
that reports `d i + δ` instead of `d i` strictly increases its
proportional allocation. Proportional rationing is not strategy-proof in
reported demand. -/
theorem proportional_misreport {i : ℕ} {δ : ℝ} (hi : i < n) (hδ : 0 < δ)
    (_hd : ∀ k, 0 ≤ d k) (hC : 0 < C)
    (hbind : C < ∑ k ∈ Finset.range n, d k)
    (hothers : d i < ∑ k ∈ Finset.range n, d k) :
    propAlloc n d C i <
      propAlloc n (Function.update d i (d i + δ)) C i := by
  set D := ∑ k ∈ Finset.range n, d k with hD
  have hDpos : 0 < D := lt_trans hC hbind
  have hupd : ∑ k ∈ Finset.range n, Function.update d i (d i + δ) k =
      D + δ := by
    rw [Finset.sum_update_of_mem (Finset.mem_range.mpr hi)]
    have herase : d i + ∑ k ∈ Finset.range n \ {i}, d k = D := by
      rw [Finset.sdiff_singleton_eq_erase, hD]
      exact Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)
    linarith
  unfold propAlloc
  rw [hupd]
  have h1 : min 1 (C / D) = C / D :=
    min_eq_right (by rw [div_le_one hDpos]; linarith)
  have h2 : min 1 (C / (D + δ)) = C / (D + δ) :=
    min_eq_right (by
      rw [div_le_one (by linarith : (0:ℝ) < D + δ)]
      linarith)
  rw [h1, h2, Function.update_self]
  calc d i * (C / D) = d i * C / D := by ring
    _ < (d i + δ) * C / (D + δ) := by
        rw [div_lt_div_iff₀ hDpos (by linarith : (0:ℝ) < D + δ)]
        nlinarith [mul_pos (mul_pos hδ (sub_pos.mpr hothers)) hC]
    _ = (d i + δ) * (C / (D + δ)) := by ring

/-- **Priority residual bound.** A class never receives more than the
residual capacity after higher classes, and receives zero however much
demand it reports once higher cumulative demand exhausts capacity:
priority rationing is strategy-proof only within the residual. -/
theorem priority_residual_bound (hd : ∀ i, 0 ≤ d i)
    (hy : PriorityAlloc n d C y) {i : ℕ} (hi : i < n) :
    y i ≤ max (C - cumDemand d i) 0 ∧
    (C ≤ cumDemand d i → y i = 0) := by
  rw [priority_alloc_unique hd hy hi]
  constructor
  · exact min_le_right _ _
  · intro h
    rw [max_eq_right (by linarith),
      min_eq_right (hd i)]

/-- **Price versus quantity rationing.** The same shortfall, three
responses: spending demand above capacity is rationed by price (Stage
1133 `short_run_full`: quantity `C` at price `M / C`), physical demand by
queue (Stage 1152, shortfall delayed) or by priority (here, shortfall
concentrated on low classes). Total served is `C` in each when demand
exceeds capacity. -/
theorem price_vs_quantity_rationing {v M p Q : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hy : PriorityAlloc n d C y)
    (hv : 0 < v) (hC : 0 < C) (hfull : v * C ≤ M)
    (hgt : C < cumDemand d n) :
    (ComputeDemandClearing.ShortRunEq v C M p Q → p = M / C ∧ Q = C) ∧
    ∑ i ∈ Finset.range n, y i = C := by
  constructor
  · intro h
    exact (ComputeDemandClearing.short_run_full hv hC hfull).mp h
  · have hcons := (shortfall_conservation hd hy.1 hy.2.1 hy.2.2.2).1
    have hsum : ∑ i ∈ Finset.range n, shortfall d y i =
        cumDemand d n - ∑ i ∈ Finset.range n, y i := by
      unfold shortfall cumDemand
      rw [Finset.sum_sub_distrib]
    rw [hsum, max_eq_left (by linarith)] at hcons
    linarith

end ComputeCapacityRationing

#print axioms ComputeCapacityRationing.cumDemand_succ
#print axioms ComputeCapacityRationing.cumDemand_mono
#print axioms ComputeCapacityRationing.waterfill_eq
#print axioms ComputeCapacityRationing.sum_waterfill
#print axioms ComputeCapacityRationing.priority_alloc_exists
#print axioms ComputeCapacityRationing.priority_alloc_unique
#print axioms ComputeCapacityRationing.at_most_one_partial
#print axioms ComputeCapacityRationing.shortfall_conservation
#print axioms ComputeCapacityRationing.priority_protection
#print axioms ComputeCapacityRationing.dispatch_consistency
#print axioms ComputeCapacityRationing.dated_backlog_by_class
#print axioms ComputeCapacityRationing.priority_starvation
#print axioms ComputeCapacityRationing.proportional_misreport
#print axioms ComputeCapacityRationing.priority_residual_bound
#print axioms ComputeCapacityRationing.price_vs_quantity_rationing
