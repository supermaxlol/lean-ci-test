/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEventStateContracts
import ComputeAssetRegister
import ComputeCapacityUtilisation
import ComputeDemandClearing

/-!
# Workload scheduling, backlog and delay (Stage 1152)

Every compute stage so far is one date at a time or a stock identity. Stage 1133
clears demand `M / p` against a fixed stock at one date; Stage 1142 counts
recognised finished jobs in an event history; Stage 1148 records dispatched
hardware per date; Stage 1151 bounds output by available capacity per date. None
of them has a queue: work that arrives at one date, is not served because
capacity binds, and is still owed at the next date. Without a backlog state a
capacity shortfall simply vanishes from the model, and delay cannot be stated.
This stage adds the physical scheduling state.

Per date `t`, in compute units: `W t` workload arriving, `C t` service capacity
(the most that can be served), `S t` workload actually served, and `B t` the
backlog at the start of the date: arrived, awaiting service. A schedule requires
`S t ≤ C t`, `S t ≤ B t + W t` and `B (t+1) = B t + W t - S t`: unserved work
carries forward. A schedule is work-conserving if capacity never idles while
work waits, `S t = min (B t + W t) (C t)`.

**Supplied:** the arrival path `W`, the capacity path `C` (or the register and
input stocks it is instantiated from in `capacity_from_register`), the initial
backlog `B 0`, and the served path `S` for non-greedy schedules. Prices and
spending enter only inside the Stage 1133 instantiation; the unit-job counting
hypothesis only inside the Stage 1142 bridge. **Derived:** the backlog path and
conservation of work; the exact cumulative feasibility characterisation;
existence and pointwise optimality of the work-conserving schedule; clearing
conditions and a drain bound; a delay lower bound; overload divergence and
idle-capacity loss; the demand-shortfall/backlog correspondence; the service
bound on recognised completion and amount owed; the aggregate schedule from
per-operator available capacity.

* `backlog_accounting`, `served_le_arrived`: conservation of work,
  `B t + ∑ s < t, S s = B 0 + ∑ s < t, W s`. Everything that arrived has been
  served or is still backlogged; cumulative service never exceeds cumulative
  arrivals plus initial backlog: capacity cannot serve work that has not
  arrived yet.
* `capacity_bound`: the backlog is at least cumulative arrivals minus
  cumulative capacity, under every schedule.
* `schedule_exists_iff`: a prescribed served path is feasible exactly when it
  never exceeds dated capacity and cumulative service is never ahead of
  cumulative arrivals; the backlog is then forced.
* `exists_work_conserving`, `work_conserving_maximal`: the greedy schedule
  exists and its backlog is pointwise minimal among all schedules with the
  same arrivals, capacity and initial backlog. Greedy across dates only;
  which operator serves and which buyer waits are Stages 1154 and 1159.
* `backlog_clears_of_capacity_dominates`, `drain_bound`: if capacity dominates
  arrivals at every date there is never any delay; if arrivals stop and
  capacity stays above a positive floor, the backlog drains at least at that
  floor per date.
* `delay_lower_bound`: work present at date `t` is still partly unserved `n`
  dates later whenever `n` dates of maximal capacity cannot drain it. This is
  the honest aggregate delay statement; per-job waiting-time distributions
  need job-level tracking and are not claimed.
* `persistent_overload_diverges` (NEGATIVE): if arrivals exceed capacity by a
  persistent margin `ε > 0`, then `B t ≥ B 0 + ε t` under every schedule.
  No scheduling rule, priority scheme or reordering fixes a physical capacity
  shortfall; only capacity or arrivals change that. It is the physical premise
  behind rationing (Stage 1159).
* `idle_capacity_cannot_be_banked` (NEGATIVE): capacity idled at one date is
  lost: cumulative service falls short of cumulative capacity by at least the
  idled amount. Future work cannot be pre-served with past idle hardware.
* `demand_shortfall_enters_backlog`: the bridge to Stage 1133. In the idle
  regime demand `M / v` fits capacity and creates no backlog from new
  arrivals; in the full regime, arrivals at any price below the clearing
  price `M / C t` exceed capacity and the excess enters the backlog. At the
  Stage 1133 price the queue is priced away; below it the queue is physical.
  Price formation stays Stage 1133's.
* `served_bounds_recognised`: the bridge to Stage 1142. Under the stated
  unit-job counting hypothesis, physical service bounds recognised completion,
  which bounds what the buyer owes (Stage 1142 `buyer_owes`). A backlog is
  work that cannot be owed at that date for, however it is attested: the scheduling
  complement of `certified_not_done`.
* `capacity_from_register`: with capacity instantiated as aggregate available
  capacity (Stage 1151) over the register (Stage 1148), per-operator served
  quantities within available capacity aggregate to a schedule, and the
  backlog obeys `capacity_bound` against register capacity. An input
  bottleneck therefore shows up as backlog growth whenever arrivals exceed
  bottleneck-capped capacity.

**Built on.** Stage 1142 (`buyer_owes`, `useContract`, `JobKind`), Stage 1148
(`Register`, `Register.Valid`), Stage 1151 (`available`, `inputCap`), Stage
1133 (`ShortRunEq`, `short_run_idle`, `short_run_full`). Every imported result
is cited by name; none is re-proved. The core queue theorems are abstract in
`W C S B`.

**Status: PARTIAL.** The queue accounting, feasibility characterisation,
greedy optimality and overload divergence are exact for the stated aggregate
model, but arrivals and capacity are supplied, jobs are unit-sized and
undifferentiated, and no operator allocation, rationing, pricing or
stochastic structure is derived.

**Not claimed.** Dispatch across operators (Stage 1154), dated market
clearing (Stage 1155), rationing among buyers under overload (Stage 1159),
multi-class workloads and priorities (Stage 1161), stochastic arrivals
(Stage 1187), recognition or payment rules (Stage 1142, Wave 8), per-job
waiting-time distributions. Any number about a real economy.
-/

namespace ComputeWorkloadScheduling

open scoped BigOperators
open Finset

variable {W C S B : ℕ → ℝ}

/-- A physically feasible schedule: service never exceeds capacity or work
present, and unserved work carries forward. -/
def Schedule (W C S B : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ W t ∧ 0 ≤ C t ∧ 0 ≤ S t ∧ 0 ≤ B t) ∧
  (∀ t, S t ≤ C t) ∧
  (∀ t, S t ≤ B t + W t) ∧
  (∀ t, B (t + 1) = B t + W t - S t)

/-- Capacity never idles while work waits. -/
def WorkConserving (W C S B : ℕ → ℝ) : Prop :=
  Schedule W C S B ∧ ∀ t, S t = min (B t + W t) (C t)

/-- **Conservation of work.** Closing backlog plus total served equals opening
backlog plus total arrivals, over any horizon. -/
theorem backlog_accounting (h : Schedule W C S B) (t : ℕ) :
    B t + ∑ s ∈ Finset.range t, S s = B 0 + ∑ s ∈ Finset.range t, W s := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h.2.2.2 n]
    linarith

/-- Cumulative service never exceeds cumulative arrivals plus initial
backlog: capacity cannot serve work that has not arrived yet. -/
theorem served_le_arrived (h : Schedule W C S B) (t : ℕ) :
    ∑ s ∈ Finset.range t, S s ≤ B 0 + ∑ s ∈ Finset.range t, W s := by
  have hB := (h.1 t).2.2.2
  have := backlog_accounting h t
  linarith

/-- **The backlog lower bound.** Under every schedule the backlog is at least
cumulative arrivals minus cumulative capacity. -/
theorem capacity_bound (h : Schedule W C S B) (t : ℕ) :
    B 0 + ∑ s ∈ Finset.range t, W s - ∑ s ∈ Finset.range t, C s ≤ B t := by
  have hsum : ∑ s ∈ Finset.range t, S s ≤ ∑ s ∈ Finset.range t, C s :=
    Finset.sum_le_sum fun s _ => h.2.1 s
  have := backlog_accounting h t
  linarith

/-- **Feasibility characterisation.** A prescribed served path can be
completed to a schedule exactly when it never exceeds dated capacity and
cumulative service is never ahead of cumulative arrivals. -/
theorem schedule_exists_iff {W C S : ℕ → ℝ} {B0 : ℝ}
    (hW : ∀ t, 0 ≤ W t) (hC : ∀ t, 0 ≤ C t) (hS : ∀ t, 0 ≤ S t)
    (hB0 : 0 ≤ B0) :
    (∃ B, B 0 = B0 ∧ Schedule W C S B) ↔
      (∀ t, S t ≤ C t) ∧
      ∀ t, ∑ s ∈ Finset.range (t + 1), S s ≤
        B0 + ∑ s ∈ Finset.range (t + 1), W s := by
  constructor
  · rintro ⟨B, hB0', h⟩
    refine ⟨h.2.1, fun t => ?_⟩
    have := served_le_arrived h (t + 1)
    rw [hB0'] at this
    exact this
  · rintro ⟨hcap, hcum⟩
    refine ⟨fun t => B0 + ∑ s ∈ Finset.range t, W s -
      ∑ s ∈ Finset.range t, S s, by simp, ?_, hcap, ?_, ?_⟩
    · intro t
      refine ⟨hW t, hC t, hS t, ?_⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simpa using hB0
      · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
        have := hcum n
        simp only
        linarith
    · intro t
      have h1 := hcum t
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
      simp only
      linarith
    · intro t
      simp only
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- The greedy backlog path: serve as much as capacity and work present
allow, carry the rest. -/
def greedyBacklog (W C : ℕ → ℝ) (B0 : ℝ) : ℕ → ℝ
  | 0 => B0
  | t + 1 => greedyBacklog W C B0 t + W t -
      min (greedyBacklog W C B0 t + W t) (C t)

/-- **The work-conserving schedule exists.** -/
theorem exists_work_conserving {W C : ℕ → ℝ} {B0 : ℝ}
    (hW : ∀ t, 0 ≤ W t) (hC : ∀ t, 0 ≤ C t) (hB0 : 0 ≤ B0) :
    ∃ S B, B 0 = B0 ∧ WorkConserving W C S B := by
  refine ⟨fun t => min (greedyBacklog W C B0 t + W t) (C t),
    greedyBacklog W C B0, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, fun t => rfl⟩⟩
  · intro t
    have hB : ∀ t, 0 ≤ greedyBacklog W C B0 t := by
      intro t
      induction t with
      | zero => exact hB0
      | succ n ih =>
        show 0 ≤ greedyBacklog W C B0 n + W n -
          min (greedyBacklog W C B0 n + W n) (C n)
        have := min_le_left (greedyBacklog W C B0 n + W n) (C n)
        linarith
    exact ⟨hW t, hC t,
      le_min (by linarith [hB t, hW t]) (hC t), hB t⟩
  · intro t
    exact min_le_right _ _
  · intro t
    exact min_le_left _ _
  · intro t
    rfl

/-- **Greedy is optimal across dates.** The work-conserving backlog is
pointwise minimal among all schedules with the same arrivals and capacity. -/
theorem work_conserving_maximal {S' B' : ℕ → ℝ}
    (h : WorkConserving W C S B) (h' : Schedule W C S' B')
    (h0 : B 0 ≤ B' 0) (t : ℕ) : B t ≤ B' t := by
  induction t with
  | zero => exact h0
  | succ n ih =>
    rw [h.1.2.2.2 n, h'.2.2.2 n, h.2 n]
    rcases le_total (B n + W n) (C n) with hle | hle
    · rw [min_eq_left hle]
      have h1 := h'.2.2.1 n
      linarith
    · rw [min_eq_right hle]
      have h1 := h'.2.1 n
      linarith

/-- If capacity dominates arrivals at every date and the initial backlog is
zero, work-conserving service never delays anything. -/
theorem backlog_clears_of_capacity_dominates
    (h : WorkConserving W C S B) (h0 : B 0 = 0)
    (hdom : ∀ s, W s ≤ C s) (t : ℕ) : B t = 0 := by
  induction t with
  | zero => exact h0
  | succ n ih =>
    rw [h.1.2.2.2 n, h.2 n, ih]
    simp [min_eq_left (by simpa using hdom n)]

/-- **Drain bound.** Once arrivals stop, a work-conserving backlog with
capacity bounded below by `c > 0` falls by at least `c` per date until it
clears. -/
theorem drain_bound (h : WorkConserving W C S B) {c : ℝ} {t₀ : ℕ}
    (hstop : ∀ s, t₀ ≤ s → W s = 0) (hcap : ∀ s, c ≤ C s) (n : ℕ) :
    B (t₀ + n) ≤ max (B t₀ - n * c) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : B (t₀ + (n + 1)) ≤ max (B (t₀ + n) - c) 0 := by
      rw [show t₀ + (n + 1) = (t₀ + n) + 1 by omega, h.1.2.2.2, h.2,
        hstop (t₀ + n) (by omega)]
      simp only [add_zero]
      rcases le_total (B (t₀ + n)) (C (t₀ + n)) with hle | hle
      · rw [min_eq_left hle]
        simp
      · rw [min_eq_right hle]
        have hc := hcap (t₀ + n)
        exact le_max_of_le_left (by linarith)
    refine le_trans hstep ?_
    rcases le_total (B t₀ - n * c) 0 with hle | hle
    · rw [max_eq_right hle] at ih
      have hB := (h.1.1 (t₀ + n)).2.2.2
      have : B (t₀ + n) = 0 := le_antisymm ih hB
      rw [this]
      simp only [zero_sub]
      rcases le_total (0 : ℝ) c with hc | hc
      · rw [max_eq_right (by linarith : -c ≤ 0)]
        exact le_max_right _ _
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ -c)]
        have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
        rw [hcast]
        apply le_max_of_le_left
        have hB0 := (h.1.1 t₀).2.2.2
        nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg (α := ℝ) n) hc]
    · rw [max_eq_left hle] at ih
      have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
      rw [hcast]
      apply max_le
      · apply le_max_of_le_left
        linarith
      · exact le_max_right _ _

/-- **Delay lower bound.** Backlog present at date `t` cannot drain faster
than maximal capacity: `n` dates later at least `B t - n * Cmax` remains. -/
theorem delay_lower_bound (h : Schedule W C S B) {Cmax : ℝ}
    (hcap : ∀ s, C s ≤ Cmax) (t n : ℕ) :
    B t - n * Cmax ≤ B (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + (n + 1) = (t + n) + 1 by omega, h.2.2.2]
    have hW := (h.1 (t + n)).1
    have hS := le_trans (h.2.1 (t + n)) (hcap (t + n))
    have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- **NEGATIVE: persistent overload diverges.** If arrivals exceed capacity
by a margin `ε > 0` at every date, the backlog grows at least linearly under
every schedule. No reordering fixes a physical capacity shortfall. -/
theorem persistent_overload_diverges (h : Schedule W C S B)
    {ε : ℝ} (_hε : 0 < ε) (hover : ∀ s, C s + ε ≤ W s) (t : ℕ) :
    B 0 + ε * t ≤ B t := by
  have hsum : ∑ s ∈ Finset.range t, (C s + ε) ≤
      ∑ s ∈ Finset.range t, W s :=
    Finset.sum_le_sum fun s _ => hover s
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have := capacity_bound h t
  linarith

/-- **NEGATIVE: idle capacity cannot be banked.** Capacity idled at date
`t₀` is lost: cumulative service by any later horizon falls short of
cumulative capacity by at least the idled amount. -/
theorem idle_capacity_cannot_be_banked (h : Schedule W C S B)
    {t₀ t : ℕ} (ht : t₀ < t) :
    ∑ s ∈ Finset.range t, S s ≤
      ∑ s ∈ Finset.range t, C s - (C t₀ - S t₀) := by
  have hidle : C t₀ - S t₀ ≤ ∑ s ∈ Finset.range t, (C s - S s) :=
    Finset.single_le_sum (f := fun s => C s - S s)
      (fun s _ => by linarith [h.2.1 s])
      (Finset.mem_range.mpr ht)
  rw [Finset.sum_sub_distrib] at hidle
  linarith

/-- **Demand shortfall enters the backlog (Stage 1133 bridge).** In the idle
regime demand fits capacity; in the full regime, arrivals at any price below
the clearing price exceed capacity and the excess enters the backlog. -/
theorem demand_shortfall_enters_backlog (h : Schedule W C S B)
    {v M : ℝ} {t : ℕ} (hv : 0 < v) (hM : 0 < M) (hC : 0 < C t) :
    (M < v * C t → M / v < C t ∧
      ComputeDemandClearing.ShortRunEq v (C t) M v (M / v)) ∧
    (∀ p : ℝ, 0 < p → p < M / C t → W t = M / p →
      C t < W t ∧ W t - C t ≤ B (t + 1)) := by
  constructor
  · intro hidle
    refine ⟨by rw [div_lt_iff₀ hv]; linarith,
      (ComputeDemandClearing.short_run_idle hv hM hidle).mpr ⟨rfl, rfl⟩⟩
  · intro p hp hprice hW
    have hlt : C t * p < M := by
      have := (lt_div_iff₀ hC).mp hprice
      linarith [this]
    have hCW : C t < W t := by
      rw [hW, lt_div_iff₀ hp]
      linarith
    refine ⟨hCW, ?_⟩
    rw [h.2.2.2 t]
    have hB := (h.1 t).2.2.2
    have hS := h.2.1 t
    linarith

/-- **Service bounds recognised completion (Stage 1142 bridge).** Under the
unit-job counting hypothesis: finished jobs in the history number at most
cumulative service: what the buyer owes is at most price times cumulative
service. A backlog is work that cannot be owed at that date for. -/
theorem served_bounds_recognised {P : Type*} (buyer op : P) (price : ℕ)
    (hist : List (EscPrimitives.Event ComputeEventStateContracts.JobKind))
    (R : Finset ℕ) {t : ℕ}
    (hcount : (hist.countP fun e =>
        decide (e.kind = ComputeEventStateContracts.JobKind.done) : ℝ) ≤
      ∑ s ∈ Finset.range t, S s) :
    (RightsObligations.total (EscPrimitives.triggered
        (ComputeEventStateContracts.useContract buyer op price) hist R) : ℝ) ≤
      price * ∑ s ∈ Finset.range t, S s := by
  have hmono : hist.countP (fun e => decide (e.id ∈ R ∧
        e.kind = ComputeEventStateContracts.JobKind.done)) ≤
      hist.countP (fun e =>
        decide (e.kind = ComputeEventStateContracts.JobKind.done)) := by
    apply List.countP_mono_left
    intro e _ hfe
    simp only [decide_eq_true_eq] at hfe ⊢
    exact hfe.2
  rw [ComputeEventStateContracts.buyer_owes]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (le_trans (by exact_mod_cast hmono) hcount) (Nat.cast_nonneg price)

/-- **Capacity from the register (Stages 1148/1151 instantiation).**
Per-operator served quantities within available capacity aggregate to a
schedule against aggregate available capacity, and the backlog obeys the
capacity bound against register capacity. -/
theorem capacity_from_register {J ι : Type*} [Fintype J] [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} {r : ComputeAssetRegister.Register J}
    {X : J → ι → ℕ → ℝ} {Q : J → ℕ → ℝ} {W B : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hr : r.Valid)
    (hX : ∀ j k t, 0 ≤ X j k t)
    (hW : ∀ t, 0 ≤ W t) (hB : ∀ t, 0 ≤ B t)
    (hQ : ∀ j t, 0 ≤ Q j t ∧
      Q j t ≤ ComputeCapacityUtilisation.available a r X j t)
    (hfit : ∀ t, ∑ j, Q j t ≤ B t + W t)
    (hident : ∀ t, B (t + 1) = B t + W t - ∑ j, Q j t) (t : ℕ) :
    Schedule W (fun t => ∑ j, ComputeCapacityUtilisation.available a r X j t)
        (fun t => ∑ j, Q j t) B ∧
      B 0 + ∑ s ∈ Finset.range t, W s -
        ∑ s ∈ Finset.range t, ∑ j,
          ComputeCapacityUtilisation.available a r X j s ≤ B t := by
  have havail : ∀ j t, 0 ≤ ComputeCapacityUtilisation.available a r X j t := by
    intro j t
    unfold ComputeCapacityUtilisation.available
      ComputeCapacityUtilisation.inputCap
    apply le_min
    · exact (hr.1 j t).2.1
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf'
        Finset.univ_nonempty (fun k => X j k t / a k)
      rw [hk]
      exact div_nonneg (hX j k t) (ha k).le
  have hsched : Schedule W
      (fun t => ∑ j, ComputeCapacityUtilisation.available a r X j t)
      (fun t => ∑ j, Q j t) B := by
    refine ⟨fun t => ⟨hW t, Finset.sum_nonneg fun j _ => havail j t,
      Finset.sum_nonneg fun j _ => (hQ j t).1, hB t⟩,
      fun t => Finset.sum_le_sum fun j _ => (hQ j t).2, hfit, hident⟩
  exact ⟨hsched, capacity_bound hsched t⟩

end ComputeWorkloadScheduling

#print axioms ComputeWorkloadScheduling.backlog_accounting
#print axioms ComputeWorkloadScheduling.served_le_arrived
#print axioms ComputeWorkloadScheduling.capacity_bound
#print axioms ComputeWorkloadScheduling.schedule_exists_iff
#print axioms ComputeWorkloadScheduling.exists_work_conserving
#print axioms ComputeWorkloadScheduling.work_conserving_maximal
#print axioms ComputeWorkloadScheduling.backlog_clears_of_capacity_dominates
#print axioms ComputeWorkloadScheduling.drain_bound
#print axioms ComputeWorkloadScheduling.delay_lower_bound
#print axioms ComputeWorkloadScheduling.persistent_overload_diverges
#print axioms ComputeWorkloadScheduling.idle_capacity_cannot_be_banked
#print axioms ComputeWorkloadScheduling.demand_shortfall_enters_backlog
#print axioms ComputeWorkloadScheduling.served_bounds_recognised
#print axioms ComputeWorkloadScheduling.capacity_from_register
