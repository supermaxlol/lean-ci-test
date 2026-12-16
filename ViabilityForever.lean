/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeProjectViabilityPath
import ComputeSystemViability
import ComputeEquilibriumViability
import OWRVUpkeepBridge
import PostShockComputeRecovery

/-!
# Viability forever (Stage 1275)

Stages 1156 and 1204 characterised viability to a finite horizon `T`
cumulatively, Stage 1246 joined viability to equilibrium and recovery
at a finite horizon, and Stage 1139 gave the constant-rate
rent-covers-upkeep criterion through the OWRV bridge. What none of
them stated is the dated, all-horizons form: when do reserves and
replacement keep capacity forever, exactly how large must the reserve
be, and what does a permanent shock below upkeep do from any finite
reserve? This stage answers those questions for the dated system.
The quantifier step itself is short — `viable_iff_cumulative` at every
`T` — and the header says so plainly; the content is the reserve
exactness, the dated rent-versus-upkeep criterion with its average
sufficient form, the shock permanence bound, and the infinite kernel.

**Results.**

* `ViableForever`, `SystemViableForever`: viability at every horizon,
  project and system form. `prefixDeficit`: the supremum prefix
  deficit of a dated net-flow path. `InfiniteKernel`: the
  intersection of Stage 1204's finite-horizon kernels.
* `viable_forever_iff_cumulative` (headline): forever-viability is
  clearing at every date, the cumulative shortfall bound at every
  date, the cumulative cash inequality at every date, and reserve
  integrity at every date. `system_viable_forever_iff_cumulative` is
  the same statement for the aggregate budget with the shared reserve
  counted once.
* `reserve_criterion`: the cash leg holds forever exactly when the
  prefix deficits are bounded above and `prefixDeficit f ≤ R` — the
  reserve that covers the supremum prefix deficit, no more and no
  less. `reserve_criterion_buffer` identifies this with Stage 1140's
  finite-list `bufferNeeded` at every horizon, closing the gap that
  the financeable form was finite-list only.
* `deficit_boundary_cases`: deficits tending to zero are not enough.
  Summable deficits `-(1/2)^t` succeed with reserve exactly `2`
  (`prefixDeficit = 2`); harmonic deficits `-1/(t+1)`, also tending
  to zero, defeat every finite reserve.
* `rent_covers_upkeep_dated`: the dated form of Stage 1139. If
  cumulative rent less upkeep never falls below opening cash, with
  replacement feasibility, clearing and reserve integrity, the
  project is viable forever. The cumulative form is the exact
  criterion; `average_rent_sufficient` proves the eventually-positive
  average form sufficient and no average iff is claimed.
  `constant_case_forever` recovers `sustainable_iff`
  (`δB ≤ r ∧ q·δB ≤ g`) and the constant viability legs as
  corollaries, cited not re-bundled.
* `shock_below_upkeep_kills_forever` (NEGATIVE): an admissible shock
  at `t₀` permanently holding net upkeep above a positive floor
  destroys viability at some finite date from any finite reserve,
  with the explicit bound
  `cash t₀ + q·(Kc t₀ − B) < T·s` on the failure horizon after the
  shock. `shock_kernel_empty` is the constant-case kernel form,
  Stage 1139 `obsolete_unsustainable` cited.
* `recovery_then_forever`: viability through a re-entry date plus
  forever-viability of the shifted post-recovery system gives
  forever-viability of the whole path — the all-horizons form of
  Stage 1246's one-date kernel re-entry, with Stage 1205's
  repeated-shocks boundary retained as a cited leg.
* `infinite_kernel_characterised`: the infinite kernel is the states
  above the floor with non-negative goods stock whose reserve covers
  every prefix deficit; reserve at least `prefixDeficit f` when
  deficits are bounded, empty when they are not. Forward invariance
  along the dated flow, and governance cost paths preserve
  forever-viability exactly when cumulative cost fits
  `viabilitySlack` at every date (Stage 1246 at all `T`).
* `viability_forever_witness` (non-vacuity): a dated, non-constant
  rent path satisfying the headline hypotheses with reserve exactly
  at the criterion, and its shocked variant failing at a finite
  date. Numbers computed in the statement.

**Supplied:** the budget and dated paths (or their instantiation on
an equilibrium path, which is an interface here, not an import: the
Stage 1271 path is not landed at drafting time), the floor, the
shock form, clearing. **Derived:** the forever criterion, reserve
exactness, the dated rent-versus-upkeep form, the failure bound,
the infinite kernel.

**Built on:** 1156 cumulative viability and finite-reserve NEGATIVE,
1204 system viability and kernel, 1246 slack and governance cost
form, 1139 OWRV upkeep bridge (the only OWRV route; the library is
never imported directly), 1205 recovery boundary, 1140
`bufferNeeded`. Nothing from those stages is re-proved.

**Status: PARTIAL.** The dated forever criterion is exact for the
stated system, but budget, paths, floor and clearing are supplied;
investment is not chosen here; governance enters only as a dated
cost line; the equilibrium-path instantiation awaits Stage 1271.

**Not claimed:** stochastic or almost-sure survival, an invariant
law (Milestone 6; `expected_viability_not_viability` retained),
infinite-horizon governance (Milestone 7), endogenous investment or
finance-in, welfare, any real-economy number.
-/

namespace ViabilityForever

open Finset Filter Topology
open scoped BigOperators

variable {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ}
variable {Clearing : ℕ → Prop} {q B : ℝ}

/-- Viable forever: Stage 1156 viability at every finite horizon. -/
def ViableForever (b : ComputeFirmBudgetPath.Budget)
    (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (B : ℝ) : Prop :=
  ∀ T, ComputeProjectViabilityPath.Viable b Kc I δw δr δo Clearing B T

#print axioms ViabilityForever.ViableForever

/-- System viable forever: Stage 1204 system viability, shared
reserve counted once, at every finite horizon. -/
def SystemViableForever {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget) (Kc I δw δr δo : ℕ → ℝ)
    (Clearing : ℕ → Prop) (B R : ℝ) : Prop :=
  ∀ T, ComputeSystemViability.SystemViable b Kc I δw δr δo Clearing
    B R T

#print axioms ViabilityForever.SystemViableForever

/-- The supremum prefix deficit of a dated net-flow path `f`: the
least reserve that keeps cumulative cash non-negative forever, when
the deficits are bounded above. Boundedness is content, not
packaging: when prefix deficits are unbounded this supremum is the
junk value of an unbounded `iSup` and `reserve_criterion` says so
through its boundedness conjunct. -/
noncomputable def prefixDeficit (f : ℕ → ℝ) : ℝ :=
  ⨆ t, -(∑ s ∈ Finset.range t, f s)

#print axioms ViabilityForever.prefixDeficit

/-- The infinite viability kernel: states in Stage 1204's
finite-horizon kernel at every horizon. -/
def InfiniteKernel {S : Type*} (f : ℕ → ℝ) (B : ℝ) :
    Set (ComputeSystemViability.SystemState S) :=
  ⋂ T, ComputeSystemViability.ViabilityKernel f B T

#print axioms ViabilityForever.InfiniteKernel

/-- **Forever-viability is a cumulative condition (headline).**
Stage 1156's characterisation at every horizon, quantifiers stated
plainly: clearing at every date, cumulative shortfall against
capacity slack at every date, cumulative net flow against opening
cash at every date, reserve integrity at every date. -/
theorem viable_forever_iff_cumulative
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) :
    ViableForever b Kc I δw δr δo Clearing B ↔
      (∀ t, Clearing t) ∧
      (∀ t, ∑ s ∈ Finset.range t,
          ComputeReplacementPolicy.shortfall Kc I δw δr δo s
        ≤ Kc 0 - B) ∧
      (∀ t, 0 ≤ b.cash0 + ∑ s ∈ Finset.range t, b.net s) ∧
      ∀ t, b.reserve t ≤ b.cash t := by
  constructor
  · intro h
    have hc : ∀ T, (∀ t < T, Clearing t) ∧
        (∀ t ≤ T, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall Kc I δw δr δo s
          ≤ Kc 0 - B) ∧
        (∀ t ≤ T, 0 ≤ b.cash0 + ∑ s ∈ Finset.range t, b.net s) ∧
        ∀ t ≤ T, b.reserve t ≤ b.cash t :=
      fun T => (ComputeProjectViabilityPath.viable_iff_cumulative
        (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
        (δo := δo) (Clearing := Clearing) (B := B) hKc T).mp (h T)
    exact ⟨fun t => (hc (t + 1)).1 t (by omega),
      fun t => (hc t).2.1 t le_rfl,
      fun t => (hc t).2.2.1 t le_rfl,
      fun t => (hc t).2.2.2 t le_rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩ T
    exact (ComputeProjectViabilityPath.viable_iff_cumulative
      (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
      (δo := δo) (Clearing := Clearing) (B := B) hKc T).mpr
      ⟨fun t _ => h1 t, fun t _ => h2 t, fun t _ => h3 t,
        fun t _ => h4 t⟩

#print axioms ViabilityForever.viable_forever_iff_cumulative

/-- **System forever-viability is a cumulative condition.** Stage
1204's characterisation at every horizon: the shared reserve enters
the cash leg exactly once, however long the system runs. -/
theorem system_viable_forever_iff_cumulative {J : Type*} [Fintype J]
    (b : J → ComputeFirmBudgetPath.Budget)
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (R : ℝ) :
    SystemViableForever b Kc I δw δr δo Clearing B R ↔
      (∀ t, Clearing t) ∧
      (∀ t, ∑ s ∈ Finset.range t,
          ComputeReplacementPolicy.shortfall Kc I δw δr δo s
        ≤ Kc 0 - B) ∧
      (∀ t, 0 ≤ ((∑ j, (b j).cash0) + R)
        + ∑ s ∈ Finset.range t, ∑ j, (b j).net s) ∧
      ∀ t, R + ∑ j, (b j).reserve t
        ≤ R + ∑ j, (b j).cash t := by
  constructor
  · intro h
    have hc : ∀ T, (∀ t < T, Clearing t) ∧
        (∀ t ≤ T, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall Kc I δw δr δo s
          ≤ Kc 0 - B) ∧
        (∀ t ≤ T, 0 ≤ ((∑ j, (b j).cash0) + R)
          + ∑ s ∈ Finset.range t, ∑ j, (b j).net s) ∧
        ∀ t ≤ T, R + ∑ j, (b j).reserve t
          ≤ R + ∑ j, (b j).cash t :=
      fun T => (ComputeSystemViability.system_viable_iff_cumulative
        b (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
        (Clearing := Clearing) (B := B) (R := R) hKc T).mp (h T)
    exact ⟨fun t => (hc (t + 1)).1 t (by omega),
      fun t => (hc t).2.1 t le_rfl,
      fun t => (hc t).2.2.1 t le_rfl,
      fun t => (hc t).2.2.2 t le_rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩ T
    exact (ComputeSystemViability.system_viable_iff_cumulative
      b (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
      (Clearing := Clearing) (B := B) (R := R) hKc T).mpr
      ⟨fun t _ => h1 t, fun t _ => h2 t, fun t _ => h3 t,
        fun t _ => h4 t⟩

#print axioms ViabilityForever.system_viable_forever_iff_cumulative

/-- **The reserve criterion is exact.** Cumulative cash stays
non-negative forever exactly when the prefix deficits are bounded
above and the reserve covers their supremum. A smaller reserve
fails at the date the deficit first exceeds it; a larger one is
idle. This is the infinite analogue of Stage 1140's
`bufferNeeded`, which was finite-list only. -/
theorem reserve_criterion (f : ℕ → ℝ) (R : ℝ) :
    (∀ t, 0 ≤ R + ∑ s ∈ Finset.range t, f s) ↔
      BddAbove (Set.range fun t => -(∑ s ∈ Finset.range t, f s)) ∧
        prefixDeficit f ≤ R := by
  constructor
  · intro h
    refine ⟨⟨R, ?_⟩, ?_⟩
    · rintro y ⟨t, rfl⟩
      linarith [h t]
    · show (⨆ t, -(∑ s ∈ Finset.range t, f s)) ≤ R
      exact ciSup_le (fun t => by linarith [h t])
  · rintro ⟨hbdd, hle⟩ t
    have h := le_ciSup hbdd t
    simp only [prefixDeficit] at hle
    linarith

#print axioms ViabilityForever.reserve_criterion

/-- Appending one cash event to a finite list: the buffer needed
is the larger of the buffer for the list and the full-list prefix
deficit. -/
theorem bufferNeeded_append_singleton (xs : List ℝ) (y : ℝ) :
    FormationLedgerCore.bufferNeeded (xs ++ [y])
      = max (FormationLedgerCore.bufferNeeded xs) (-(xs.sum + y)) := by
  induction xs with
  | nil =>
    simp [FormationLedgerCore.bufferNeeded]
  | cons x xs ih =>
    have h1 : FormationLedgerCore.bufferNeeded ((x :: xs) ++ [y])
        = max 0 (max (FormationLedgerCore.bufferNeeded xs)
            (-(xs.sum + y)) - x) := by
      simp only [List.cons_append,
        FormationLedgerCore.bufferNeeded]
      rw [ih]
    rw [h1]
    simp only [List.sum_cons,
      FormationLedgerCore.bufferNeeded]
    rw [← max_sub_sub_right,
      show (-(xs.sum + y) - x) = -((x + xs.sum) + y) from by ring,
      ← max_assoc]

#print axioms ViabilityForever.bufferNeeded_append_singleton

/-- **The finite-list buffer at every horizon is the forever
criterion.** Stage 1140's `bufferNeeded` on the first `T` net flows
never exceeds `R`, for any `T`, exactly when cumulative cash with
opening reserve `R` never goes negative. With
`reserve_criterion`, `prefixDeficit` is the supremum of the finite
buffers' requirement. -/
theorem reserve_criterion_buffer (f : ℕ → ℝ) (R : ℝ) :
    (∀ T, FormationLedgerCore.bufferNeeded
        ((List.range T).map f) ≤ R) ↔
      ∀ t, 0 ≤ R + ∑ s ∈ Finset.range t, f s := by
  have hsum : ∀ T : ℕ, ((List.range T).map f).sum
      = ∑ s ∈ Finset.range T, f s := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Finset.sum_range_succ]
  have hsucc : ∀ T : ℕ,
      FormationLedgerCore.bufferNeeded ((List.range (T + 1)).map f)
        = max (FormationLedgerCore.bufferNeeded
            ((List.range T).map f))
          (-(∑ s ∈ Finset.range (T + 1), f s)) := by
    intro T
    rw [List.range_succ, List.map_append, List.map_singleton,
      bufferNeeded_append_singleton, hsum T,
      Finset.sum_range_succ]
  constructor
  · intro h t
    cases t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have h0 := h 0
      simpa [FormationLedgerCore.bufferNeeded] using h0
    | succ t =>
      have hle : -(∑ s ∈ Finset.range (t + 1), f s)
          ≤ FormationLedgerCore.bufferNeeded
            ((List.range (t + 1)).map f) := by
        rw [hsucc t]
        exact le_max_right _ _
      linarith [h (t + 1)]
  · intro h T
    induction T with
    | zero =>
      have h0 := h 0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
      simpa [FormationLedgerCore.bufferNeeded] using h0
    | succ T ih =>
      rw [hsucc T]
      exact max_le ih (by linarith [h (T + 1)])

#print axioms ViabilityForever.reserve_criterion_buffer

/-- **Deficits tending to zero are not enough (boundary cases).**
Summable deficits `-(1/2)^t` are covered forever by reserve `2`,
and `2` is exact: `prefixDeficit = 2`. Harmonic deficits
`-1/(t+1)`, also tending to zero, defeat every finite reserve:
cumulative upkeep outruns any buffer, however slowly. The dividing
line is summability of the deficit path, not its limit. -/
theorem deficit_boundary_cases :
    (∀ t, 0 ≤ 2 + ∑ s ∈ Finset.range t, (-(1 / 2 : ℝ) ^ s)) ∧
    Tendsto (fun t : ℕ => (-(1 / 2 : ℝ) ^ t)) atTop (𝓝 0) ∧
    prefixDeficit (fun s => (-(1 / 2 : ℝ) ^ s)) = 2 ∧
    Tendsto (fun t : ℕ => (-(1 / ((t : ℝ) + 1)))) atTop (𝓝 0) ∧
    ∀ R : ℝ, ∃ t, R + ∑ s ∈ Finset.range t,
        (-(1 / ((s : ℝ) + 1))) < 0 := by
  have hgeom : ∀ t : ℕ, ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ s
      = 2 * (1 - (1 / 2 : ℝ) ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ t / 2 := by
        rw [pow_succ]; ring
      linarith
  have hsumneg : ∀ (g : ℕ → ℝ) (t : ℕ),
      ∑ s ∈ Finset.range t, (-g s)
        = -(∑ s ∈ Finset.range t, g s) :=
    fun g t => by rw [Finset.sum_neg_distrib]
  have hdef : ∀ t : ℕ,
      -(∑ s ∈ Finset.range t, (-(1 / 2 : ℝ) ^ s))
        = 2 * (1 - (1 / 2 : ℝ) ^ t) := by
    intro t
    rw [hsumneg _ t, hgeom t]
    ring
  have hbound : BddAbove
      (Set.range fun t =>
        -(∑ s ∈ Finset.range t, (-(1 / 2 : ℝ) ^ s))) := by
    refine ⟨2, ?_⟩
    rintro y ⟨t, rfl⟩
    show -(∑ s ∈ Finset.range t, (-(1 / 2 : ℝ) ^ s)) ≤ 2
    rw [hdef t]
    have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
    linarith
  have hharmonic : ∀ n : ℕ,
      1 + n / 2 ≤ ∑ s ∈ Finset.range (2 ^ n),
        (1 / ((s : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [pow_succ]; ring
      rw [hsplit, Finset.sum_range_add]
      have hblock : (1 : ℝ) / 2 ≤ ∑ s ∈ Finset.range (2 ^ n),
          (1 / (((2 ^ n + s : ℕ) : ℝ) + 1)) := by
        have hterm : ∀ s ∈ Finset.range (2 ^ n),
            (1 : ℝ) / (2 ^ (n + 1) : ℕ)
              ≤ 1 / (((2 ^ n + s : ℕ) : ℝ) + 1) := by
          intro s hs
          rw [Finset.mem_range] at hs
          apply one_div_le_one_div_of_le (by positivity)
          have hs' : s + 1 ≤ 2 ^ n := hs
          have hcast : ((2 ^ n + s : ℕ) : ℝ) + 1
              ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
            have hnat : 2 ^ n + s + 1 ≤ 2 ^ (n + 1) := by
              rw [pow_succ]
              omega
            exact_mod_cast hnat
          push_cast at hcast ⊢
          linarith
        calc (1 : ℝ) / 2
            = ∑ _s ∈ Finset.range (2 ^ n),
                (1 : ℝ) / (2 ^ (n + 1) : ℕ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              push_cast
              rw [pow_succ]
              field_simp
          _ ≤ ∑ s ∈ Finset.range (2 ^ n),
                (1 / (((2 ^ n + s : ℕ) : ℝ) + 1)) :=
              Finset.sum_le_sum hterm
      have hcastn : ((n + 1 : ℕ) : ℝ) / 2 = n / 2 + 1 / 2 := by
        push_cast; ring
      rw [hcastn]
      linarith
  refine ⟨fun t => by
      rw [hsumneg _ t, hgeom t]
      have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
      linarith,
    by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).neg,
    ?_, by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
    ?_⟩
  · apply le_antisymm
    · show (⨆ t, -(∑ s ∈ Finset.range t,
          (-(1 / 2 : ℝ) ^ s))) ≤ 2
      apply ciSup_le
      intro t
      rw [hdef t]
      have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (show (0 : ℝ) < (2 - prefixDeficit
            (fun s => (-(1 / 2 : ℝ) ^ s))) / 2 by linarith)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hle := le_ciSup hbound n
      rw [hdef n] at hle
      simp only [prefixDeficit] at hlt hn
      linarith
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * R)
    refine ⟨2 ^ n, ?_⟩
    rw [hsumneg _ (2 ^ n)]
    have h := hharmonic n
    have hn' : (2 : ℝ) * R < n := hn
    linarith

#print axioms ViabilityForever.deficit_boundary_cases

/-- **Rent covers upkeep, dated form (Stage 1139 generalised).**
If the budget's net flow is dated rent less dated upkeep, cumulative
rent less upkeep never falls below opening cash, replacement
shortfall stays within capacity slack, clearing holds at every
date and the reserve stays inside cash, the project is viable
forever. The cumulative inequality is the exact criterion — it is
the cash leg of `viable_forever_iff_cumulative` — and no average
form is claimed as an iff. -/
theorem rent_covers_upkeep_dated (rent upkeep : ℕ → ℝ)
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hnet : ∀ t, b.net t = rent t - upkeep t)
    (hcum : ∀ t, -b.cash0
      ≤ ∑ s ∈ Finset.range t, (rent s - upkeep s))
    (hshort : ∀ t, ∑ s ∈ Finset.range t,
        ComputeReplacementPolicy.shortfall Kc I δw δr δo s
      ≤ Kc 0 - B)
    (hclear : ∀ t, Clearing t)
    (hreserve : ∀ t, b.reserve t ≤ b.cash t) :
    ViableForever b Kc I δw δr δo Clearing B := by
  refine (viable_forever_iff_cumulative (b := b) (Kc := Kc)
    (I := I) (δw := δw) (δr := δr) (δo := δo)
    (Clearing := Clearing) (B := B) hKc).mpr
    ⟨hclear, hshort, fun t => ?_, hreserve⟩
  rw [Finset.sum_congr rfl (fun s _ => hnet s)]
  linarith [hcum t]

#print axioms ViabilityForever.rent_covers_upkeep_dated

/-- **Eventually positive average net rent is sufficient.** If
cumulative net rent eventually grows at least linearly with a
positive rate, prefix deficits are bounded above and some finite
reserve covers them forever. Sufficiency only: the exact criterion
is cumulative (`rent_covers_upkeep_dated`), and
`deficit_boundary_cases` shows vanishing deficits can still fail. -/
theorem average_rent_sufficient (g : ℕ → ℝ)
    (hex : ∃ c : ℝ, ∃ T0 : ℕ, 0 < c ∧
      ∀ t ≥ T0, c * t ≤ ∑ s ∈ Finset.range t, g s) :
    BddAbove (Set.range fun t => -(∑ s ∈ Finset.range t, g s)) ∧
      ∃ R : ℝ, ∀ t, -R ≤ ∑ s ∈ Finset.range t, g s := by
  obtain ⟨c, T0, hc, havg⟩ := hex
  refine ⟨⟨∑ s ∈ Finset.range T0, |g s|, ?_⟩,
    ∑ s ∈ Finset.range T0, |g s|, fun t => ?_⟩
  · rintro y ⟨t, rfl⟩
    by_cases ht : t ≤ T0
    · calc -(∑ s ∈ Finset.range t, g s)
          ≤ |∑ s ∈ Finset.range t, g s| := neg_le_abs _
        _ ≤ ∑ s ∈ Finset.range t, |g s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.range T0, |g s| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.2 ht)
              (fun s _ _ => abs_nonneg _)
    · have h := havg t (by omega)
      have ht0 : (0 : ℝ) ≤ t := by positivity
      have hsumabs : (0 : ℝ)
          ≤ ∑ s ∈ Finset.range T0, |g s| :=
        Finset.sum_nonneg (fun s _ => abs_nonneg _)
      nlinarith [mul_nonneg hc.le ht0]
  · by_cases ht : t ≤ T0
    · have h1 : |∑ s ∈ Finset.range t, g s|
          ≤ ∑ s ∈ Finset.range T0, |g s| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 ht)
            (fun s _ _ => abs_nonneg _))
      linarith [neg_abs_le (∑ s ∈ Finset.range t, g s)]
    · have h := havg t (by omega)
      have ht0 : (0 : ℝ) ≤ t := by positivity
      have hsumabs : (0 : ℝ)
          ≤ ∑ s ∈ Finset.range T0, |g s| :=
        Finset.sum_nonneg (fun s _ => abs_nonneg _)
      nlinarith [mul_nonneg hc.le ht0]

#print axioms ViabilityForever.average_rent_sufficient

/-- **Constant case recovers Stage 1139.** At constant total
outflow rate and constant net receipts, forever-viability forces
the replacement cap and upkeep inequalities, the constant
replacement path is viable forever when upkeep is paid, and the
inequalities are OWRV kernel non-emptiness (`sustainable_iff`).
Cited from Stage 1156, not re-derived. -/
theorem constant_case_forever {δ g r X : ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hrate : ∀ t, δw t + δr t + δo t = δ)
    (hcapex : ∀ t, b.capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, b.financeIn t = 0 ∧ b.distributions t = 0)
    (hnetg : ∀ t, b.receipts t + b.resaleProceeds t - b.inputCost t
      - b.wages t - b.maintenance t = g)
    (hclear : ∀ t, Clearing t) (hKc0 : Kc 0 = B)
    (hcash0 : b.cash0 = 0) (hcap : ∀ t, I t ≤ r) :
    (ViableForever b Kc I δw δr δo Clearing B →
      δ * B ≤ r ∧ q * δ * B ≤ g) ∧
    (q * δ * B ≤ g → (∀ t, Kc t = B) → (∀ t, I t = δ * B) →
      (∀ t, b.reserve t ≤ b.cash t) →
      ViableForever b Kc I δw δr δo Clearing B) ∧
    (0 < q → 0 ≤ δ * B → 0 ≤ X → 0 ≤ r →
      ((OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty ↔
        δ * B ≤ r ∧ q * (δ * B) ≤ g)) := by
  have hconst := ComputeProjectViabilityPath.constant_case_1139
    (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
    (δo := δo) (Clearing := Clearing) (q := q) (B := B)
    (δ := δ) (g := g) (r := r) (X := X)
    hKc hrate hcapex hq hfin hnetg hclear hKc0 hcash0 hcap
  exact ⟨fun h => hconst.1 h, fun h1 h2 h3 h4 =>
    hconst.2.1 h1 h2 h3 h4, hconst.2.2⟩

#print axioms ViabilityForever.constant_case_forever

/-- The budget shifted to start at date `t₀`: every flow line
re-dated, opening cash and reserve the dated stocks at `t₀`. The
post-shock and post-recovery system is this budget with shifted
paths. -/
def shiftBudget (b : ComputeFirmBudgetPath.Budget) (t₀ : ℕ) :
    ComputeFirmBudgetPath.Budget where
  receipts := fun t => b.receipts (t + t₀)
  resaleProceeds := fun t => b.resaleProceeds (t + t₀)
  financeIn := fun t => b.financeIn (t + t₀)
  inputCost := fun t => b.inputCost (t + t₀)
  wages := fun t => b.wages (t + t₀)
  maintenance := fun t => b.maintenance (t + t₀)
  capex := fun t => b.capex (t + t₀)
  distributions := fun t => b.distributions (t + t₀)
  reserveIn := fun t => b.reserveIn (t + t₀)
  reserveDraw := fun t => b.reserveDraw (t + t₀)
  cash0 := b.cash t₀
  reserve0 := b.reserve t₀

#print axioms ViabilityForever.shiftBudget

/-- Shifting re-dates net flow, cash and reserve exactly. -/
theorem shiftBudget_paths (b : ComputeFirmBudgetPath.Budget)
    (t₀ t : ℕ) :
    (shiftBudget b t₀).net t = b.net (t + t₀) ∧
    (shiftBudget b t₀).cash t = b.cash (t + t₀) ∧
    (shiftBudget b t₀).reserve t = b.reserve (t + t₀) := by
  have hnetall : ∀ s : ℕ, (shiftBudget b t₀).net s
      = b.net (s + t₀) := fun s => rfl
  refine ⟨hnetall t, ?_, ?_⟩
  · show b.cash t₀ + ∑ s ∈ Finset.range t,
        (shiftBudget b t₀).net s = b.cash (t + t₀)
    rw [Finset.sum_congr rfl (fun s _ => hnetall s)]
    show (b.cash0 + ∑ s ∈ Finset.range t₀, b.net s)
        + ∑ s ∈ Finset.range t, b.net (s + t₀)
      = b.cash0 + ∑ s ∈ Finset.range (t + t₀), b.net s
    have hcomm : ∀ s ∈ Finset.range t, b.net (t₀ + s)
        = b.net (s + t₀) :=
      fun s _ => by rw [add_comm]
    rw [show t + t₀ = t₀ + t from by ring, Finset.sum_range_add,
      Finset.sum_congr rfl hcomm]
    ring
  · show b.reserve t₀ + ∑ s ∈ Finset.range t,
        ((shiftBudget b t₀).reserveIn s
          - (shiftBudget b t₀).reserveDraw s)
      = b.reserve (t + t₀)
    show (b.reserve0 + ∑ s ∈ Finset.range t₀,
          (b.reserveIn s - b.reserveDraw s))
        + ∑ s ∈ Finset.range t,
          (b.reserveIn (s + t₀) - b.reserveDraw (s + t₀))
      = b.reserve0 + ∑ s ∈ Finset.range (t + t₀),
          (b.reserveIn s - b.reserveDraw s)
    have hcomm : ∀ s ∈ Finset.range t,
        (b.reserveIn (t₀ + s) - b.reserveDraw (t₀ + s))
          = (b.reserveIn (s + t₀) - b.reserveDraw (s + t₀)) :=
      fun s _ => by rw [add_comm]
    rw [show t + t₀ = t₀ + t from by ring, Finset.sum_range_add,
      Finset.sum_congr rfl hcomm]
    ring

#print axioms ViabilityForever.shiftBudget_paths

/-- Viability transports to the shifted system. -/
theorem viable_shift {t₀ T : ℕ}
    (h : ComputeProjectViabilityPath.Viable b Kc I δw δr δo
      Clearing B (t₀ + T)) :
    ComputeProjectViabilityPath.Viable (shiftBudget b t₀)
      (fun t => Kc (t + t₀)) (fun t => I (t + t₀))
      (fun t => δw (t + t₀)) (fun t => δr (t + t₀))
      (fun t => δo (t + t₀)) (fun t => Clearing (t + t₀)) B T := by
  refine ⟨fun t ht => h.1 (t + t₀) (by omega),
    fun t ht => h.2.1 (t + t₀) (by omega), fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [(shiftBudget_paths b t₀ t).2.1]
    exact h.2.2.1 (t + t₀) (by omega)
  · rw [(shiftBudget_paths b t₀ t).2.2,
      (shiftBudget_paths b t₀ t).2.1]
    exact h.2.2.2 (t + t₀) (by omega)

#print axioms ViabilityForever.viable_shift

/-- **NEGATIVE: a shock below upkeep kills forever-viability.**
From date `t₀` net upkeep stays above a positive floor `s` — rent
permanently below upkeep, the dated form of Stage 1139's
`c' − u < q·δh`. Then viability fails at some finite date after
the shock from any finite reserve, with the explicit bound
`cash t₀ + q·(Kc t₀ − B) < T·s`: invest at the requirement and
cash fails, cut investment and capacity fails, and the bound
prices both legs together. A reserve delays the date; it does not
change the sign. -/
theorem shock_below_upkeep_kills_forever
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hcapex : ∀ t, b.capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, b.financeIn t = 0 ∧ b.distributions t = 0)
    {s : ℝ} (hs : 0 < s) (t₀ : ℕ)
    (hshock : ∀ t ≥ t₀, s
      ≤ ComputeProjectViabilityPath.netUpkeep b Kc δw δr δo q t) :
    ∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable b Kc I δw δr δo
        Clearing B (t₀ + T) ∧
      b.cash t₀ + q * (Kc t₀ - B) < T * s := by
  have hKc' : ∀ t, (fun t => Kc (t + t₀)) (t + 1)
      = (1 - ((fun t => δw (t + t₀)) t
          + (fun t => δr (t + t₀)) t
          + (fun t => δo (t + t₀)) t))
        * (fun t => Kc (t + t₀)) t + (fun t => I (t + t₀)) t := by
    intro t
    have h := hKc (t + t₀)
    show Kc (t + 1 + t₀)
        = (1 - (δw (t + t₀) + δr (t + t₀) + δo (t + t₀)))
          * Kc (t + t₀) + I (t + t₀)
    rwa [show t + 1 + t₀ = t + t₀ + 1 from by ring]
  obtain ⟨T, hT, hbound⟩ :=
    ComputeProjectViabilityPath.finite_reserve_negative_upkeep
      (b := shiftBudget b t₀) (Kc := fun t => Kc (t + t₀))
      (I := fun t => I (t + t₀)) (δw := fun t => δw (t + t₀))
      (δr := fun t => δr (t + t₀)) (δo := fun t => δo (t + t₀))
      (Clearing := fun t => Clearing (t + t₀)) (q := q) (B := B)
      (s := s) hKc' (fun t => hcapex (t + t₀)) hq
      (fun t => hfin (t + t₀)) hs
      (fun t => hshock (t + t₀) (by omega))
  refine ⟨T, fun hv => hT (viable_shift hv), ?_⟩
  have hcash0 : (shiftBudget b t₀).cash0 = b.cash t₀ := rfl
  rw [hcash0] at hbound
  simpa using hbound

#print axioms ViabilityForever.shock_below_upkeep_kills_forever

/-- **The constant-case kernel form of the shock.** After an
obsolescence shock cutting net rent below upkeep, the OWRV kernel
is empty: no start is sustainable. Stage 1139 cited. -/
theorem shock_kernel_empty {δh X c' u r : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δh) (hB : 0 < B) (hX : 0 ≤ X)
    (hr : 0 ≤ r) (hshock : c' - u < q * δh) :
    OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q (δh * B) r X ((c' - u) * B))
      = ∅ :=
  OWRVUpkeepBridge.obsolete_unsustainable (q := q) (δh := δh)
    (B := B) (r := r) (X := X) (c' := c') (u := u)
    hq hδ hB hX hr hshock

#print axioms ViabilityForever.shock_kernel_empty

/-- **Recovery, then forever.** Viability through the re-entry
date `t₀` plus forever-viability of the shifted post-recovery
system gives forever-viability of the whole path. This closes the
one-date, supplied-reserve gap in Stage 1246's kernel re-entry:
post-recovery viability is the cumulative criterion itself, not an
assumed reserve. Stage 1205's boundary is retained: under repeated
bad states the stock is driven below any target above the
investment bound, so recovery-then-forever needs the post-recovery
criterion, not recovery alone. -/
theorem recovery_then_forever {t₀ : ℕ}
    (hpre : ∀ t ≤ t₀, Clearing t ∧ B ≤ Kc t ∧ 0 ≤ b.cash t
      ∧ b.reserve t ≤ b.cash t)
    (hpost : ViableForever (shiftBudget b t₀)
      (fun t => Kc (t + t₀)) (fun t => I (t + t₀))
      (fun t => δw (t + t₀)) (fun t => δr (t + t₀))
      (fun t => δo (t + t₀)) (fun t => Clearing (t + t₀)) B) :
    ViableForever b Kc I δw δr δo Clearing B ∧
    ∀ {S : Type*} [Fintype S]
      (tech : ComputeTechnologyMarkovShocks.TechShock S)
      (π : StochasticComputeCapitalPolicy.Policy S)
      (h : ℕ → S) (Kc0 I δbad Kstar : ℝ),
      0 < δbad → δbad ≤ 1 →
      (∀ t, δbad ≤ ComputeTechnologyMarkovShocks.δcS tech (h t)
        ∧ ComputeTechnologyMarkovShocks.δcS tech (h t) ≤ 1) →
      (∀ s Kc, 0 ≤ π s Kc ∧ π s Kc ≤ I) →
      0 ≤ Kc0 → I / δbad < Kstar →
      (∀ t, 0 ≤ StochasticComputeCapitalPolicy.pathKc tech π h
            Kc0 t ∧
          StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
            ≤ I / δbad + (1 - δbad) ^ t * (Kc0 - I / δbad)) ∧
        ∃ t, StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
          < Kstar := by
  refine ⟨fun T => ?_,
    fun tech π h Kc0 I δbad Kstar h1 h2 h3 h4 h5 h6 =>
      PostShockComputeRecovery.repeated_shocks_no_recovery
        tech π h Kc0 I δbad Kstar h1 h2 h3 h4 h5 h6⟩
  by_cases hT : T ≤ t₀
  · exact ⟨fun t ht => (hpre t (by omega)).1,
      fun t ht => (hpre t (by omega)).2.1,
      fun t ht => (hpre t (by omega)).2.2.1,
      fun t ht => (hpre t (by omega)).2.2.2⟩
  · have hshift := hpost (T - t₀)
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · by_cases ht0 : t ≤ t₀
      · exact (hpre t ht0).1
      · have h : Clearing (t - t₀ + t₀) :=
          hshift.1 (t - t₀) (by omega)
        rwa [show t - t₀ + t₀ = t from by omega] at h
    · by_cases ht0 : t ≤ t₀
      · exact (hpre t ht0).2.1
      · have h : B ≤ Kc (t - t₀ + t₀) :=
          hshift.2.1 (t - t₀) (by omega)
        rwa [show t - t₀ + t₀ = t from by omega] at h
    · by_cases ht0 : t ≤ t₀
      · exact (hpre t ht0).2.2.1
      · have h := hshift.2.2.1 (t - t₀) (by omega)
        rw [(shiftBudget_paths b t₀ (t - t₀)).2.1,
          show t - t₀ + t₀ = t from by omega] at h
        exact h
    · by_cases ht0 : t ≤ t₀
      · exact (hpre t ht0).2.2.2
      · have h := hshift.2.2.2 (t - t₀) (by omega)
        rw [(shiftBudget_paths b t₀ (t - t₀)).2.2,
          (shiftBudget_paths b t₀ (t - t₀)).2.1,
          show t - t₀ + t₀ = t from by omega] at h
        exact h

#print axioms ViabilityForever.recovery_then_forever

/-- **The infinite kernel, characterised.** Membership is the
floor, non-negative goods stock, and reserve covering every prefix
deficit. When deficits are bounded that last clause is reserve at
least `prefixDeficit f`; when they are unbounded the kernel is
empty — no finite reserve is viable forever. The state type's
limits are named: Stage 1204's `s` field is inert and its goods
stock static, so forward invariance is proved for the reserve and
stock legs along the dated flow, not for a full state transition
the base does not have. -/
theorem infinite_kernel_characterised {S : Type*} (f : ℕ → ℝ) :
    (∀ x : ComputeSystemViability.SystemState S,
      x ∈ InfiniteKernel f B ↔
        B ≤ x.Kc ∧ 0 ≤ x.K ∧
          ∀ t, 0 ≤ x.reserve + ∑ s ∈ Finset.range t, f s) ∧
    (BddAbove (Set.range fun t => -(∑ s ∈ Finset.range t, f s)) →
      ∀ x : ComputeSystemViability.SystemState S,
        x ∈ InfiniteKernel f B ↔
          B ≤ x.Kc ∧ 0 ≤ x.K ∧ prefixDeficit f ≤ x.reserve) ∧
    (¬ BddAbove (Set.range fun t =>
        -(∑ s ∈ Finset.range t, f s)) →
      InfiniteKernel (S := S) f B = ∅) ∧
    (∀ x : ComputeSystemViability.SystemState S,
      x ∈ InfiniteKernel f B →
      {x with reserve := x.reserve + f 0}
        ∈ InfiniteKernel (fun t => f (t + 1)) B) := by
  have hmem : ∀ (g : ℕ → ℝ)
      (x : ComputeSystemViability.SystemState S),
      x ∈ InfiniteKernel g B ↔
        B ≤ x.Kc ∧ 0 ≤ x.K ∧
          ∀ t, 0 ≤ x.reserve + ∑ s ∈ Finset.range t, g s := by
    intro g x
    constructor
    · intro hx
      have hxT : ∀ T, x ∈ ComputeSystemViability.ViabilityKernel
          g B T := fun T => Set.mem_iInter.1 hx T
      exact ⟨(hxT 0).1, (hxT 0).2.1,
        fun t => (hxT t).2.2 t le_rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact Set.mem_iInter.2 (fun T => ⟨h1, h2,
        fun t _ => h3 t⟩)
  refine ⟨hmem f, fun hbdd x => ?_, fun hunbdd => ?_,
    fun x hx => ?_⟩
  · rw [hmem f x]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2,
        ((reserve_criterion f x.reserve).1 h3).2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2,
        (reserve_criterion f x.reserve).2 ⟨hbdd, h3⟩⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hunbdd
      ((reserve_criterion f x.reserve).1 ((hmem f x).1 hx).2.2).1
  · rw [hmem f x] at hx
    rw [hmem (fun t => f (t + 1))
      {x with reserve := x.reserve + f 0}]
    refine ⟨hx.1, hx.2.1, fun t => ?_⟩
    have h := hx.2.2 (t + 1)
    rw [Finset.sum_range_succ'] at h
    show 0 ≤ x.reserve + f 0
      + ∑ s ∈ Finset.range t, f (s + 1)
    linarith

#print axioms ViabilityForever.infinite_kernel_characterised

/-- **Governance cost preserves forever-viability exactly when it
fits the slack at every date.** Stage 1246's finite-horizon iff at
all horizons: a non-negative dated governance cost path booked on
maintenance preserves forever-viability exactly when the original
system is viable forever and cumulative cost never exceeds
`viabilitySlack`. -/
theorem governance_cost_preserves_forever (c : ℕ → ℝ)
    (hc : ∀ t, 0 ≤ c t) :
    ViableForever (ComputeEquilibriumViability.governanceBudget b c)
        Kc I δw δr δo Clearing B ↔
      ViableForever b Kc I δw δr δo Clearing B ∧
        ∀ t, ∑ s ∈ Finset.range t, c s
          ≤ ComputeEquilibriumViability.viabilitySlack b t := by
  have hiff : ∀ T,
      ComputeProjectViabilityPath.Viable
          (ComputeEquilibriumViability.governanceBudget b c)
          Kc I δw δr δo Clearing B T ↔
        ComputeProjectViabilityPath.Viable b Kc I δw δr δo
            Clearing B T ∧
          ∀ t ≤ T, ∑ s ∈ Finset.range t, c s
            ≤ ComputeEquilibriumViability.viabilitySlack b t :=
    fun T => (ComputeEquilibriumViability.governance_decision_preserves_viability.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Fin 1) (ι := Fin 1)
      b Kc I δw δr δo
      Clearing B T c hc).1
  constructor
  · intro h
    exact ⟨fun T => ((hiff T).1 (h T)).1,
      fun t => ((hiff t).1 (h t)).2 t le_rfl⟩
  · rintro ⟨h1, h2⟩ T
    exact (hiff T).2 ⟨h1 T, fun t _ => h2 t⟩

#print axioms ViabilityForever.governance_cost_preserves_forever

/-- The witness budget: dated rent `3 + (1/2)^t` on receipts,
maintenance `1`, capex `1` (hardware price `1`, investment `1`),
no other flows, opening cash and reserve zero. Net flow is
`1 + (1/2)^t`, non-constant and always positive. -/
noncomputable def witnessBudget : ComputeFirmBudgetPath.Budget where
  receipts := fun t => 3 + (1 / 2 : ℝ) ^ t
  resaleProceeds := fun _ => 0
  financeIn := fun _ => 0
  inputCost := fun _ => 0
  wages := fun _ => 0
  maintenance := fun _ => 1
  capex := fun _ => 1
  distributions := fun _ => 0
  reserveIn := fun _ => 0
  reserveDraw := fun _ => 0
  cash0 := 0
  reserve0 := 0

#print axioms ViabilityForever.witnessBudget

/-- The shocked witness budget: rent collapses to zero from date
`2`, everything else as `witnessBudget`. Net upkeep from date `2`
is `2`, permanently above the floor `1`. -/
noncomputable def witnessBudgetShocked : ComputeFirmBudgetPath.Budget where
  receipts := fun t => if t < 2 then 3 + (1 / 2 : ℝ) ^ t else 0
  resaleProceeds := fun _ => 0
  financeIn := fun _ => 0
  inputCost := fun _ => 0
  wages := fun _ => 0
  maintenance := fun _ => 1
  capex := fun _ => 1
  distributions := fun _ => 0
  reserveIn := fun _ => 0
  reserveDraw := fun _ => 0
  cash0 := 0
  reserve0 := 0

#print axioms ViabilityForever.witnessBudgetShocked

/-- **Non-vacuity witness.** Constant compute stock `Kc = 4` at
floor `B = 4`, wear rate `1/4`, investment `1` exactly replacing
wear, clearing at every date. The witness budget is viable
forever by `rent_covers_upkeep_dated` with rent `3 + (1/2)^t` and
upkeep `2`; the reserve criterion is met exactly at the summable
deficit path (`prefixDeficit = 2`, reserve `2`); and the shocked
budget, rent zero from date `2`, fails viability at a finite date
by `shock_below_upkeep_kills_forever` with floor `s = 1`. Every
hypothesis of the headline, rent and shock theorems is discharged
on these numbers, so none of them is vacuous. -/
theorem viability_forever_witness :
    ViableForever witnessBudget (fun _ => 4) (fun _ => 1)
        (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 ∧
    prefixDeficit (fun s => (-(1 / 2 : ℝ) ^ s)) = 2 ∧
    (∀ t, 0 ≤ 2 + ∑ s ∈ Finset.range t, (-(1 / 2 : ℝ) ^ s)) ∧
    ∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        witnessBudgetShocked (fun _ => 4) (fun _ => 1)
        (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 (2 + T) ∧
      witnessBudgetShocked.cash 2 + 1 * ((fun _ => (4 : ℝ)) 2 - 4)
        < T * 1 := by
  have hKc : ∀ t, (fun _ => (4 : ℝ)) (t + 1)
      = (1 - ((fun _ => (1 / 4 : ℝ)) t + (fun _ => (0 : ℝ)) t
          + (fun _ => (0 : ℝ)) t)) * (fun _ => (4 : ℝ)) t
        + (fun _ => (1 : ℝ)) t := by
    intro t
    norm_num
  refine ⟨?_, deficit_boundary_cases.2.2.1,
    deficit_boundary_cases.1, ?_⟩
  · refine rent_covers_upkeep_dated
      (b := witnessBudget) (Kc := fun _ => 4) (I := fun _ => 1)
      (δw := fun _ => 1 / 4) (δr := fun _ => 0) (δo := fun _ => 0)
      (Clearing := fun _ => True) (B := 4)
      (fun t => 3 + (1 / 2 : ℝ) ^ t) (fun _ => 2) hKc
      (fun t => by
        show (3 + (1 / 2 : ℝ) ^ t) + 0 + 0 - 0 - 0 - 1 - 1 - 0
            = (3 + (1 / 2 : ℝ) ^ t) - 2
        ring)
      (fun t => by
        show -(0 : ℝ) ≤ ∑ s ∈ Finset.range t,
            ((3 + (1 / 2 : ℝ) ^ s) - 2)
        have hterm : ∀ s ∈ Finset.range t,
            (0 : ℝ) ≤ (3 + (1 / 2 : ℝ) ^ s) - 2 := by
          intro s _
          have hpos : (0 : ℝ) < (1 / 2) ^ s := by positivity
          linarith
        have h := Finset.sum_nonneg hterm
        linarith)
      (fun t => by
        have hshort : ∀ s : ℕ,
            ComputeReplacementPolicy.shortfall (fun _ => 4)
                (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
                (fun _ => 0) s = 0 := by
          intro s
          show (1 / 4 + 0 + 0) * 4 - 1 = 0
          norm_num
        rw [Finset.sum_congr rfl (fun s _ => hshort s)]
        simp)
      (fun _ => trivial)
      (fun t => by
        show (0 : ℝ) + ∑ s ∈ Finset.range t, ((0 : ℝ) - 0)
            ≤ 0 + ∑ s ∈ Finset.range t,
              ((3 + (1 / 2 : ℝ) ^ s) + 0 + 0 - 0 - 0 - 1 - 1 - 0)
        have hterm : ∀ s ∈ Finset.range t,
            (0 : ℝ) ≤ (3 + (1 / 2 : ℝ) ^ s) + 0 + 0 - 0 - 0
              - 1 - 1 - 0 := by
          intro s _
          have hpos : (0 : ℝ) < (1 / 2) ^ s := by positivity
          linarith
        have h := Finset.sum_nonneg hterm
        have hzero : ∑ s ∈ Finset.range t, ((0 : ℝ) - 0) = 0 := by
          simp
        rw [hzero]
        simpa using h)
  · exact shock_below_upkeep_kills_forever
      (b := witnessBudgetShocked) (Kc := fun _ => 4)
      (I := fun _ => 1) (δw := fun _ => 1 / 4) (δr := fun _ => 0)
      (δo := fun _ => 0) (Clearing := fun _ => True) (q := 1)
      (B := 4) (s := 1) hKc
      (fun t => by show (1 : ℝ) = 1 * 1; norm_num) (by norm_num)
      (fun t => ⟨rfl, rfl⟩) (by norm_num) 2
      (fun t ht => by
        show (1 : ℝ) ≤ 1 + 1 * ((1 / 4 + 0 + 0) * 4)
            + 0 + 0
            - (if t < 2 then 3 + (1 / 2 : ℝ) ^ t else 0) - 0
        rw [ite_eq_right (by omega : ¬ t < 2)]
        norm_num)

#print axioms ViabilityForever.viability_forever_witness

end ViabilityForever
