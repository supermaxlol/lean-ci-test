/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticComputeSolvency
import ComputeNetworkShockPropagation

/-!
# Compute system viability (Stage 1204)

Stages 1156 and 1192 treated viability and solvency for one project and
one budget. This stage lifts both to the joint system: a finite family
of project budgets (operators, pool, household-facing legs, as supplied)
plus one shared reserve, one aggregate capacity path and one clearing
condition. The aggregate is itself a Stage 1149 `Budget`, formed
componentwise, with the shared reserve entering aggregate cash exactly
once — the register discipline of Stage 1148 applied to viability: a
reserve counted per project would overstate the system's buffer by the
number of projects.

**Supplied:** the family of budgets, the shared reserve, the aggregate
capacity/investment/outflow paths, the clearing condition, the capacity
floor, the shock law where a quantifier needs one, and the horizon.
**Derived:** the aggregate budget and its net/cash/reserve paths, the
cumulative criterion, the quantifier chain at system level, the
project/system separation in both directions, kernel monotonicity, the
persistent-upkeep exit, the Stage 1139 constant-case boundary, and the
financeability form.

* `sysBudget_net`, `sysBudget_cash`, `sysBudget_reserve`: aggregation is
  exact accounting. Aggregate net flow is the sum of project net flows;
  aggregate cash is the shared reserve plus the sum of project cash
  paths; aggregate reserve earmarking is the shared reserve plus the sum
  of project earmarkings. Nothing is created by aggregation and the
  shared reserve is counted once.
* `system_viable_iff_cumulative` (headline): pathwise system viability
  to horizon `T` is clearing, the cumulative capacity-shortfall bound of
  Stage 1156, and one cumulative cash inequality — opening project cash
  plus the shared reserve plus cumulative aggregate net flow stays
  non-negative on every prefix — plus aggregate reserve integrity.
  Stage 1156 `viable_iff_cumulative` applied to the aggregate budget.
* `quantifier_chain_system`: pathwise system viability implies
  stationary-law solvency, expected solvency and zero insolvent mass
  for closing aggregate cash under any law (Stage 1192
  `implication_chain` lifted). The converses fail by Stage 1192's own
  examples, embedded unchanged: expected solvency with insolvent mass
  `1 / 2`, and law solvency on a support that never visits the insolvent
  state.
* `project_vs_system`: neither direction of project/system viability
  holds in general. (a) A two-project system is viable over the horizon
  while one project is not: the other project's surplus absorbs its
  deficit in aggregate cash, which is what a pool/reserve leg does
  (Stages 1198/1199 enter through the supplied budgets). (b) Every
  project is law-solvent under a law concentrated on the good state,
  yet aggregate cash is negative on the bad history, so the system is
  not pathwise solvent; Stage 1203
  `local_viability_not_system_viability` is the network form of the
  same separation (propagation binds aggregate capacity while node
  cash holds), and Stage 1202 common-mode failure is the correlated
  mechanism behind the bad history. Both directions are exhibited, not
  asserted.
* `kernel_monotone`: the finite-horizon viability kernel — states
  `(Kc, K, reserve, s)` at or above the capacity floor with non-negative
  goods stock whose reserve covers every cumulative prefix deficit of
  the supplied system net flow — shrinks in the horizon and grows in
  reserve and in initial stocks.
* `kernel_exit_persistent`, `kernel_empty_persistent`: persistent
  negative system net flow empties every kernel eventually: each state
  exits at some finite horizon, with the reserve bound explicit; at
  project level this is Stage 1156 `finite_reserve_negative_upkeep`
  applied to the aggregate budget, so no shared reserve, however large,
  defeats permanently positive net upkeep. "Kernel empty" is therefore
  stated in its correct form — no state survives all horizons — not as
  emptiness at a fixed horizon, which a large reserve always defeats.
* `owrv_bridge_system`: the constant-parameter case recovers Stage 1139
  at system level. Viability over every horizon forces the replacement
  cap and upkeep inequalities `δ * B ≤ r`, `q * δ * B ≤ g`; the
  constant replacement path is viable when upkeep is paid; the two
  inequalities are exactly non-emptiness of the OWRV kernel
  (`sustainable_iff`); at competitive rent `g = q * (δ + ρ) * B` the
  kernel is non-empty (`competitive_sustainable`); and an obsolescence
  shock cutting net rent below upkeep empties the kernel
  (`obsolete_unsustainable`) — the obsolescence state shrinks the
  system kernel to nothing in the constant case.
* `viable_financeable_system`: system viability is equivalent to
  clearing, the capacity floor, aggregate reserve integrity, and the
  exact subscription inequality of Stage 1156 `viable_financeable` on
  aggregate net flow, with aggregate finance-in identically zero when
  every project's is: replacement is financeable from receipts plus the
  shared reserve, with no external funds hidden in the aggregate. The
  recognised-receipts leg that would certify those receipts is Stage
  B2's, cited in the stage note, not restated here.
* `expected_viability_not_viability` (NEGATIVE): positive expected
  closing cash, insolvent mass `1 / 2`, failure of law solvency and of
  pathwise solvency, and every state exiting the kernel of a
  persistently negative system flow at some finite horizon. Expected
  viability is not viability; the failure statement is in mass and
  finite-horizon form, with no almost-sure claim (no measure on
  histories is constructed).
* `viability_not_welfare` (NEGATIVE): for every `ε > 0` there is a
  system viable over every horizon whose household consumption path is
  identically zero, hence below `ε` at every date: receipts are hoarded
  as cash and the viability conditions — clearing, floor, solvency,
  reserve integrity — impose no consumption floor. Viability is a
  constraint set, not an objective; ranking viable systems is Stage
  1206.
* `singleton_recovers`: a one-project system with zero shared reserve
  is Stage 1156 viability of that project, exactly. The system layer
  contains the project layer.

**Built on.** Stage 1156 (`Viable`, `viable_iff_cumulative`,
`viable_financeable`, `finite_reserve_negative_upkeep`,
`constant_case_1139`), Stage 1192 (`PathwiseSolvent`, `LawSolvent`,
`ExpectedSolvent`, `insolventMass`, `implication_chain`,
`expected_solvent_not_pathwise`, `law_solvent_not_pathwise`,
`budgetOf`), Stage 1139 (`sustainable_iff`, `competitive_sustainable`,
`obsolete_unsustainable`, `projectSys`), Stage 1203
(`local_viability_not_system_viability`), Stage 1149 (`Budget` and its
cash/reserve accounting). Stages 1198/1199 are not imported: pool
funding and reserve sizing enter through the supplied project budgets
and the shared reserve, and importing them would add no theorem used
here. Stage 1195 is not cited; no stationary law for capital is used.

**Status: PARTIAL.** Finite horizon throughout; the kernel is the
cumulative-criterion kernel for a supplied net-flow path, not an
infinite-horizon viability kernel computed from a policy class, and
almost-sure survival is open (OWRV `InfiniteSurvival` is the external
benchmark, not imported as a claim). The policy/policy-class existence
form of system viability is represented by the supplied paths and
budgets: which policies generate them is not derived. Household
optimisation, dispatch and pool participation are inside the supplied
budgets, not re-derived; the separation examples are finite and exact
but small.

**Not claimed.** Infinite-horizon or almost-sure system viability, a
stationary distribution for system stocks, welfare ranking of viable
systems (Stage 1206), recovery dynamics (Stage 1205), any real-economy
number.
-/

namespace ComputeSystemViability

open scoped BigOperators
open Finset ComputeFirmBudgetPath ComputeProjectViabilityPath
  StochasticComputeSolvency

/-- A system state: compute stock, goods stock, shared reserve, and the
current shock state. -/
structure SystemState (S : Type*) where
  Kc : ℝ
  K : ℝ
  reserve : ℝ
  s : S

/-- The aggregate budget of a finite family of project budgets plus one
shared reserve `R`. Every flow line aggregates componentwise; opening
cash and opening reserve earmarking each gain `R` exactly once. -/
def sysBudget {J : Type*} [Fintype J] (b : J → Budget) (R : ℝ) :
    Budget where
  receipts := fun t => ∑ j, (b j).receipts t
  resaleProceeds := fun t => ∑ j, (b j).resaleProceeds t
  financeIn := fun t => ∑ j, (b j).financeIn t
  inputCost := fun t => ∑ j, (b j).inputCost t
  wages := fun t => ∑ j, (b j).wages t
  maintenance := fun t => ∑ j, (b j).maintenance t
  capex := fun t => ∑ j, (b j).capex t
  distributions := fun t => ∑ j, (b j).distributions t
  reserveIn := fun t => ∑ j, (b j).reserveIn t
  reserveDraw := fun t => ∑ j, (b j).reserveDraw t
  cash0 := (∑ j, (b j).cash0) + R
  reserve0 := (∑ j, (b j).reserve0) + R

/-- **Aggregation is exact on net flow.** -/
theorem sysBudget_net {J : Type*} [Fintype J] (b : J → Budget)
    (R : ℝ) (t : ℕ) :
    (sysBudget b R).net t = ∑ j, (b j).net t := by
  show (∑ j, (b j).receipts t) + (∑ j, (b j).resaleProceeds t)
      + (∑ j, (b j).financeIn t) - (∑ j, (b j).inputCost t)
      - (∑ j, (b j).wages t) - (∑ j, (b j).maintenance t)
      - (∑ j, (b j).capex t) - (∑ j, (b j).distributions t)
    = ∑ j, ((b j).receipts t + (b j).resaleProceeds t
      + (b j).financeIn t - (b j).inputCost t - (b j).wages t
      - (b j).maintenance t - (b j).capex t - (b j).distributions t)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Aggregate cash is the shared reserve, counted once, plus project
cash.** -/
theorem sysBudget_cash {J : Type*} [Fintype J] (b : J → Budget)
    (R : ℝ) (t : ℕ) :
    (sysBudget b R).cash t = R + ∑ j, (b j).cash t := by
  show ((∑ j, (b j).cash0) + R)
      + ∑ s ∈ Finset.range t, (sysBudget b R).net s
    = R + ∑ j, ((b j).cash0 + ∑ s ∈ Finset.range t, (b j).net s)
  rw [Finset.sum_congr rfl (fun s _ => sysBudget_net b R s),
    Finset.sum_add_distrib, Finset.sum_comm]
  ring

/-- **Aggregate reserve earmarking is the shared reserve, counted once,
plus project earmarkings.** -/
theorem sysBudget_reserve {J : Type*} [Fintype J] (b : J → Budget)
    (R : ℝ) (t : ℕ) :
    (sysBudget b R).reserve t = R + ∑ j, (b j).reserve t := by
  show ((∑ j, (b j).reserve0) + R)
      + ∑ s ∈ Finset.range t,
          ((sysBudget b R).reserveIn s - (sysBudget b R).reserveDraw s)
    = R + ∑ j, ((b j).reserve0
        + ∑ s ∈ Finset.range t, ((b j).reserveIn s
            - (b j).reserveDraw s))
  have hline : ∀ s : ℕ, (sysBudget b R).reserveIn s
        - (sysBudget b R).reserveDraw s
      = ∑ j, ((b j).reserveIn s - (b j).reserveDraw s) := by
    intro s
    show (∑ j, (b j).reserveIn s) - (∑ j, (b j).reserveDraw s) = _
    rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun s _ => hline s),
    Finset.sum_add_distrib, Finset.sum_comm]
  ring

/-- System viability to horizon `T`: Stage 1156 viability of the
aggregate budget against the aggregate capacity path, floor `B` and
clearing condition, with shared reserve `R`. -/
def SystemViable {J : Type*} [Fintype J] (b : J → Budget)
    (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (B R : ℝ)
    (T : ℕ) : Prop :=
  Viable (sysBudget b R) Kc I δw δr δo Clearing B T

/-- The finite-horizon viability kernel for a supplied system net-flow
path `f` and capacity floor `B`: states at or above the floor, with
non-negative goods stock, whose reserve covers every cumulative prefix
deficit of `f` to horizon `T`. -/
def ViabilityKernel {S : Type*} (f : ℕ → ℝ) (B : ℝ) (T : ℕ) :
    Set (SystemState S) :=
  {x | B ≤ x.Kc ∧ 0 ≤ x.K
    ∧ ∀ t ≤ T, 0 ≤ x.reserve + ∑ s ∈ Finset.range t, f s}

/-- Cash path of Stage 1192's one-line budget. -/
theorem budgetOf_cash' (f : ℕ → ℝ) (R0 : ℝ) (t : ℕ) :
    (budgetOf f R0).cash t = R0 + ∑ s ∈ Finset.range t, f s := by
  simp [budgetOf, Budget.cash, Budget.net]

/-- Reserve earmarking of Stage 1192's one-line budget is zero. -/
theorem budgetOf_reserve' (f : ℕ → ℝ) (R0 : ℝ) (t : ℕ) :
    (budgetOf f R0).reserve t = 0 := by
  simp [budgetOf, Budget.reserve]

/-- **System viability is a cumulative condition (headline).** Clearing,
the Stage 1156 cumulative capacity-shortfall bound, one cumulative cash
inequality with the shared reserve entering once, and aggregate reserve
integrity. -/
theorem system_viable_iff_cumulative {J : Type*} [Fintype J]
    (b : J → Budget) {Kc I δw δr δo : ℕ → ℝ}
    {Clearing : ℕ → Prop} {B R : ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (T : ℕ) :
    SystemViable b Kc I δw δr δo Clearing B R T ↔
      (∀ t < T, Clearing t) ∧
      (∀ t ≤ T, ∑ s ∈ Finset.range t,
          ComputeReplacementPolicy.shortfall Kc I δw δr δo s
        ≤ Kc 0 - B) ∧
      (∀ t ≤ T, 0 ≤ ((∑ j, (b j).cash0) + R)
        + ∑ s ∈ Finset.range t, ∑ j, (b j).net s) ∧
      ∀ t ≤ T, R + ∑ j, (b j).reserve t
        ≤ R + ∑ j, (b j).cash t := by
  have hiff := viable_iff_cumulative (b := sysBudget b R) (Kc := Kc)
    (I := I) (δw := δw) (δr := δr) (δo := δo) (Clearing := Clearing)
    (B := B) hKc T
  constructor
  · intro h
    have hc := hiff.mp h
    refine ⟨hc.1, hc.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · have h3 := hc.2.2.1 t ht
      rw [Finset.sum_congr rfl (fun s _ => sysBudget_net b R s)] at h3
      exact h3
    · have h4 := hc.2.2.2 t ht
      rw [sysBudget_reserve b R t, sysBudget_cash b R t] at h4
      exact h4
  · intro h
    refine hiff.mpr ⟨h.1, h.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · have h3 := h.2.2.1 t ht
      rw [Finset.sum_congr rfl (fun s _ => sysBudget_net b R s)]
      exact h3
    · rw [sysBudget_reserve b R t, sysBudget_cash b R t]
      exact h.2.2.2 t ht

/-- **The quantifier chain at system level.** Pathwise system viability
implies law solvency, expected solvency and zero insolvent mass for
closing aggregate cash; the converses fail by Stage 1192's examples,
embedded unchanged. -/
theorem quantifier_chain_system {S J : Type*} [Fintype S] [Fintype J]
    (b : (ℕ → S) → J → Budget)
    (Kc I δw δr δo : (ℕ → S) → ℕ → ℝ)
    (Clearing : (ℕ → S) → ℕ → Prop) (B R : ℝ) (T : ℕ)
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ) :
    ((∀ h, SystemViable (b h) (Kc h) (I h) (δw h) (δr h) (δo h)
        (Clearing h) B R T)
      → LawSolvent μ (fun s => (sysBudget (b (fun _ => s)) R).cash T)
        ∧ ExpectedSolvent μ
            (fun s => (sysBudget (b (fun _ => s)) R).cash T)
        ∧ insolventMass μ
            (fun s => (sysBudget (b (fun _ => s)) R).cash T) = 0) ∧
    (ExpectedSolvent (fun _ : Fin 2 => 1 / 2)
        (fun s => if s = 0 then (3 : ℝ) else -1)
      ∧ insolventMass (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then (3 : ℝ) else -1) = 1 / 2
      ∧ ¬ LawSolvent (fun _ : Fin 2 => 1 / 2)
          (fun s => if s = 0 then (3 : ℝ) else -1)) ∧
    (LawSolvent (fun s : Fin 2 => if s = 0 then (1 : ℝ) else 0)
        (fun s => if s = 0 then (3 : ℝ) else -1)
      ∧ ¬ PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1)) := by
  refine ⟨fun hv => ?_, ⟨expected_solvent_not_pathwise.1,
    expected_solvent_not_pathwise.2.2.1,
    expected_solvent_not_pathwise.2.2.2.1⟩,
    ⟨law_solvent_not_pathwise.1, law_solvent_not_pathwise.2.2.2⟩⟩
  have hlaw : LawSolvent μ
      (fun s => (sysBudget (b (fun _ => s)) R).cash T) := by
    intro s _
    have hv' : Viable (sysBudget (b (fun _ => s)) R) (Kc (fun _ => s))
        (I (fun _ => s)) (δw (fun _ => s)) (δr (fun _ => s))
        (δo (fun _ => s)) (Clearing (fun _ => s)) B T :=
      hv (fun _ => s)
    exact hv'.2.2.1 T le_rfl
  have hchain := implication_chain (S := S)
    (fun h _ => (sysBudget (b h) R).cash T)
    (fun s => (sysBudget (b (fun _ => s)) R).cash T)
    (fun s => ⟨fun _ => s, 0, rfl⟩) μ hμ
  exact ⟨hlaw, hchain.2.1 hlaw, hchain.2.2 hlaw⟩

/-- **Project viability and system viability are different statements,
in both directions.** (a) The system is viable while a project is not:
aggregate cash absorbs the failing project. (b) Every project is
law-solvent yet aggregate cash fails on the bad history; Stage 1203's
network separation is the propagation form of (b). -/
theorem project_vs_system :
    (∃ b : Fin 2 → Budget,
      SystemViable b (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => True) 0 0 1
        ∧ ¬ Viable (b 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1) ∧
    ((∀ _j : Fin 2,
        LawSolvent (fun s : Fin 2 => if s = 0 then (1 : ℝ) else 0)
          (fun s => if s = 0 then (1 : ℝ) else -1))
      ∧ ¬ PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ =>
            ∑ _j : Fin 2, (if h 0 = 0 then (1 : ℝ) else -1))
      ∧ ¬ ∀ (μ : Unit → ℝ) (cash : Unit → Unit → ℝ)
            (cap M : Unit → ℝ),
          (∀ j, LawSolvent μ (cash j))
            → StochasticComputeDispatch.shortfallMass μ cap M = 0) := by
  constructor
  · refine ⟨![budgetOf (fun _ => -1) 0, budgetOf (fun _ => 2) 0],
      ⟨fun _ _ => trivial, fun _ _ => le_rfl, ?_, ?_⟩, ?_⟩
    · intro t _
      rw [sysBudget_cash]
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, budgetOf_cash',
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    · intro t _
      rw [sysBudget_reserve, sysBudget_cash]
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, budgetOf_cash',
        budgetOf_reserve', Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      linarith
    · intro h
      have h1 := h.2.2.1 1 le_rfl
      simp only [Matrix.cons_val_zero, budgetOf_cash',
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      norm_num at h1
  · refine ⟨fun _j s hs => ?_, fun hpath => ?_,
      ComputeNetworkShockPropagation.local_viability_not_system_viability⟩
    · show 0 ≤ (if s = 0 then (1 : ℝ) else -1)
      by_cases hs0 : s = 0
      · rw [if_pos hs0]; norm_num
      · exfalso
        exact hs (by simp [hs0])
    · have h1 := hpath (fun _ => 1) 0
      have hne : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [Fin.sum_univ_two, if_neg hne] at h1
      norm_num at h1

/-- **Kernel monotonicity.** The kernel shrinks in the horizon and grows
in the reserve and in the initial stocks. -/
theorem kernel_monotone {S : Type*} (f : ℕ → ℝ) (B : ℝ)
    {T T' : ℕ} (hT : T' ≤ T) :
    ViabilityKernel (S := S) f B T ⊆ ViabilityKernel f B T' ∧
    (∀ x ∈ ViabilityKernel (S := S) f B T, ∀ R' : ℝ,
      x.reserve ≤ R'
        → {x with reserve := R'} ∈ ViabilityKernel f B T) ∧
    (∀ x ∈ ViabilityKernel (S := S) f B T, ∀ Kc' K' : ℝ,
      x.Kc ≤ Kc' → x.K ≤ K'
        → {x with Kc := Kc', K := K'} ∈ ViabilityKernel f B T) := by
  refine ⟨fun x hx => ⟨hx.1, hx.2.1,
      fun t ht => hx.2.2 t (le_trans ht hT)⟩,
    fun x hx R' hR => ⟨hx.1, hx.2.1, fun t ht =>
      le_trans (hx.2.2 t ht) (by linarith : x.reserve
        + ∑ s ∈ Finset.range t, f s
        ≤ R' + ∑ s ∈ Finset.range t, f s)⟩,
    fun x hx Kc' K' hKc hK =>
      ⟨le_trans hx.1 hKc, le_trans hx.2.1 hK, hx.2.2⟩⟩

/-- **Persistent negative system flow exits every state from the kernel
at some finite horizon.** A reserve delays the date; it does not change
the sign. -/
theorem kernel_exit_persistent {S : Type*} {s : ℝ} (hs : 0 < s)
    (B : ℝ) (x : SystemState S) :
    ∃ T : ℕ, x ∉ ViabilityKernel (fun _ => -s) B T := by
  obtain ⟨T, hT⟩ := exists_nat_gt (x.reserve / s)
  have hTs : x.reserve < T * s := by
    have h' : x.reserve / s < T := hT
    rw [div_lt_iff₀ hs] at h'
    linarith
  refine ⟨T, fun hx => ?_⟩
  have hle := hx.2.2 T le_rfl
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  linarith

/-- **No shared reserve defeats permanently positive net upkeep.**
Stage 1156 `finite_reserve_negative_upkeep` on the aggregate budget,
plus kernel exit for every state under the corresponding persistent
negative flow. -/
theorem kernel_empty_persistent {J S : Type*} [Fintype J]
    (b : J → Budget) {Kc I δw δr δo : ℕ → ℝ}
    {Clearing : ℕ → Prop} {B R q : ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hcapex : ∀ t, (sysBudget b R).capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, (sysBudget b R).financeIn t = 0
      ∧ (sysBudget b R).distributions t = 0)
    {s : ℝ} (hs : 0 < s)
    (hupkeep : ∀ t, s
      ≤ netUpkeep (sysBudget b R) Kc δw δr δo q t) :
    (∃ T : ℕ, ¬ SystemViable b Kc I δw δr δo Clearing B R T
      ∧ (sysBudget b R).cash0 + q * (Kc 0 - B) < T * s) ∧
    ∀ x : SystemState S, ∃ T : ℕ,
      x ∉ ViabilityKernel (fun _ => -s) B T := by
  refine ⟨finite_reserve_negative_upkeep (b := sysBudget b R)
    (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
    (Clearing := Clearing) (q := q) (B := B) (s := s)
    hKc hcapex hq hfin hs hupkeep,
    fun x => kernel_exit_persistent hs B x⟩

/-- **The constant case recovers Stage 1139 at system level.** All-horizon
system viability forces the replacement cap and upkeep inequalities;
the constant replacement path is viable when upkeep is paid; the
inequalities are OWRV kernel non-emptiness; competitive rent is
sustainable; an obsolescence shock below upkeep empties the kernel. -/
theorem owrv_bridge_system {J : Type*} [Fintype J] (b : J → Budget)
    {Kc I δw δr δo : ℕ → ℝ} {Clearing : ℕ → Prop}
    {B R q δ g r X c' u : ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hrate : ∀ t, δw t + δr t + δo t = δ)
    (hcapex : ∀ t, (sysBudget b R).capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, (sysBudget b R).financeIn t = 0
      ∧ (sysBudget b R).distributions t = 0)
    (hnetg : ∀ t, (sysBudget b R).receipts t
        + (sysBudget b R).resaleProceeds t
        - (sysBudget b R).inputCost t - (sysBudget b R).wages t
        - (sysBudget b R).maintenance t = g)
    (hclear : ∀ t, Clearing t) (hKc0 : Kc 0 = B)
    (hcash0 : (sysBudget b R).cash0 = 0) (hcap : ∀ t, I t ≤ r)
    (hq' : 0 < q) (hδ : 0 ≤ δ) (hB : 0 < B) (hX : 0 ≤ X)
    (hr : 0 ≤ r) (hshock : c' - u < q * δ) :
    ((∀ T, SystemViable b Kc I δw δr δo Clearing B R T)
        → δ * B ≤ r ∧ q * δ * B ≤ g) ∧
    (q * δ * B ≤ g → (∀ t, Kc t = B) → (∀ t, I t = δ * B)
      → (∀ t, (sysBudget b R).reserve t ≤ (sysBudget b R).cash t)
      → ∀ T, SystemViable b Kc I δw δr δo Clearing B R T) ∧
    ((OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty
      ↔ δ * B ≤ r ∧ q * (δ * B) ≤ g) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → δ * B ≤ r → g = q * (δ + ρ) * B
      → (OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty) ∧
    OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q (δ * B) r X ((c' - u) * B))
      = ∅ := by
  have hconst := constant_case_1139 (b := sysBudget b R) (Kc := Kc)
    (I := I) (δw := δw) (δr := δr) (δo := δo) (Clearing := Clearing)
    (q := q) (B := B) (δ := δ) (g := g) (r := r) (X := X)
    hKc hrate hcapex hq hfin hnetg hclear hKc0 hcash0 hcap
  refine ⟨hconst.1, hconst.2.1,
    hconst.2.2 hq' (mul_nonneg hδ hB.le) hX hr, fun ρ hρ hcap' hg => ?_,
    OWRVUpkeepBridge.obsolete_unsustainable (q := q) (δh := δ)
      (B := B) (r := r) (X := X) (c' := c') (u := u)
      hq' hδ hB hX hr hshock⟩
  rw [hg]
  exact OWRVUpkeepBridge.competitive_sustainable (q := q) (δh := δ)
    (ρ := ρ) (B := B) (r := r) (X := X) hq' hδ hρ hB.le hX hcap'

/-- **A viable system is financeable from its own receipts and reserve.**
Stage 1156 `viable_financeable` on the aggregate budget, with aggregate
finance-in identically zero when every project's is: no external funds
are hidden in the aggregate. -/
theorem viable_financeable_system {J : Type*} [Fintype J]
    (b : J → Budget) {Kc I δw δr δo : ℕ → ℝ}
    {Clearing : ℕ → Prop} {B R : ℝ}
    (subs constr outside : ℝ) (T : ℕ)
    (hcash : (sysBudget b R).cash0 = subs - (constr + outside))
    (hfin0 : ∀ j t, (b j).financeIn t = 0) :
    SystemViable b Kc I δw δr δo Clearing B R T ↔
      (∀ t < T, Clearing t) ∧ (∀ t ≤ T, B ≤ Kc t) ∧
      (∀ t ≤ T, (sysBudget b R).reserve t ≤ (sysBudget b R).cash t) ∧
      constr + outside + FormationLedgerCore.bufferNeeded
          ((List.range T).map (sysBudget b R).net) ≤ subs ∧
      ∀ t, (sysBudget b R).financeIn t = 0 := by
  have hiff := viable_financeable (b := sysBudget b R) (Kc := Kc)
    (I := I) (δw := δw) (δr := δr) (δo := δo) (Clearing := Clearing)
    (B := B) subs constr outside T hcash
  have hfin : ∀ t, (sysBudget b R).financeIn t = 0 := by
    intro t
    show (∑ j, (b j).financeIn t) = 0
    simp [hfin0]
  constructor
  · intro h
    have hc := hiff.mp h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hfin⟩
  · intro h
    exact hiff.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **NEGATIVE: expected viability is not viability.** Positive expected
closing cash with insolvent mass `1 / 2`, law and pathwise failure, and
every state exiting the kernel of a persistently negative system flow
at some finite horizon. No almost-sure claim is made. -/
theorem expected_viability_not_viability :
    (∃ μ cashS : Fin 2 → ℝ, ExpectedSolvent μ cashS
      ∧ insolventMass μ cashS = 1 / 2 ∧ ¬ LawSolvent μ cashS
      ∧ ¬ PathwiseSolvent
          (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1))
    ∧ ∀ x : SystemState (Fin 2), ∃ T : ℕ,
        x ∉ ViabilityKernel (fun _ => (-1 : ℝ)) 0 T :=
  ⟨⟨fun _ => 1 / 2, fun s => if s = 0 then 3 else -1,
    expected_solvent_not_pathwise.1,
    expected_solvent_not_pathwise.2.2.1,
    expected_solvent_not_pathwise.2.2.2.1,
    expected_solvent_not_pathwise.2.2.2.2⟩,
   fun x => kernel_exit_persistent one_pos 0 x⟩

/-- **NEGATIVE: viability is not welfare.** For every `ε > 0` a system
viable over every horizon exists with household consumption identically
zero: viability imposes no consumption floor. Ranking viable systems is
Stage 1206. -/
theorem viability_not_welfare :
    ∀ ε : ℝ, 0 < ε → ∃ (b : Unit → Budget) (cons : ℕ → ℝ),
      (∀ T, SystemViable b (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => True) 0 0 T)
        ∧ ∀ t, cons t < ε := by
  intro ε hε
  refine ⟨fun _ => budgetOf (fun _ => 1) 0, fun _ => 0, fun T => ?_,
    fun _ => hε⟩
  refine ⟨fun _ _ => trivial, fun _ _ => le_rfl, ?_, ?_⟩
  · intro t _
    have hcash : (sysBudget (fun _ : Unit => budgetOf (fun _ => (1 : ℝ)) 0)
        0).cash t = (t : ℝ) := by
      simp [sysBudget_cash, budgetOf_cash']
    rw [hcash]
    exact Nat.cast_nonneg t
  · intro t _
    have hcash : (sysBudget (fun _ : Unit => budgetOf (fun _ => (1 : ℝ)) 0)
        0).cash t = (t : ℝ) := by
      simp [sysBudget_cash, budgetOf_cash']
    have hreserve : (sysBudget (fun _ : Unit =>
        budgetOf (fun _ => (1 : ℝ)) 0) 0).reserve t = 0 := by
      simp [sysBudget_reserve, budgetOf_reserve']
    rw [hreserve, hcash]
    exact Nat.cast_nonneg t

/-- **One project, no shared reserve: Stage 1156 exactly.** -/
theorem singleton_recovers (b : Budget) {Kc I δw δr δo : ℕ → ℝ}
    {Clearing : ℕ → Prop} {B : ℝ} (T : ℕ) :
    SystemViable (fun _ : Unit => b) Kc I δw δr δo Clearing B 0 T
      ↔ Viable b Kc I δw δr δo Clearing B T := by
  constructor
  · intro h
    have h' : Viable (sysBudget (fun _ : Unit => b) 0) Kc I δw δr δo
        Clearing B T := h
    refine ⟨h'.1, h'.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · have h3 := h'.2.2.1 t ht
      rw [sysBudget_cash] at h3
      simpa [Fintype.sum_unique] using h3
    · have h4 := h'.2.2.2 t ht
      rw [sysBudget_reserve, sysBudget_cash] at h4
      simpa [Fintype.sum_unique] using h4
  · intro h
    refine ⟨h.1, h.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · rw [sysBudget_cash]
      simpa [Fintype.sum_unique] using h.2.2.1 t ht
    · rw [sysBudget_reserve, sysBudget_cash]
      simpa [Fintype.sum_unique] using h.2.2.2 t ht

#print axioms ComputeSystemViability.SystemState
#print axioms ComputeSystemViability.sysBudget
#print axioms ComputeSystemViability.sysBudget_net
#print axioms ComputeSystemViability.sysBudget_cash
#print axioms ComputeSystemViability.sysBudget_reserve
#print axioms ComputeSystemViability.SystemViable
#print axioms ComputeSystemViability.ViabilityKernel
#print axioms ComputeSystemViability.budgetOf_cash'
#print axioms ComputeSystemViability.budgetOf_reserve'
#print axioms ComputeSystemViability.system_viable_iff_cumulative
#print axioms ComputeSystemViability.quantifier_chain_system
#print axioms ComputeSystemViability.project_vs_system
#print axioms ComputeSystemViability.kernel_monotone
#print axioms ComputeSystemViability.kernel_exit_persistent
#print axioms ComputeSystemViability.kernel_empty_persistent
#print axioms ComputeSystemViability.owrv_bridge_system
#print axioms ComputeSystemViability.viable_financeable_system
#print axioms ComputeSystemViability.expected_viability_not_viability
#print axioms ComputeSystemViability.viability_not_welfare
#print axioms ComputeSystemViability.singleton_recovers

end ComputeSystemViability
