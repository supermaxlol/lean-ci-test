/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeReplacementPolicy
import ComputeFirmBudgetPath
import ComputeProjectFinanceability
import OWRVUpkeepBridge

/-!
Status: PARTIAL. Viability takes a supplied dynamic equilibrium with supplied clearing and solvency fields. A viable path is not derived from primitives.
# Compute project viability path (Stage 1156)

Wave 1 built the dated pieces separately: capital transition (1147), asset
register (1148), firm budget path (1149), replacement policy (1150),
utilisation (1151), workload scheduling (1152), heterogeneous operators
(1153), dispatch (1154), multi-period clearing (1155). No stage yet stated
when one operator is *viable over a horizon*: capacity path, cash path and
replacement path jointly sustainable while the market clears each date, and
where the failure boundaries are. The earlier viability results each cover
one dimension in a constant setting: 1139 constant upkeep against constant
rent, 1140 a dated cash list financeable iff the buffer fits subscriptions,
1150 a persistent replacement shortfall exhausting capacity or reserve.
This stage is the joint, dated statement.

Viability over horizon `T` is the conjunction of four legs: the market
clears at every date before `T`, capacity stays at or above a supplied
floor `B`, the Stage 1149 budget is solvent, and the replacement reserve
stays an earmarking inside cash (never added to it, Stage 1149
`reserve_double_count`). The capacity floor is a service obligation:
`B = Kc 0` is preservation, `B < Kc 0` allows planned shrinkage; neither
is chosen here.

* `viable_mono`: viability is downward closed in the horizon, which is
  what makes a maximal viable horizon and a first failure date meaningful.
* `viable_iff_cumulative` (headline): viability is characterised by
  cumulative inequalities: cumulative replacement shortfall (Stage 1150)
  against the capacity slack `Kc 0 - B`, and cumulative net cash flow
  (Stage 1149) against opening cash. Three dated paths collapse to
  cumulative checks; no per-date simulation is needed.
* `viable_financeable`: a viable horizon has an exact subscription price,
  Stage 1140's buffer criterion on the itemised budget's net path, via
  Stage 1149 `financeable_budget`.
* `replacement_funded_of_viable`: viability forces replacement to be paid
  for out of the paths. Cumulative capex is `q` times cumulative
  investment, cumulative investment is at least cumulative required less
  the capacity slack, and that spend is covered by opening cash plus
  cumulative inflows. The finance-in term is explicit: viability with
  `financeIn > 0` is viability conditional on that financing.
* `constraints_independent`: each leg can bind alone: solvent and
  clearing with capacity failing, capacity and clearing holding with cash
  failing, capacity and cash holding with clearing failing. No leg is
  redundant; viability is not implied by solvency, capacity preservation
  or clearing separately.
* `failure_date`: if viability fails by `T` there is a first failure date
  at or before `T`, with the binding constraint named. Entry and exit
  (1157) and resolution (1215) attach consequences to this date; this
  stage only locates it.
* `finite_reserve_negative_upkeep` (NEGATIVE): if net upkeep: maintenance
  plus required replacement spend plus inputs and wages, net of receipts
  and resale: is permanently positive with a floor, no finite opening
  cash is viable over every horizon. The proof is the joint content:
  invest at the requirement and the cash leg fails; cut investment to
  save cash and the capacity leg fails instead. A reserve delays the
  date; it does not change the sign.
* `constant_case_1139`: at constant rates and constant net receipts,
  viability over every horizon forces Stage 1139's two inequalities
  `δ * B ≤ r` and `q * δ * B ≤ g`, the constant path `I t = δ * B` is
  viable when they hold, and the kernel form is Stage 1139
  `sustainable_iff`. This stage is the dated generalisation of 1139, not
  a competing viability definition; no dated kernel claim is made.
* `viability_wave1`: the instantiation binding the interfaces to a Stage
  1155 dynamic equilibrium operator: clearing holds by construction,
  receipts, input costs and capex are pinned by the market, solvency is
  part of the equilibrium, so viability of that operator is exactly the
  capacity floor plus reserve integrity.

**Supplied:** outflow-rate paths, initial stock and capacity floor,
hardware price, budget flow lines and opening cash and reserve (receipts
and input costs pinned by clearing at instantiation), the clearing path
itself, purchase cap and subscriptions in the boundary theorems.
**Derived:** the viability predicate and its cumulative characterisation,
the exact subscription price of a viable horizon, the
replacement-funding identity with finance-in explicit, independence of
the legs, the first failure date, finite-time failure under permanently
positive net upkeep, and the constant-case recovery of 1139.

**Built on:** 1155 clearing and budget feeding, 1150 shortfall accounting,
1149 budget identity and solvency characterisation, 1140 financeability,
1139 sustainable upkeep. Nothing from those stages is re-proved.

**Status: PARTIAL.** The characterisation, independence, failure date and
NEGATIVE are proved for the stated dated model, but rates, floor, price
and the clearing path are supplied or assumed, investment is not chosen,
finance-in is explicit but exogenous, and receipts are clearing-pinned,
not evidence-recognised.

**Not claimed:** entry or exit (1157), investment choice (1163),
stochastic or system viability (1192, 1204), endogenous finance-in
(1207–1209), governance or recognised receipts, the Stage 1186
reproduction milestone (households, goods production and endogenous
saving are absent), any real-economy number.
-/

namespace ComputeProjectViabilityPath

open scoped BigOperators
open Finset ComputeFirmBudgetPath ComputeReplacementPolicy
  DynamicOperatorMarketClearing

variable {Kc I δw δr δo : ℕ → ℝ} {b : Budget} {Clearing : ℕ → Prop}
variable {q B : ℝ}

/-- Net upkeep at date `t`: what staying in place costs beyond what
clearing receipts cover. Maintenance and required replacement spend, plus
inputs and wages, net of receipts and resale proceeds. Finance-in and
distributions are excluded: viability must not be bought by unexplained
external financing or hidden by payouts. -/
def netUpkeep (b : Budget) (Kc δw δr δo : ℕ → ℝ) (q : ℝ) (t : ℕ) : ℝ :=
  b.maintenance t + q * required Kc δw δr δo t
    + b.inputCost t + b.wages t - b.receipts t - b.resaleProceeds t

/-- Viable over horizon `T`: the market clears at every date before `T`,
capacity stays at or above the floor `B`, the budget is solvent, and the
reserve stays an earmarking inside cash. No second capital or cash
recursion is defined: Stage 1147's stock and Stage 1149's cash are the
only stocks. -/
def Viable (b : Budget) (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
    (B : ℝ) (T : ℕ) : Prop :=
  (∀ t < T, Clearing t) ∧ (∀ t ≤ T, B ≤ Kc t) ∧ b.Solvent T ∧
    ∀ t ≤ T, b.reserve t ≤ b.cash t

/-- **Viability is downward closed in the horizon.** -/
theorem viable_mono {T T' : ℕ} (h : Viable b Kc I δw δr δo Clearing B T)
    (hT : T' ≤ T) : Viable b Kc I δw δr δo Clearing B T' :=
  ⟨fun t ht => h.1 t (lt_of_lt_of_le ht hT),
    fun t ht => h.2.1 t (le_trans ht hT),
    fun t ht => h.2.2.1 t (le_trans ht hT),
    fun t ht => h.2.2.2 t (le_trans ht hT)⟩

/-- **Viability is a cumulative condition (headline).** Under the Stage
1147 transition, viability over `T` is clearing plus two cumulative
inequalities: cumulative shortfall against capacity slack, cumulative
net flow against opening cash: plus reserve integrity. -/
theorem viable_iff_cumulative
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t) (T : ℕ) :
    Viable b Kc I δw δr δo Clearing B T ↔
      (∀ t < T, Clearing t) ∧
      (∀ t ≤ T, ∑ s ∈ Finset.range t, shortfall Kc I δw δr δo s
        ≤ Kc 0 - B) ∧
      (∀ t ≤ T, 0 ≤ b.cash0 + ∑ s ∈ Finset.range t, b.net s) ∧
      ∀ t ≤ T, b.reserve t ≤ b.cash t := by
  have hcap : ∀ t : ℕ, B ≤ Kc t ↔
      ∑ s ∈ Finset.range t, shortfall Kc I δw δr δo s ≤ Kc 0 - B := by
    intro t
    have h := shortfall_accounting hKc t
    constructor <;> intro h' <;> linarith
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun t ht => (hcap t).mp (h2 t ht),
      (solvent_iff_cumulative T).mp h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun t ht => (hcap t).mpr (h2 t ht),
      (solvent_iff_cumulative T).mpr h3, h4⟩

/-- **A viable horizon has an exact subscription price.** With opening
cash what remains of subscriptions `S` after construction `K` and the
suppliers' outside option `R`, the cash leg of viability is Stage 1140's
buffer criterion on the itemised budget's net path. -/
theorem viable_financeable (S K R : ℝ) (T : ℕ)
    (hcash : b.cash0 = S - (K + R)) :
    Viable b Kc I δw δr δo Clearing B T ↔
      (∀ t < T, Clearing t) ∧ (∀ t ≤ T, B ≤ Kc t) ∧
      (∀ t ≤ T, b.reserve t ≤ b.cash t) ∧
      K + R + FormationLedgerCore.bufferNeeded
        ((List.range T).map b.net) ≤ S := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h4, (financeable_budget S K R T hcash).mp h3⟩
  · rintro ⟨h1, h2, h4, h3⟩
    exact ⟨h1, h2, (financeable_budget S K R T hcash).mpr h3, h4⟩

/-- **Viability forces replacement to be paid for.** Cumulative capex is
the hardware bill for cumulative investment; cumulative investment is at
least cumulative required less the capacity slack the floor allows (at
`B = Kc 0`, preservation cannot be financed by silently
under-replacing); and that spend is covered by opening cash plus
cumulative inflows, finance-in explicit. -/
theorem replacement_funded_of_viable
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hcapex : ∀ t, b.capex t = q * I t) (hv : b.Valid) {T : ℕ}
    (h : Viable b Kc I δw δr δo Clearing B T) :
    (∑ t ∈ Finset.range T, b.capex t)
        = q * ∑ t ∈ Finset.range T, I t ∧
    (∑ t ∈ Finset.range T, required Kc δw δr δo t)
        ≤ (∑ t ∈ Finset.range T, I t) + (Kc 0 - B) ∧
    (∑ t ∈ Finset.range T, b.capex t) ≤ b.cash0
      + ∑ t ∈ Finset.range T,
          (b.receipts t + b.resaleProceeds t + b.financeIn t) := by
  have hshort : ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t
      ≤ Kc 0 - B :=
    ((viable_iff_cumulative hKc T).mp h).2.1 T le_rfl
  have hsplit : ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t
      = (∑ t ∈ Finset.range T, required Kc δw δr δo t)
        - ∑ t ∈ Finset.range T, I t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => rfl
  refine ⟨?_, by linarith, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hcapex t
  · have hacc := horizon_accounting (b := b) T
    have hcashT : 0 ≤ b.cash T := h.2.2.1 T le_rfl
    have hle : (∑ t ∈ Finset.range T, b.capex t)
        ≤ ∑ t ∈ Finset.range T,
            (b.inputCost t + b.wages t + b.maintenance t + b.capex t
              + b.distributions t) := by
      apply Finset.sum_le_sum
      intro t _
      have hnn := (hv.1 t)
      linarith [hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1,
        hnn.2.2.2.2.2.2.2.1]
    linarith

/-- The zero budget: every line zero, no opening cash or reserve. -/
def zeroBudget : Budget where
  receipts := fun _ => 0
  resaleProceeds := fun _ => 0
  financeIn := fun _ => 0
  inputCost := fun _ => 0
  wages := fun _ => 0
  maintenance := fun _ => 0
  capex := fun _ => 0
  distributions := fun _ => 0
  reserveIn := fun _ => 0
  reserveDraw := fun _ => 0
  cash0 := 0
  reserve0 := 0

/-- **The legs are independent.** Each can bind alone, so viability is
not implied by solvency, capacity preservation or clearing separately,
and no leg of the definition is redundant. -/
theorem constraints_independent :
    (∃ (b : Budget) (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ),
      (∀ t < 1, Clearing t) ∧ (∀ t ≤ 1, B ≤ Kc t) ∧
      (∀ t ≤ 1, b.reserve t ≤ b.cash t) ∧ ¬ b.Solvent 1) ∧
    (∃ (b : Budget) (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ),
      (∀ t < 1, Clearing t) ∧ b.Solvent 1 ∧
      (∀ t ≤ 1, b.reserve t ≤ b.cash t) ∧ ¬ ∀ t ≤ 1, B ≤ Kc t) ∧
    (∃ (b : Budget) (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ),
      (∀ t ≤ 1, B ≤ Kc t) ∧ b.Solvent 1 ∧
      (∀ t ≤ 1, b.reserve t ≤ b.cash t) ∧ ¬ ∀ t < 1, Clearing t) := by
  have hzero_cash : ∀ t, zeroBudget.cash t = 0 := by
    intro t
    simp [Budget.cash, Budget.net, zeroBudget]
  have hzero_res : ∀ t, zeroBudget.reserve t = 0 := by
    intro t
    simp [Budget.reserve, zeroBudget]
  refine ⟨?_, ?_, ?_⟩
  · -- Clearing, capacity and reserve hold; cash fails.
    refine ⟨({ zeroBudget with maintenance := (fun _ => 1), reserve0 := -1 } : Budget),
      fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => True, 1, fun _ _ => trivial, fun _ _ => le_rfl, ?_, ?_⟩
    · intro t ht
      interval_cases t <;>
        norm_num [Budget.cash, Budget.net, Budget.reserve, zeroBudget,
          Finset.sum_range_succ]
    · intro hsolv
      have h1 := hsolv 1 le_rfl
      norm_num [Budget.cash, Budget.net, zeroBudget, Finset.sum_range_succ] at h1
  · -- Clearing, cash and reserve hold; capacity fails.
    refine ⟨zeroBudget, fun t => if t = 0 then 1 else 0,
      fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0,
      fun _ => True, 1, fun _ _ => trivial,
      fun t _ => by rw [hzero_cash t],
      fun t _ => by rw [hzero_res t, hzero_cash t], ?_⟩
    intro hcap
    have h1 := hcap 1 le_rfl
    norm_num at h1
  · -- Capacity, cash and reserve hold; clearing fails.
    refine ⟨zeroBudget, fun _ => 1, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => False, 1,
      fun _ _ => le_rfl, fun t _ => by rw [hzero_cash t],
      fun t _ => by rw [hzero_res t, hzero_cash t], ?_⟩
    intro hclear
    exact hclear 0 (by norm_num)

/-- **First failure date.** If viability fails by `T`, some first date at
or before `T` binds, with the failing constraint named, and no earlier
date fails. -/
theorem failure_date {T : ℕ}
    (h : ¬ Viable b Kc I δw δr δo Clearing B T) :
    ∃ t ≤ T,
      ((t < T ∧ ¬ Clearing t) ∨ Kc t < B ∨ b.cash t < 0 ∨
        b.cash t < b.reserve t) ∧
      ∀ s < t, ¬ ((s < T ∧ ¬ Clearing s) ∨ Kc s < B ∨ b.cash s < 0 ∨
        b.cash s < b.reserve s) := by
  classical
  set P : ℕ → Prop := fun t =>
    (t < T ∧ ¬ Clearing t) ∨ Kc t < B ∨ b.cash t < 0 ∨
      b.cash t < b.reserve t with hP
  have hex : ∃ t, t ≤ T ∧ P t := by
    by_contra hcon
    push Not at hcon
    apply h
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · by_contra hc
      exact hcon t (le_of_lt ht) (Or.inl ⟨ht, hc⟩)
    · by_contra hc
      exact hcon t ht (Or.inr (Or.inl (lt_of_not_ge hc)))
    · by_contra hc
      exact hcon t ht (Or.inr (Or.inr (Or.inl (lt_of_not_ge hc))))
    · by_contra hc
      exact hcon t ht (Or.inr (Or.inr (Or.inr (lt_of_not_ge hc))))
  obtain ⟨t₀, ht₀T, ht₀P⟩ := hex
  have hex' : ∃ t, P t := ⟨t₀, ht₀P⟩
  refine ⟨Nat.find hex', ?_, Nat.find_spec hex', ?_⟩
  · have hle := Nat.find_min' hex' ht₀P
    omega
  · intro s hs
    exact Nat.find_min hex' hs

/-- **NEGATIVE: finite reserves do not defeat permanently positive net
upkeep.** With no finance-in and no distributions, if net upkeep stays
above a positive floor, viability fails at some finite horizon, however
large the opening cash. Invest at the requirement and cash fails; cut
investment and capacity fails instead: the bound below prices both legs
together. A reserve delays the date; it does not change the sign. -/
theorem finite_reserve_negative_upkeep
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hcapex : ∀ t, b.capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, b.financeIn t = 0 ∧ b.distributions t = 0)
    {s : ℝ} (hs : 0 < s)
    (hupkeep : ∀ t, s ≤ netUpkeep b Kc δw δr δo q t) :
    ∃ T : ℕ, ¬ Viable b Kc I δw δr δo Clearing B T ∧
      b.cash0 + q * (Kc 0 - B) < T * s := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((b.cash0 + q * (Kc 0 - B)) / s)
  refine ⟨T, ?_, ?_⟩
  · intro hviable
    have hcum := (viable_iff_cumulative hKc T).mp hviable
    have hshort := hcum.2.1 T le_rfl
    have hcash := hcum.2.2.1 T le_rfl
    have hnet : ∀ t, b.net t
        = - netUpkeep b Kc δw δr δo q t
          + q * shortfall Kc I δw δr δo t := by
      intro t
      unfold Budget.net netUpkeep shortfall required
      rw [hcapex t, (hfin t).1, (hfin t).2]
      ring
    have hsum : ∑ t ∈ Finset.range T, b.net t
        ≤ - (T : ℝ) * s
          + q * ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t := by
      have hle : ∑ t ∈ Finset.range T, b.net t
          ≤ ∑ t ∈ Finset.range T,
              (- s + q * shortfall Kc I δw δr δo t) := by
        apply Finset.sum_le_sum
        intro t _
        rw [hnet t]
        have := hupkeep t
        linarith
      have hsplit : ∑ t ∈ Finset.range T,
            (- s + q * shortfall Kc I δw δr δo t)
          = - (T : ℝ) * s
            + q * ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      linarith
    have hqshort : q * ∑ t ∈ Finset.range T, shortfall Kc I δw δr δo t
        ≤ q * (Kc 0 - B) :=
      mul_le_mul_of_nonneg_left hshort hq
    have hTs : b.cash0 + q * (Kc 0 - B) < T * s := by
      have h' : (b.cash0 + q * (Kc 0 - B)) / s < T := hT
      rw [div_lt_iff₀ hs] at h'
      linarith
    linarith
  · have h' : (b.cash0 + q * (Kc 0 - B)) / s < T := hT
    rw [div_lt_iff₀ hs] at h'
    linarith

/-- **Constant case recovers Stage 1139.** At constant total outflow rate
`δ`, constant net receipts `g` (receipts and resale less inputs, wages
and maintenance), no finance-in or distributions, opening cash zero and
floor at the initial stock: viability over every horizon forces
`δ * B ≤ r` (under the purchase cap `r`) and `q * δ * B ≤ g`; the
constant investment path `I t = δ * B` holding the stock at `B` is viable
over every horizon when `q * δ * B ≤ g`; and the kernel form of the two
inequalities is Stage 1139 `sustainable_iff`. -/
theorem constant_case_1139 {δ g r X : ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hrate : ∀ t, δw t + δr t + δo t = δ)
    (hcapex : ∀ t, b.capex t = q * I t) (hq : 0 ≤ q)
    (hfin : ∀ t, b.financeIn t = 0 ∧ b.distributions t = 0)
    (hnetg : ∀ t, b.receipts t + b.resaleProceeds t - b.inputCost t
      - b.wages t - b.maintenance t = g)
    (hclear : ∀ t, Clearing t) (hKc0 : Kc 0 = B) (hcash0 : b.cash0 = 0)
    (hcap : ∀ t, I t ≤ r) :
    ((∀ T, Viable b Kc I δw δr δo Clearing B T) →
      δ * B ≤ r ∧ q * δ * B ≤ g) ∧
    (q * δ * B ≤ g → (∀ t, Kc t = B) → (∀ t, I t = δ * B) →
      (∀ t, b.reserve t ≤ b.cash t) →
      ∀ T, Viable b Kc I δw δr δo Clearing B T) ∧
    (0 < q → 0 ≤ δ * B → 0 ≤ X → 0 ≤ r →
      ((OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X g)).Nonempty ↔
        δ * B ≤ r ∧ q * (δ * B) ≤ g)) := by
  have hnet : ∀ t, b.net t = g - q * I t := by
    intro t
    unfold Budget.net
    rw [hcapex t, (hfin t).1, (hfin t).2]
    have := hnetg t
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    have h1 := hall 1
    have hKc1 : B ≤ Kc 1 := h1.2.1 1 le_rfl
    have hstep := hKc 0
    rw [hrate 0, hKc0] at hstep
    have hI0 : δ * B ≤ I 0 := by linarith
    refine ⟨le_trans hI0 (hcap 0), ?_⟩
    have hcash1 : 0 ≤ b.cash 1 := h1.2.2.1 1 le_rfl
    have hcasheq : b.cash 1 = g - q * I 0 := by
      unfold Budget.cash
      simp [hcash0, hnet 0]
    have hqI : q * (δ * B) ≤ q * I 0 :=
      mul_le_mul_of_nonneg_left hI0 hq
    nlinarith [hcash1, hcasheq, hqI]
  · intro hg hKcB hI hres T
    refine ⟨fun t _ => hclear t, fun t _ => le_of_eq (hKcB t).symm,
      ?_, fun t _ => hres t⟩
    intro t _
    unfold Budget.cash
    rw [hcash0]
    have hsum : ∑ s ∈ Finset.range t, b.net s
        = ∑ _s ∈ Finset.range t, (g - q * (δ * B)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hnet s, hI s]
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnn : 0 ≤ g - q * (δ * B) := by nlinarith [hg]
    positivity
  · intro hq' hdB hX hr
    exact OWRVUpkeepBridge.sustainable_iff hq' hdB hX hr

/-- **Wave 1 instantiation.** For an operator in a Stage 1155 dynamic
equilibrium, clearing holds by construction, receipts, input costs and
capex are pinned by the market, and solvency is part of the equilibrium;
viability of that operator against a capacity path and floor is exactly
the capacity floor plus reserve integrity. The capacity path itself is
Stage 1147's stock at instantiation, with `hKc` discharged by
`stock_flow` there. -/
theorem viability_wave1 {J ι : Type*} [Fintype J] [Fintype ι]
    [DecidableEq J] {c : J → ℕ → ℝ} {a : J → ι → ℝ}
    {X : ι → ℕ → ℝ} {M I' : ℕ → ℝ} {serv : J → ℕ → ℝ}
    (E : DynamicEq c a X M q I' serv) (j : J) (T : ℕ) :
    Viable (E.budget j) Kc I δw δr δo
        (fun t => ClearsAt (fun j' => c j' t) (fun j' => E.cap j' t) a
          (fun k => X k t) (M t) (E.p t) (E.D t)
          (fun j' => E.x j' t)) B T ↔
      (∀ t ≤ T, B ≤ Kc t) ∧
      (∀ t ≤ T, (E.budget j).reserve t ≤ (E.budget j).cash t) ∧
      (∀ t, (E.budget j).receipts t = E.p t * E.x j t) ∧
      (∀ t, (E.budget j).inputCost t = c j t * E.x j t) ∧
      (∀ t, (E.budget j).capex t = q * E.additions j t) := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2.2, E.receipts_eq j, E.inputCost_eq j,
      E.capex_eq j⟩
  · rintro ⟨hcap, hres, -, -, -⟩
    exact ⟨fun t _ => E.clears t, hcap, (E.solvent j).2 T, hres⟩

end ComputeProjectViabilityPath

#print axioms ComputeProjectViabilityPath.viable_mono
#print axioms ComputeProjectViabilityPath.viable_iff_cumulative
#print axioms ComputeProjectViabilityPath.viable_financeable
#print axioms ComputeProjectViabilityPath.replacement_funded_of_viable
#print axioms ComputeProjectViabilityPath.constraints_independent
#print axioms ComputeProjectViabilityPath.failure_date
#print axioms ComputeProjectViabilityPath.finite_reserve_negative_upkeep
#print axioms ComputeProjectViabilityPath.constant_case_1139
#print axioms ComputeProjectViabilityPath.viability_wave1
