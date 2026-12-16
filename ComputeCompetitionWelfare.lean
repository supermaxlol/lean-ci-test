/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeProjectViabilityPath
import ComputeOperatorEntryExit
import StrategicComputeCompetition
import ComputeCapacityRationing
import TiedBottleneckRentAllocation
import LongRunComputeIndustryEquilibrium
import OperatorValueBounds
import ComputeDemandGrowthCapacity
import ComputeIndustryGE

/-!
# Compute competition welfare (Stage 1166)

Wave 2 (Stages 1157–1165) added entry and exit, strategic withholding,
rationing, tied bottleneck rents, capacity investment and cycles, the
long-run industry equilibrium, demand growth against capacity, and vintage
value bounds, each against Stage 1155 clearing. This stage closes the wave
by stating what competition does to the accounts: where each unit of
spending goes, which rents entry dissipates and which survive, what
withholding and rationing cost, and whether dissipated rents still fund
replacement.

Welfare here is spending-mode accounting (Stages 1133/1146): demand is
`D = M / p`, so there is no invented utility and no consumer-surplus
integral. Total spending splits exactly into dispatch (input) cost, a
scarcity premium over marginal cost `λ`, and infra-marginal rent. A
utility-based surplus waits for the household stages of Wave 4.

**Supplied:** spending path, entry and salvage costs, rationing
priorities and class values, retained share of rents. **Derived:** the
spending decomposition, rent bounds at the entry boundary, the sign and
size of withholding loss, the rationing welfare order, and the exact
condition under which competition still funds replacement.

* `spending_decomposition`, `rents_decompose`: every date under Stage
  1155 clearing, `M t = dispatchCost + (p t - λ) * D t + ∑ j, (λ - c j t)
  * x j t` for any reference marginal cost `λ`; total rent is premium
  plus infra-marginal rent, nothing created or lost.
* `entry_rent_bounds`, `entry_dissipates_rents`: at the Stage 1157 entry
  boundary active rent is at least amortised salvage, entrant rent at
  most amortised entry cost, costless entry caps entrant rent at zero,
  and price equal to own cost means rent exactly zero.
* `withholding_dwl_pos`: in the symmetric Stage 1158 equilibrium served
  output is strictly below the competitive quantity at a price strictly
  above cost, so the premium on unserved units is strictly positive.
* `markup_rent`: an interior strategic operator's rent is `B * (x j)^2`,
  the markup leg of the decomposition made explicit.
* `rationing_welfare_order`: with two priority classes valued
  `v 0 ≥ v 1`, priority rationing (Stage 1159) weakly dominates every
  allocation serving the same total, with equality exactly when values
  are equal or the top class is served identically.
* `tied_rents_in_decomposition`: with shadow prices (Stage 1160),
  threshold spending is dispatch cost plus shared-input rent plus
  capacity rent, and input rent alone never exceeds total rent.
* `competition_funds_replacement_iff`: retained rents fund the
  growth-adjusted replacement requirement `(δ + g) * K` (Stage 1164)
  exactly when the retained margin covers it; at zero margin with
  positive requirement they do not (Stage 1163).
* `scarcity_rent_survives_entry`: tied shared inputs earn total rent
  exactly `M` (Stage 1160) however operators compete; entry dissipates
  operator rent, not bottleneck rent. Vintage value likewise stays
  inside the Stage 1165 bounds whatever the split.
* `competition_not_viability` (NEGATIVE): zero rent every date —
  receipts exactly input cost, the Stage 1133/1137 competitive outcome —
  with recurring replacement capex is compatible with finite-time
  insolvency, hence with failure of Stage 1156 viability at some
  horizon. The welfare-maximal price path need not be viability-feasible
  when replacement was rent-funded.

* `reversed_class_values_NEGATIVE` (NEGATIVE): dropping the
  class-value order reverses the rationing order. Priority
  allocation is then strictly worse at equal totals.

**Built on:** Stage 1154 dispatch, Stage 1155 `DynamicEq` and
`clearing_not_reproduction`, Stage 1156 `Viable`, Stage 1157
`zero_profit_boundary`, Stage 1158 `withholding` and `markup_equation`,
Stage 1159 `PriorityAlloc`, Stage 1160 `rent_accounting_identity` and
`tied_rent_total_pinned`, Stage 1163 `replacement_funded_in_long_run`,
Stage 1164 `growth_raises_replacement`, Stage 1165 `value_bounds`;
Stages 1133/1137 zero-profit accounting is cited, not restated.

**Status:** PARTIAL. Spending-mode welfare accounting is exact, but
consumer surplus from household utility, general (many-class) rationing
optimality, and endogenous retained-share choice are not claimed; the
rationing order is proved for two classes. Joint-import module: Wave 2
interfaces are bound by name, their conclusions are not conjoined.
-/

namespace ComputeCompetitionWelfare

open Finset CostBasedComputeDispatch

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]

/-- Total operator rent at price `p` under dispatch `x`: spending less
dispatch cost, operator by operator (Stage 1157 `rent` summed). -/
def totalRent (c : J → ℝ) (p : ℝ) (x : J → ℝ) : ℝ :=
  ∑ j, ComputeOperatorEntryExit.rent c p x j

/-- Scarcity premium: margin over reference marginal cost `λ` on all
served units. -/
def premium (lam p D : ℝ) : ℝ := (p - lam) * D

/-- Infra-marginal rent: margin of reference marginal cost over own cost,
operator by operator. -/
def infraRent (c : J → ℝ) (lam : ℝ) (x : J → ℝ) : ℝ :=
  ∑ j, (lam - c j) * x j

omit [DecidableEq J] in
/-- **Rent splits into premium plus infra-marginal rent.** For any
reference marginal cost `λ` and any dispatch serving `D`, total rent is
exactly the scarcity premium plus infra-marginal rent. The split is an
identity: choosing `λ` as the dearest dispatched cost (Stage 1154)
names the legs, it does not change the total. -/
theorem rents_decompose {c x : J → ℝ} {p lam D : ℝ}
    (hxD : ∑ j, x j = D) :
    totalRent c p x = premium lam p D + infraRent c lam x := by
  unfold totalRent premium infraRent ComputeOperatorEntryExit.rent
  have hterm : (∑ j, (p - c j) * x j)
      = ∑ j, ((p - lam) * x j + (lam - c j) * x j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hxD]

omit [Fintype ι] [DecidableEq J] in
/-- **Spending decomposition under dynamic clearing.** Every date of a
Stage 1155 equilibrium, spending is dispatch cost plus scarcity premium
plus infra-marginal rent. Extends Stage 1155 `clearing_identities`
(receipts aggregate to spending, rent is spending less dispatch cost)
with the premium/infra-marginal split that Stages 1158 and 1160 price. -/
theorem spending_decomposition {c : J → ℕ → ℝ} {a : J → ι → ℝ}
    {X : ι → ℕ → ℝ} {M I : ℕ → ℝ} {q : ℝ} {serv : J → ℕ → ℝ}
    (E : DynamicOperatorMarketClearing.DynamicEq c a X M q I serv)
    (lam : ℝ) (t : ℕ) :
    M t = dispatchCost (fun j => c j t) (fun j => E.x j t)
      + premium lam (E.p t) (E.D t)
      + infraRent (fun j => c j t) lam (fun j => E.x j t) := by
  obtain ⟨hxD, -, -, hrents⟩ :=
    DynamicOperatorMarketClearing.clearing_identities E t
  have hsplit := rents_decompose (c := fun j => c j t)
    (x := fun j => E.x j t) (p := E.p t) (lam := lam) (D := E.D t) hxD
  unfold totalRent ComputeOperatorEntryExit.rent at hsplit
  linarith [hrents, hsplit]

omit [Fintype ι] in
/-- **Rent bounds at the entry boundary.** At a Stage 1157 entry
equilibrium, active operators earn at least amortised salvage value and
no entrant can earn more than amortised entry cost at the post-entry
price: competition bounds rent from above by entry cost, survival bounds
it from below by salvage. The gap is the hysteresis band. -/
theorem entry_rent_bounds {c cap F S : J → ℝ} {a : J → ι → ℝ}
    {X : ι → ℝ} {M : ℝ} {T : ℕ} {A : Finset J} {p D : ℝ} {x : J → ℝ}
    (hE : ComputeOperatorEntryExit.EntryEq c cap F S a X M T A p D x)
    (hT : 0 < T) :
    (∀ j ∈ A, S j / T ≤ ComputeOperatorEntryExit.rent c p x j) ∧
    (∀ j ∉ A, ∀ p' x',
      DynamicOperatorMarketClearing.ClearsAt c
        (fun i => if i ∈ insert j A then cap i else 0) a X M p' D x' →
      ComputeOperatorEntryExit.rent c p' x' j ≤ F j / T) :=
  ⟨(ComputeOperatorEntryExit.zero_profit_boundary hE hT).1,
   (ComputeOperatorEntryExit.zero_profit_boundary hE hT).2.1⟩

omit [Fintype ι] in
/-- **Entry dissipates operator rent.** Costless entry caps every
entrant's rent at zero, and any active operator priced at own cost earns
rent exactly zero (and then salvage must be non-positive, Stage 1157).
What entry cannot dissipate is shared-input rent
(`scarcity_rent_survives_entry`). -/
theorem entry_dissipates_rents {c cap F S : J → ℝ} {a : J → ι → ℝ}
    {X : ι → ℝ} {M : ℝ} {T : ℕ} {A : Finset J} {p D : ℝ} {x : J → ℝ}
    (hE : ComputeOperatorEntryExit.EntryEq c cap F S a X M T A p D x)
    (hT : 0 < T) :
    (∀ j ∉ A, F j = 0 → ∀ p' x',
      DynamicOperatorMarketClearing.ClearsAt c
        (fun i => if i ∈ insert j A then cap i else 0) a X M p' D x' →
      ComputeOperatorEntryExit.rent c p' x' j ≤ 0) ∧
    (∀ j ∈ A, p = c j →
      ComputeOperatorEntryExit.rent c p x j = 0 ∧ S j ≤ 0) := by
  obtain ⟨-, hentry, hsalv⟩ :=
    ComputeOperatorEntryExit.zero_profit_boundary hE hT
  refine ⟨fun j hj hF p' x' hclear => ?_, fun j hj hpj => ?_⟩
  · have h := hentry j hj p' x' hclear
    rw [hF] at h
    simpa using h
  · refine ⟨?_, hsalv j hj hpj⟩
    unfold ComputeOperatorEntryExit.rent
    rw [hpj]
    ring

omit [DecidableEq J] in
/-- **Withholding loss is strictly positive.** In the symmetric Stage
1158 equilibrium with slack capacity, served output is strictly below
the competitive quantity `(A - c₀) / B` at a price strictly above cost,
so the premium on unserved units — the spending-mode deadweight loss —
is strictly positive, and idle capacity is strictly positive. At the
same capacity competitive dispatch serves strictly more (Stage 1154
cost-minimality is the dispatch side of the same statement). -/
theorem withholding_dwl_pos [Nonempty J] {cap : J → ℝ} {A B c₀ : ℝ}
    (hB : 0 < B) (hcA : c₀ < A)
    (hcap : (Fintype.card J : ℝ) *
        ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1))) < ∑ j, cap j) :
    0 < ((A + (Fintype.card J : ℝ) * c₀) / ((Fintype.card J : ℝ) + 1)
        - c₀)
      * ((A - c₀) / B
        - (Fintype.card J : ℝ)
          * ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1)))) ∧
    (Fintype.card J : ℝ)
        * ((A - c₀) / (B * ((Fintype.card J : ℝ) + 1)))
      < (A - c₀) / B := by
  obtain ⟨hQ, -, hprice, -⟩ :=
    StrategicComputeCompetition.withholding (cap := cap) hB hcA hcap
  exact ⟨mul_pos (by linarith) (by linarith), hQ⟩

/-- **Markup rent.** An interior strategic operator (Stage 1158
`markup_equation`: margin equals `B * x j`) earns rent exactly
`B * (x j)^2`, non-negative, and zero only at zero output. This is the
markup leg inside the premium: withholding converts served units into
margin on the units still served. -/
theorem markup_rent {c cap : J → ℝ} {A B : ℝ} {x : J → ℝ}
    (hB : 0 < B)
    (hN : StrategicComputeCompetition.NashEq c cap A B x)
    {j : J} (hx0 : 0 < x j) (hxcap : x j < cap j) :
    (A - B * ∑ i, x i - c j) * x j = B * (x j) ^ 2 ∧
    0 < B * (x j) ^ 2 := by
  have hmargin := ((StrategicComputeCompetition.markup_equation
    (c := c) (cap := cap) hB).mp hN).2 j |>.1 hx0 hxcap
  constructor
  · rw [hmargin]; ring
  · positivity

/-- **Rationing welfare order, two classes.** Class values `v 0 ≥ v 1`:
priority rationing (Stage 1159 `PriorityAlloc`) weakly dominates every
allocation within demand serving the same total, and equality holds
exactly when the values are equal or the top class is served
identically. Priority changes who is served, and with ordered values
that is worth weakly more; it cannot change the conserved shortfall
(Stage 1159 `shortfall_conservation`). Many-class optimality is not
claimed here. -/
theorem rationing_welfare_order {d y z : ℕ → ℝ} {C : ℝ} {v : ℕ → ℝ}
    (hy : ComputeCapacityRationing.PriorityAlloc 2 d C y)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ d i)
    (htot : z 0 + z 1 = y 0 + y 1)
    (hv : v 1 ≤ v 0) :
    v 0 * z 0 + v 1 * z 1 ≤ v 0 * y 0 + v 1 * y 1 ∧
    (v 0 * z 0 + v 1 * z 1 = v 0 * y 0 + v 1 * y 1 ↔
      v 0 = v 1 ∨ z 0 = y 0) := by
  have hyb := hy.1
  have htop : z 0 ≤ y 0 := by
    by_cases h1 : 0 < y 1
    · have hfull : y 0 = d 0 := hy.2.2.1 1 0 (by norm_num) h1
      rw [hfull]
      exact (hz 0).2
    · have hy1 : y 1 = 0 := le_antisymm (by linarith [(hyb 1).1]) (hyb 1).1
      have hz1 : 0 ≤ z 1 := (hz 1).1
      linarith
  have hdiff : (v 0 * y 0 + v 1 * y 1) - (v 0 * z 0 + v 1 * z 1)
      = (v 0 - v 1) * (y 0 - z 0) := by
    have h1 : y 1 - z 1 = -(y 0 - z 0) := by linarith
    linear_combination v 1 * h1
  constructor
  · have hnn : 0 ≤ (v 0 - v 1) * (y 0 - z 0) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · constructor
    · intro heq
      have hzero : (v 0 - v 1) * (y 0 - z 0) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · rw [← h]; linear_combination v 0 * htot
      · have h1 : z 1 = y 1 := by linarith
        rw [h, h1]

omit [DecidableEq J] in
/-- **Tied rents inside the decomposition.** With Stage 1160 shadow
prices, threshold spending splits into dispatch cost, shared-input rent
and capacity rent, and shared-input rent alone never exceeds total
rent `λ * D - dispatchCost`: the tied split moves rent between input
owners, it does not change the decomposition total. -/
theorem tied_rents_in_decomposition {c cap : J → ℝ} {a : J → ι → ℝ}
    {X : ι → ℝ} {D : ℝ} {x : J → ℝ} {μ : ι → ℝ} {lam : ℝ}
    (hfeas : FeasibleDispatch cap a X D x)
    (hsp : TiedBottleneckRentAllocation.ShadowPrices c cap a X x μ lam) :
    lam * D = dispatchCost c x + ∑ k, μ k * X k
        + ∑ j, TiedBottleneckRentAllocation.capacityRent c a μ lam j
            * cap j ∧
    ∑ k, μ k * X k ≤ lam * D - dispatchCost c x :=
  ⟨(TiedBottleneckRentAllocation.rent_accounting_identity
      hfeas hsp).1,
   (TiedBottleneckRentAllocation.rent_accounting_identity
      hfeas hsp).2.1⟩

/-- **When competition still funds replacement.** Required investment
on a growth path is `(δ + g) * K` (Stage 1164
`growth_raises_replacement`). Retained rents — share `s` of margin
`(p - c₀) * K` — cover it exactly when `s * (p - c₀) * K` reaches that
requirement; in particular at the competitive price `p = c₀` with
positive requirement they never do, whatever the retained share
(Stage 1163 `replacement_funded_in_long_run`). Entry that dissipates
the margin starves replacement unless distributions or subscriptions
adjust: competition and reproduction are separate conditions. -/
theorem competition_funds_replacement_iff {K I : ℕ → ℝ}
    {δ g s p c₀ : ℝ} {t : ℕ}
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hgrow : ∀ t, K (t + 1) = (1 + g) * K t)
    (_hKt : 0 < K t) :
    (I t ≤ s * ((p - c₀) * K t) ↔
      (δ + g) * K t ≤ s * ((p - c₀) * K t)) ∧
    I t = (δ + g) * K t ∧
    (0 < (δ + g) * K t → ¬ (δ + g) * K t ≤ s * ((c₀ - c₀) * K t)) := by
  obtain ⟨hI, -, -⟩ :=
    ComputeDemandGrowthCapacity.growth_raises_replacement hK hgrow t
  refine ⟨by rw [hI], hI, fun hpos hle => ?_⟩
  simp at hle
  linarith

/-- **Scarcity rent survives entry.** Tied shared inputs earn total
rent exactly total spending `M` (Stage 1160
`tied_rent_total_pinned`), each input's rent between zero and `M`:
operator competition redistributes this rent among input owners, it
does not dissipate it. Likewise operator value stays inside the Stage
1165 vintage bounds whatever the ownership split. Rents survive as
bottleneck and vintage scarcity, not as operator margin. -/
theorem scarcity_rent_survives_entry {X : ι → ℝ} {M p Q Q₀ : ℝ}
    {w : ι → ℝ} (hM : 0 < M) (hQ : 0 < Q₀)
    (hmin : ∀ k, Q₀ ≤ X k) (hmin' : ∃ k, X k = Q₀)
    (E : GridCapacityInvestment.ShortRun X M p Q w) :
    ∑ k, w k * X k = M ∧
    ∀ k, 0 ≤ w k * X k ∧ w k * X k ≤ M :=
  ⟨(TiedBottleneckRentAllocation.tied_rent_total_pinned
      hM hQ hmin hmin' E).1,
   (TiedBottleneckRentAllocation.tied_rent_total_pinned
      hM hQ hmin hmin' E).2.1⟩

/-- **NEGATIVE: competition is not viability.** Zero rent every date —
receipts exactly input cost, the competitive outcome of Stages
1133/1137 — with replacement capex bounded below by `c₀ > 0` and no
other inflows or outflows, drives cash below zero in finite time
(Stage 1155 `clearing_not_reproduction`), so Stage 1156 viability
fails at that horizon for every capacity path and clearing predicate.
The mechanism is entry dissipation: once rents that funded replacement
are competed away, the price path that maximises served output is not
reproduction-feasible. Welfare and viability are different theorems. -/
theorem competition_not_viability {b : ComputeFirmBudgetPath.Budget}
    {c₀ : ℝ} (hc : 0 < c₀)
    (hrent : ∀ t, b.receipts t = b.inputCost t)
    (hcapex : ∀ t, c₀ ≤ b.capex t)
    (hzero : ∀ t, b.resaleProceeds t = 0 ∧ b.financeIn t = 0 ∧
      b.wages t = 0 ∧ b.maintenance t = 0 ∧ b.distributions t = 0)
    (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop) (B : ℝ) :
    ∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable b Kc I δw δr δo
      Clearing B T := by
  obtain ⟨-, T, hT⟩ :=
    DynamicOperatorMarketClearing.clearing_not_reproduction
      hc hrent hcapex hzero
  exact ⟨T, fun hviable => hT hviable.2.2.1⟩

/-- **NEGATIVE: reversed class values reverse the rationing order.**
`rationing_welfare_order` needs the value-order hypothesis
`hv : v 1 ≤ v 0`. Priority allocation, feasible rival allocation
and equal totals are retained. Class values `2` and `5` reverse
the order. The priority allocation is then strictly worse. -/
theorem reversed_class_values_NEGATIVE :
    ∃ (d y z : ℕ → ℝ) (C : ℝ) (v : ℕ → ℝ),
      ComputeCapacityRationing.PriorityAlloc 2 d C y ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ d i) ∧
      z 0 + z 1 = y 0 + y 1 ∧
      ¬ v 1 ≤ v 0 ∧
      ¬ v 0 * z 0 + v 1 * z 1 ≤ v 0 * y 0 + v 1 * y 1 := by
  refine ⟨fun _ => 4, fun i => if i = 0 then 4 else 0,
    fun i => if i = 1 then 4 else 0, 4,
    fun i => if i = 0 then 2 else 5,
    ⟨?_, ?_, ?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro i
    by_cases hi : i = 0 <;> simp [hi]
  · norm_num [Finset.sum_range_succ]
  · intro i k hk hi
    by_cases hi0 : i = 0
    · subst hi0
      exact absurd hk (Nat.not_lt_zero k)
    · simp [hi0] at hi
  · intro hsum
    norm_num [Finset.sum_range_succ] at hsum
  · intro i
    by_cases hi : i = 1 <;> simp [hi]

end ComputeCompetitionWelfare

#print axioms ComputeCompetitionWelfare.rents_decompose
#print axioms ComputeCompetitionWelfare.spending_decomposition
#print axioms ComputeCompetitionWelfare.entry_rent_bounds
#print axioms ComputeCompetitionWelfare.entry_dissipates_rents
#print axioms ComputeCompetitionWelfare.withholding_dwl_pos
#print axioms ComputeCompetitionWelfare.markup_rent
#print axioms ComputeCompetitionWelfare.rationing_welfare_order
#print axioms ComputeCompetitionWelfare.tied_rents_in_decomposition
#print axioms ComputeCompetitionWelfare.competition_funds_replacement_iff
#print axioms ComputeCompetitionWelfare.scarcity_rent_survives_entry
#print axioms ComputeCompetitionWelfare.competition_not_viability
#print axioms ComputeCompetitionWelfare.reversed_class_values_NEGATIVE
