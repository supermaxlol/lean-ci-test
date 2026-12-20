/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CostBasedComputeDispatch
import ComputeFirmBudgetPath
import ComputeWorkloadScheduling
import ComputeDemandClearing

/-!
# Dynamic operator market clearing (Stage 1155)

Wave 1 built the pieces of a dated operator industry; none of them cleared a
market across dates. Stage 1147 carries the aggregate compute stock forward
with derived investment, 1148 registers it operator by operator, 1149 gives
the firm a dated cash account with supplied receipts, 1152 queues unserved
workload, 1153 makes operators heterogeneous, and 1154 dispatches a given
demand at least cost at one date. Stage 1133 cleared demand `M / p` against
one cost or one fixed stock at one date; Stage 1137 cleared one technology
with supplied shares and zero profit for all. Neither has a next date.

This stage is the join: a dated equilibrium path in which, at every date,
buyers' demand equals the merit-order dispatch, dispatch determines input
requirements and operator receipts, receipts enter operator budgets (1149
indexed by operator), and additions funded from those budgets sum to the
derived investment path while capacity stays within the serviceable stock.
Price, quantity, capacity and investment are one path, not four supplied
paths. Wages and maintenance sit outside the unit cost `c j t` here: they are
separate budget lines, so rent `(p t - c j t) * x j t` is what remains for
wages, maintenance, replacement capex and distributions.

Two demand modes are kept separate. Spending mode (1133/1146): buyers spend
`M t`, demand is `M t / p t`, price adjusts; this is the headline, because
1146 derived `M t` and 1147 derived investment from it. Physical mode
(1152): workload arrives, backlog is owed, price does not ration. The stage
proves the spending mode and the physical boundary, and does not blend them.

* `clearing_identities`: per date, dispatch sums to demand, receipts
  aggregate to spending, input requirements are bounded by shared inputs,
  and aggregate rent is spending minus dispatch cost.
* `price_regimes`: the dated 1133 regimes. Slack capacity pins price to
  marginal cost; full capacity pins price to spending over total capacity.
* `operator_budget_path`: aggregate receipts and capex over any horizon,
  summed from operator budgets fed by the market.
* `capacity_path`: total capacity within the serviceable stock, and budget
  capex exactly the hardware bill for derived investment.
* `net_eq_rent`: operator net cash flow is rent plus other inflows less
  wages, maintenance, capex and distributions: the bridge viability
  (1156) consumes.
* `exists_path_of_per_date_dispatch`, `stationary_equilibrium_exists`:
  existence where it is honestly provable: conditional assembly from
  per-date witnesses, and the constant path. No fixed point across dates
  is needed because investment is derived and additions allocation is
  supplied; per-date dispatch existence is 1154's question, inherited.
* NEGATIVE `clearing_not_reproduction`: zero rents every date with
  replacement capex recurring exhausts cash in finite time. Clearing is
  not reproduction.
* NEGATIVE `price_cannot_create_capacity`: demand above total capacity
  admits no clearing dispatch at any price, and in physical mode the
  excess is backlog.

**Supplied:** operator costs and requirements, shared input capacities,
spending path `M t` (derived by 1146 only in its setting), serviceable
stock path, derived investment path `I t` (1147's `inv` at instantiation),
additions allocation, budget lines other than receipts/input cost/capex,
opening cash. **Derived:** the equilibrium definition and its per-date
identities, price regimes, budget feeding and aggregation, capacity and
capex consistency, the rent form of net cash flow, conditional and
stationary existence, and both negative boundaries.

**Built on:** 1154 dispatch and merit order, 1149 budgets, 1152 schedule,
1133 demand shape. Nothing from those stages is re-proved.

**Status: PARTIAL. Clearing and solvency are supplied fields and hypotheses. Path existence is assembly from supplied clearing and solvency. It is not derived.
cost-minimising, not strategic; household demand feedback is derived only
in 1146's setting.

**Not claimed:** entry or exit (1157), bidding (1158), rationing (1159),
tied bottleneck rents (1160), optimal capacity investment (1163), long-run
equilibrium with entry (1164), viability itself (1156), general existence
(1244).
-/

namespace DynamicOperatorMarketClearing

open scoped BigOperators
open Finset CostBasedComputeDispatch ComputeFirmBudgetPath

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]

/-- One date of operator-market clearing, spending mode: demand equals
dispatch, dispatch is merit-order at marginal cost `lam`, price is at least
`lam`, with equality when any operator has slack capacity. The price clause
is the dated form of Stage 1133's two short-run regimes. -/
def ClearsAt (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
    (M p D : ℝ) (x : J → ℝ) : Prop :=
  0 < p ∧ D = M / p ∧
  FeasibleDispatch cap a X D x ∧
  (∃ lam, MeritOrder c cap x lam ∧ lam ≤ p ∧
    ((∃ j, x j < cap j) → p = lam))

/-- A dynamic operator-market equilibrium path, spending mode. Parameters
are the economy: dated costs `c`, requirements `a`, shared inputs `X`,
spending `M`, hardware price `q`, derived investment `I` (Stage 1147's
`inv` at instantiation) and serviceable stock `serv` (Stage 1148's register
at instantiation). Fields are the path: capacities, dispatch, price,
demand, additions and operator budgets, tied together by clearing,
capacity consistency, additions consistency and budget feeding. -/
structure DynamicEq (c : J → ℕ → ℝ) (a : J → ι → ℝ) (X : ι → ℕ → ℝ)
    (M : ℕ → ℝ) (q : ℝ) (I : ℕ → ℝ) (serv : J → ℕ → ℝ) where
  cap : J → ℕ → ℝ
  x : J → ℕ → ℝ
  p : ℕ → ℝ
  D : ℕ → ℝ
  additions : J → ℕ → ℝ
  budget : J → Budget
  clears : ∀ t, ClearsAt (fun j => c j t) (fun j => cap j t) a
    (fun k => X k t) (M t) (p t) (D t) (fun j => x j t)
  cap_le_serviceable : ∀ j t, cap j t ≤ serv j t
  additions_sum : ∀ t, ∑ j, additions j t = I t
  receipts_eq : ∀ j t, (budget j).receipts t = p t * x j t
  inputCost_eq : ∀ j t, (budget j).inputCost t = c j t * x j t
  capex_eq : ∀ j t, (budget j).capex t = q * additions j t
  solvent : ∀ j, (budget j).Valid ∧ ∀ T, (budget j).Solvent T

variable {c : J → ℕ → ℝ} {a : J → ι → ℝ} {X : ι → ℕ → ℝ}
variable {M I : ℕ → ℝ} {q : ℝ} {serv : J → ℕ → ℝ}

omit [Fintype ι] [DecidableEq J] in
/-- **Per-date accounts.** In equilibrium every date: dispatch sums to
demand, receipts aggregate to spending, input requirements respect shared
inputs, and aggregate rent is spending minus dispatch cost. Dispatch
determines input requirements and receipts; nothing is supplied twice. -/
theorem clearing_identities (E : DynamicEq c a X M q I serv) (t : ℕ) :
    ∑ j, E.x j t = E.D t ∧
    ∑ j, E.p t * E.x j t = M t ∧
    (∀ k, ∑ j, a j k * E.x j t ≤ X k t) ∧
    ∑ j, (E.p t - c j t) * E.x j t =
      M t - dispatchCost (fun j => c j t) (fun j => E.x j t) := by
  obtain ⟨hp, hD, hfeas, -⟩ := E.clears t
  obtain ⟨-, hxD, hX⟩ := hfeas
  have hrev : ∑ j, E.p t * E.x j t = M t := by
    rw [← Finset.mul_sum, hxD, hD]
    field_simp
  refine ⟨hxD, hrev, hX, ?_⟩
  have hterm : ∀ j, (E.p t - c j t) * E.x j t =
      E.p t * E.x j t - c j t * E.x j t := fun j => by ring
  rw [sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, hrev]
  rfl

omit [Fintype ι] [DecidableEq J] in
/-- **The dated 1133 regimes.** At each date exactly one shape holds:
slack: some operator below capacity, price is marginal cost, and no
dispatched operator sells below cost; or full: every operator at
capacity, demand is total capacity, and spending is price times total
capacity (so price is spending over total capacity when that is
positive), at least marginal cost. Price is determined by marginal cost
when capacity is slack and by spending over capacity when it binds. The
product form is stated because at zero spending and zero capacity the
division form would pin price to zero, which clearing does not. -/
theorem price_regimes (E : DynamicEq c a X M q I serv) (t : ℕ) :
    ((∃ j, E.x j t < E.cap j t) ∧
      (∃ lam, MeritOrder (fun j => c j t) (fun j => E.cap j t)
        (fun j => E.x j t) lam ∧ E.p t = lam) ∧
      ∀ j, 0 < E.x j t → c j t ≤ E.p t) ∨
    ((∀ j, E.x j t = E.cap j t) ∧ E.D t = ∑ j, E.cap j t ∧
      E.p t * ∑ j, E.cap j t = M t ∧
      ∃ lam, MeritOrder (fun j => c j t) (fun j => E.cap j t)
        (fun j => E.x j t) lam ∧ lam ≤ E.p t) := by
  obtain ⟨hp, hD, hfeas, lam, hmerit, hlamP, hslack⟩ := E.clears t
  obtain ⟨hxb, hxD, -⟩ := hfeas
  by_cases h : ∃ j, E.x j t < E.cap j t
  · refine Or.inl ⟨h, ⟨lam, hmerit, hslack h⟩, fun j hj => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx0 : E.x j t = 0 := (hmerit j).2 (by rw [← hslack h]; exact hlt)
    linarith
  · push Not at h
    have hfull : ∀ j, E.x j t = E.cap j t :=
      fun j => le_antisymm (hxb j).2 (h j)
    have hDcap : E.D t = ∑ j, E.cap j t := by
      rw [← hxD]
      exact sum_congr rfl fun j _ => hfull j
    have hM : E.p t * E.D t = M t := by
      rw [hD]; field_simp
    refine Or.inr ⟨hfull, hDcap, ?_, lam, hmerit, hlamP⟩
    rw [← hDcap]
    exact hM

omit [Fintype ι] [DecidableEq J] in
/-- **Budgets fed by the market, aggregated.** Over any horizon, aggregate
operator receipts are cumulative spending and aggregate operator capex is
the hardware bill for cumulative derived investment. The consolidated
budget is the sum of operator budgets; per-operator solvency is the field,
and aggregate solvency hiding one operator's deficit is resolution (1215),
not clearing. -/
theorem operator_budget_path (E : DynamicEq c a X M q I serv) (T : ℕ) :
    ∑ j, ∑ t ∈ Finset.range T, (E.budget j).receipts t =
      ∑ t ∈ Finset.range T, M t ∧
    ∑ j, ∑ t ∈ Finset.range T, (E.budget j).capex t =
      q * ∑ t ∈ Finset.range T, I t := by
  constructor
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl fun j _ => E.receipts_eq j t]
    exact (clearing_identities E t).2.1
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl fun j _ => E.capex_eq j t, ← Finset.mul_sum,
      E.additions_sum t]

omit [Fintype ι] [DecidableEq J] in
/-- **Capacity evolves from the stock, capex enters it.** Total capacity
never exceeds the serviceable stock, and each date's budget capex is
exactly the hardware bill `q * I t` for derived investment. No capacity
appears without a budget line and no budget capex disappears without
entering the stock additions sum. -/
theorem capacity_path (E : DynamicEq c a X M q I serv) (t : ℕ) :
    ∑ j, E.cap j t ≤ ∑ j, serv j t ∧
    ∑ j, (E.budget j).capex t = q * I t := by
  refine ⟨Finset.sum_le_sum fun j _ => E.cap_le_serviceable j t, ?_⟩
  rw [sum_congr rfl fun j _ => E.capex_eq j t, ← Finset.mul_sum,
    E.additions_sum t]

omit [Fintype ι] [DecidableEq J] in
/-- **Net cash flow is rent plus named lines.** Each operator's net flow
is rent `(p t - c j t) * x j t`, plus resale and finance-in, less wages,
maintenance, capex and distributions. Replacement is funded from the
market alone exactly when cumulative rent covers the other lines; that
inequality along the path is viability (1156), not clearing. -/
theorem net_eq_rent (E : DynamicEq c a X M q I serv) (j : J) (t : ℕ) :
    (E.budget j).net t = (E.p t - c j t) * E.x j t
      + (E.budget j).resaleProceeds t + (E.budget j).financeIn t
      - (E.budget j).wages t - (E.budget j).maintenance t
      - (E.budget j).capex t - (E.budget j).distributions t := by
  unfold Budget.net
  rw [E.receipts_eq j t, E.inputCost_eq j t]
  ring

omit [Fintype ι] [DecidableEq J] in
/-- **Existence, conditional and finite-horizon in content.** Given
per-date clearing witnesses, capacity and additions consistency, and
solvent operator budgets fed by the market, a dynamic equilibrium exists
by assembly: dates interact only through state already fixed by the
serviceable-stock and budget paths, so no fixed point across dates is
needed. Per-date dispatch existence itself is Stage 1154's question and
is inherited as hypothesis, not assumed away. -/
theorem exists_path_of_per_date_dispatch
    (cap x : J → ℕ → ℝ) (p D : ℕ → ℝ) (additions : J → ℕ → ℝ)
    (budget : J → Budget)
    (hclears : ∀ t, ClearsAt (fun j => c j t) (fun j => cap j t) a
      (fun k => X k t) (M t) (p t) (D t) (fun j => x j t))
    (hcap : ∀ j t, cap j t ≤ serv j t)
    (hadd : ∀ t, ∑ j, additions j t = I t)
    (hrec : ∀ j t, (budget j).receipts t = p t * x j t)
    (hin : ∀ j t, (budget j).inputCost t = c j t * x j t)
    (hcapex : ∀ j t, (budget j).capex t = q * additions j t)
    (hsolv : ∀ j, (budget j).Valid ∧ ∀ T, (budget j).Solvent T) :
    Nonempty (DynamicEq c a X M q I serv) :=
  ⟨⟨cap, x, p, D, additions, budget, hclears, hcap, hadd, hrec, hin,
    hcapex, hsolv⟩⟩

omit [Fintype ι] [DecidableEq J] in
/-- **Existence, stationary case.** Constant costs, capacities, spending,
investment and serviceable stock, a one-date clearing witness, and solvent
budgets fed by the constant market: the constant path is a dynamic
equilibrium. Its hypotheses are supplied; this is not the long-run
equilibrium with entry (1164). -/
theorem stationary_equilibrium_exists
    (c₀ cap₀ x₀ serv₀ additions₀ : J → ℝ) (a : J → ι → ℝ) (X₀ : ι → ℝ)
    (M₀ p₀ D₀ q I₀ : ℝ) (budget : J → Budget)
    (hclear : ClearsAt c₀ cap₀ a X₀ M₀ p₀ D₀ x₀)
    (hcap : ∀ j, cap₀ j ≤ serv₀ j)
    (hadd : ∑ j, additions₀ j = I₀)
    (hrec : ∀ j t, (budget j).receipts t = p₀ * x₀ j)
    (hin : ∀ j t, (budget j).inputCost t = c₀ j * x₀ j)
    (hcapex : ∀ j t, (budget j).capex t = q * additions₀ j)
    (hsolv : ∀ j, (budget j).Valid ∧ ∀ T, (budget j).Solvent T) :
    Nonempty (DynamicEq (fun j _ => c₀ j) a (fun k _ => X₀ k)
      (fun _ => M₀) q (fun _ => I₀) (fun j _ => serv₀ j)) :=
  exists_path_of_per_date_dispatch (fun j _ => cap₀ j) (fun j _ => x₀ j)
    (fun _ => p₀) (fun _ => D₀) (fun j _ => additions₀ j) budget
    (fun _ => hclear) (fun j _ => hcap j) (fun _ => hadd)
    hrec hin hcapex hsolv

/-- **NEGATIVE: clearing is not reproduction.** An operator whose receipts
exactly cover input cost every date: zero rent, the marginal-cost pricing
outcome: with no resale, finance-in, wages, maintenance or distributions,
but replacement capex of at least `c₀ > 0` recurring, loses at least `c₀`
of cash per date and is insolvent in finite time, however cleanly the
market clears. Marginal-cost pricing with no scarcity rent does not fund
replacement; reproduction needs rents, finance-in, or retained surplus
from somewhere named. -/
theorem clearing_not_reproduction {b : Budget} {c₀ : ℝ} (hc : 0 < c₀)
    (hrent : ∀ t, b.receipts t = b.inputCost t)
    (hcapex : ∀ t, c₀ ≤ b.capex t)
    (hzero : ∀ t, b.resaleProceeds t = 0 ∧ b.financeIn t = 0 ∧
      b.wages t = 0 ∧ b.maintenance t = 0 ∧ b.distributions t = 0) :
    (∀ T : ℕ, b.cash T ≤ b.cash0 - T * c₀) ∧ ∃ T : ℕ, ¬ b.Solvent T := by
  have hnet : ∀ t, b.net t ≤ -c₀ := by
    intro t
    obtain ⟨h1, h2, h3, h4, h5⟩ := hzero t
    unfold Budget.net
    rw [hrent t, h1, h2, h3, h4, h5]
    linarith [hcapex t]
  have hbound : ∀ T : ℕ, b.cash T ≤ b.cash0 - T * c₀ := by
    intro T
    unfold Budget.cash
    have hsum : (∑ s ∈ Finset.range T, b.net s)
        ≤ ∑ _s ∈ Finset.range T, (-c₀) :=
      Finset.sum_le_sum fun s _ => hnet s
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith [hsum]
  refine ⟨hbound, ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (b.cash0 / c₀)
  refine ⟨T, fun hsolv => ?_⟩
  have hclose : 0 ≤ b.cash T := hsolv T (le_refl T)
  have hTc : b.cash0 < T * c₀ := by
    have h := (div_lt_iff₀ hc).mp hT
    linarith [h]
  linarith [hbound T, hclose, hTc]

omit [Fintype ι] [DecidableEq J] in
/-- **NEGATIVE: price cannot create capacity.** Demand above total
capacity admits no clearing dispatch at any price (Stage 1154
infeasibility), and in physical mode work present above total capacity
remains as backlog next date at least by the excess (Stage 1152 schedule
identity): price rations spending demand, it does not add units, and
investment bought at a date enters capacity only through later additions.
Who waits is rationing (1159); that someone waits is proved here. -/
theorem price_cannot_create_capacity
    (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ) (M D : ℝ)
    (hD : ∑ j, cap j < D) :
    (∀ p x, ¬ ClearsAt c cap a X M p D x) ∧
    ∀ W S B : ℕ → ℝ, ComputeWorkloadScheduling.Schedule W
        (fun _ => ∑ j, cap j) S B →
      ∀ t, B t + W t - ∑ j, cap j ≤ B (t + 1) := by
  refine ⟨fun p x hclear => ?_, fun W S B hSched t => ?_⟩
  · exact (CostBasedComputeDispatch.infeasible_above_capacity
      (cap := cap) (a := a) (X := X) (D := D)).1 hD x hclear.2.2.1
  · have hle : S t ≤ ∑ j, cap j := hSched.2.1 t
    have hid : B (t + 1) = B t + W t - S t := hSched.2.2.2 t
    linarith

end DynamicOperatorMarketClearing

#print axioms DynamicOperatorMarketClearing.clearing_identities
#print axioms DynamicOperatorMarketClearing.price_regimes
#print axioms DynamicOperatorMarketClearing.operator_budget_path
#print axioms DynamicOperatorMarketClearing.capacity_path
#print axioms DynamicOperatorMarketClearing.net_eq_rent
#print axioms DynamicOperatorMarketClearing.exists_path_of_per_date_dispatch
#print axioms DynamicOperatorMarketClearing.stationary_equilibrium_exists
#print axioms DynamicOperatorMarketClearing.clearing_not_reproduction
#print axioms DynamicOperatorMarketClearing.price_cannot_create_capacity
