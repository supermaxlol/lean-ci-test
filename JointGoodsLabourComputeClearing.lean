/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GoodsComputeResourceConstraint
import HouseholdComputeDemand
import FirmComputeInvestmentFunding
import CostBasedComputeDispatch
import ComputeFactorSubstitution

/-!
# Joint goods/labour/compute clearing (Stage 1174)

Earlier stages cleared one market at a time: Stage 1130 goods and capital
with compute absent, Stage 1137 compute with spending given, Stage 1155
compute across dates. This stage states one date at which the three
markets clear together, so the consistency conditions between them are
theorems rather than juxtapositions — the criticism Stage 1146's audit
made of its own one-period equilibrium.

The clearing object ties together: the Stage 1171 resource constraint
(consumption, goods investment and compute's real resource cost exhaust
gross output `Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`); factor prices
at marginal products (Stage 1167 `wageC`, `rentC`); the compute price at
zero-profit unit cost (Stage 1137, slack capacity); household compute
spending `Mh` paying for the services delivered, `p * C = Mh` (Stage
1172's aggregate quantity `Mh / p` at derived spending); and the firm
choosing that same quantity optimally, `C = Cstar p` (Stage 1169).
Households fund the compute stock's services and firms use them as an
input, so the two demands are demands for one quantity, and joint
clearing is exactly the condition that they agree.

**Supplied:** productivity `A`, shares `α` and `γ`, factor quantities
`K` and `L` (labour supply is fixed; chosen labour is not claimed),
input prices `q` and requirements `a`, household compute spending `Mh`.
**Derived:** wage `w`, rent `r`, compute price `p` in the slack regime,
quantity `C`, the consumption/investment split's total, and every
consistency identity below.

* `joint_clearing_consistent` (headline): Euler exhaustion on gross
  output, `w * L + r * K + p * C = Y`; factor incomes exhaust *net*
  output, `w * L + r * K = netOutput`; household spending is pinned to
  compute's Euler share, `Mh = γ * Y`; the split divides factor
  incomes, `cons + invG = w * L + r * K`; and the priced input bill
  equals `Mh` exactly (Stage 1171 `resource_cost_identity_of_supplied_prices`). Spending,
  quantity and output cannot be chosen independently.
* `walras_redundancy`: given factor pricing and `p * C` equal to the
  resource cost, the goods leg (resource exhaustion) holds exactly when
  the split divides factor incomes. One leg is redundant given the
  others and the budgets; the markets are not independent.
* `price_regimes`: slack capacity gives `p = unitCost q a` and zero
  operator rent over the input bill; a binding-capacity price
  `p ≥ unitCost q a` leaves rent `(p - unitCost q a) * C ≥ 0`, strict
  when the price strictly exceeds unit cost, and household quantity
  demand falls strictly as the price rises at fixed spending (Stage
  1172 `demand_elasticity`). The dated dispatch form of the regimes is
  Stage 1155 `price_regimes`, cited there.
* `labour_price_consistent`: at `γ = 0` the wage and rent are Stage
  1005's `FactorPrices.wage` and `FactorPrices.rent`, and Euler
  exhaustion is Stage 1005's `euler` — the regression to the
  pre-compute factor prices. The boundary is `γ = 0`, not `C = 0`
  (Stage 1167 essentiality).
* `existence_conditional`: in the slack regime, given positive state
  and unit cost and household spending consistent with derived demand
  (`Mh = γ * Y` at `Cstar (unitCost q a)`), prices and a split clearing
  all three markets exist, constructed explicitly; the slack price is
  pinned at unit cost (`price_unique_slack`). The spending-consistency
  hypothesis is the content, not a technicality: it is the equation
  Stage 1175's stationary path must satisfy every date. No dispatch
  minimiser is assumed beyond Stage 1154's status, and the operator
  split remains non-unique under cost ties (Stage 1154
  `ties_not_pinned`).
* `compute_raises_wage`: compute deepening raises the wage level
  (Stage 1170 `wageC_strictMonoOn_C`), and cheaper compute raises it
  through derived demand (Stage 1170
  `wage_level_rises_cheap_compute`) — complementarity in levels, while
  factor shares stay fixed (Stage 1170 `shares_not_policy`).
* `clearing_without_funding` (NEGATIVE): joint clearing at a date does
  not fund next date's investment. With zero saving and zero retained
  cash the Stage 1173 funding identity cannot hold for the clearing
  split, since goods investment plus the compute bill is positive.
  Clearing is not reproduction, dated analogue of Stage 1155
  `clearing_not_reproduction`.
* `price_cannot_clear_physical_shortage` (NEGATIVE): demand above
  total operator capacity admits no feasible dispatch at any price
  (Stage 1154 `infeasible_above_capacity`); within the date the
  shortage is backlog or rationing (Stages 1152, 1159), not a price.

**Built on.** Stage 1171 (`ResourceFeasible`, `netOutput`,
`resource_cost_identity_of_supplied_prices`, `resource_identity`), Stage 1167 (`Y`, `wageC`,
`rentC`, `rC`, `euler_augmented`, `factor_shares`), Stage 1169
(`Cstar`, `demand_derived`, `marginal_at_cstar`, `cstar_pos`), Stage
1172 (`computeDemand`, `demand_elasticity`, aggregate quantity at
derived spending), Stage 1170 (wage complementarity), Stage 1173
(`Funding`), Stage 1154 (`FeasibleDispatch`,
`infeasible_above_capacity`), Stage 1136 (`unitCost`), Stage 1137
(zero-profit price), Stage 1005 (`FactorPrices.wage`, `rent`, `euler`).

**Status: PARTIAL.** Joint consistency, Walras redundancy, the price
regimes and conditional slack-regime existence are proved as stated,
but labour supply is fixed, existence is conditional on the
spending-consistency equation, capacity-binding prices are
characterised rather than derived from dispatch, and log utility with
full depreciation of goods capital is inherited. Stationarity is
Stage 1175; the integrated equilibrium is Stage 1176.

**Not claimed.** General existence, chosen labour, unequal patience,
any number about a real economy.
-/

noncomputable section

namespace JointGoodsLabourComputeClearing

open scoped BigOperators
open Finset ComputeAugmentedProduction JointComputeFactorChoice
  GoodsComputeResourceConstraint

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- One date of joint clearing, slack-capacity form. `Mh` is aggregate
household compute spending (Stage 1172's derived spending at
instantiation); the firm-optimal quantity and the household-funded
quantity are the same `C`. -/
structure JointClearing (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ) : Prop where
  goods : ResourceFeasible A α γ K L C q a cons invG
  labour : w = wageC A α γ K L C
  capital : r = rentC A α γ K L C
  price_cost : p = unitCost q a
  household_demand : p * C = Mh
  firm_optimal : C = FirmOptimalComputeDemand.Cstar A α γ K L p

/-- **Joint clearing is consistent exactly at Euler exhaustion.**
Factor payments exhaust gross output, factor incomes exhaust net
output, household spending is compute's Euler share, the split divides
factor incomes, and the input bill is household spending. -/
theorem joint_clearing_consistent (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p)
    (h : JointClearing A α γ K L C w r p cons invG Mh q a) :
    w * L + r * K + p * C = Y A α γ K L C ∧
      w * L + r * K = netOutput A α γ K L C q a ∧
      Mh = γ * Y A α γ K L C ∧
      cons + invG = w * L + r * K ∧
      NetOutputAfterComputeCosts.inputDiversion q a C = Mh := by
  have hC : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL hγ hp
  have heuler := euler_augmented A α γ K L C hK hL hC
  have hprice : rC A α γ K L C = p := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.marginal_at_cstar A α γ K L p
      hA hK hL hγ hγ1 hp
  have hdem : p * C = γ * Y A α γ K L C := by
    have hd := FirmOptimalComputeDemand.demand_derived A α γ K L p
      hA hK hL hγ hγ1 hp
    rw [← h.firm_optimal] at hd
    exact hd
  have hsplit := resource_cost_identity_of_supplied_prices A α γ K L C p Mh q a cons invG
    h.goods h.household_demand.symm h.price_cost
  have hpriceC : rC A α γ K L C * C = p * C := by rw [hprice]
  have hres := resource_identity A α γ K L C q a cons invG h.goods
  refine ⟨?_, ?_, by linarith [hdem, h.household_demand], ?_, hsplit.2.1⟩ <;>
    rw [h.labour, h.capital] <;>
    linarith [heuler, hpriceC, hdem, h.household_demand, hsplit.1, hres]

/-- **Walras redundancy.** Given factor pricing at marginal products
and the compute bill equal to the resource cost, the goods leg holds
exactly when consumption plus goods investment divides factor incomes:
any one leg is implied by the others with the budgets. -/
theorem walras_redundancy (A α γ K L C w r p cons invG : ℝ)
    (q a : κ → ℝ) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (hw : w = wageC A α γ K L C) (hr : r = rentC A α γ K L C)
    (hprice : rC A α γ K L C = p) (hbill : p * C = resourceCostOf q a C) :
    (cons + invG + resourceCostOf q a C = Y A α γ K L C) ↔
      cons + invG = w * L + r * K := by
  have heuler := euler_augmented A α γ K L C hK hL hC
  have hpriceC : rC A α γ K L C * C = p * C := by rw [hprice]
  rw [hw, hr]
  constructor <;> intro hleg <;> linarith [heuler, hpriceC, hbill, hleg]

/-- **Price regimes.** Slack capacity: price is unit cost and operator
rent over the input bill is zero. Binding capacity: a price at or
above unit cost leaves non-negative rent, strict above unit cost, and
household quantity demand falls strictly in the price at fixed
spending. -/
theorem price_regimes (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ) (hC : 0 < C)
    (h : JointClearing A α γ K L C w r p cons invG Mh q a)
    {θ e p' : ℝ} (hθ : 0 < θ) (he : 0 < e) (hp : 0 < p) (hp' : p < p') :
    p = unitCost q a ∧ p * C - resourceCostOf q a C = 0 ∧
      (∀ pb : ℝ, unitCost q a ≤ pb →
        0 ≤ (pb - unitCost q a) * C ∧
          (unitCost q a < pb → 0 < (pb - unitCost q a) * C)) ∧
      HouseholdComputeDemand.computeDemand θ p' e <
        HouseholdComputeDemand.computeDemand θ p e := by
  refine ⟨h.price_cost, ?_, ?_, ?_⟩
  · unfold resourceCostOf
    rw [h.price_cost]
    ring
  · intro pb hpb
    exact ⟨mul_nonneg (by linarith) hC.le,
      fun hlt => mul_pos (by linarith) hC⟩
  · exact (HouseholdComputeDemand.demand_elasticity hθ he hp
      (by linarith) hp').1

/-- **The `γ = 0` regression.** Wage and rent are Stage 1005's factor
prices and Euler exhaustion is Stage 1005's identity. -/
theorem labour_price_consistent (A α K L C : ℝ) (hK : 0 < K) (hL : 0 < L)
    (_hC : 0 < C) :
    wageC A α 0 K L C = FactorPrices.wage A α K L ∧
      rentC A α 0 K L C = FactorPrices.rent A α K L ∧
      FactorPrices.wage A α K L * L + FactorPrices.rent A α K L * K =
        FactorPrices.output A α K L := by
  refine ⟨?_, ?_, FactorPrices.euler A α K L hK hL⟩ <;>
    simp [wageC, rentC, FactorPrices.wage, FactorPrices.rent]

/-- **Conditional existence, slack regime.** Given a positive state,
positive unit cost, and household spending consistent with derived
demand at the zero-profit price, prices and a split clearing goods,
labour and compute exist, constructed explicitly. -/
theorem existence_conditional (A α γ K L Mh : ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hp : 0 < unitCost q a)
    (hMh : Mh = γ * Y A α γ K L
      (FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a))) :
    ∃ w r p C cons invG : ℝ,
      JointClearing A α γ K L C w r p cons invG Mh q a ∧
        0 < C ∧ cons + invG = (1 - γ) * Y A α γ K L C := by
  set C := FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a) with hCdef
  have hC : 0 < C :=
    FirmOptimalComputeDemand.cstar_pos A α γ K L (unitCost q a)
      hA hK hL hγ hp
  have hdem : unitCost q a * C = γ * Y A α γ K L C := by
    have hd := FirmOptimalComputeDemand.demand_derived A α γ K L
      (unitCost q a) hA hK hL hγ hγ1 hp
    rw [← hCdef] at hd
    exact hd
  have hY : 0 < Y A α γ K L C := output_pos A α γ K L C hA hK hL hC
  refine ⟨wageC A α γ K L C, rentC A α γ K L C, unitCost q a, C,
    (1 - γ) * Y A α γ K L C, 0, ⟨?_, rfl, rfl, rfl, ?_, rfl⟩, hC, by ring⟩
  · refine ⟨mul_nonneg (by linarith) hY.le, le_refl 0, ?_⟩
    unfold resourceCostOf
    linarith [hdem]
  · rw [hMh]
    exact hdem

/-- **The slack price is pinned.** Any joint clearing in the slack
form has price exactly unit cost; what remains non-unique is the
operator split under cost ties, not the price. -/
theorem price_unique_slack (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ)
    (h : JointClearing A α γ K L C w r p cons invG Mh q a) :
    p = unitCost q a :=
  h.price_cost

/-- **Compute raises the wage level.** Deepening compute raises the
marginal product of labour, and cheaper compute raises it through
derived demand: complements in levels. -/
theorem compute_raises_wage (A α γ K L p p' : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hp : 0 < p) (hp' : 0 < p') (hpp : p' < p) :
    (∀ C D : ℝ, 0 < C → C < D →
      wageC A α γ K L C < wageC A α γ K L D) ∧
      wageC A α γ K L (FirmOptimalComputeDemand.Cstar A α γ K L p) <
        wageC A α γ K L (FirmOptimalComputeDemand.Cstar A α γ K L p') := by
  have hmono := ComputeFactorSubstitution.wageC_strictMonoOn_C
    A α γ K L hA hK hL hγ hαγ
  refine ⟨fun C D hC hCD => hmono (Set.mem_Ioi.mpr hC)
    (Set.mem_Ioi.mpr (by linarith)) hCD, ?_⟩
  exact ComputeFactorSubstitution.wage_level_rises_cheap_compute
    A α γ K L p p' hA hK hL hγ hγ1 hαγ hp hp' hpp

/-- **Clearing without funding (NEGATIVE).** Joint clearing does not
fund investment: at zero saving and zero retained cash, Stage 1173's
funding identity cannot hold for the clearing split, because goods
investment plus the compute bill is strictly positive. -/
theorem clearing_without_funding (A α γ K L C w r p cons invG Mh : ℝ)
    (q a : κ → ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hp : 0 < p)
    (h : JointClearing A α γ K L C w r p cons invG Mh q a) :
    ¬ FirmComputeInvestmentFunding.Funding 0 0 invG (p * C) := by
  have hC : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL hγ hp
  intro hfund
  have hbill : 0 < p * C := mul_pos hp hC
  linarith [hfund.identity, h.goods.invG_nonneg, hbill]

omit [Fintype κ] [DecidableEq J] in
/-- **Price cannot clear a physical shortage (NEGATIVE).** Demand
above total operator capacity admits no feasible dispatch, whatever
price is posted; the shortage is backlog or rationing within the
date. -/
theorem price_cannot_clear_physical_shortage (cap : J → ℝ)
    (a : J → κ → ℝ) (X : κ → ℝ) (C : ℝ) (hcap : ∑ j, cap j < C) :
    ∀ x : J → ℝ, ¬ CostBasedComputeDispatch.FeasibleDispatch cap a X C x :=
  (CostBasedComputeDispatch.infeasible_above_capacity).1 hcap

end JointGoodsLabourComputeClearing

#print axioms JointGoodsLabourComputeClearing.joint_clearing_consistent
#print axioms JointGoodsLabourComputeClearing.walras_redundancy
#print axioms JointGoodsLabourComputeClearing.price_regimes
#print axioms JointGoodsLabourComputeClearing.labour_price_consistent
#print axioms JointGoodsLabourComputeClearing.existence_conditional
#print axioms JointGoodsLabourComputeClearing.price_unique_slack
#print axioms JointGoodsLabourComputeClearing.compute_raises_wage
#print axioms JointGoodsLabourComputeClearing.clearing_without_funding
#print axioms JointGoodsLabourComputeClearing.price_cannot_clear_physical_shortage
