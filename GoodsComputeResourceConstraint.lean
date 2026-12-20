/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL identity. Spending equals price times quantity and price equals unit cost are supplied hypotheses. The theorem rearranges them. Price and quantity choice are not derived here.
 Headline substitutes supplied price and spending equalities into assumed feasible split.

-/
import NetOutputAfterComputeCosts
import FirmOptimalComputeDemand

/-!
# Goods–compute resource constraint (Stage 1171)

Stage 1146 stated its own gap: compute was a consumption good, and "the
resource cost of compute inputs is not taken out of goods output". Stage 1167
made compute a productive input, `Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`,
and Stage 1168 defined net output with the resource cost deducted once.
This stage states the dated resource constraint those definitions serve:
consumption, goods investment and compute's real resource cost exhaust
gross output — nothing counted twice, nothing free.

**Supplied:** productivity `A`, shares `α` and `γ`, factor quantities
`K`, `L`, `C`, input prices `q` and requirements `a`. **Derived:** the
resource cost `unitCost q a * C`, net output, and the feasible
consumption/investment split. Neither `C` nor `q` is cleared here: firm
demand for `C` is Stage 1169, household demand Stage 1172, joint clearing
Stage 1174.

* `resource_identity`: a feasible split satisfies
  `cons + invG = netOutput`, the Stage 1130 goods identity with gross
  output replaced by output net of compute's resource cost.
* `resource_cost_identity_of_supplied_prices` (headline): when compute spending `M = p * C` is
  booked inside consumption (Stage 1146 accounting) and operators earn
  zero profit at `p = unitCost q a` (Stage 1137), the money paid *is* the
  resource cost: `cons + invG + M = Y` and the priced input bill
  `∑ k, q k * (a k * C)` equals `M` exactly. Deducting both `M` and the
  input bill therefore overstates the deduction by exactly `M`.
* `net_le_gross`: net output is at most gross, strictly below exactly
  when the resource cost is positive.
* `gamma_zero_recovers`: at `γ = 0` gross output is Stage 1005's
  `FactorPrices.output` (Stage 1167 `recovers_factor_prices`), so net
  output is two-factor output less the resource cost, and with zero
  resource cost the pre-compute identity is recovered exactly. Note the
  boundary is `γ = 0`, not `C = 0`: with `γ > 0` compute is essential
  (Stage 1167 `no_compute_no_output`), so there is no `C = 0` regression
  to Stage 1130 at positive `γ`.
* `resourceCost_1147_bridge`: Stage 1147's carried resource cost
  `(1 - λ) * M_t` equals the real resource cost `unitCost q a * C`
  exactly when `(1 - λ) * p = unitCost q a` (given `M_t = p * C`,
  `C ≠ 0`). The share `λ` stops being free once input prices are named:
  the two accountings agree only at that `λ`.
* `feasible_iff_net_nonneg`: a non-negative consumption/investment split
  exists exactly when net output is non-negative.
* `net_at_optimal_demand`: at Stage 1169's derived demand and the
  zero-profit price, the resource cost absorbs exactly compute's Euler
  share `γ * Y`, so a feasible split divides `(1 - γ) * Y` between
  consumption and goods investment.
* `compute_not_free` (NEGATIVE): with `C > 0` and `unitCost q a > 0`,
  every feasible split has `cons + invG < Y`, short of gross output by
  exactly `unitCost q a * C`. Booking `cons + invG = Y` — the Stage 1146
  accounting, cost undeducted — overstates available goods by that
  amount. This is the formal statement of the gap Stage 1146 named.

**Built on.** Stage 1168 (`Ynet`, `inputDiversion`, `inputDiversion_eq`,
`no_double_deduction` — net output and the input bill are defined there
and cited, not redefined), Stage 1167 (`Y`, `recovers_factor_prices`),
Stage 1169 (`Cstar`, `demand_derived`), Stage 1147 (`resourceCost`),
Stage 1136 (`unitCost`), Stage 1137 (zero-profit price), Stage 1130
(`goods_clear`, the identity this extends), Stage 1146 (spending `M`
booked inside consumption).

**Status: PARTIAL.** The resource identity, the deducted-once headline,
the Stage 1147 bridge and the feasible-split characterisation are proved
as stated, but `C`, `q` and the split itself are supplied: no buyer
demands `C` here, no input market clears `q`, and consumption versus
investment is not chosen. Those are Stages 1172–1174.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

noncomputable section

namespace GoodsComputeResourceConstraint

open scoped BigOperators
open Finset ComputeAugmentedProduction JointComputeFactorChoice
  NetOutputAfterComputeCosts

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Real resource cost of delivering compute services `C` at input prices
`q` and requirements `a`: the goods value of the inputs used up. This is
Stage 1168's priced input diversion (`resourceCostOf_eq_inputDiversion`). -/
def resourceCostOf (q a : κ → ℝ) (C : ℝ) : ℝ := unitCost q a * C

/-- Net goods output after paying compute's real inputs: Stage 1168's
`Ynet` at the resource cost above. -/
def netOutput (A α γ K L C : ℝ) (q a : κ → ℝ) : ℝ :=
  Ynet A α γ K L C (resourceCostOf q a C)

/-- A dated resource-feasible split: consumption and goods investment are
non-negative and, with compute's resource cost, exhaust gross output. -/
structure ResourceFeasible (A α γ K L C : ℝ) (q a : κ → ℝ)
    (cons invG : ℝ) : Prop where
  cons_nonneg : 0 ≤ cons
  invG_nonneg : 0 ≤ invG
  exhausts : cons + invG + resourceCostOf q a C = Y A α γ K L C

/-- The resource cost is Stage 1168's priced input diversion. -/
theorem resourceCostOf_eq_inputDiversion (q a : κ → ℝ) (C : ℝ) :
    resourceCostOf q a C = inputDiversion q a C := by
  unfold resourceCostOf
  rw [inputDiversion_eq]

/-- **The resource identity.** A feasible split divides net output between
consumption and goods investment: Stage 1130's goods identity with gross
output replaced by output net of compute's resource cost. -/
theorem resource_identity (A α γ K L C : ℝ) (q a : κ → ℝ) (cons invG : ℝ)
    (h : ResourceFeasible A α γ K L C q a cons invG) :
    cons + invG = netOutput A α γ K L C q a := by
  unfold netOutput Ynet
  linarith [h.exhausts]

/-- **Cost deducted once.** If compute spending `M = p * C` is booked
inside consumption (Stage 1146 accounting) and the price is the
zero-profit unit cost (Stage 1137), then the money paid is exactly the
resource cost: `cons + invG + M = Y`, the priced input bill equals `M`,
and deducting both `M` and the input bill overstates the deduction by
exactly `M`. -/
theorem resource_cost_identity_of_supplied_prices (A α γ K L C p M : ℝ) (q a : κ → ℝ)
    (cons invG : ℝ)
    (h : ResourceFeasible A α γ K L C q a cons invG)
    (hM : M = p * C) (hp : p = unitCost q a) :
    cons + invG + M = Y A α γ K L C ∧
      inputDiversion q a C = M ∧
      (cons + invG + M + inputDiversion q a C) - Y A α γ K L C = M := by
  have hbill : inputDiversion q a C = M := by
    rw [← resourceCostOf_eq_inputDiversion]
    unfold resourceCostOf
    rw [hM, hp]
  have hrc : resourceCostOf q a C = M := by
    rw [resourceCostOf_eq_inputDiversion]; exact hbill
  refine ⟨?_, hbill, ?_⟩ <;> linarith [h.exhausts, hbill, hrc]

/-- Net output is at most gross output, strictly below exactly when the
resource cost is positive. -/
theorem net_le_gross (A α γ K L C : ℝ) (q a : κ → ℝ)
    (hc : 0 ≤ unitCost q a) (hC : 0 ≤ C) :
    netOutput A α γ K L C q a ≤ Y A α γ K L C ∧
      (netOutput A α γ K L C q a < Y A α γ K L C ↔
        0 < resourceCostOf q a C) := by
  have hrc : 0 ≤ resourceCostOf q a C := mul_nonneg hc hC
  unfold netOutput Ynet
  refine ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **The `γ = 0` regression.** Gross output is Stage 1005's two-factor
output, so net output is that output less the resource cost; at zero
resource cost the pre-compute identity is recovered exactly. The boundary
is `γ = 0`, not `C = 0` (Stage 1167 essentiality). -/
theorem gamma_zero_recovers (A α K L C : ℝ) (q a : κ → ℝ) (hC : 0 < C) :
    netOutput A α 0 K L C q a =
        FactorPrices.output A α K L - resourceCostOf q a C ∧
      (resourceCostOf q a C = 0 →
        netOutput A α 0 K L C q a = FactorPrices.output A α K L) := by
  have hY : Y A α 0 K L C = FactorPrices.output A α K L :=
    recovers_factor_prices A α K L C hC
  unfold netOutput Ynet
  refine ⟨by rw [hY], fun hrc => by rw [hY, hrc, sub_zero]⟩

/-- **The Stage 1147 bridge.** Stage 1147's carried resource cost
`(1 - λ) * M_t` equals the real resource cost `unitCost q a * C` exactly
when `(1 - λ) * p = unitCost q a`, given `M_t = p * C` and `C ≠ 0`. The
share `λ` is pinned by input prices; it is not a free parameter once both
accountings must agree. -/
theorem resourceCost_1147_bridge {A α β K0 : ℝ} (θ lam p C : ℝ)
    (q a : κ → ℝ) (h : JointHouseholdSaving.Households ι K0) (t : ℕ)
    (hM : ComputationalOwnershipEquilibrium.M A α β K0 θ h t = p * C)
    (hC : C ≠ 0) :
    ComputeCapitalTransition.resourceCost A α β K0 θ lam h t =
        resourceCostOf q a C ↔
      (1 - lam) * p = unitCost q a := by
  unfold ComputeCapitalTransition.resourceCost resourceCostOf
  rw [hM]
  constructor
  · intro heq
    have : ((1 - lam) * p) * C = unitCost q a * C := by
      linear_combination heq
    exact mul_right_cancel₀ hC this
  · intro heq
    have : ((1 - lam) * p) * C = unitCost q a * C := by rw [heq]
    linear_combination this

/-- A non-negative consumption/investment split exists exactly when net
output is non-negative. -/
theorem feasible_iff_net_nonneg (A α γ K L C : ℝ) (q a : κ → ℝ) :
    (∃ cons invG : ℝ, ResourceFeasible A α γ K L C q a cons invG) ↔
      0 ≤ netOutput A α γ K L C q a := by
  constructor
  · rintro ⟨cons, invG, h⟩
    rw [← resource_identity A α γ K L C q a cons invG h]
    exact add_nonneg h.cons_nonneg h.invG_nonneg
  · intro hnet
    refine ⟨netOutput A α γ K L C q a, 0, hnet, le_refl 0, ?_⟩
    unfold netOutput Ynet
    ring

/-- **Net output at derived demand.** At Stage 1169's optimal compute
quantity and the zero-profit price `p = unitCost q a`, the resource cost
absorbs exactly compute's Euler share `γ * Y`, so any feasible split
divides `(1 - γ) * Y` between consumption and goods investment. -/
theorem net_at_optimal_demand (A α γ K L : ℝ) (q a : κ → ℝ)
    (cons invG : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < unitCost q a)
    (h : ResourceFeasible A α γ K L
      (FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a))
      q a cons invG) :
    cons + invG =
      (1 - γ) * Y A α γ K L
        (FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a)) := by
  have hdem := FirmOptimalComputeDemand.demand_derived A α γ K L
    (unitCost q a) hA hK hL hγ hγ1 hp
  have hrc : resourceCostOf q a
      (FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a)) =
      γ * Y A α γ K L
        (FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a)) := hdem
  linarith [h.exhausts, hrc]

/-- **Compute is not free** (NEGATIVE). With `C > 0` and positive unit
cost, every feasible split falls short of gross output by exactly the
resource cost. Booking `cons + invG = Y`, as Stage 1146's accounting did
with the cost undeducted, overstates available goods by
`unitCost q a * C`. -/
theorem compute_not_free (A α γ K L C : ℝ) (q a : κ → ℝ)
    (cons invG : ℝ)
    (h : ResourceFeasible A α γ K L C q a cons invG)
    (hC : 0 < C) (hc : 0 < unitCost q a) :
    cons + invG < Y A α γ K L C ∧
      Y A α γ K L C - (cons + invG) = unitCost q a * C ∧
      ¬ cons + invG = Y A α γ K L C := by
  have hrc : 0 < resourceCostOf q a C := mul_pos hc hC
  have hrc' : resourceCostOf q a C = unitCost q a * C := rfl
  refine ⟨by linarith [h.exhausts], by linarith [h.exhausts],
    fun heq => by linarith [h.exhausts]⟩

end GoodsComputeResourceConstraint

#print axioms GoodsComputeResourceConstraint.resourceCostOf_eq_inputDiversion
#print axioms GoodsComputeResourceConstraint.resource_identity
#print axioms GoodsComputeResourceConstraint.resource_cost_identity_of_supplied_prices
#print axioms GoodsComputeResourceConstraint.net_le_gross
#print axioms GoodsComputeResourceConstraint.gamma_zero_recovers
#print axioms GoodsComputeResourceConstraint.resourceCost_1147_bridge
#print axioms GoodsComputeResourceConstraint.feasible_iff_net_nonneg
#print axioms GoodsComputeResourceConstraint.net_at_optimal_demand
#print axioms GoodsComputeResourceConstraint.compute_not_free
