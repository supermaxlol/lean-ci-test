/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointComputeFactorChoice
import EndogenousStationaryGE

/-!
# One competitive compute industry (Stage 1137)

Stages 1133 to 1136 priced compute, energy and the other inputs one market at a time. Here many
operators, input owners and buyers clear together, and the owners' rate `ρ` comes from the
households of Stage 1131.

Setting: inputs `k` with requirements `a k > 0` and unit prices `q k ≥ 0`, unit cost
`c = Σ q k a k > 0` (Stage 1136). Energy is one input, priced at `uE + f` by Stage 1134.
Operators `j` serve demand shares `σ j ≥ 0` adding up to 1. Buyers spend `M > 0`.

* `operator_optimal`: at the price `c`, each operator's proportional plan for its share
  `σ j M / c` is profit-maximising (Stage 1136).
* `outputs_clear`, `inputs_clear`: operators' outputs add up to the quantity buyers take, `M / c`,
  and their use of each input adds up to `a k M / c`.
* `zero_profits`: every operator earns zero profit. Returns go to the owners of the capacities,
  at the rate `ρ` (Stages 1133, 1134).
* `energy_inside`: the energy input's price clears the energy market exactly at `uE + f`.
* `rho_from_households`: at Stage 1131's stationary state the gross return is `1 / β`, so the
  rate `ρ` in every holding cost is `1 / β - 1`, the households' own patience.
* `split_free` (NEGATIVE): every division of demand among operators gives the same prices and
  totals. The model does not pin how many operators there are or how big each is.

**Built on.** Stage 1136 (`Feasible`, `profit`, `unitCost`, `joint_optimal`, `profit_prop`),
Stage 1134 (`long_run_general`, `energyDemand`), Stage 1133 (`long_run_iff`), Stage 1131
(`stationary_return`), Stage 1125 (holding cost `q (δh + ρ)`).

**Status: PARTIAL.** Long run, constant returns, one technology. Buyers' spending `M` is given
here. Stage 1146 gives a restricted formula for it from household consumption, with the taste share supplied, under log utility and full depreciation.

**Not claimed.** Any number about real compute or energy markets.
-/

namespace ComputeIndustryGE

open scoped BigOperators
open Finset JointComputeFactorChoice

variable {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
variable {a q : κ → ℝ} {σ : ι → ℝ} {M : ℝ}

/-- Operator `j`'s output. -/
noncomputable def out (q a : κ → ℝ) (M : ℝ) (σ : ι → ℝ) (j : ι) : ℝ := σ j * M / unitCost q a

omit [Fintype ι] in
/-- **Each operator is optimal at the price `c`.** -/
theorem operator_optimal (hq : ∀ k, 0 ≤ q k) (j : ι) {Q : ℝ} {X : κ → ℝ}
    (hF : Feasible a Q X) (hQ : Q ≤ out q a M σ j) :
    profit (unitCost q a) q Q X ≤
      profit (unitCost q a) q (out q a M σ j) (fun k => a k * out q a M σ j) :=
  joint_optimal hq le_rfl hF hQ

/-- **Operators' outputs add up to the quantity buyers take.** -/
theorem outputs_clear (hσ : ∑ j, σ j = 1) : ∑ j, out q a M σ j = M / unitCost q a := by
  unfold out; rw [← sum_div, ← sum_mul, hσ, one_mul]

/-- **Input use adds up.** -/
theorem inputs_clear (hσ : ∑ j, σ j = 1) (k : κ) :
    ∑ j, a k * out q a M σ j = a k * (M / unitCost q a) := by
  rw [← mul_sum, outputs_clear hσ]

omit [Fintype ι] in
/-- **Every operator earns zero profit.** -/
theorem zero_profits (j : ι) :
    profit (unitCost q a) q (out q a M σ j) (fun k => a k * out q a M σ j) = 0 := by
  rw [profit_prop]; ring

/-- **The energy input's price clears the energy market at `uE + f`.** -/
theorem energy_inside {e u v uE f pE E : ℝ} (he : 0 < e) (hM : 0 < M) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hc : 0 < uE + f) :
    EnergySupplyInvestment.LongRunEqD (uE + f) (EnergySupplyInvestment.energyDemand e M u v) pE E ↔
      pE = uE + f ∧ E = EnergySupplyInvestment.energyDemand e M u v (uE + f) := by
  refine EnergySupplyInvestment.long_run_general hc fun x hx => ?_
  unfold EnergySupplyInvestment.energyDemand
  have := mul_pos he hx; positivity

/-- **The owners' rate is the households' patience.** -/
theorem rho_from_households {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (t : ℕ) (qh δh : ℝ) :
    qh * (δh + (WorkerCapital.R α (JointHouseholdSaving.Yp A α β (EndogenousStationaryGE.Ks A α β))
      (JointHouseholdSaving.Kp A α β (EndogenousStationaryGE.Ks A α β)) t - 1)) =
      qh * (δh + (1 / β - 1)) := by
  rw [EndogenousStationaryGE.stationary_return hA hα hα1 hβ]

/-- **NEGATIVE: the split among operators is not pinned.** Two divisions give the same total
output and input use. -/
theorem split_free {σ σ' : ι → ℝ} (hσ : ∑ j, σ j = 1) (hσ' : ∑ j, σ' j = 1) (k : κ) :
    ∑ j, out q a M σ j = ∑ j, out q a M σ' j ∧
      ∑ j, a k * out q a M σ j = ∑ j, a k * out q a M σ' j := by
  rw [inputs_clear hσ, inputs_clear hσ', outputs_clear hσ, outputs_clear hσ']; simp

end ComputeIndustryGE

#print axioms ComputeIndustryGE.operator_optimal
#print axioms ComputeIndustryGE.outputs_clear
#print axioms ComputeIndustryGE.inputs_clear
#print axioms ComputeIndustryGE.zero_profits
#print axioms ComputeIndustryGE.energy_inside
#print axioms ComputeIndustryGE.rho_from_households
#print axioms ComputeIndustryGE.split_free
