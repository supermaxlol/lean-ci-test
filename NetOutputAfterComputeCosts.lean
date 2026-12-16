/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import ComputeCapitalTransition
import JointComputeFactorChoice
import ComputeIndustryGE

/-!
# Net output after compute costs (Stage 1168)

Stage 1147 carried the resource cost of running compute, `(1 - λ) M_t`,
explicitly *not* deducted from goods output. Stage 1167 made compute a
productive input, so gross output `Y = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`
now has to pay for the real resources compute uses — the energy, cooling
and networking inputs of Stages 1136/1137. This stage deducts that cost
exactly once.

Two forms of the deduction are defined and proved equal where they should
be. The spending-side form is Stage 1147's `resourceCost`, the share of
compute spending that does not buy hardware. The input-side form,
`inputDiversion w a C = ∑ k, w k * (a k * C)`, prices the physical inputs
diverted to produce `C` units of compute at input prices `w`. Net output
is defined once, in the spending-side form,

`Ynet = Y - rc`,

with `rc` instantiated to `resourceCost` in the dated theorems; the
input-side form is proved to be the same quantity at zero profit, so
deducting both is double counting (`no_double_deduction`), the goods-side
analogue of Stage 1148's `no_double_count` and Stage 1149's
`reserve_double_count`. Goods price is normalised to one, so spending
units and goods units coincide; that normalisation is stated, not derived.

**Supplied:** productivity and shares `A α γ`, factor quantities
`K L C`, the investment share `λ`, hardware price `q`, input prices `w`
and requirements `a`, taste share `θ`. **Derived:** net output, the
equivalence of the two deduction forms, positivity conditions, the
spending decomposition.

* `net_eq_gross_sub_resource`: `Ynet + rc = Y`. The deduction is the
  whole gap between gross and net, nothing else is removed.
* `net_accounting_closes`: with Stage 1147's `spending_split`,
  `Ynet + M_t = Y + q * I_t`. Every unit of compute spending is hardware
  or resource cost, and net output plus spending closes against gross
  output plus capex.
* `inputDiversion_eq`: priced input diversion is `unitCost w a * C`
  (Stage 1136's unit cost times quantity).
* `diversion_eq_spending`: at Stage 1137's industry allocation, priced
  aggregate input use is exactly the spending that funds it,
  `∑ k, w k * (∑ j, a k * out w a Mres σ j) = Mres`, via `inputs_clear`.
  So when the resource share of spending funds the input bill, the
  input-side deduction *is* the spending-side deduction.
* `operator_input_bill`: each operator's input bill equals its revenue
  at the unit-cost price, and its profit is zero (`zero_profits`).
  There is no rent leg hiding in the deduction at this price.
* `no_double_deduction`: deducting both `rc` and priced input diversion
  understates net output by exactly `rc` (strictly, when `rc > 0`).
* `net_pos_iff`: `0 < Ynet ↔ rc < Y`.
* `resource_share_iff`: when `rc = unitCost w a * C`, the resource cost
  share is at most the productive share, `rc ≤ γ * Y`, exactly when
  unit cost is at most compute's marginal product, `unitCost w a ≤ rC`
  (Stage 1167 `factor_shares`). This connects Stage 1136's `unitCost`
  to Stage 1167's `rC`.
* `net_pos_of_unitCost_le_rC`: if unit cost does not exceed the marginal
  product and `γ < 1`, net output is positive.
* `net_at_euler`: `Ynet = rentC * K + wageC * L + (rC * C - rc)`; if
  the resource cost exactly absorbs compute's Euler share, net output is
  exactly the rent and wage bills.
* `derived_demand_setup`: compute's productive expenditure candidate is
  `γ * Y = rC * C` (accounting identity here; optimality is Stage 1169),
  and total compute spending decomposes by source: Stage 1146 taste
  spending `θ * (1 - α * β) * Yp t` plus productive expenditure `γ * Y`.
  `θ` and `γ` are distinct demand sources; clearing the sum against
  supply is Stage 1171, not this stage.
* `resourceCost_pos`: the resource cost is positive when `λ < 1` and
  taste spending is positive.
* `gross_output_overstates` (NEGATIVE): gross output exceeds net output
  by exactly `rc > 0`, so a household budget written against gross `Y`
  overstates consumable output by exactly the resource cost. The
  Stage 1146 consumption path, feasible against gross output, is
  infeasible as stated once compute is productive and resource-using
  and the cost is charged to goods.

**Built on.** Stage 1167 (`Y`, `rentC`, `wageC`, `rC`, `factor_shares`,
`euler_augmented`, `output_pos`), Stage 1147 (`resourceCost`, `inv`,
`spending_split`), Stage 1146 (`M`, `spending_derived`, `spending_pos`),
Stage 1136 (`unitCost`, `profit`), Stage 1137 (`out`, `inputs_clear`,
`zero_profits`). Stage 1147's split is spending-side; the new content is
the goods-side deduction and the equivalence of the two forms.

**Status: PARTIAL.** Net output, the deduction equivalence, positivity
and the spending decomposition are proved as stated, but prices, shares
and `λ` are supplied, no firm chooses `C` yet (Stage 1169), the two
demand sources are not yet cleared against supply (Stage 1171), and the
goods-price normalisation is assumed. Whether `λ` itself is priced
inside the economy is not settled here.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

noncomputable section

namespace NetOutputAfterComputeCosts

open scoped BigOperators
open Finset ComputeAugmentedProduction JointComputeFactorChoice

variable {ι κ ω : Type*} [Fintype ι] [Fintype κ] [Fintype ω]

/-- Net goods output: gross output with compute's resource cost `rc`
deducted once, in goods units (goods price normalised to one). The dated
instantiation is `rc = ComputeCapitalTransition.resourceCost … t`. -/
def Ynet (A α γ K L C rc : ℝ) : ℝ := Y A α γ K L C - rc

/-- Priced input diversion: the physical inputs `a k * C` diverted to
produce `C` units of compute, priced at input prices `w`. -/
def inputDiversion (w a : κ → ℝ) (C : ℝ) : ℝ := ∑ k, w k * (a k * C)

theorem net_eq_gross_sub_resource (A α γ K L C rc : ℝ) :
    Ynet A α γ K L C rc + rc = Y A α γ K L C := by
  unfold Ynet
  ring

/-- **The accounting closes.** Net output plus compute spending equals
gross output plus hardware capex, by Stage 1147's `spending_split`. -/
theorem net_accounting_closes {A α β K0 : ℝ} (γ K L C θ lam q : ℝ) (hq : q ≠ 0)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ) :
    Ynet A α γ K L C (ComputeCapitalTransition.resourceCost A α β K0 θ lam h t) +
        ComputationalOwnershipEquilibrium.M A α β K0 θ h t =
      Y A α γ K L C + q * ComputeCapitalTransition.inv A α β K0 θ lam q h t := by
  have hs := ComputeCapitalTransition.spending_split (A := A) (α := α) (β := β) hq θ lam h t
  unfold Ynet
  linarith

theorem inputDiversion_eq (w a : κ → ℝ) (C : ℝ) :
    inputDiversion w a C = unitCost w a * C := by
  unfold inputDiversion unitCost
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Priced aggregate input use is exactly the spending funding it**,
at Stage 1137's allocation (`inputs_clear`). When the resource share of
spending is that funding, input-side and spending-side deductions agree. -/
theorem diversion_eq_spending (w a : κ → ℝ) (σ : ω → ℝ) (Mres : ℝ)
    (hσ : ∑ j, σ j = 1) (hc : unitCost w a ≠ 0) :
    ∑ k, w k * (∑ j, a k * ComputeIndustryGE.out w a Mres σ j) = Mres := by
  calc ∑ k, w k * (∑ j, a k * ComputeIndustryGE.out w a Mres σ j)
      = ∑ k, w k * (a k * (Mres / unitCost w a)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [ComputeIndustryGE.inputs_clear hσ k]
    _ = ∑ k, (w k * a k) * (Mres / unitCost w a) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = unitCost w a * (Mres / unitCost w a) := by
        unfold unitCost
        rw [Finset.sum_mul]
    _ = Mres := by field_simp

omit [Fintype ω] in
/-- **Each operator's input bill is its revenue** at the unit-cost price,
and profit is zero: no rent leg hides in the deduction at this price. -/
theorem operator_input_bill (w a : κ → ℝ) (σ : ω → ℝ) (Mres : ℝ) (j : ω) :
    ∑ k, w k * (a k * ComputeIndustryGE.out w a Mres σ j) =
        unitCost w a * ComputeIndustryGE.out w a Mres σ j ∧
      profit (unitCost w a) w (ComputeIndustryGE.out w a Mres σ j)
        (fun k => a k * ComputeIndustryGE.out w a Mres σ j) = 0 :=
  ⟨inputDiversion_eq w a _, ComputeIndustryGE.zero_profits j⟩

/-- **No double deduction.** Deducting both the resource cost and priced
input diversion understates net output by exactly the resource cost. -/
theorem no_double_deduction (A α γ K L C rc : ℝ) (w a : κ → ℝ)
    (hdiv : inputDiversion w a C = rc) (hrc : 0 < rc) :
    Y A α γ K L C - rc - inputDiversion w a C = Ynet A α γ K L C rc - rc ∧
      Y A α γ K L C - rc - inputDiversion w a C < Ynet A α γ K L C rc := by
  rw [hdiv]
  unfold Ynet
  constructor <;> linarith

theorem net_pos_iff (A α γ K L C rc : ℝ) :
    0 < Ynet A α γ K L C rc ↔ rc < Y A α γ K L C := by
  unfold Ynet
  constructor <;> intro h <;> linarith

/-- **The resource share is bounded by the productive share exactly when
unit cost is at most compute's marginal product.** -/
theorem resource_share_iff (A α γ K L C rc : ℝ) (w a : κ → ℝ)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hrc : rc = unitCost w a * C) :
    rc ≤ γ * Y A α γ K L C ↔ unitCost w a ≤ rC A α γ K L C := by
  have h3 := (factor_shares A α γ K L C hK hL hC).2.2
  rw [hrc, ← h3]
  constructor
  · intro hle
    exact le_of_mul_le_mul_right hle hC
  · intro hle
    exact mul_le_mul_of_nonneg_right hle hC.le

theorem net_pos_of_unitCost_le_rC (A α γ K L C rc : ℝ) (w a : κ → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hγ : γ < 1)
    (hrc : rc = unitCost w a * C) (hc : unitCost w a ≤ rC A α γ K L C) :
    0 < Ynet A α γ K L C rc := by
  have hY : 0 < Y A α γ K L C := output_pos A α γ K L C hA hK hL hC
  have hshare : rc ≤ γ * Y A α γ K L C :=
    (resource_share_iff A α γ K L C rc w a hK hL hC hrc).mpr hc
  have hlt : γ * Y A α γ K L C < Y A α γ K L C := by
    have := mul_lt_mul_of_pos_right hγ hY
    rwa [one_mul] at this
  exact (net_pos_iff A α γ K L C rc).mpr (lt_of_le_of_lt hshare hlt)

/-- **Net output in Euler form.** If the resource cost exactly absorbs
compute's Euler share, net output is the rent and wage bills. -/
theorem net_at_euler (A α γ K L C rc : ℝ) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) :
    Ynet A α γ K L C rc =
        rentC A α γ K L C * K + wageC A α γ K L C * L +
          (rC A α γ K L C * C - rc) ∧
      (rc = rC A α γ K L C * C →
        Ynet A α γ K L C rc =
          rentC A α γ K L C * K + wageC A α γ K L C * L) := by
  have he := euler_augmented A α γ K L C hK hL hC
  unfold Ynet
  exact ⟨by linarith, fun h => by linarith⟩

/-- **Derived demand setup.** Productive compute expenditure is the
share `γ * Y = rC * C` (optimality is Stage 1169), and total compute
spending decomposes into Stage 1146 taste spending plus that productive
expenditure. The two sources are distinct; clearing is Stage 1171. -/
theorem derived_demand_setup {A α β K0 : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hK0 : 0 < K0) (θ γ K L C : ℝ) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) (h : JointHouseholdSaving.Households ι K0) (t : ℕ) :
    rC A α γ K L C * C = γ * Y A α γ K L C ∧
      ComputationalOwnershipEquilibrium.M A α β K0 θ h t + γ * Y A α γ K L C =
        θ * (1 - α * β) * JointHouseholdSaving.Yp A α β K0 t +
          γ * Y A α γ K L C := by
  refine ⟨(factor_shares A α γ K L C hK hL hC).2.2, ?_⟩
  rw [ComputationalOwnershipEquilibrium.spending_derived hA hα hβ hK0]

theorem resourceCost_pos {A α β K0 : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β < 1) (hK0 : 0 < K0) {θ lam : ℝ} (hθ : 0 < θ)
    (hlam : lam < 1) (h : JointHouseholdSaving.Households ι K0) (t : ℕ) :
    0 < ComputeCapitalTransition.resourceCost A α β K0 θ lam h t := by
  unfold ComputeCapitalTransition.resourceCost
  exact mul_pos (by linarith)
    (ComputationalOwnershipEquilibrium.spending_pos hA hα hβ hαβ hK0 hθ h t)

/-- **Gross output overstates consumable output** (NEGATIVE) by exactly
the resource cost. A budget written against gross `Y` — as Stage 1146's
was, before compute was productive — claims `rc` more than net output
provides. -/
theorem gross_output_overstates (A α γ K L C rc : ℝ) (hrc : 0 < rc) :
    Y A α γ K L C - Ynet A α γ K L C rc = rc ∧
      Ynet A α γ K L C rc < Y A α γ K L C ∧
      ¬ Y A α γ K L C ≤ Ynet A α γ K L C rc := by
  unfold Ynet
  refine ⟨by ring, by linarith, by linarith⟩

end NetOutputAfterComputeCosts

#print axioms NetOutputAfterComputeCosts.net_eq_gross_sub_resource
#print axioms NetOutputAfterComputeCosts.net_accounting_closes
#print axioms NetOutputAfterComputeCosts.inputDiversion_eq
#print axioms NetOutputAfterComputeCosts.diversion_eq_spending
#print axioms NetOutputAfterComputeCosts.operator_input_bill
#print axioms NetOutputAfterComputeCosts.no_double_deduction
#print axioms NetOutputAfterComputeCosts.net_pos_iff
#print axioms NetOutputAfterComputeCosts.resource_share_iff
#print axioms NetOutputAfterComputeCosts.net_pos_of_unitCost_le_rC
#print axioms NetOutputAfterComputeCosts.net_at_euler
#print axioms NetOutputAfterComputeCosts.derived_demand_setup
#print axioms NetOutputAfterComputeCosts.resourceCost_pos
#print axioms NetOutputAfterComputeCosts.gross_output_overstates
