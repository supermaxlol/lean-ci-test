/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OperatorBestResponseCorrespondence
import HeterogeneousComputeOperators
import CostBasedComputeDispatch
import ComputeAssetRegister
import ComputeOperatorEntryExit
import LongRunComputeIndustryEquilibrium
import OperatorCapacityInvestment
import DynamicComputeEquilibriumState
import DynamicOperatorMarketClearing
import FirmOptimalComputeDemand
import JointComputeFactorChoice

/-!
# Operator supply attainability (Stage 1250)

Wave 11 eliminates Stage 1244's supplied `DateConsistency` clause by
clause. This stage closes the operator-supply clause in the slack
regime named by the wave design: identical operator technology
`req j = par.a`, common input prices `par.q`, price
`p = unitCost par.q par.a`, and capacities defined from the state
stock `s.Kc` rather than supplied in a clearing context. The
operator fields are carried in a partial `OperatorData` structure,
not in a full clearing context with placeholder values for the
household, funding and goods fields that later stages construct.

The equal capacity split `capOf s j = s.Kc / card J` is a definition,
not a claim that the register distributes serviceable hardware
equally. Its aggregate is exactly `s.Kc`, and under Stage 1237
coherence that aggregate is the register stock `r.Kreg t`. A
per-operator bound by serviceable stock is a separate hypothesis;
when it holds, Stage 1153's `register_capacity_consistency` applies.
This distinction matters: aggregate coherence alone does not put
the equal split inside every operator's register bound.

**Supplied:** parameters, the state stock `s.Kc`, a nonempty finite
operator set, firm demand quantity through Stage 1169 `Cstar`,
labour in that demand, capacity adequacy
`Cstar … (unitCost par.q par.a) ≤ s.Kc`, non-negativity of that
demand quantity, and positive unit cost where the Stage 1155
`ClearsAt` spending form is used. Heterogeneous requirements and
input prices remain primitives in the boundary theorem. Entry cost,
salvage, holding charge and spending remain primitives in the
entry/long-run comparison. **Derived:** the operator capacity,
cost, requirement, input-price and input-supply fields; the exact
aggregate supply interval at a general price; slack-regime supply
attainability with input feasibility, merit order and `ClearsAt`
form; necessity of capacity adequacy; the heterogeneous interval
boundary; and the exact positivity condition on unit cost.

**Results.**

* `cap_total_and_register`: equal-split capacities are
  non-negative at a non-negative compute stock, aggregate exactly
  to `s.Kc`, agree in aggregate with a coherent register, and obey
  Stage 1153's register bound when the per-operator serviceable
  bound is supplied.
* `slack_supply_attainable`: at price equal to common unit cost,
  identical technology and capacity adequacy give a supply best
  response aggregating to firm demand, with exact input use,
  vacuous merit order at the price, feasible dispatch, and Stage
  1155 `ClearsAt` at spending `p * Cstar`. This discharges the
  attainable-dispatch interface in the slack regime.
* `capacity_adequacy_necessary` (NEGATIVE): if
  `s.Kc < Cstar … (unitCost par.q par.a)`, no supply best response
  at any price at or above unit cost aggregates to demand; below
  unit cost supply is identically zero. Adequacy is therefore an
  invariant-domain condition, not a per-date derivation.
* `heterogeneous_interval_exact`: for general requirements and
  input prices, an aggregate quantity is attainable by a supply
  best response exactly when it lies in
  `[∑_{c j < p} cap j, ∑_{c j ≤ p} cap j]`. Sufficiency is the
  proportional fill of the tied group, obtained as a convex
  combination of the strict-below and weak-below endpoint fills.
  With shared-input feasibility supplied, the same selection is a
  feasible merit-order dispatch; without it, Stage 1154's
  `merit_order_can_be_infeasible` boundary remains.
* `slack_not_entry_stable` (NEGATIVE): an active operator priced
  exactly at unit cost in an entry equilibrium must have
  non-positive salvage, so positive salvage makes slack clearing
  exit-unstable; the hysteresis band leaves activity history-
  dependent. Long-run capacity `M / (c + u)` and finite-operator
  Nash capacity `M * (card J - 1) / (card J * (c + u))` are cited
  as steady-state comparison forms, not per-date attainability at
  a predetermined stock.
* `unit_cost_pos_condition`: under non-negative input prices and
  requirements, unit cost is positive exactly when some input has
  `0 < par.q k * par.a k`. Stage 1237 `ParamsValid` supplies the
  non-negativity used here but not this strict leg; positivity is
  a named parameter strengthening for the invariant domain.

**Built on.** Stage 1239 (`supplyBR`, `supplyBR_characterisation`,
`supplyBR_properties`); Stage 1153 (`unitCostOp`,
`register_capacity_consistency`, identical-technology form);
Stage 1154 (`FeasibleDispatch`, `MeritOrder`,
`aggregate_identities`, `merit_order_can_be_infeasible`); Stage
1148 (`Register`, `Register.Kreg`); Stage 1155 (`ClearsAt`);
Stage 1157 (`EntryEq`, `zero_profit_boundary`, `hysteresis_band`);
Stage 1161 (`InvestNash`, `symmetric_nash_exists`,
`nash_markup_and_underinvestment`); Stage 1163
(`long_run_exists_symmetric`, `nash_gap_exact`); Stage 1169
(`Cstar`); Stage 1237 (`ComputeEquilibriumParams`, `DynamicState`,
`Coherent`, `ParamsValid`); Stage 1136 (`unitCost`).

**Status: PARTIAL.** Slack price and identical technology are a
named regime, not a derivation of heterogeneous technology or
vector input-price formation. Capacity adequacy, positive unit
cost and the register's per-operator distribution are domain or
state conditions with preservation deferred to the invariant-domain
stage. The Stage 1247 supply-interval audit is not in `formal/` at
drafting time, so the interval and its sufficiency fill are proved
here rather than imported; if Stage 1247 lands first, this stage's
interval should be identified with it rather than duplicated.
Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Heterogeneous supply elimination beyond the exact
interval condition; shared-input shadow-price existence; entry,
exit or capacity choice as equilibrium outcomes at a predetermined
stock; preservation of capacity adequacy; metering truth; identity
uniqueness in the world; any number about a real economy.
-/

namespace OperatorSupplyAttainability

open Finset
open scoped Classical

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- The operator fields of a clearing context, defined separately
from the household, funding and goods fields. A partial structure
is used deliberately: no placeholder zeros are introduced for
quantities this stage does not construct. Each field carries its
own type on its own line. -/
structure OperatorData (J κ : Type*) where
  cap : J → ℝ
  cost : J → ℝ
  req : J → κ → ℝ
  inputPrice : κ → ℝ
  inputs : κ → ℝ

#print axioms OperatorSupplyAttainability.OperatorData

/-- Equal split of the state's compute stock across operators.
This is an aggregate capacity definition; it does not assert that
each operator's register serviceable stock equals the equal share. -/
noncomputable def capOf [Nonempty J]
    (s : DynamicComputeEquilibriumState.DynamicState I P) (_j : J) : ℝ :=
  s.Kc / (Fintype.card J : ℝ)

#print axioms OperatorSupplyAttainability.capOf

/-- Operator data derived from parameters, state and a compute
quantity in the slack identical-technology regime: equal-split
capacities, common unit cost, common requirements and input
prices, and input supply exactly covering the quantity. Assembly
into a full clearing context belongs to the stage that constructs
the remaining fields. -/
noncomputable def operatorDataOf [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (C : ℝ) :
    OperatorData J κ where
  cap := capOf s
  cost := fun _ => JointComputeFactorChoice.unitCost par.q par.a
  req := fun _ => par.a
  inputPrice := par.q
  inputs := fun k => par.a k * C

#print axioms OperatorSupplyAttainability.operatorDataOf

/-- The exact aggregate supply interval at price `p`: operators
strictly below price must run at capacity, operators at price may
run anywhere within capacity, and operators above price are shut
down. The filter form uses classical decidability, recorded here
rather than hidden in an instance hypothesis. -/
def supplyInterval (c cap : J → ℝ) (p : ℝ) : Set ℝ :=
  Set.Icc
    (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j)
    (∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j)

#print axioms OperatorSupplyAttainability.supplyInterval

omit [DecidableEq I] [Fintype κ] [DecidableEq J] in
/-- **Equal-split capacities aggregate to the state and register
stocks.** Non-negativity and the aggregate identity are derived
from the definition. Coherence identifies the aggregate with the
register stock; the per-operator serviceable bound remains a
separate hypothesis for Stage 1153's register consistency form. -/
theorem cap_total_and_register [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hKc : 0 ≤ s.Kc) :
    (∀ j : J, 0 ≤ capOf s j) ∧
    (∑ j : J, capOf s j) = s.Kc ∧
    (∀ (r : ComputeAssetRegister.Register J) (t : ℕ),
      DynamicComputeEquilibriumState.Coherent par s r t →
      (∑ j : J, capOf s j) = r.Kreg t
        ∧ (∑ j : J, capOf s j) = s.Kc) ∧
    (∀ (r : ComputeAssetRegister.Register J) (t : ℕ) (Q : J → ℝ),
      (∀ j, capOf s j ≤ r.serviceable j t) →
      (∀ j, Q j ≤ capOf s j) →
      (∑ j : J, capOf s j) ≤ r.Kreg t ∧ (∑ j, Q j) ≤ r.Kreg t) := by
  have hcard : (0 : ℝ) < Fintype.card J := by
    exact_mod_cast Fintype.card_pos
  have htotal : (∑ j : J, capOf s j) = s.Kc := by
    unfold capOf
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']
  refine ⟨fun j => div_nonneg hKc hcard.le, htotal, fun r t hcoh => ?_,
    fun r t Q hbound hQ => ?_⟩
  · exact ⟨by rw [htotal, hcoh.2.1], htotal⟩
  · exact HeterogeneousComputeOperators.register_capacity_consistency
      (cap := fun j _ => capOf s j) (r := r) (t := t) (Q := Q)
      hbound hQ

#print axioms OperatorSupplyAttainability.cap_total_and_register

omit [DecidableEq I] in
/-- **Slack-regime supply attainability.** At price equal to the
common unit cost, with identical requirements and capacity
adequacy, firm demand is attained by a supply best response. The
selection is the equal split of demand; input use is exact, merit
order at the price is vacuous, and the Stage 1155 clearing form
holds at spending `p * Cstar`. Positive unit cost is explicit
because `ClearsAt` is a spending form with positive price. -/
theorem slack_supply_attainable [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (L : ℝ)
    (hC0 : 0 ≤ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
      (JointComputeFactorChoice.unitCost par.q par.a))
    (hadequate : FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
        (JointComputeFactorChoice.unitCost par.q par.a) ≤ s.Kc)
    (hp : 0 < JointComputeFactorChoice.unitCost par.q par.a) :
    let C := FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
      (JointComputeFactorChoice.unitCost par.q par.a)
    let data := operatorDataOf par s C
    ∃ x : J → ℝ,
      x ∈ OperatorBestResponseCorrespondence.supplyBR
        data.inputPrice data.req data.cap
        (JointComputeFactorChoice.unitCost par.q par.a) ∧
      (∑ j, x j) = C ∧
      (∀ k, ∑ j, data.req j k * x j = par.a k * C) ∧
      CostBasedComputeDispatch.FeasibleDispatch
        data.cap data.req data.inputs C x ∧
      CostBasedComputeDispatch.MeritOrder data.cost data.cap x
        (JointComputeFactorChoice.unitCost par.q par.a) ∧
      DynamicOperatorMarketClearing.ClearsAt data.cost data.cap data.req
        data.inputs
        (JointComputeFactorChoice.unitCost par.q par.a * C)
        (JointComputeFactorChoice.unitCost par.q par.a) C x ∧
      (∀ j, HeterogeneousComputeOperators.unitCostOp
          data.inputPrice data.req j
        = JointComputeFactorChoice.unitCost par.q par.a) := by
  intro C data
  have hcard : (0 : ℝ) < Fintype.card J := by
    exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => C / (Fintype.card J : ℝ), ?_, ?_, ?_, ?_, ?_, ?_,
    fun j => rfl⟩
  · refine (OperatorBestResponseCorrespondence.supplyBR_characterisation
      data.inputPrice data.req data.cap
      (JointComputeFactorChoice.unitCost par.q par.a) _).mpr
      ⟨fun j => ⟨div_nonneg hC0 hcard.le, ?_⟩, fun j => ⟨fun hlt => ?_,
        fun hgt => ?_⟩⟩
    · show C / (Fintype.card J : ℝ) ≤ capOf s j
      unfold capOf
      exact div_le_div_of_nonneg_right hadequate hcard.le
    · exfalso
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_irrefl _ hgt
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']
  · intro k
    calc ∑ j, data.req j k * (C / (Fintype.card J : ℝ))
        = ∑ _j : J, par.a k * (C / (Fintype.card J : ℝ)) := rfl
      _ = (Fintype.card J : ℝ) *
            (par.a k * (C / (Fintype.card J : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = par.a k * C := by field_simp [hcard.ne']
  · refine ⟨fun j => ⟨div_nonneg hC0 hcard.le, ?_⟩, ?_, fun k => ?_⟩
    · show C / (Fintype.card J : ℝ) ≤ capOf s j
      unfold capOf
      exact div_le_div_of_nonneg_right hadequate hcard.le
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard.ne']
    · have hinput : ∑ j, data.req j k * (C / (Fintype.card J : ℝ))
          = par.a k * C := by
        calc ∑ j, data.req j k * (C / (Fintype.card J : ℝ))
            = ∑ _j : J, par.a k * (C / (Fintype.card J : ℝ)) := rfl
          _ = (Fintype.card J : ℝ) *
                (par.a k * (C / (Fintype.card J : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = par.a k * C := by field_simp [hcard.ne']
      rw [hinput]
      exact le_rfl
  · intro j
    constructor <;> intro h <;> exact absurd h (lt_irrefl _)
  · refine ⟨hp, (mul_div_cancel_left₀ C hp.ne').symm, ⟨fun j => ⟨div_nonneg hC0 hcard.le, ?_⟩,
      ?_, fun k => ?_⟩,
      JointComputeFactorChoice.unitCost par.q par.a, ?_, le_rfl,
      fun _ => rfl⟩
    · show C / (Fintype.card J : ℝ) ≤ capOf s j
      unfold capOf
      exact div_le_div_of_nonneg_right hadequate hcard.le
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard.ne']
    · have hinput : ∑ j, data.req j k * (C / (Fintype.card J : ℝ))
          = par.a k * C := by
        calc ∑ j, data.req j k * (C / (Fintype.card J : ℝ))
            = ∑ _j : J, par.a k * (C / (Fintype.card J : ℝ)) := rfl
          _ = (Fintype.card J : ℝ) *
                (par.a k * (C / (Fintype.card J : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = par.a k * C := by field_simp [hcard.ne']
      rw [hinput]
      exact le_rfl
    · intro j
      constructor <;> intro h <;> exact absurd h (lt_irrefl _)

#print axioms OperatorSupplyAttainability.slack_supply_attainable

omit [DecidableEq I] in
/-- **NEGATIVE: capacity adequacy is necessary.** Below the
required stock, no supply best response at or above unit cost
aggregates to firm demand, because every bounded selection
aggregates to at most the stock. Below unit cost the identical-
technology supply best response is identically zero. The zero-stock
case is included when demand is positive. -/
theorem capacity_adequacy_necessary [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (L : ℝ)
    (hlt : s.Kc < FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
      (JointComputeFactorChoice.unitCost par.q par.a)) :
    (∀ p : ℝ, JointComputeFactorChoice.unitCost par.q par.a ≤ p →
      ∀ x : J → ℝ,
        x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
          (fun _ => par.a) (capOf s) p →
        (∑ j, x j) ≠ FirmOptimalComputeDemand.Cstar par.A par.α par.γ
          s.K L (JointComputeFactorChoice.unitCost par.q par.a)) ∧
    (∀ p : ℝ, p < JointComputeFactorChoice.unitCost par.q par.a →
      ∀ x : J → ℝ,
        x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
          (fun _ => par.a) (capOf s) p →
        x = 0 ∧ (∑ j, x j) = 0) ∧
    (s.Kc = 0 →
      0 < FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
        (JointComputeFactorChoice.unitCost par.q par.a)) := by
  have hcard : (0 : ℝ) < Fintype.card J := by
    exact_mod_cast Fintype.card_pos
  have htotal : (∑ j : J, capOf s j) = s.Kc := by
    unfold capOf
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']
  refine ⟨fun p _hp x hx hsum => ?_, fun p hp x hx => ?_,
    fun hKc0 => by rw [hKc0] at hlt; exact hlt⟩
  · have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation
      par.q (fun _ => par.a) (capOf s) p x).mp hx
    have hle : (∑ j, x j) ≤ ∑ j, capOf s j :=
      Finset.sum_le_sum fun j _ => (hchar.1 j).2
    rw [htotal, hsum] at hle
    exact not_lt_of_ge hle hlt
  · have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation
      par.q (fun _ => par.a) (capOf s) p x).mp hx
    have hx0 : x = 0 := by
      funext j
      exact (hchar.2 j).2 hp
    exact ⟨hx0, by rw [hx0]; simp⟩

#print axioms OperatorSupplyAttainability.capacity_adequacy_necessary

/-- **Heterogeneous attainability is exactly the supply interval.**
Necessity reads the Stage 1239 characterisation coordinate by
coordinate. Sufficiency fills the tied group proportionally: the
endpoint fills below and at price are supply best responses, their
convex combination is a supply best response by Stage 1239
convexity, and its aggregate is the prescribed point of the
interval. Shared-input feasibility is not implied by supply
optimality; with it supplied, the selection is a feasible
merit-order dispatch and Stage 1154's aggregate identities apply.
Without it, merit order by unit cost can be infeasible. -/
theorem heterogeneous_interval_exact
    (q : ι → ℝ) (a : J → ι → ℝ) (cap : J → ℝ) (p D : ℝ)
    (hcap : ∀ j, 0 ≤ cap j) :
    ((∃ x : J → ℝ,
        x ∈ OperatorBestResponseCorrespondence.supplyBR q a cap p ∧
        (∑ j, x j) = D) ↔
      D ∈ supplyInterval
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j) cap p) ∧
    (∀ (X : ι → ℝ) (x : J → ℝ),
      x ∈ OperatorBestResponseCorrespondence.supplyBR q a cap p →
      (∑ j, x j) = D →
      (∀ k, ∑ j, a j k * x j ≤ X k) →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x ∧
      CostBasedComputeDispatch.MeritOrder
        (fun j => HeterogeneousComputeOperators.unitCostOp q a j) cap x p ∧
      (∀ k, 0 ≤ X k - ∑ j, a j k * x j) ∧
      CostBasedComputeDispatch.dispatchCost
          (fun j => HeterogeneousComputeOperators.unitCostOp q a j) x
        = p * D - ∑ j,
            (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j) ∧
    (let c' : Fin 2 → ℝ := ![1, 2]
     let cap' : Fin 2 → ℝ := ![10, 10]
     let a' : Fin 2 → Fin 1 → ℝ := ![![2], ![1]]
     let X' : Fin 1 → ℝ := ![15]
     CostBasedComputeDispatch.MeritOrder c' cap' ![10, 0] 1 ∧
     ¬ CostBasedComputeDispatch.FeasibleDispatch cap' a' X' 10 ![10, 0] ∧
     CostBasedComputeDispatch.FeasibleDispatch cap' a' X' 10 ![5, 5] ∧
     CostBasedComputeDispatch.dispatchCost c' ![10, 0] = 10 ∧
     CostBasedComputeDispatch.dispatchCost c' ![5, 5] = 15) := by
  set c : J → ℝ := fun j => HeterogeneousComputeOperators.unitCostOp q a j
    with hcdef
  have hchar : ∀ x : J → ℝ,
      x ∈ OperatorBestResponseCorrespondence.supplyBR q a cap p ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
      ∀ j, (c j < p → x j = cap j) ∧ (p < c j → x j = 0) := by
    intro x
    exact OperatorBestResponseCorrespondence.supplyBR_characterisation
      q a cap p x
  have hlow_mem :
      (fun j => if c j < p then cap j else 0) ∈
        OperatorBestResponseCorrespondence.supplyBR q a cap p := by
    refine (hchar _).mpr ⟨fun j => ?_, fun j => ⟨fun hlt => ?_,
      fun hgt => ?_⟩⟩
    · by_cases hlt : c j < p
      · rw [ite_eq_left hlt]
        exact ⟨hcap j, le_rfl⟩
      · rw [ite_eq_right hlt]
        exact ⟨le_rfl, hcap j⟩
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
  have hhigh_mem :
      (fun j => if c j ≤ p then cap j else 0) ∈
        OperatorBestResponseCorrespondence.supplyBR q a cap p := by
    refine (hchar _).mpr ⟨fun j => ?_, fun j => ⟨fun hlt => ?_,
      fun hgt => ?_⟩⟩
    · by_cases hle : c j ≤ p
      · rw [ite_eq_left hle]
        exact ⟨hcap j, le_rfl⟩
      · rw [ite_eq_right hle]
        exact ⟨le_rfl, hcap j⟩
    · rw [ite_eq_left hlt.le]
    · rw [ite_eq_right (not_le.mpr hgt)]
  have hlow_sum :
      (∑ j, (fun j => if c j < p then cap j else 0) j)
        = ∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j := by
    rw [Finset.sum_filter]
  have hhigh_sum :
      (∑ j, (fun j => if c j ≤ p then cap j else 0) j)
        = ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j := by
    rw [Finset.sum_filter]
  refine ⟨⟨fun ⟨x, hx, hsum⟩ => ?_, fun hD => ?_⟩, fun X x hx hsum hX => ?_,
    CostBasedComputeDispatch.merit_order_can_be_infeasible⟩
  · obtain ⟨hb, hreg⟩ := (hchar x).mp hx
    show (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j) ≤ D ∧
      D ≤ ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j
    refine ⟨?_, ?_⟩
    · have hfilter : (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j)
          = ∑ j ∈ Finset.univ.filter (fun j => c j < p), x j :=
        Finset.sum_congr rfl fun j hj => by
          rw [(hreg j).1 (Finset.mem_filter.mp hj).2]
      rw [← hsum, hfilter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun j => c j < p) Finset.univ)
        (fun j _ _ => (hb j).1)
    · have hsum_filter : (∑ j, x j)
          = ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), x j := by
        symm
        apply Finset.sum_subset
          (Finset.filter_subset (fun j => c j ≤ p) Finset.univ)
        intro j _ hj
        have hgt : p < c j := by
          by_contra hnot
          exact hj (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, le_of_not_gt hnot⟩)
        exact (hreg j).2 hgt
      rw [← hsum, hsum_filter]
      exact Finset.sum_le_sum fun j _ => (hb j).2
  · obtain ⟨hDlow, hDhigh⟩ := hD
    by_cases heq :
        (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j)
          = ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j
    · refine ⟨fun j => if c j < p then cap j else 0, hlow_mem, ?_⟩
      rw [hlow_sum]
      exact le_antisymm hDlow (by rw [heq]; exact hDhigh)
    · have hlt :
          (∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j)
            < ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j := by
        refine lt_of_le_of_ne ?_ heq
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.le⟩
        · intro j _ _
          exact hcap j
      set lo : ℝ := ∑ j ∈ Finset.univ.filter (fun j => c j < p), cap j
        with hlodef
      set hi : ℝ := ∑ j ∈ Finset.univ.filter (fun j => c j ≤ p), cap j
        with hidef
      have hgap : (0 : ℝ) < hi - lo := sub_pos.mpr hlt
      have hconv := (OperatorBestResponseCorrespondence.supplyBR_properties
        q a cap hcap).2.1 p
      refine ⟨((hi - D) / (hi - lo)) •
          (fun j => if c j < p then cap j else 0) +
        ((D - lo) / (hi - lo)) •
          (fun j => if c j ≤ p then cap j else 0), ?_, ?_⟩
      · exact hconv hlow_mem hhigh_mem
          (div_nonneg (sub_nonneg.mpr hDhigh) hgap.le)
          (div_nonneg (sub_nonneg.mpr hDlow) hgap.le)
          (by
            rw [← add_div,
              show hi - D + (D - lo) = hi - lo by ring]
            exact div_self hgap.ne')
      · have hsum_combo :
            (∑ j, (((hi - D) / (hi - lo)) •
                (fun j => if c j < p then cap j else 0) +
              ((D - lo) / (hi - lo)) •
                (fun j => if c j ≤ p then cap j else 0)) j)
              = ((hi - D) / (hi - lo)) * lo
                + ((D - lo) / (hi - lo)) * hi := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hlow_sum, hhigh_sum, hlodef, hidef]
        rw [hsum_combo]
        field_simp [hgap.ne']
        ring
  · obtain ⟨hb, hreg⟩ := (hchar x).mp hx
    have hfeas : CostBasedComputeDispatch.FeasibleDispatch cap a X D x :=
      ⟨hb, hsum, hX⟩
    have hmerit : CostBasedComputeDispatch.MeritOrder c cap x p :=
      fun j => ⟨fun hlt => (hreg j).1 hlt, fun hgt => (hreg j).2 hgt⟩
    have hagg := CostBasedComputeDispatch.aggregate_identities
      (c := c) (cap := cap) (a := a) (X := X) (D := D) (x := x)
      (lam := p) hfeas hmerit
    exact ⟨hfeas, hmerit, hagg.2.1, hagg.2.2.1⟩

#print axioms OperatorSupplyAttainability.heterogeneous_interval_exact

omit [Fintype ι] in
/-- **NEGATIVE: slack attainability is not entry stability.** At
price equal to unit cost, an active operator in a Stage 1157 entry
equilibrium earns zero rent, so positive salvage forces exit;
below entry cost, the hysteresis band leaves activity dependent on
history. The long-run and finite-operator Nash capacity totals are
steady-state comparisons at supplied spending and holding charge,
not attainability at a predetermined stock. -/
theorem slack_not_entry_stable :
    (∀ (c cap F S : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
        (M : ℝ) (T : ℕ) (A : Finset J) (p D : ℝ) (x : J → ℝ),
      ComputeOperatorEntryExit.EntryEq c cap F S a X M T A p D x →
      0 < T →
      (∀ j ∈ A, p = c j → S j ≤ 0) ∧
      (∀ j ∈ A, p = c j → ¬ 0 < S j)) ∧
    (∀ (F S : J → ℝ) (T : ℕ) (j : J), S j < F j → 0 < T →
      ∃ r : ℝ, S j / T < r ∧ r < F j / T ∧
        ¬ F j / T < r ∧ ¬ r < S j / T) ∧
    (∀ (a : J → ι → ℝ) (X : ι → ℝ) (M δc c₀ u₀ : ℝ),
      0 < M → 0 < c₀ + u₀ → 0 ≤ u₀ →
      ∀ cap : J → ℝ, (∀ j, 0 ≤ cap j) →
        (∑ j, cap j) = M / (c₀ + u₀) →
        (∀ k, ∑ j, a j k * cap j ≤ X k) →
        Nonempty (LongRunComputeIndustryEquilibrium.LongRunEq
          (fun _ => c₀) (fun _ => u₀) a X M δc)) ∧
    (∀ (M c u : ℝ), 0 < M → 0 < c + u → 2 ≤ Fintype.card J →
      OperatorCapacityInvestment.InvestNash M c u
          (fun _ : J => M * ((Fintype.card J : ℝ) - 1)
            / ((Fintype.card J : ℝ) ^ 2 * (c + u))) ∧
        (∑ _i : J, M * ((Fintype.card J : ℝ) - 1)
            / ((Fintype.card J : ℝ) ^ 2 * (c + u)))
          = M * ((Fintype.card J : ℝ) - 1)
            / ((Fintype.card J : ℝ) * (c + u)) ∧
        M * ((Fintype.card J : ℝ) - 1)
            / ((Fintype.card J : ℝ) * (c + u))
          < M / (c + u)) := by
  refine ⟨fun c cap F S a X M T A p D x hE hT => ?_,
    fun F S T j hSF hT => ?_, fun a X M δc c₀ u₀ hM hw hu cap hcap hsum hX => ?_,
    fun M c u hM hw hn => ?_⟩
  · have hzero := (ComputeOperatorEntryExit.zero_profit_boundary
      (c := c) (cap := cap) (F := F) (S := S) (a := a) (X := X)
      (M := M) (T := T) hE hT).2.2
    exact ⟨hzero, fun j hj hpj hS => not_lt_of_ge (hzero j hj hpj) hS⟩
  · exact ComputeOperatorEntryExit.hysteresis_band
      (S := S) (F := F) (T := T) (j := j) hSF hT
  · exact LongRunComputeIndustryEquilibrium.long_run_exists_symmetric
      (a := a) (X := X) (M := M) (δc := δc) hM hw hu cap hcap hsum hX
  · have hNash := OperatorCapacityInvestment.symmetric_nash_exists
      (M := M) (c := c) (u := u) hM hw hn
    have hmarkup := OperatorCapacityInvestment.nash_markup_and_underinvestment
      (M := M) (c := c) (u := u) hM hw hn
    exact ⟨hNash.1, hNash.2.1, hmarkup.2.2.2⟩

#print axioms OperatorSupplyAttainability.slack_not_entry_stable

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **Positive unit cost is an exact extra condition.** With
non-negative input prices and requirements, unit cost is positive
exactly when at least one input contributes positively. Stage 1237
validity supplies the non-negativity, so the same equivalence holds
under `ParamsValid`; validity alone does not supply the strict
contribution. -/
theorem unit_cost_pos_condition
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) :
    ((∀ k, 0 ≤ par.q k) → (∀ k, 0 ≤ par.a k) →
      (0 < JointComputeFactorChoice.unitCost par.q par.a ↔
        ∃ k, 0 < par.q k * par.a k)) ∧
    (DynamicComputeEquilibriumState.ParamsValid par →
      (0 < JointComputeFactorChoice.unitCost par.q par.a ↔
        ∃ k, 0 < par.q k * par.a k)) ∧
    ((∀ k, par.q k * par.a k = 0) →
      JointComputeFactorChoice.unitCost par.q par.a = 0) := by
  have hiff : (∀ k, 0 ≤ par.q k) → (∀ k, 0 ≤ par.a k) →
      (0 < JointComputeFactorChoice.unitCost par.q par.a ↔
        ∃ k, 0 < par.q k * par.a k) := by
    intro hq ha
    unfold JointComputeFactorChoice.unitCost
    rw [Finset.sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (hq k) (ha k))]
    constructor
    · rintro ⟨k, -, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k, hk⟩
  refine ⟨hiff, fun V => hiff V.hq V.ha, fun hzero => ?_⟩
  unfold JointComputeFactorChoice.unitCost
  exact Finset.sum_eq_zero fun k _ => hzero k

#print axioms OperatorSupplyAttainability.unit_cost_pos_condition

end OperatorSupplyAttainability
