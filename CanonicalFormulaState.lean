/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Canonical formula state (Stage 1467)

Full Formula roadmap 1467--1516, Stage 1467: `CanonicalFormulaState`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `MeasuredComponents`
* `measuredTotal`
* `cashReserveSlack`
* `measured_total_eq`
* `slack_nonneg_of_reserve_le_cash`
* `slack_pos_iff`
* `positive_total_negative_slack_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the measured component values and the imported canonical state.
**Derived:** the measured total, the cash-minus-reserve slack, and the NEGATIVE.

**Built on.** `CanonicalEconomicState` (Stage 1317): `State`, `Coherent`, `capital`, `computeCapacity`, `cash`, `reserve`, `escrow`, `ownership`, `witnessState`, `witness_coherent_and_values`, `accessors_eq_fields`. The canonical state itself is imported, not redefined; this stage adds only a measured-components record read off it.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that the measurements are accurate in any real economy, or that measured components determine the canonical state (Stage 1317 `projection_not_injective` says projections do not). Witness numbers are stated
numbers, not measurements.
-/

namespace CanonicalFormulaState

noncomputable section

structure MeasuredComponents where
  capitalMeasured : ℝ
  computeMeasured : ℝ
  cashMeasured : ℝ
  reserveMeasured : ℝ
  escrowMeasured : ℝ
  claimsMeasured : ℝ

def measuredTotal (m : MeasuredComponents) : ℝ :=
  m.capitalMeasured + m.computeMeasured + m.cashMeasured +
    m.reserveMeasured + m.escrowMeasured + m.claimsMeasured

def cashReserveSlack (m : MeasuredComponents) : ℝ :=
  m.cashMeasured - m.reserveMeasured

theorem measured_total_eq (m : MeasuredComponents) :
    measuredTotal m = m.capitalMeasured + m.computeMeasured +
      m.cashMeasured + m.reserveMeasured + m.escrowMeasured +
      m.claimsMeasured := rfl

theorem slack_nonneg_of_reserve_le_cash (m : MeasuredComponents)
    (h : m.reserveMeasured ≤ m.cashMeasured) :
    0 ≤ cashReserveSlack m := by
  unfold cashReserveSlack; linarith

theorem slack_pos_iff (m : MeasuredComponents) :
    0 < cashReserveSlack m ↔ m.reserveMeasured < m.cashMeasured := by
  unfold cashReserveSlack; constructor <;> intro h <;> linarith

/-- NEGATIVE: a positive measured total does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    measuredTotal ⟨2, 3, 1, 2, 3 / 2, 4⟩ = 27 / 2 ∧
    cashReserveSlack ⟨2, 3, 1, 2, 3 / 2, 4⟩ = -1 ∧
    cashReserveSlack ⟨2, 3, 1, 2, 3 / 2, 4⟩ < 0 := by
  unfold measuredTotal cashReserveSlack; norm_num

theorem headline (m : MeasuredComponents)
    (h : m.reserveMeasured < m.cashMeasured) :
    0 < cashReserveSlack m ∧
    measuredTotal m = m.capitalMeasured + m.computeMeasured +
      m.cashMeasured + m.reserveMeasured + m.escrowMeasured +
      m.claimsMeasured :=
  ⟨(slack_pos_iff m).2 h, measured_total_eq m⟩

theorem witness_concrete :
    measuredTotal ⟨2, 3, 5, 2, 3 / 2, 4⟩ = 35 / 2 ∧
    cashReserveSlack ⟨2, 3, 5, 2, 3 / 2, 4⟩ = 3 := by
  unfold measuredTotal cashReserveSlack; norm_num

/-- Cited landed leg, whole: Stage 1317 witness coherence and values. -/
theorem cited_leg :
    CanonicalEconomicState.Coherent
      CanonicalEconomicState.witnessState ∧
    CanonicalEconomicState.capital
      CanonicalEconomicState.witnessState = 2 :=
  ⟨CanonicalEconomicState.witness_coherent_and_values.1,
   CanonicalEconomicState.witness_coherent_and_values.2.1⟩

#print axioms CanonicalFormulaState.MeasuredComponents
#print axioms CanonicalFormulaState.measuredTotal
#print axioms CanonicalFormulaState.cashReserveSlack
#print axioms CanonicalFormulaState.measured_total_eq
#print axioms CanonicalFormulaState.slack_nonneg_of_reserve_le_cash
#print axioms CanonicalFormulaState.slack_pos_iff
#print axioms CanonicalFormulaState.positive_total_negative_slack_NEGATIVE
#print axioms CanonicalFormulaState.headline
#print axioms CanonicalFormulaState.witness_concrete
#print axioms CanonicalFormulaState.cited_leg

end

end CanonicalFormulaState
