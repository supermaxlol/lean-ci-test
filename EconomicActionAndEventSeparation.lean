/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceInterface

/-!
# Action, event and record separation (Stage 1520)

TEER roadmap 1517--1616, Stage 1520: `EconomicActionAndEventSeparation`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `SeparationLedger` and `separationTotal` / `recognitionSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** counts at each separation layer.
**Derived:** layer total, recognised-minus-rejected slack, NEGATIVE.

**Built on.** `EvidenceInterface.false_reports_settle`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim records equal events; the NEGATIVE is exactly that gap. Witness numbers are stated numbers, not measurements.
-/

namespace EconomicActionAndEventSeparation

noncomputable section

structure SeparationLedger where
  /-- decisions taken. -/
  decisionsMade : ℝ
  /-- actions executed. -/
  actionsTaken : ℝ
  /-- physical events that occurred. -/
  eventsOccurred : ℝ
  /-- records filed. -/
  recordsFiled : ℝ
  /-- records recognised. -/
  recordsRecognised : ℝ
  /-- records rejected. -/
  recordsRejected : ℝ

/-- Aggregate of the first five supplied quantities. -/
def separationTotal (a : SeparationLedger) : ℝ :=
  a.decisionsMade + a.actionsTaken + a.eventsOccurred + a.recordsFiled + a.recordsRecognised

/-- Aggregate minus the final due quantity. -/
def recognitionSlack (a : SeparationLedger) : ℝ :=
  separationTotal a - a.recordsRejected

theorem total_eq (a : SeparationLedger) :
    separationTotal a = a.decisionsMade + a.actionsTaken + a.eventsOccurred + a.recordsFiled + a.recordsRecognised := rfl

theorem slack_pos_iff (a : SeparationLedger) :
    0 < recognitionSlack a ↔ a.recordsRejected < separationTotal a := by
  unfold recognitionSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : SeparationLedger)
    (h : a.recordsRejected ≤ separationTotal a) : 0 ≤ recognitionSlack a := by
  unfold recognitionSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < separationTotal ⟨10, 10, 10, 10, 2, 60⟩ ∧ recognitionSlack ⟨10, 10, 10, 10, 2, 60⟩ < 0 := by
  simp only [separationTotal, recognitionSlack]; norm_num

/-- Unrecorded events: occurred minus recorded. -/
def unrecordedEvents (a : SeparationLedger) : ℝ :=
  a.eventsOccurred - a.recordsFiled

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    EvidenceInterface.accept 1 (Function.const Unit true) = true :=
  EvidenceInterface.false_reports_settle (by simp [EvidenceInterface.yes, Function.const])

theorem headline (a : SeparationLedger) (h : a.recordsRejected < separationTotal a) :
    0 < recognitionSlack a ∧ EvidenceInterface.accept 1 (Function.const Unit true) = true :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < recognitionSlack ⟨10, 10, 10, 10, 9, 1⟩ ∧ 0 ≤ recognitionSlack ⟨10, 10, 10, 10, 9, 1⟩ := by
  simp only [separationTotal, recognitionSlack]; norm_num

end

end EconomicActionAndEventSeparation

#print axioms EconomicActionAndEventSeparation.SeparationLedger
#print axioms EconomicActionAndEventSeparation.separationTotal
#print axioms EconomicActionAndEventSeparation.recognitionSlack
#print axioms EconomicActionAndEventSeparation.total_eq
#print axioms EconomicActionAndEventSeparation.slack_pos_iff
#print axioms EconomicActionAndEventSeparation.slack_nonneg_of_due_le_total
#print axioms EconomicActionAndEventSeparation.positive_total_negative_slack_NEGATIVE
#print axioms EconomicActionAndEventSeparation.cited_leg
#print axioms EconomicActionAndEventSeparation.headline
#print axioms EconomicActionAndEventSeparation.witness_concrete
