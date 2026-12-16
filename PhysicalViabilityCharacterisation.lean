/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ViabilityForever

/-!
# Physical viability characterisation (Stage 1536)

TEER roadmap 1517--1616, Stage 1536: `PhysicalViabilityCharacterisation`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ViabilityLedger` and `viabilityTotal` / `viabilitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `ViabilityForever.reserve_criterion`)

**Supplied:** physical buffers by type.
**Derived:** buffer total, slack over shock, NEGATIVE.


**Built on.** `ViabilityForever.reserve_criterion`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** physical viability alone is not reproductive viability. Witness numbers are stated numbers, not measurements.
-/

namespace PhysicalViabilityCharacterisation

noncomputable section

structure ViabilityLedger where
  /-- physical buffer. -/
  physicalBuffer : ℝ
  /-- replacement buffer. -/
  replacementBuffer : ℝ
  /-- input buffer. -/
  inputBuffer : ℝ
  /-- energy buffer. -/
  energyBuffer : ℝ
  /-- maintenance buffer. -/
  maintenanceBuffer : ℝ
  /-- shock due. -/
  shockDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def viabilityTotal (a : ViabilityLedger) : ℝ :=
  a.physicalBuffer + a.replacementBuffer + a.inputBuffer + a.energyBuffer + a.maintenanceBuffer

/-- Aggregate minus the final due quantity. -/
def viabilitySlack (a : ViabilityLedger) : ℝ :=
  viabilityTotal a - a.shockDue

theorem total_eq (a : ViabilityLedger) :
    viabilityTotal a = a.physicalBuffer + a.replacementBuffer + a.inputBuffer + a.energyBuffer + a.maintenanceBuffer := rfl

theorem slack_pos_iff (a : ViabilityLedger) :
    0 < viabilitySlack a ↔ a.shockDue < viabilityTotal a := by
  unfold viabilitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ViabilityLedger)
    (h : a.shockDue ≤ viabilityTotal a) : 0 ≤ viabilitySlack a := by
  unfold viabilitySlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < viabilityTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ viabilitySlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [viabilityTotal, viabilitySlack]; norm_num

theorem headline (a : ViabilityLedger) (f : ℕ → ℝ)
    (hall : ∀ t, 0 ≤ viabilityTotal a + ∑ s ∈ Finset.range t, f s) :
    ViabilityForever.prefixDeficit f ≤ viabilityTotal a := by
  have h := (ViabilityForever.reserve_criterion f (viabilityTotal a)).mp hall
  exact h.2

theorem witness_concrete :
    0 < viabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ viabilitySlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [viabilityTotal, viabilitySlack]; norm_num

end

end PhysicalViabilityCharacterisation

#print axioms PhysicalViabilityCharacterisation.ViabilityLedger
#print axioms PhysicalViabilityCharacterisation.viabilityTotal
#print axioms PhysicalViabilityCharacterisation.viabilitySlack
#print axioms PhysicalViabilityCharacterisation.total_eq
#print axioms PhysicalViabilityCharacterisation.slack_pos_iff
#print axioms PhysicalViabilityCharacterisation.slack_nonneg_of_due_le_total
#print axioms PhysicalViabilityCharacterisation.positive_total_negative_slack_NEGATIVE
#print axioms PhysicalViabilityCharacterisation.headline
#print axioms PhysicalViabilityCharacterisation.witness_concrete
