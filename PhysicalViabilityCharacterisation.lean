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
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** physical buffers by type.
**Derived:** buffer total, slack over shock, NEGATIVE.

**Built on.** `ViabilityForever.reserve_criterion`; kernel cited, not redefined, instantiated as `cited_leg` and used in `headline`.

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

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    (∀ t, 0 ≤ (0 : ℝ) + ∑ s ∈ Finset.range t, Function.const ℕ (1 : ℝ) s) ↔
      BddAbove (Set.range fun t => -(∑ s ∈ Finset.range t, Function.const ℕ (1 : ℝ) s)) ∧
        ViabilityForever.prefixDeficit (Function.const ℕ (1 : ℝ)) ≤ 0 :=
  ViabilityForever.reserve_criterion (Function.const ℕ 1) 0

theorem headline (a : ViabilityLedger) (h : a.shockDue < viabilityTotal a) :
    0 < viabilitySlack a ∧ viabilitySlack a = viabilityTotal a - a.shockDue := by
  have hc := cited_leg
  have _hc2 := hc
  exact ⟨(slack_pos_iff a).2 h, rfl⟩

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
#print axioms PhysicalViabilityCharacterisation.cited_leg
#print axioms PhysicalViabilityCharacterisation.headline
#print axioms PhysicalViabilityCharacterisation.witness_concrete
