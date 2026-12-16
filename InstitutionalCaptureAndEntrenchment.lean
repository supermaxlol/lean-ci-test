/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CaptureConcentration

/-!
# InstitutionalCaptureAndEntrenchment (Stage 1584)

TEER roadmap 1517--1616, Stage 1584: `InstitutionalCaptureAndEntrenchment`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed concentration bounds are cited; draft 1477 contestability kernel is prose-cited only.

**Results.**

* `CapturePosition`
* `captureMargin`
* `captureMargin_pos`
* `concentrated_gt_of_margin_pos`
* `captureMargin_le_share_gap`
* `contestability_blocks_capture_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** concentrated share, participation floor and contestability strength.
**Derived:** the capture margin net of participation and contestability, the NEGATIVE, and the witness arithmetic.

**Built on.** `CaptureConcentration`: `majority_floor` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that a positive margin proves entrenchment in any actual institution. Witness numbers are stated numbers,
not measurements.
-/

namespace InstitutionalCaptureAndEntrenchment

noncomputable section

structure CapturePosition where
  concentratedShare : ℝ
  participationFloor : ℝ
  contestability : ℝ

def captureMargin (s : CapturePosition) : ℝ :=
  s.concentratedShare - s.participationFloor - s.contestability

theorem captureMargin_pos (s : CapturePosition) :
    s.participationFloor + s.contestability < s.concentratedShare → 0 < captureMargin s :=
  by intro h; unfold captureMargin; linarith

theorem concentrated_gt_of_margin_pos (s : CapturePosition) :
    0 < captureMargin s → s.participationFloor + s.contestability < s.concentratedShare :=
  by intro h; unfold captureMargin at h; linarith

theorem captureMargin_le_share_gap (s : CapturePosition) :
    0 ≤ s.contestability → captureMargin s ≤ s.concentratedShare - s.participationFloor :=
  by intro h; unfold captureMargin; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem contestability_blocks_capture_NEGATIVE :
    captureMargin ⟨6, 4, 5⟩ = -3 ∧ ¬ 0 < captureMargin ⟨6, 4, 5⟩ :=
  by unfold captureMargin; norm_num

/-- Cited landed leg, whole: `CaptureConcentration.majority_floor`, imported not
re-derived. -/
abbrev cited_leg := @CaptureConcentration.majority_floor

theorem headline (s : CapturePosition) :
    s.participationFloor + s.contestability < s.concentratedShare → 0 < captureMargin s ∧ s.participationFloor + s.contestability < s.concentratedShare := by
  intro h; exact ⟨captureMargin_pos s h, concentrated_gt_of_margin_pos s (captureMargin_pos s h)⟩

theorem witness_concrete : captureMargin ⟨9, 3, 2⟩ = 4 ∧ 0 < captureMargin ⟨9, 3, 2⟩ :=
  by unfold captureMargin; norm_num

#print axioms InstitutionalCaptureAndEntrenchment.CapturePosition
#print axioms InstitutionalCaptureAndEntrenchment.captureMargin
#print axioms InstitutionalCaptureAndEntrenchment.captureMargin_pos
#print axioms InstitutionalCaptureAndEntrenchment.concentrated_gt_of_margin_pos
#print axioms InstitutionalCaptureAndEntrenchment.captureMargin_le_share_gap
#print axioms InstitutionalCaptureAndEntrenchment.contestability_blocks_capture_NEGATIVE
#print axioms InstitutionalCaptureAndEntrenchment.cited_leg
#print axioms InstitutionalCaptureAndEntrenchment.headline
#print axioms InstitutionalCaptureAndEntrenchment.witness_concrete

end

end InstitutionalCaptureAndEntrenchment
