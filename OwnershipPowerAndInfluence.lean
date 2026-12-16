/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CaptureConcentration

/-!
# OwnershipPowerAndInfluence (Stage 1582)

TEER roadmap 1517--1616, Stage 1582: `OwnershipPowerAndInfluence`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `CaptureConcentration.herfindahl_ge` (imported from `CaptureConcentration`): it applies that theorem to
the same objects and derives the bound with unit slack. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `OwnershipPowerPosition`, `powerMargin`, `powerMargin_pos`, `threshold_lt_of_margin_pos`, `powerMargin_add_threshold`, `below_decisiveness_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `CaptureConcentration.herfindahl_ge` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `CaptureConcentration`: `CaptureConcentration.herfindahl_ge`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `CaptureConcentration.herfindahl_ge`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace OwnershipPowerAndInfluence

structure OwnershipPowerPosition where
  ownershipShare : ℝ
  decisivenessThreshold : ℝ
  largestOtherShare : ℝ

def powerMargin (s : OwnershipPowerPosition) : ℝ :=
  s.ownershipShare - s.decisivenessThreshold

theorem powerMargin_pos (s : OwnershipPowerPosition) :
    s.decisivenessThreshold < s.ownershipShare → 0 < powerMargin s :=
  by intro h; unfold powerMargin; linarith

theorem threshold_lt_of_margin_pos (s : OwnershipPowerPosition) :
    0 < powerMargin s → s.decisivenessThreshold < s.ownershipShare :=
  by intro h; unfold powerMargin at h; linarith

theorem powerMargin_add_threshold (s : OwnershipPowerPosition) :
    powerMargin s + s.decisivenessThreshold = s.ownershipShare :=
  by unfold powerMargin; ring

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem below_decisiveness_NEGATIVE :
    powerMargin ⟨3, 5, 4⟩ = -2 ∧ ¬ 0 < powerMargin ⟨3, 5, 4⟩ :=
  by unfold powerMargin; norm_num

/-- Headline bridge/interface corollary: applies `CaptureConcentration.herfindahl_ge` to the
same objects and derives the bound with unit slack. -/
theorem headline {ι : Type*} [inst : Fintype ι] [inst2 : Nonempty ι] {s : ι → ℝ} (h1 : ∑ i, s i = 1) :
    1 / ↑(Fintype.card ι) ≤ (CaptureConcentration.herf s) + 1 :=
  le_trans (@CaptureConcentration.herfindahl_ge ι inst inst2 s h1) (by linarith)

theorem witness_concrete : powerMargin ⟨7, 5, 3⟩ = 2 ∧ 0 < powerMargin ⟨7, 5, 3⟩ :=
  by unfold powerMargin; norm_num

end OwnershipPowerAndInfluence

#print axioms OwnershipPowerAndInfluence.OwnershipPowerPosition
#print axioms OwnershipPowerAndInfluence.powerMargin
#print axioms OwnershipPowerAndInfluence.powerMargin_pos
#print axioms OwnershipPowerAndInfluence.threshold_lt_of_margin_pos
#print axioms OwnershipPowerAndInfluence.powerMargin_add_threshold
#print axioms OwnershipPowerAndInfluence.below_decisiveness_NEGATIVE
#print axioms OwnershipPowerAndInfluence.headline
#print axioms OwnershipPowerAndInfluence.witness_concrete
