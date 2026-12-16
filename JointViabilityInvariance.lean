/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# JointViabilityInvariance (Stage 1589)

TEER roadmap 1517--1616, Stage 1589: `JointViabilityInvariance`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed kernel-good invariance is the bridge leg; draft 1470 kernel margins are prose-cited only.

**Results.**

* `InvariancePosition`
* `preservedMargin`
* `preservedMargin_pos`
* `shock_lt_of_preserved_pos`
* `preservedMargin_le_successor`
* `shock_exceeds_successor_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** current margin, successor margin and shock size.
**Derived:** the shock-adjusted preserved margin, the NEGATIVE, and the witness arithmetic.

**Built on.** `WholeDomainSuccessorClosure`: `kernel_good` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim of invariance under shocks larger than the successor margin. Witness numbers are stated numbers,
not measurements.
-/

namespace JointViabilityInvariance

noncomputable section

structure InvariancePosition where
  currentMargin : ℝ
  successorMargin : ℝ
  shock : ℝ

def preservedMargin (s : InvariancePosition) : ℝ :=
  s.successorMargin - s.shock

theorem preservedMargin_pos (s : InvariancePosition) :
    s.shock < s.successorMargin → 0 < preservedMargin s :=
  by intro h; unfold preservedMargin; linarith

theorem shock_lt_of_preserved_pos (s : InvariancePosition) :
    0 < preservedMargin s → s.shock < s.successorMargin :=
  by intro h; unfold preservedMargin at h; linarith

theorem preservedMargin_le_successor (s : InvariancePosition) :
    0 ≤ s.shock → preservedMargin s ≤ s.successorMargin :=
  by intro h; unfold preservedMargin; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem shock_exceeds_successor_NEGATIVE :
    preservedMargin ⟨5, 3, 7⟩ = -4 ∧ ¬ 0 < preservedMargin ⟨5, 3, 7⟩ :=
  by unfold preservedMargin; norm_num

/-- Cited landed leg, whole: `WholeDomainSuccessorClosure.kernel_good`, imported not
re-derived. -/
abbrev cited_leg := @WholeDomainSuccessorClosure.kernel_good

theorem headline (s : InvariancePosition) :
    s.shock < s.successorMargin → 0 < preservedMargin s ∧ s.shock < s.successorMargin := by
  intro h; exact ⟨preservedMargin_pos s h, shock_lt_of_preserved_pos s (preservedMargin_pos s h)⟩

theorem witness_concrete : preservedMargin ⟨5, 6, 2⟩ = 4 ∧ 0 < preservedMargin ⟨5, 6, 2⟩ :=
  by unfold preservedMargin; norm_num

#print axioms JointViabilityInvariance.InvariancePosition
#print axioms JointViabilityInvariance.preservedMargin
#print axioms JointViabilityInvariance.preservedMargin_pos
#print axioms JointViabilityInvariance.shock_lt_of_preserved_pos
#print axioms JointViabilityInvariance.preservedMargin_le_successor
#print axioms JointViabilityInvariance.shock_exceeds_successor_NEGATIVE
#print axioms JointViabilityInvariance.cited_leg
#print axioms JointViabilityInvariance.headline
#print axioms JointViabilityInvariance.witness_concrete

end

end JointViabilityInvariance
