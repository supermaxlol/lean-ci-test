/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingPower

/-!
# OwnershipPowerAndInfluence (Stage 1582)

TEER roadmap 1517--1616, Stage 1582: `OwnershipPowerAndInfluence`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed voting-power decisiveness is cited; drafts 1486 and 1488 on claim conversion and institutional power are prose-cited only.

**Results.**

* `OwnershipPowerPosition`
* `powerMargin`
* `powerMargin_pos`
* `threshold_lt_of_margin_pos`
* `powerMargin_add_threshold`
* `below_decisiveness_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** ownership share, decisiveness threshold and the largest other share.
**Derived:** the margin by which ownership clears the threshold, the NEGATIVE, and the witness arithmetic.

**Built on.** `VotingPower`: `single_decisive_iff` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that share alone measures bargaining or constitutional power (P9 distinction preserved). Witness numbers are stated numbers,
not measurements.
-/

namespace OwnershipPowerAndInfluence

noncomputable section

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

/-- Cited landed leg, whole: `VotingPower.single_decisive_iff`, imported not
re-derived. -/
abbrev cited_leg := @VotingPower.single_decisive_iff

theorem headline (s : OwnershipPowerPosition) :
    s.decisivenessThreshold < s.ownershipShare → 0 < powerMargin s ∧ s.decisivenessThreshold < s.ownershipShare := by
  intro h; exact ⟨powerMargin_pos s h, threshold_lt_of_margin_pos s (powerMargin_pos s h)⟩

theorem witness_concrete : powerMargin ⟨7, 5, 3⟩ = 2 ∧ 0 < powerMargin ⟨7, 5, 3⟩ :=
  by unfold powerMargin; norm_num

#print axioms OwnershipPowerAndInfluence.OwnershipPowerPosition
#print axioms OwnershipPowerAndInfluence.powerMargin
#print axioms OwnershipPowerAndInfluence.powerMargin_pos
#print axioms OwnershipPowerAndInfluence.threshold_lt_of_margin_pos
#print axioms OwnershipPowerAndInfluence.powerMargin_add_threshold
#print axioms OwnershipPowerAndInfluence.below_decisiveness_NEGATIVE
#print axioms OwnershipPowerAndInfluence.cited_leg
#print axioms OwnershipPowerAndInfluence.headline
#print axioms OwnershipPowerAndInfluence.witness_concrete

end

end OwnershipPowerAndInfluence
