/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AppealsCorrection

/-!
# InstitutionalSuccessionAndRecovery (Stage 1585)

TEER roadmap 1517--1616, Stage 1585: `InstitutionalSuccessionAndRecovery`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed appeals-correction convergence is the bridge leg; succession procedures are not redefined.

**Results.**

* `RecoveryPosition`
* `recoveredCapacity`
* `recovered_gt_damaged`
* `recovered_eq_damaged`
* `recovered_lt_damaged`
* `recovery_below_decay_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** damaged institutional capacity, recovery investment and decay loss.
**Derived:** recovered capacity and its improvement criterion, the NEGATIVE, and the witness arithmetic.

**Built on.** `AppealsCorrection`: `rounds_vanish` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that correction rounds converge beyond the cited landed leg. Witness numbers are stated numbers,
not measurements.
-/

namespace InstitutionalSuccessionAndRecovery

noncomputable section

structure RecoveryPosition where
  damagedCapacity : ℝ
  recoveryInvestment : ℝ
  decayLoss : ℝ

def recoveredCapacity (s : RecoveryPosition) : ℝ :=
  s.damagedCapacity + s.recoveryInvestment - s.decayLoss

theorem recovered_gt_damaged (s : RecoveryPosition) :
    s.decayLoss < s.recoveryInvestment → s.damagedCapacity < recoveredCapacity s :=
  by intro h; unfold recoveredCapacity; linarith

theorem recovered_eq_damaged (s : RecoveryPosition) :
    s.recoveryInvestment = s.decayLoss → recoveredCapacity s = s.damagedCapacity :=
  by intro h; unfold recoveredCapacity; linarith

theorem recovered_lt_damaged (s : RecoveryPosition) :
    s.recoveryInvestment < s.decayLoss → recoveredCapacity s < s.damagedCapacity :=
  by intro h; unfold recoveredCapacity; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem recovery_below_decay_NEGATIVE :
    recoveredCapacity ⟨10, 2, 6⟩ = 6 ∧ recoveredCapacity ⟨10, 2, 6⟩ < 10 :=
  by unfold recoveredCapacity; norm_num

/-- Cited landed leg, whole: `AppealsCorrection.rounds_vanish`, imported not
re-derived. -/
abbrev cited_leg := @AppealsCorrection.rounds_vanish

theorem headline (s : RecoveryPosition) :
    s.decayLoss < s.recoveryInvestment → s.damagedCapacity < recoveredCapacity s ∧ recoveredCapacity s = s.damagedCapacity + s.recoveryInvestment - s.decayLoss := by
  intro h; exact ⟨recovered_gt_damaged s h, rfl⟩

theorem witness_concrete : recoveredCapacity ⟨10, 6, 2⟩ = 14 ∧ 10 < recoveredCapacity ⟨10, 6, 2⟩ :=
  by unfold recoveredCapacity; norm_num

#print axioms InstitutionalSuccessionAndRecovery.RecoveryPosition
#print axioms InstitutionalSuccessionAndRecovery.recoveredCapacity
#print axioms InstitutionalSuccessionAndRecovery.recovered_gt_damaged
#print axioms InstitutionalSuccessionAndRecovery.recovered_eq_damaged
#print axioms InstitutionalSuccessionAndRecovery.recovered_lt_damaged
#print axioms InstitutionalSuccessionAndRecovery.recovery_below_decay_NEGATIVE
#print axioms InstitutionalSuccessionAndRecovery.cited_leg
#print axioms InstitutionalSuccessionAndRecovery.headline
#print axioms InstitutionalSuccessionAndRecovery.witness_concrete

end

end InstitutionalSuccessionAndRecovery
