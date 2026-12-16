/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DisputeAppealAndResolution

/-!
# Dispute, appeal and economic resolution (Stage 1555)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1555: `DisputeAppealAndEconomicResolution`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Model challenges, appeals, corrections, adjudication and resolution.

Overlap: landed `DisputeAppealAndResolution` and `AppealsCorrection`, and the separate draft stage 1455 on evidence and accountability, already model disputes; this file is a bridge/interface layer joining scalar recovery accounting to the landed recovery bounds.

**Results.**

* `recoveredAmount`
* `unrecoveredAmount`
* `recovered_le_disputed`
* `recovered_add_unrecovered`
* `zero_recovery_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the disputed amount, the recovery amount, and the dispute package in the cited leg.
**Derived:** recovered and unrecovered amounts, their bounds, and the NEGATIVE.

**Built on.** `DisputeAppealAndResolution`: `DisputeAppealAndResolution.recovery_bounds`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that adjudication is impartial, timely, or restores the pre-dispute state. Witness numbers are stated numbers, not measurements.
-/

namespace DisputeAppealAndEconomicResolution

noncomputable section

def recoveredAmount (disputed recovery : ℝ) : ℝ := min disputed recovery

def unrecoveredAmount (disputed recovery : ℝ) : ℝ :=
  disputed - recoveredAmount disputed recovery

theorem recovered_le_disputed (disputed recovery : ℝ) :
    recoveredAmount disputed recovery ≤ disputed := by
  unfold recoveredAmount
  exact min_le_left disputed recovery

theorem recovered_add_unrecovered (disputed recovery : ℝ) :
    recoveredAmount disputed recovery +
      unrecoveredAmount disputed recovery = disputed := by
  unfold unrecoveredAmount; ring

/-- NEGATIVE: with zero recovery the whole disputed amount remains
unrecovered; opening a dispute is not resolving it. -/
theorem zero_recovery_NEGATIVE :
    recoveredAmount 90 0 = 0 ∧ unrecoveredAmount 90 0 = 90 := by
  unfold unrecoveredAmount recoveredAmount; norm_num

/-- Cited landed leg: recovered plus unrecovered equals the disputed
amount in the landed dispute package
(`DisputeAppealAndResolution.recovery_bounds`). -/
theorem cited_leg {I : Type*}
    (p : DisputeAppealAndResolution.DisputePackage I)
    (hd : 0 ≤ p.disputedAmount) (hr : 0 ≤ p.recovery) :
    DisputeAppealAndResolution.recovered p +
      DisputeAppealAndResolution.unrecovered p = p.disputedAmount :=
  (DisputeAppealAndResolution.recovery_bounds p hd hr).2.2.2.1

theorem headline {I : Type*}
    (p : DisputeAppealAndResolution.DisputePackage I)
    (hd : 0 ≤ p.disputedAmount) (hr : 0 ≤ p.recovery)
    (disputed recovery : ℝ) :
    recoveredAmount disputed recovery +
      unrecoveredAmount disputed recovery = disputed ∧
    DisputeAppealAndResolution.recovered p +
      DisputeAppealAndResolution.unrecovered p = p.disputedAmount :=
  ⟨recovered_add_unrecovered disputed recovery, cited_leg p hd hr⟩

theorem witness_concrete :
    recoveredAmount 90 70 = 70 ∧ unrecoveredAmount 90 70 = 20 := by
  unfold unrecoveredAmount recoveredAmount; norm_num

#print axioms DisputeAppealAndEconomicResolution.recoveredAmount
#print axioms DisputeAppealAndEconomicResolution.unrecoveredAmount
#print axioms DisputeAppealAndEconomicResolution.recovered_le_disputed
#print axioms DisputeAppealAndEconomicResolution.recovered_add_unrecovered
#print axioms DisputeAppealAndEconomicResolution.zero_recovery_NEGATIVE
#print axioms DisputeAppealAndEconomicResolution.cited_leg
#print axioms DisputeAppealAndEconomicResolution.headline
#print axioms DisputeAppealAndEconomicResolution.witness_concrete

end

end DisputeAppealAndEconomicResolution
