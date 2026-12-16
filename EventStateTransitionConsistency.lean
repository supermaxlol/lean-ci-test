/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventEconomy

/-!
# Event-state transition consistency (Stage 1551)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1551: `EventStateTransitionConsistency`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Prove consistency between actual events, recognised states and subsequent transitions.

Overlap: landed `EventsToStates`, `EventEconomy` and `EscTransition` already prove state consistency and payable monotonicity; this file is a bridge/interface layer joining a recognised-versus-paid gap to the landed payable monotonicity.

**Results.**

* `unpaidGap`
* `gap_nonneg_iff`
* `recognised_eq_paid_add_gap`
* `paid_beyond_recognised_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** recognised and paid amounts, and the contracts, history and recognised sets in the cited leg.
**Derived:** the unpaid gap, its sign condition, transition accounting, and the NEGATIVE.

**Built on.** `EventEconomy`: `EventEconomy.payable_mono`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that recognised amounts are true amounts, or that consistency of records implies solvency. Witness numbers are stated numbers, not measurements.
-/

namespace EventStateTransitionConsistency

noncomputable section

def unpaidGap (recognised paid : ℝ) : ℝ := recognised - paid

theorem gap_nonneg_iff (recognised paid : ℝ) :
    0 ≤ unpaidGap recognised paid ↔ paid ≤ recognised := by
  unfold unpaidGap
  constructor <;> intro h <;> linarith

theorem recognised_eq_paid_add_gap (recognised paid : ℝ) :
    recognised = paid + unpaidGap recognised paid := by
  unfold unpaidGap; ring

/-- NEGATIVE: paying more than was recognised leaves a negative gap;
the transition has outrun the recognised state. -/
theorem paid_beyond_recognised_NEGATIVE :
    unpaidGap 80 100 = -20 ∧ unpaidGap 80 100 < 0 := by
  unfold unpaidGap; norm_num

/-- Cited landed leg: payable obligations are monotone in the recognised
set (`EventEconomy.payable_mono`), cited whole. -/
theorem cited_leg {P K : Type*} [DecidableEq K]
    (cs : List (EscPrimitives.Contract P K))
    (h : List (EscPrimitives.Event K)) {R R' : Finset ℕ} (hR : R ⊆ R') :
    EventEconomy.payable cs h R ≤ EventEconomy.payable cs h R' :=
  EventEconomy.payable_mono cs h hR

theorem headline {P K : Type*} [DecidableEq K]
    (cs : List (EscPrimitives.Contract P K))
    (h : List (EscPrimitives.Event K)) {R R' : Finset ℕ} (hR : R ⊆ R')
    (recognised paid : ℝ) :
    recognised = paid + unpaidGap recognised paid ∧
    EventEconomy.payable cs h R ≤ EventEconomy.payable cs h R' :=
  ⟨recognised_eq_paid_add_gap recognised paid, cited_leg cs h hR⟩

theorem witness_concrete :
    unpaidGap 100 70 = 30 ∧ 0 ≤ unpaidGap 100 70 := by
  unfold unpaidGap; norm_num

#print axioms EventStateTransitionConsistency.unpaidGap
#print axioms EventStateTransitionConsistency.gap_nonneg_iff
#print axioms EventStateTransitionConsistency.recognised_eq_paid_add_gap
#print axioms EventStateTransitionConsistency.paid_beyond_recognised_NEGATIVE
#print axioms EventStateTransitionConsistency.cited_leg
#print axioms EventStateTransitionConsistency.headline
#print axioms EventStateTransitionConsistency.witness_concrete

end

end EventStateTransitionConsistency
