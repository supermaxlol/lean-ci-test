/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AppealOutcome1840

/-!
# Appeal timeliness: bounded review periods (Stage 1841)

Plan objective (Phase D): define bounded review periods and procedural
timeliness. Two bounds, not one: a filing window (the appeal must be
filed by the deadline the challenged trace issued, Stage 1818 route)
and a bounded review period (the reviewer must decide within a stated
period after filing). The superseded window/finality draft had the
filing window only; the review-duration bound the remap found missing
is added here. Finality after the deadline is represented as
untimeliness of late filing, not identified with Stage 1068
disputed-fund finality.

Headline: the canonical appeal, filed at 12 against a route deadline
of 40 and decided on review at 20, is timely on both bounds; the
route deadline every `evaluate` decision issues is exactly thirty
periods after the decision.

Composition (exact): Stage 1837 `canonicalAppeal` /
`canonicalAppeal_wellFormed`, Stage 1818 `evaluate` appeal route,
Stage 1840 outcome availability is unaffected by timeliness legs.

**Status: PARTIAL.** Timeliness predicates and bounds proved in-model;
the bound values are stipulated model parameters, and consequences of
reviewer delay beyond untimeliness are not modelled. Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- Timely filing: filed no earlier than the decision and no later
than the deadline in the appeal route the challenged trace issued. -/
def TimelyFiling (a : Appeal) : Prop :=
  a.challenged.decidedAt ≤ a.filedAt ∧
    ∃ route : AppealRoute,
      a.challenged.appealRoute = some route ∧ a.filedAt ≤ route.deadline

/-- Bounded review: the review decision is reached no earlier than
filing and within `bound` periods after filing. -/
def BoundedReview (a : Appeal) (reviewDecidedAt bound : Time) : Prop :=
  a.filedAt ≤ reviewDecidedAt ∧ reviewDecidedAt ≤ a.filedAt + bound

/-- Procedural timeliness of an appeal: timely filing and bounded
review, both. -/
def TimelyAppeal (a : Appeal) (reviewDecidedAt bound : Time) : Prop :=
  TimelyFiling a ∧ BoundedReview a reviewDecidedAt bound

/-- Every decision `evaluate` produces issues an appeal route with
deadline exactly thirty periods after the decision: the filing window
is a property of the gate, not of the claimant's diligence. -/
theorem evaluate_route_deadline (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) :
    ∃ route : AppealRoute,
      (evaluate spec c ev facilities t).appealRoute = some route ∧
        route.deadline = t + 30 ∧ route.reviewer = verifierInst :=
  ⟨⟨⟨1⟩, verifierInst, t + 30⟩, rfl, rfl, rfl⟩

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
appeal is timely -- filed at 12 within the window to 40, review
decided at 20 within a thirty-period review bound. -/
theorem canonicalAppeal_timely :
    TimelyAppeal canonicalAppeal 20 30 := by
  refine ⟨⟨by decide, ⟨⟨1⟩, verifierInst, 40⟩, rfl, by decide⟩,
    by decide, by decide⟩

/-- Timeliness is monotone in the review bound: a review timely under
a tighter bound is timely under any looser bound. Bounds constrain;
they do not create timeliness from nothing. -/
theorem timely_mono_bound (a : Appeal) (reviewDecidedAt bound bound' : Time)
    (h : TimelyAppeal a reviewDecidedAt bound) (hle : bound ≤ bound') :
    TimelyAppeal a reviewDecidedAt bound' :=
  ⟨h.1, h.2.1, Nat.le_trans h.2.2 (Nat.add_le_add_left hle a.filedAt)⟩

/-- Witness: canonical appeal well-formed, independently reviewed
(Stage 1839) and timely, with reversal available (Stage 1840). -/
theorem witness_1841 :
    AppealWellFormed recognitionGateSpec canonicalAppeal ∧
      TimelyAppeal canonicalAppeal 20 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved :=
  ⟨canonicalAppeal_wellFormed, canonicalAppeal_timely,
    reversal_changes_incorrect_denial.2.1⟩

/-- NEGATIVE (dropped hypothesis: filing window). The same appeal
filed at 41, one period after the route deadline of 40, is not
timely filed, however meritorious its factual ground. -/
theorem late_filing_NEGATIVE :
    ¬ TimelyFiling { canonicalAppeal with filedAt := 41 } ∧
      FactualAppeal { canonicalAppeal with filedAt := 41 } := by
  refine ⟨?_, by simp [FactualAppeal, canonicalAppeal]⟩
  intro h
  obtain ⟨-, route, hroute, hle⟩ := h
  have hdeadline : route.deadline = 40 := by
    have : route = ⟨⟨1⟩, verifierInst, 40⟩ := by
      injection hroute with hroute'
      exact hroute'.symm
    rw [this]
  have hle' : (41 : Time) ≤ route.deadline := hle
  rw [hdeadline] at hle'
  exact absurd hle' (by decide)

/-- NEGATIVE (dropped hypothesis: bounded review period). Timely
filing with review decided a thousand periods later violates a
thirty-period review bound: a right to appeal answered after
unbounded delay is not the bounded procedure the plan requires. -/
theorem unbounded_review_NEGATIVE :
    TimelyFiling canonicalAppeal ∧
      ¬ BoundedReview canonicalAppeal 1012 30 ∧
      ¬ TimelyAppeal canonicalAppeal 1012 30 := by
  refine ⟨canonicalAppeal_timely.1, ?_, ?_⟩
  · intro h
    exact absurd h.2 (by decide)
  · intro h
    exact absurd h.2.2 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.evaluate_route_deadline
#print axioms InstitutionalAccessControl.canonicalAppeal_timely
#print axioms InstitutionalAccessControl.timely_mono_bound
#print axioms InstitutionalAccessControl.witness_1841
#print axioms InstitutionalAccessControl.late_filing_NEGATIVE
#print axioms InstitutionalAccessControl.unbounded_review_NEGATIVE
