/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DisputeFinality
import RecognitionTransitions
import QuorumConsistency
import EscTransition

/-!
# Safety and consistency of evidence-dependent transitions (Stage 1057)

* `invariant_reach`: in any transition system, a property that holds at the start and is kept
  by every step holds at every reachable state.
* `safety_1068`: in the dispute system of Stage 1068, at every reachable state paid lies inside
  final, final inside recognised, and nothing reversed is final. This is `invariant_reach` for
  that system.

Built on earlier stages: Stage 1063's `reach_nodup` (`no_double_recognition_1063`): no event
is recognised twice. Stage 539's `no_contradiction` (`consistency_539`). Stage 1069's
`esc_transition` (`esc_1069`): every payment traces to admissible, final evidence.

**Not claimed here.** Liveness: that a valid claim is eventually paid.
-/

namespace EvidenceSafety

/-- Reachability in a transition system. -/
inductive Reach {σ : Type*} (init : σ) (step : σ → σ → Prop) : σ → Prop
  | start : Reach init step init
  | next {s t} : Reach init step s → step s t → Reach init step t

theorem invariant_reach {σ : Type*} {init : σ} {step : σ → σ → Prop} {I : σ → Prop}
    (h0 : I init) (hstep : ∀ s t, I s → step s t → I t) {s : σ} (hs : Reach init step s) : I s := by
  induction hs with
  | start => exact h0
  | next _ hst ih => exact hstep _ _ ih hst

/-- Stage 1068: the dispute invariant holds at every reachable state. -/
alias safety_1068 := DisputeFinality.reach_inv
/-- Stage 1063: no event is recognised twice. -/
alias no_double_recognition_1063 := RecognitionTransitions.reach_nodup
/-- Stage 539: no contradictory recognitions. -/
alias consistency_539 := QuorumConsistency.no_contradiction
/-- Stage 1069: the ESC transition theorem. -/
alias esc_1069 := EscTransition.esc_transition

end EvidenceSafety

#print axioms EvidenceSafety.invariant_reach
#print axioms EvidenceSafety.safety_1068
#print axioms EvidenceSafety.no_double_recognition_1063
#print axioms EvidenceSafety.consistency_539
#print axioms EvidenceSafety.esc_1069
