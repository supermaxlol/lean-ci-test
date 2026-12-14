/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceInterface
import EvidenceMechanism

/-!
# The information and evidence economy (Stage 1050)

The world is in a true state or a false one. A test reports on it with a false-positive rate
`α` and a false-negative rate `β`. The prior probability of the true state is `p`.

* `accuracy`: the test is right with probability `p (1 - β) + (1 - p) (1 - α)`.
* `accuracy_mono_alpha`, `accuracy_mono_beta`: lowering either error rate never lowers accuracy.
* `perfect_test`: with no errors the test is always right.
* `uninformative` (NEGATIVE): when `α + β = 1`, a positive report is as likely in either state,
  so the report carries no information about the state.

Built on earlier stages: Stage 532's `reads_only_reports` (`reads_only_reports_532`): decisions
depend on reports, not on the world. Stage 821's `evidence_equilibrium`
(`evidence_equilibrium_821`): an equilibrium with endogenous test design and verification.

**Not claimed here.** That reporters are truthful. Every result follows from the stated error
rates.
-/

namespace EvidenceEconomy

/-- Probability that the test is right. -/
def accuracy (p α β : ℝ) : ℝ := p * (1 - β) + (1 - p) * (1 - α)

theorem accuracy_mono_alpha {p α α' β : ℝ} (hp : p ≤ 1) (h : α' ≤ α) :
    accuracy p α β ≤ accuracy p α' β := by
  unfold accuracy; nlinarith

theorem accuracy_mono_beta {p α β β' : ℝ} (hp : 0 ≤ p) (h : β' ≤ β) :
    accuracy p α β ≤ accuracy p α β' := by
  unfold accuracy; nlinarith

theorem perfect_test (p : ℝ) : accuracy p 0 0 = 1 := by unfold accuracy; ring

/-- **A test with `α + β = 1` is uninformative (NEGATIVE).** The chance of a positive report is
`1 - β` in the true state and `α` in the false state, and these are equal. -/
theorem uninformative {α β : ℝ} (h : α + β = 1) : 1 - β = α := by linarith

/-- Stage 532: decisions read reports, not the world. -/
alias reads_only_reports_532 := EvidenceInterface.reads_only_reports
/-- Stage 821: equilibrium with endogenous evidence. -/
alias evidence_equilibrium_821 := EvidenceMechanism.evidence_equilibrium

end EvidenceEconomy

#print axioms EvidenceEconomy.accuracy_mono_alpha
#print axioms EvidenceEconomy.accuracy_mono_beta
#print axioms EvidenceEconomy.perfect_test
#print axioms EvidenceEconomy.uninformative
#print axioms EvidenceEconomy.reads_only_reports_532
#print axioms EvidenceEconomy.evidence_equilibrium_821
