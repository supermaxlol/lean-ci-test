/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import QuorumConsistency
import EvidenceGate
import OwnershipAMMAndConsensus

/-!
# Multiple attesters and correlated errors (Stage 1055)

A finite probability space `Ω` with weights `μ ω ≥ 0` summing to one. `P A = ∑ ω ∈ A, μ ω`.

* `independent_all_wrong`: if `n` attesters err independently, each with probability `e`, all
  are wrong with probability `e^n`, which goes to zero for `e < 1` (`all_wrong_vanishes`).
* `common_error_floor` (NEGATIVE): if a common shock makes every attester wrong, a quorum is wrong
  with at least the probability of that shock, however many attesters there are. Adding attesters
  does not remove a shared error.

Built on earlier stages: Stage 539's `no_contradiction` (`quorum_consistent_539`): a strict
quorum never accepts contradictory events. Stage 428's `quorum_truth` (`quorum_truth_428`).
Stage 866's `aumann_agreement` (`aumann_866`): attesters with a common prior and common
knowledge of their posteriors cannot agree to disagree.

**Not claimed here.** A model of how errors are correlated. Only the two extremes are treated.
-/

namespace CorrelatedAttesters

open Finset BigOperators

theorem independent_all_wrong (e : ℝ) (n : ℕ) : ∏ _i ∈ Finset.range n, e = e ^ n := by simp

theorem all_wrong_vanishes {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    Filter.Tendsto (fun n : ℕ => e ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

theorem common_error_floor {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    {shock wrong : Finset Ω} (h : shock ⊆ wrong) : ∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hμ ω

/-- Stage 539: a strict quorum never accepts contradictory events. -/
alias quorum_consistent_539 := QuorumConsistency.no_contradiction
/-- Stage 428: an honest quorum certifies only true events. -/
alias quorum_truth_428 := EvidenceGate.quorum_truth
/-- Stage 866: no agreeing to disagree. -/
alias aumann_866 := OwnershipAMMAndConsensus.AumannCore.aumann_agreement

end CorrelatedAttesters

#print axioms CorrelatedAttesters.independent_all_wrong
#print axioms CorrelatedAttesters.all_wrong_vanishes
#print axioms CorrelatedAttesters.common_error_floor
#print axioms CorrelatedAttesters.quorum_consistent_539
#print axioms CorrelatedAttesters.quorum_truth_428
#print axioms CorrelatedAttesters.aumann_866
