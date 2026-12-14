/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceMechanism
import GeneralEvidence

/-!
# Evidence, verification and financing in one equilibrium (Stage 1059)

A funder finances a claim of size `m` against a pool. False claims gain `G`; checks find them
with probability `a` and impose `F`; each check costs `c` per claim financed.

* `financed_honest`: when `G ≤ a F`, the net gain of a false claim, `G - a F`, is not positive.
* `financing_feasible`: the outlay for `n` claims, `n m` in payments plus `n a c` in checks, is
  within the funds when `n (m + a c)` is.

These two are accounting steps; the substance of this stage is in the earlier equilibria it
joins.

Built on earlier stages: Stage 821's `evidence_equilibrium` (`evidence_821`) and Stage 824's
`general_equilibrium` (`general_824`): equilibria with endogenous tests and verification. Stage
855's collusion-proof equilibrium is joined in Stage 1054 (`collusion_proof_855` there); its
module cannot be imported beside Stage 824's, because both define the same lower-level names.

**Status.** PARTIAL for the block goal. The pieces above are proved; one equilibrium in which
evidence quality, audit rates and the financing of the productive economy of Stage 1024 are all
determined together is not.

**Not claimed here.** That witnesses are truthful. Results follow from the evidence system's
assumptions.
-/

namespace EvidenceFinancing

theorem financed_honest {G F a : ℝ} (h : G ≤ a * F) : G - a * F ≤ 0 := by linarith

theorem financing_feasible {n m a c funds : ℝ} (h : n * (m + a * c) ≤ funds) :
    n * m + n * (a * c) ≤ funds := by linarith

/-- Stage 821: the evidence equilibrium. -/
alias evidence_821 := EvidenceMechanism.evidence_equilibrium
/-- Stage 824: the general evidence equilibrium. -/
alias general_824 := GeneralEvidence.general_equilibrium

end EvidenceFinancing

#print axioms EvidenceFinancing.financed_honest
#print axioms EvidenceFinancing.financing_feasible
#print axioms EvidenceFinancing.evidence_821
#print axioms EvidenceFinancing.general_824
