/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RuntimeAndCompilerAssurance1942

/-!
# Post-hoc and online proof semantics (Stage 1943, Wave VIII)

Plan: distinguish delayed proof generation from verification before
reliance. A proof that is generated and verified only after an
institution has already relied on the output does not retroactively
make that reliance verified at the time it occurred; the plan's
contemporary example lists post-hoc proofs among its limitations
for exactly this reason. In-model, a reliance record names when
the proof became available and when reliance occurred; timing is
computed from those two values, and justified reliance requires
both a valid proof and online timing. Proof validity and proof
timing are separate legs: the canonical proof is valid in both
records, justified in only one. Real clock, latency and
proof-generation cost measurement are OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

/-- Proof timing relative to reliance, distinct by construction. -/
inductive ProofTiming where
  | onlineBeforeReliance
  | postHocAfterReliance
  deriving DecidableEq, Repr

/-- When the proof became available versus when reliance occurred,
in model time units. -/
structure RelianceRecord where
  proofAvailableAt : Nat
  reliedAt : Nat
  deriving DecidableEq, Repr

def proofTimingOf (r : RelianceRecord) : ProofTiming :=
  if r.proofAvailableAt ≤ r.reliedAt then
    ProofTiming.onlineBeforeReliance
  else
    ProofTiming.postHocAfterReliance

def timingIsOnline : ProofTiming → Bool
  | ProofTiming.onlineBeforeReliance => true
  | ProofTiming.postHocAfterReliance => false

/-- Justified reliance at the time of reliance: valid proof and
online timing, both legs required. -/
def relianceJustified (r : RelianceRecord) (proofValid : Bool) :
    Bool :=
  proofValid && timingIsOnline (proofTimingOf r)

/-- Canonical online record: proof available at reliance time. -/
def canonicalOnlineReliance : RelianceRecord :=
  { proofAvailableAt := 10, reliedAt := 10 }

/-- Canonical post-hoc record: proof available only after reliance. -/
def canonicalPostHocReliance : RelianceRecord :=
  { proofAvailableAt := 20, reliedAt := 10 }

/-- Headline (PARTIAL as a stage): with the same valid canonical
proof (Stage 1927 verifier), online reliance is justified and
post-hoc reliance is not justified at the time it occurred; the
assurance chain (Stage 1942) remains incomplete in both cases, a
third separate leg. -/
theorem postHocAndOnlineProofSemantics1943_canonical_check_PARTIAL :
    proofTimingOf canonicalOnlineReliance =
      ProofTiming.onlineBeforeReliance ∧
    proofTimingOf canonicalPostHocReliance =
      ProofTiming.postHocAfterReliance ∧
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) = true ∧
    relianceJustified canonicalOnlineReliance true = true ∧
    relianceJustified canonicalPostHocReliance true = false ∧
    assuranceChainComplete canonicalAssuranceChain = false := by
  decide

/-- Witness (Test A): earlier proof availability is online, equal
times are online, later availability is post-hoc. -/
theorem witness_1943 :
    proofTimingOf { proofAvailableAt := 5, reliedAt := 10 } =
      ProofTiming.onlineBeforeReliance ∧
    proofTimingOf canonicalOnlineReliance =
      ProofTiming.onlineBeforeReliance ∧
    proofTimingOf canonicalPostHocReliance =
      ProofTiming.postHocAfterReliance := by
  decide

/-- NEGATIVE (Test B, timing leg dropped): a valid proof alone does
not justify reliance -- the post-hoc record with a valid proof is
the counterexample, and no general implication from proof validity
to justified reliance holds. Delayed proof generation is not
verification before reliance. -/
theorem posthoc_not_online_NEGATIVE :
    relianceJustified canonicalPostHocReliance true = false ∧
    ¬ (∀ (r : RelianceRecord), relianceJustified r true = true) ∧
    relianceJustified canonicalOnlineReliance false = false := by
  refine ⟨by decide, ?_, by decide⟩
  intro h
  have := h canonicalPostHocReliance
  exact absurd this (by decide)

/-- Hollow audit (Test D): flipping availability time flips timing
and justified reliance; timing is computed, not supplied. -/
theorem timing_not_supplied_hollow :
    proofTimingOf canonicalOnlineReliance ≠
      proofTimingOf canonicalPostHocReliance ∧
    relianceJustified canonicalOnlineReliance true ≠
      relianceJustified canonicalPostHocReliance true := by
  decide

#print axioms VerifiableAI.postHocAndOnlineProofSemantics1943_canonical_check_PARTIAL
#print axioms VerifiableAI.posthoc_not_online_NEGATIVE
#print axioms VerifiableAI.witness_1943

end VerifiableAI
