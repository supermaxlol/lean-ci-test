/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ZeroKnowledgeSimulation1894

/-!
# Proof composition and domain separation (Stage 1895, Wave II)

Plan objective: establish safe composition, context binding and
separation of proof purposes. A proof is tagged with its context --
verifier, purpose, rule version, nonce and domain tag -- and
verification in a different context rejects regardless of the proof's
validity in its own context: a proof for ownership recognition does
not replay into lending, under a new rule version, or against a fresh
nonce. Composition of two checks carries the union bound on counted
error probabilities (Stage 1889), so composed error is the sum of
the legs' errors, never silently the maximum or zero.

Composition (exact): Stage 1892 `ProofSystem`,
`witnessRevealingSystem`; Stage 1889 `probEvent_or_le`; Stage 1827
`data_boundary_no_cross_purpose`; Stage 1828 series/parallel outcome
separation via `separation_drop_NEGATIVE`.

**Status: PARTIAL.** Context binding and union bound PROVED
in-model; composition of concrete schemes under concurrent/
adaptive adversaries is OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- The context a proof is bound to: who verifies, for what purpose,
under which rule version, against which challenge nonce, in which
protocol domain. Changing any leg is a different context. -/
structure ProofContext where
  verifier : Institution
  purpose : Purpose
  ruleVersion : RuleVersion
  nonce : Nat
  domainTag : Nat
  deriving DecidableEq, Repr

/-- A proof together with the context it was produced for. -/
structure TaggedProof (Proof : Type) where
  context : ProofContext
  proof : Proof

/-- Context-bound verification: the tag must equal the verifier's
context exactly, and the underlying proof must verify. -/
def verifyInContext {Proof Coin : Type} (sys : ProofSystem Proof Coin)
    (ctx : ProofContext) (x : PublicStatement)
    (tagged : TaggedProof Proof) : Bool :=
  decide (tagged.context = ctx) && sys.verify x tagged.proof

/-- Canonical context: registry, ownership recognition, rule version
one, nonce 42, domain tag 1889. -/
def canonicalContext : ProofContext :=
  ⟨registry, Purpose.ownershipRecognition, ruleV1, 42, 1889⟩

/-- Headline (PARTIAL as a stage, proved in-model): context binding
is exact. In its own context a tagged proof verifies exactly when
the underlying proof does; in any different context -- different
purpose, rule version, nonce, verifier or domain -- it is rejected
whatever the underlying proof's validity. Replay across contexts is
excluded by the tag check, not by hope. -/
theorem proofComposition1895_PARTIAL {Proof Coin : Type}
    (sys : ProofSystem Proof Coin) (x : PublicStatement)
    (tagged : TaggedProof Proof) :
    verifyInContext sys tagged.context x tagged =
        sys.verify x tagged.proof ∧
    ∀ ctx : ProofContext, ctx ≠ tagged.context →
      verifyInContext sys ctx x tagged = false := by
  refine ⟨?_, ?_⟩
  · unfold verifyInContext
    simp
  · intro ctx hne
    unfold verifyInContext
    simp [Ne.symm hne]

/-- Composition error bound: if two acceptance events over one coin
list each have counted probability at most their leg's error, the
composed (either-accepts) event has probability at most the sum.
Composed error accumulates; it is not the better leg's error. -/
theorem composition_error_bound {Coin : Type} (coins : List Coin)
    (a b : Coin → Bool) (eps₁ eps₂ : Rat)
    (ha : probEvent coins a ≤ eps₁) (hb : probEvent coins b ≤ eps₂) :
    probEvent coins (fun c => a c || b c) ≤ eps₁ + eps₂ :=
  le_trans (probEvent_or_le coins a b) (add_le_add ha hb)

/-- Witness (Test A): the canonical tagged proof verifies in the
canonical context and is rejected under a lending-purpose context, a
rule-version-two context and a fresh-nonce context, on the common
path; the bank still has no health access for lending (Stage 1827),
so purpose separation in proofs matches the data boundary. -/
theorem witness_1895 :
    verifyInContext witnessRevealingSystem canonicalContext
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = true ∧
    verifyInContext witnessRevealingSystem
        { canonicalContext with purpose := Purpose.lending }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    verifyInContext witnessRevealingSystem
        { canonicalContext with ruleVersion := ruleV2 }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    verifyInContext witnessRevealingSystem
        { canonicalContext with nonce := 43 }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    ¬ CanAccess bank DataField.health Purpose.lending := by
  refine ⟨?_, ?_, ?_, ?_, data_boundary_no_cross_purpose.1⟩ <;> decide

/-- NEGATIVE (Test B, dropped hypothesis: the context tag). Without
tagging, the same proof object verifies for the canonical statement
no matter which purpose, rule version or nonce the verifier intended:
untagged verification cannot distinguish the contexts that tagged
verification separates above. Domain separation is load-bearing. -/
theorem domain_separation_drop_NEGATIVE :
    witnessRevealingSystem.verify canonicalStatement
        canonicalWitness = true ∧
    canonicalContext ≠
        { canonicalContext with purpose := Purpose.lending } ∧
    verifyInContext witnessRevealingSystem
        { canonicalContext with purpose := Purpose.lending }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    collapseOutcome (seriesOutcome GateOutcome.approved
        GateOutcome.conditional) =
      collapseOutcome (seriesOutcome GateOutcome.approved
        GateOutcome.denied) := by
  refine ⟨by decide, by decide, by decide,
    separation_drop_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): every context leg is operative -- changing
verifier, purpose, rule version, nonce or domain tag alone changes
the context and hence the tagged verification outcome on the
canonical proof. No leg is decoration. -/
theorem context_legs_hollow :
    verifyInContext witnessRevealingSystem
        { canonicalContext with verifier := bank }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    verifyInContext witnessRevealingSystem
        { canonicalContext with domainTag := 1895 }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
    verifyInContext witnessRevealingSystem canonicalContext
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = true := by
  refine ⟨by decide, by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.proofComposition1895_PARTIAL
#print axioms InstitutionalAccessControl.composition_error_bound
#print axioms InstitutionalAccessControl.witness_1895
#print axioms InstitutionalAccessControl.domain_separation_drop_NEGATIVE
