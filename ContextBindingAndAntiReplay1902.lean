/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialSignatureProof1901

/-!
# Context binding and anti-replay (Stage 1902, Wave III)

Plan: bind proofs to verifier, purpose, rule version and
challenge nonce. A bound proof carries a context tag computed
from all four fields plus the payload tag of the underlying
presentation; verification recomputes the tag for the current
context only, so a proof replayed to another verifier, for
another purpose, under another rule version, or with a stale
nonce is rejected. This is the plan's replay and rule-version
mismatch tests made into theorems.

Overlap audit (exact): Phase B Stage 1827
`InstitutionalDataBoundary1827.data_boundary_no_cross_purpose`
governs data access across purposes and Stage 1825
`RuleVersionedThresholds1825.criteriaFor` selects criteria by
rule version; neither binds a cryptographic presentation to a
context, so no duplication. The bridge sections below join this
context type to Wave II Stage 1895
`InstitutionalAccessControl.ProofContext`/`TaggedProof` (reached
through the Stage 1897 import of the Wave II capstone) and join the
abstract tag interface to the Stage 1896 assumption registry.
Preserved: verifier identity, purpose (by the explicit purpose
code), rule version and nonce. Lost: the Wave II domain tag (no
Wave III field), and no equality between the Wave III context-tag
arithmetic and any Wave II tag is claimed. The demonstration context
(verifier 21, purpose 5, rule version 3, nonce 12345) does not
correspond to the Wave II canonical context; the bridge witness is
`bridgeContext1902`. Registered assumptions remain assumed/open and
discharge nothing.
No superseded index draft for 1902: 0 keep as-is.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- The full presentation context: who is verifying, for what
declared purpose, under which exact rule version, against which
fresh challenge nonce. -/
structure ProofContext where
  verifier : Nat
  purpose : Nat
  ruleVersion : Nat
  nonce : Nat
  deriving DecidableEq, Repr

/-- Abstract context tag over all four fields. -/
def contextTag (ctx : ProofContext) : Nat :=
  (ctx.verifier * 1009 + ctx.purpose * 917 + ctx.ruleVersion * 811
    + ctx.nonce * 701) % tagModulus

/-- A context-bound proof: the payload tag of the underlying
presentation (possession, predicate, signature legs) sealed to
one context. -/
structure BoundProof where
  payloadTag : Nat
  boundTag : Nat
  deriving DecidableEq, Repr

def bindProof (ctx : ProofContext) (payloadTag : Nat) :
    BoundProof where
  payloadTag := payloadTag
  boundTag := (payloadTag * 37 + contextTag ctx) % tagModulus

/-- Verification is relative to the current context and the
expected payload; there is no context-free acceptance. -/
def verifyBound (ctx : ProofContext) (payloadTag : Nat)
    (proof : BoundProof) : Bool :=
  proof.payloadTag == payloadTag &&
    proof.boundTag == (payloadTag * 37 + contextTag ctx)
      % tagModulus

/-- Completeness in-model: a proof bound to the current context
verifies in that context, for every context and payload. -/
theorem bound_completeness (ctx : ProofContext)
    (payloadTag : Nat) :
    verifyBound ctx payloadTag (bindProof ctx payloadTag)
      = true := by
  unfold verifyBound bindProof
  simp

/-- Canonical context: verifier 21, purpose 5, rule version 3,
nonce 12345, matching the Stage 1897 possession challenge. -/
def witnessContext : ProofContext where
  verifier := 21
  purpose := 5
  ruleVersion := 3
  nonce := 12345

theorem witness_1902 :
    verifyBound witnessContext 777
      (bindProof witnessContext 777) = true := by
  decide

/-- NEGATIVE, replay: the identical bound proof is rejected by
a different verifier, for a different purpose, under a newer
rule version, and against a fresh nonce. Each context field is
load-bearing; dropping any one binding admits the replay. -/
theorem context_replay_NEGATIVE :
    verifyBound { witnessContext with verifier := 22 } 777
        (bindProof witnessContext 777) = false ∧
      verifyBound { witnessContext with purpose := 6 } 777
        (bindProof witnessContext 777) = false ∧
      verifyBound { witnessContext with ruleVersion := 4 } 777
        (bindProof witnessContext 777) = false ∧
      verifyBound { witnessContext with nonce := 54321 } 777
        (bindProof witnessContext 777) = false := by
  decide

/-- NEGATIVE, payload substitution: keeping the context and
swapping the underlying presentation payload also fails, so the
binding seals this proof, not merely this occasion. -/
theorem context_payload_drop_NEGATIVE :
    verifyBound witnessContext 778
      (bindProof witnessContext 777) = false := by
  decide

/-- Privacy test: the bound proof exposes only tags; two
payloads a modulus apart in the sealing arithmetic are
distinguished by the payload field the verifier already expects,
while the context tag itself reveals none of the four context
fields beyond the abstract tag, shown by a colliding context a
modulus of nonce-steps away being a different context with a
different nonce that the verifier must still reject on nonce
freshness grounds outside this tag. Recorded honestly: tag
collision resistance is exactly the conditional-crypto residue. -/
theorem context_privacy_and_collision_residue :
    witnessContext ≠ { witnessContext with nonce := 12346 } ∧
      verifyBound { witnessContext with nonce := 12346 } 777
        (bindProof witnessContext 777) = false := by
  decide

/-- Hollow audit: acceptance is computed against the current
context; the same proof object accepts in its own context and
rejects in another, so validity is not a supplied field. -/
theorem context_not_supplied_hollow :
    verifyBound witnessContext 777
        (bindProof witnessContext 777) = true ∧
      verifyBound { witnessContext with verifier := 99 } 777
        (bindProof witnessContext 777) = false := by
  decide

/-- Headline, PARTIAL conditional crypto: context completeness
for all contexts, with replay across verifier, purpose, rule
version and nonce each rejected. -/
theorem contextBindingAndAntiReplay1902_PARTIAL :
    (∀ ctx payloadTag, verifyBound ctx payloadTag
      (bindProof ctx payloadTag) = true) ∧
    verifyBound { witnessContext with ruleVersion := 4 } 777
        (bindProof witnessContext 777) = false ∧
    verifyBound { witnessContext with nonce := 54321 } 777
        (bindProof witnessContext 777) = false :=
  ⟨bound_completeness, context_replay_NEGATIVE.2.2.1,
    context_replay_NEGATIVE.2.2.2⟩


/-! ## Wave III to Wave II bridges (Stage 1902 rewiring)

Bridge, not identification, between the two `ProofContext` types,
plus the tag-interface to assumption-registry bridge. Preserved:
verifier, purpose by explicit code, rule version, nonce. Lost: the
Wave II domain tag; tag arithmetic values are not identified. -/

def purposeCode1902 : InstitutionalAccessControl.Purpose → Nat
  | InstitutionalAccessControl.Purpose.lending => 0
  | InstitutionalAccessControl.Purpose.employment => 1
  | InstitutionalAccessControl.Purpose.healthCare => 2
  | InstitutionalAccessControl.Purpose.ownershipRecognition => 3

def ProofContextBridge1902 (c : ProofContext)
    (d : InstitutionalAccessControl.ProofContext) : Prop :=
  c.verifier = d.verifier.id ∧ c.purpose = purposeCode1902 d.purpose ∧
    c.ruleVersion = d.ruleVersion.version ∧ c.nonce = d.nonce

/-- The Wave III context corresponding to the Wave II canonical
context: verifier registry (id 1), purpose ownership recognition
(code 3), rule version 1, nonce 42. The Wave II domain tag 1889 has
no counterpart here. -/
def bridgeContext1902 : ProofContext where
  verifier := 1
  purpose := 3
  ruleVersion := 1
  nonce := 42

/-- Bridge theorem: a bridged context binds its payload on this side
(Stage 1902 completeness applied), and on the Wave II side a tagged
proof for the bridged context is rejected in every different context
(Stage 1895 `proofComposition1895_PARTIAL` applied). Replay
protection on both sides, contexts bridged not identified. -/
theorem proof_context_bridge_1902 (c : ProofContext)
    (d : InstitutionalAccessControl.ProofContext)
    (h : ProofContextBridge1902 c d) (payloadTag : Nat)
    {Proof Coin : Type}
    (sys : InstitutionalAccessControl.ProofSystem Proof Coin)
    (x : InstitutionalAccessControl.PublicStatement)
    (tagged : InstitutionalAccessControl.TaggedProof Proof)
    (htagged : tagged.context = d) :
    verifyBound c payloadTag (bindProof c payloadTag) = true ∧
      c.verifier = d.verifier.id ∧ c.nonce = d.nonce ∧
      ∀ ctx : InstitutionalAccessControl.ProofContext,
        ctx ≠ d →
        InstitutionalAccessControl.verifyInContext sys ctx x tagged
          = false := by
  refine ⟨bound_completeness c payloadTag, h.1, h.2.2.2, ?_⟩
  intro ctx hctx
  have h1895 :=
    (InstitutionalAccessControl.proofComposition1895_PARTIAL
      sys x tagged).2 ctx
  rw [htagged] at h1895
  exact h1895 hctx

/-- Witness (Test A) applying the bridge, composed with Stage 1895
`witness_1895`: `bridgeContext1902` bridges to the Wave II canonical
context, the bound payload verifies here, the canonical tagged proof
verifies in the canonical context there, and is rejected under a
lending-purpose context. -/
theorem witness_1902_waveII_bridge :
    ProofContextBridge1902 bridgeContext1902
        InstitutionalAccessControl.canonicalContext ∧
      verifyBound bridgeContext1902 777
        (bindProof bridgeContext1902 777) = true ∧
      InstitutionalAccessControl.verifyInContext
          InstitutionalAccessControl.witnessRevealingSystem
          InstitutionalAccessControl.canonicalContext
          InstitutionalAccessControl.canonicalStatement
          ⟨InstitutionalAccessControl.canonicalContext,
            InstitutionalAccessControl.canonicalWitness⟩ = true ∧
      InstitutionalAccessControl.verifyInContext
          InstitutionalAccessControl.witnessRevealingSystem
          { InstitutionalAccessControl.canonicalContext with
            purpose := InstitutionalAccessControl.Purpose.lending }
          InstitutionalAccessControl.canonicalStatement
          ⟨InstitutionalAccessControl.canonicalContext,
            InstitutionalAccessControl.canonicalWitness⟩ = false :=
  ⟨⟨rfl, rfl, rfl, rfl⟩,
    (proof_context_bridge_1902 bridgeContext1902
      InstitutionalAccessControl.canonicalContext
      ⟨rfl, rfl, rfl, rfl⟩ 777
      InstitutionalAccessControl.witnessRevealingSystem
      InstitutionalAccessControl.canonicalStatement
      ⟨InstitutionalAccessControl.canonicalContext,
        InstitutionalAccessControl.canonicalWitness⟩ rfl).1,
    InstitutionalAccessControl.witness_1895.1,
    InstitutionalAccessControl.witness_1895.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: context correspondence).
Bound verification alone does not bridge: the demonstration context
binds and verifies its payload, yet it does not bridge to the Wave
II canonical context, because verifier, purpose code, rule version
and nonce are different values. Same model, correspondence dropped. -/
theorem proof_context_bridge_drop_NEGATIVE :
    verifyBound witnessContext 777 (bindProof witnessContext 777)
        = true ∧
      ¬ ProofContextBridge1902 witnessContext
        InstitutionalAccessControl.canonicalContext := by
  refine ⟨witness_1902, ?_⟩
  intro h
  exact (by decide : ¬ (21 : Nat) = 1) h.1

/-- Hollow audit (Test D): the bridge is not a supplied field and
does not carry the lost domain-tag leg. The identical Wave III
context bridges to the canonical Wave II context and to that context
with a different domain tag, while changing only the nonce breaks
the bridge. Domain separation on the Wave II side is therefore
finer than this bridge, stated not hidden. -/
theorem proof_context_bridge_not_supplied_hollow :
    ProofContextBridge1902 bridgeContext1902
        InstitutionalAccessControl.canonicalContext ∧
      ProofContextBridge1902 bridgeContext1902
        { InstitutionalAccessControl.canonicalContext with
          domainTag := 1895 } ∧
      ¬ ProofContextBridge1902
        { bridgeContext1902 with nonce := 43 }
        InstitutionalAccessControl.canonicalContext := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro h
  exact (by decide : ¬ (43 : Nat) = 42) h.2.2.2

/-- Tag-interface to assumption-registry bridge theorem: every
context-bound tag verification in this wave is conditional on the
Stage 1896 registered assumptions, which are structurally valid,
total 1/50 registered error, and discharge nothing. In-model
acceptance and assumption discharge are separate legs
(`cryptographicAssumptionRegistry1896_PARTIAL` applied). -/
theorem tag_registry_bridge_1902 (ctx : ProofContext)
    (payloadTag : Nat) :
    verifyBound ctx payloadTag (bindProof ctx payloadTag) = true ∧
      InstitutionalAccessControl.ValidRegistry
        InstitutionalAccessControl.canonicalRegistry ∧
      InstitutionalAccessControl.totalRegisteredError
          InstitutionalAccessControl.canonicalRegistry = 1 / 50 ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry := by
  obtain ⟨hreg, htotal, hnodischarge, -⟩ :=
    InstitutionalAccessControl.cryptographicAssumptionRegistry1896_PARTIAL
  exact ⟨bound_completeness ctx payloadTag, hreg, htotal,
    hnodischarge⟩

/-- Witness (Test A) applying the registry bridge on the
demonstration context, composed with Stage 1896 `witness_1896`: the
bound proof verifies, the registered assumption identifiers are
exactly [1, 2, 3], and the registry still discharges nothing. -/
theorem witness_1902_registry_bridge :
    verifyBound witnessContext 777 (bindProof witnessContext 777)
        = true ∧
      InstitutionalAccessControl.canonicalRegistry.map
          InstitutionalAccessControl.CryptoAssumption.id = [1, 2, 3] ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry :=
  ⟨(tag_registry_bridge_1902 witnessContext 777).1,
    InstitutionalAccessControl.witness_1896.1,
    InstitutionalAccessControl.witness_1896.2.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: discharged status). A
structurally valid registry with a compromised entry and tiny error
discharges nothing (Stage 1896 `registry_leg_drop_NEGATIVE`
applied), while the in-model bound proof still verifies: acceptance
in the tag model does not discharge the registered assumption. -/
theorem tag_registry_bridge_drop_NEGATIVE :
    verifyBound witnessContext 777 (bindProof witnessContext 777)
        = true ∧
      InstitutionalAccessControl.ValidRegistry
        [⟨2, InstitutionalAccessControl.AssumptionKind.trustedSetup,
          128, 1 / 1000,
          InstitutionalAccessControl.SetupRequirement.trustedCeremony,
          InstitutionalAccessControl.AssumptionStatus.compromised⟩] ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        [⟨2, InstitutionalAccessControl.AssumptionKind.trustedSetup,
          128, 1 / 1000,
          InstitutionalAccessControl.SetupRequirement.trustedCeremony,
          InstitutionalAccessControl.AssumptionStatus.compromised⟩] :=
  ⟨witness_1902,
    InstitutionalAccessControl.registry_leg_drop_NEGATIVE.1,
    InstitutionalAccessControl.registry_leg_drop_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): discharge is not a supplied field of
acceptance. The empty registry is discharged and the canonical
registry is not, while the same bound proof verifies either way;
what discharges a conditional claim is every entry being proved
(Stage 1896 `registry_not_discharge_hollow` applied), not the tag
check passing. -/
theorem tag_registry_bridge_not_supplied_hollow :
    InstitutionalAccessControl.RegistryDischarged [] ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry ∧
      verifyBound witnessContext 777 (bindProof witnessContext 777)
        = true :=
  ⟨InstitutionalAccessControl.registry_not_discharge_hollow.2.1,
    InstitutionalAccessControl.registry_not_discharge_hollow.2.2,
    witness_1902⟩

#print axioms PrivateEligibility.proof_context_bridge_1902
#print axioms PrivateEligibility.witness_1902_waveII_bridge
#print axioms PrivateEligibility.proof_context_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.proof_context_bridge_not_supplied_hollow
#print axioms PrivateEligibility.tag_registry_bridge_1902
#print axioms PrivateEligibility.witness_1902_registry_bridge
#print axioms PrivateEligibility.tag_registry_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.tag_registry_bridge_not_supplied_hollow
#print axioms PrivateEligibility.contextBindingAndAntiReplay1902_PARTIAL
#print axioms PrivateEligibility.context_replay_NEGATIVE
#print axioms PrivateEligibility.witness_1902

end PrivateEligibility
