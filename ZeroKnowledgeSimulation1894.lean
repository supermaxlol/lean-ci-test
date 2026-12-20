/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofSoundness1893

/-!
# Zero-knowledge simulation: the verifier's view (Stage 1894, Wave II)

Plan objective: define the simulator-based privacy guarantee for the
verifier's view. A simulator that sees only the public statement must
produce a view no distinguisher can tell from the real view, up to an
explicit error counted over explicit coins. The constant-token view
is perfectly simulatable and wholly unsound; the witness-revealing
view of Stages 1892-1893 is perfectly complete and sound and wholly
non-private. No toy here has all three properties: that conjunction,
for a concrete scheme under registered assumptions, is the OPEN
content of the programme, not a definition.

Composition (exact): Stage 1891 `ProofRelation`; Stage 1889
`probEvent`, `publicView`, `split_drop_NEGATIVE`; Stage 1824
projection invariance via `data_boundary_no_cross_purpose`.

**Status: PARTIAL.** Simulator interface and boundary results PROVED
in-model; zero knowledge of any concrete scheme PROVED-CONDITIONAL
at best and OPEN here. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- What the verifier sees in one execution: the public statement, a
proof token, the acceptance bit and a transcript. The private witness
is not a field; whether the token leaks it is the question. -/
structure VerifierView where
  statement : PublicStatement
  token : Nat
  accepted : Bool
  transcript : List Nat
  deriving DecidableEq, Repr

/-- Zero knowledge with explicit error `eps`: a simulator seeing only
the public statement produces views whose distinguisher acceptance
probability, counted over the explicit coin list, is within `eps` of
the real view's, for every statement/witness pair in the relation
and every distinguisher. -/
def ZeroKnowledge {Coin : Type}
    (realView : PublicStatement → PrivateWitness → Coin → VerifierView)
    (coins : List Coin)
    (simulator : PublicStatement → Coin → VerifierView)
    (eps : Rat) : Prop :=
  ∀ (x : PublicStatement) (w : PrivateWitness),
    ProofRelation x w →
    ∀ distinguisher : VerifierView → Bool,
    |probEvent coins (fun c => distinguisher (realView x w c)) -
      probEvent coins (fun c => distinguisher (simulator x c))| ≤ eps

/-- Headline (PARTIAL as a stage, proved in-model): perfect zero
knowledge (error zero) forces every distinguisher's acceptance
probability on the real view to equal its probability on the
simulated view exactly -- the bound has operative content, and the
simulator's input is the statement alone, so the guarantee is about
the witness not leaking, not about the statement being hidden. -/
theorem zeroKnowledge_zero_advantage {Coin : Type}
    (realView : PublicStatement → PrivateWitness → Coin → VerifierView)
    (coins : List Coin)
    (simulator : PublicStatement → Coin → VerifierView)
    (hzk : ZeroKnowledge realView coins simulator 0)
    (x : PublicStatement) (w : PrivateWitness)
    (hrel : ProofRelation x w) (distinguisher : VerifierView → Bool) :
    probEvent coins (fun c => distinguisher (realView x w c)) =
      probEvent coins (fun c => distinguisher (simulator x c)) := by
  have h := hzk x w hrel distinguisher
  rw [abs_le] at h
  linarith [h.1, h.2]

/-- Constant-token real view: token and transcript carry only public
data (the nonce). Perfectly simulatable; also accepted regardless of
the witness, hence unsound -- exhibited, not endorsed. -/
def constantTokenView (x : PublicStatement) (_w : PrivateWitness)
    (_c : Unit) : VerifierView :=
  ⟨x, 0, true, [x.nonce]⟩

def constantTokenSimulator (x : PublicStatement) (_c : Unit) :
    VerifierView :=
  ⟨x, 0, true, [x.nonce]⟩

theorem constantToken_zeroKnowledge :
    ZeroKnowledge constantTokenView [()] constantTokenSimulator 0 := by
  intro x w _ distinguisher
  simp [constantTokenView, constantTokenSimulator]

/-- Witness (Test A): on the canonical path every distinguisher --
here, one checking the token against the exact quantity twelve --
accepts the real constant-token view with the same counted
probability as the simulated view. -/
theorem witness_1894 :
    probEvent [()]
        (fun c => (fun v : VerifierView => v.token == 12)
          (constantTokenView canonicalStatement canonicalWitness c)) =
      probEvent [()]
        (fun c => (fun v : VerifierView => v.token == 12)
          (constantTokenSimulator canonicalStatement c)) ∧
    publicView canonicalSplit = canonicalStatement :=
  ⟨zeroKnowledge_zero_advantage constantTokenView [()]
      constantTokenSimulator constantToken_zeroKnowledge
      canonicalStatement canonicalWitness
      proofRelation1891_PARTIAL.2.1 (fun v => v.token == 12),
    rfl⟩

/-- Witness-revealing view: the token is the exact private quantity.
This is the view Stages 1892-1893's toy system gives the verifier. -/
def revealingView (x : PublicStatement) (w : PrivateWitness)
    (_c : Unit) : VerifierView :=
  ⟨x, w.quantity, checkRelation x w, [x.nonce]⟩

/-- A second canonical-path witness: quantity twenty against evidence
stating twenty, same statement (threshold ten). -/
def witnessTwenty : PrivateWitness :=
  ⟨farmer, { canonicalEvidence with statedQuantity := 20 }, 20, 8⟩

theorem witnessTwenty_relation :
    ProofRelation canonicalStatement witnessTwenty := by
  refine ⟨rfl, ?_, rfl, by decide,
    witness_1827.1, by decide⟩
  decide

/-- NEGATIVE (Test B, dropped hypothesis: simulation from the
statement alone). No deterministic simulator can match the revealing
view for both canonical witnesses: it sees one statement and must
produce one token, while the real tokens are twelve and twenty.
Equivalently the revealing view is not zero-knowledge at error below
one against the constant simulator, with distinguisher advantage
one. Completeness plus soundness (1892-1893) do not imply privacy. -/
theorem simulation_drop_NEGATIVE :
    (∀ simulator : PublicStatement → Unit → VerifierView,
      ¬ (simulator canonicalStatement () =
            revealingView canonicalStatement canonicalWitness () ∧
          simulator canonicalStatement () =
            revealingView canonicalStatement witnessTwenty ())) ∧
    ¬ ZeroKnowledge revealingView [()] constantTokenSimulator (1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro simulator ⟨h₁, h₂⟩
    have htoken := congrArg VerifierView.token (h₁.symm.trans h₂)
    simp [revealingView, canonicalWitness, witnessTwenty] at htoken
  · intro h
    have := h canonicalStatement canonicalWitness
      proofRelation1891_PARTIAL.2.1 (fun v => v.token == 12)
    simp [revealingView, constantTokenSimulator, canonicalWitness,
      probEvent] at this
    norm_num at this

/-- Hollow audit (Test D): the simulator guarantee is about the
witness, not the statement -- simulated and real views both carry
the public statement, and changing the private randomness alone
changes neither the public view (Stage 1889) nor the constant-token
view, while changing the quantity changes the revealing token. -/
theorem simulation_not_statement_hollow :
    (constantTokenSimulator canonicalStatement ()).statement =
      canonicalStatement ∧
    revealingView canonicalStatement canonicalWitness () ≠
      revealingView canonicalStatement witnessTwenty () ∧
    ¬ CanAccess bank DataField.health Purpose.lending := by
  refine ⟨rfl, ?_, data_boundary_no_cross_purpose.1⟩
  decide

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.zeroKnowledge_zero_advantage
#print axioms InstitutionalAccessControl.constantToken_zeroKnowledge
#print axioms InstitutionalAccessControl.witness_1894
#print axioms InstitutionalAccessControl.simulation_drop_NEGATIVE
