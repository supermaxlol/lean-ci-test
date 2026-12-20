/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PublicPrivateStatementSplit1889

/-!
# Commitment scheme abstraction: binding and hiding interfaces
(Stage 1890, Wave II)

Plan objective: define commitment, binding and hiding interfaces.
Binding and hiding are separate properties with separate error
bounds; neither is assumed from the other, and no concrete scheme is
claimed secure. Two toy schemes mark the boundary exactly: the
identity commitment is perfectly binding and not hiding at all; the
constant commitment is perfectly hiding and not binding at all. A
real scheme needs computational assumptions (Stage 1896 registry),
which remain OPEN here.

Composition (exact): Stage 1889 `probEvent`, `probEvent_eq_zero_of_none`,
`canonicalWitness`; Stage 1827 `data_boundary_no_cross_purpose` via
1889. Messages are the private quantities of Stage 1889.

**Status: PARTIAL.** Interfaces and toy boundary results PROVED
in-model; a scheme that is both binding and hiding is
PROVED-CONDITIONAL on registered assumptions at best, and no concrete
instantiation is supplied (OPEN). Counts 0/2/10 unchanged. No repo
edit, push, merge or publish.
-/

namespace InstitutionalAccessControl

/-- A commitment scheme interface: commit to a message with randomness,
later open and verify. No security is built into the interface. -/
structure CommitmentScheme (Msg Rand Com : Type) where
  commit : Msg → Rand → Com
  verifyOpen : Com → Msg → Rand → Bool

/-- Honest openings verify. A correctness leg, not a security leg. -/
def CommitmentCorrect {Msg Rand Com : Type}
    (scheme : CommitmentScheme Msg Rand Com) : Prop :=
  ∀ (m : Msg) (r : Rand),
    scheme.verifyOpen (scheme.commit m r) m r = true

/-- Perfect binding: no commitment opens to two different messages. -/
def PerfectlyBinding {Msg Rand Com : Type}
    (scheme : CommitmentScheme Msg Rand Com) : Prop :=
  ∀ (c : Com) (m₁ m₂ : Msg) (r₁ r₂ : Rand),
    scheme.verifyOpen c m₁ r₁ = true →
    scheme.verifyOpen c m₂ r₂ = true → m₁ = m₂

/-- A binding adversary: from its coins it produces one commitment and
two claimed openings. Success is both openings verifying with
different messages; its probability is counted over explicit coins. -/
structure BindingAdversary (Msg Rand Com Coin : Type) where
  produce : Coin → Com × Msg × Rand × Msg × Rand
  queries : Nat

def bindingSuccess {Msg Rand Com Coin : Type} [DecidableEq Msg]
    (scheme : CommitmentScheme Msg Rand Com)
    (adv : BindingAdversary Msg Rand Com Coin) (coin : Coin) : Bool :=
  let p := adv.produce coin
  scheme.verifyOpen p.1 p.2.1 p.2.2.1 &&
    scheme.verifyOpen p.1 p.2.2.2.1 p.2.2.2.2 &&
    !(p.2.1 == p.2.2.2.1)

/-- Computational binding with explicit error bound: every adversary
within the query bound succeeds with probability at most `eps`,
counted over the stated coin list. The assumption set under which
this could hold for a concrete scheme is Stage 1896's registry. -/
def BindingBound {Msg Rand Com Coin : Type} [DecidableEq Msg]
    (scheme : CommitmentScheme Msg Rand Com) (coins : List Coin)
    (queryBound : Nat) (eps : Rat) : Prop :=
  ∀ adv : BindingAdversary Msg Rand Com Coin,
    adv.queries ≤ queryBound →
    probEvent coins (bindingSuccess scheme adv) ≤ eps

/-- Hiding with explicit error bound: no distinguisher's acceptance
probability over the randomness list moves by more than `eps` between
commitments to two messages. -/
def HidingBound {Msg Rand Com : Type}
    (scheme : CommitmentScheme Msg Rand Com) (rands : List Rand)
    (eps : Rat) : Prop :=
  ∀ (m₀ m₁ : Msg) (distinguisher : Com → Bool),
    |probEvent rands (fun r => distinguisher (scheme.commit m₀ r)) -
      probEvent rands (fun r => distinguisher (scheme.commit m₁ r))| ≤ eps

/-- Toy scheme 1: identity commitment. Perfectly binding, leaks the
message completely. -/
def identityCommitment : CommitmentScheme Nat Nat Nat where
  commit m _ := m
  verifyOpen c m _ := c == m

/-- Toy scheme 2: constant commitment. Perfectly hiding, binds to
nothing. -/
def constantCommitment : CommitmentScheme Nat Nat Nat where
  commit _ _ := 0
  verifyOpen c _ _ := c == 0

/-- Headline (PARTIAL as a stage, proved in-model): the two interfaces
are independent. The identity scheme is correct and perfectly binding
(hence binding error 0 against every adversary, any query bound); the
constant scheme is correct and perfectly hiding (error 0). Neither
toy has the other property (NEGATIVE below), so binding and hiding
must be established separately under explicit assumptions. -/
theorem commitmentSchemeAbstraction1890_PARTIAL :
    CommitmentCorrect identityCommitment ∧
    PerfectlyBinding identityCommitment ∧
    BindingBound identityCommitment [0, 1] 1000000 0 ∧
    CommitmentCorrect constantCommitment ∧
    HidingBound constantCommitment [0, 1] 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m r
    simp [identityCommitment]
  · intro c m₁ m₂ r₁ r₂ h₁ h₂
    simp [identityCommitment] at h₁ h₂
    omega
  · intro adv _
    rw [probEvent_eq_zero_of_none]
    intro coin _
    unfold bindingSuccess identityCommitment
    by_cases h : (adv.produce coin).2.1 = (adv.produce coin).2.2.2.1
    · simp [h]
    · by_cases h₁ : (adv.produce coin).1 = (adv.produce coin).2.1
      · have h₂ : (adv.produce coin).1 ≠ (adv.produce coin).2.2.2.1 := by
          intro hc
          exact h (h₁.symm.trans hc)
        simp [h₁]
      · simp [h, h₁]
  · intro m r
    simp [constantCommitment]
  · intro m₀ m₁ distinguisher
    simp [constantCommitment]

/-- Witness (Test A): committing to the canonical private quantity
twelve under the identity scheme opens only to twelve; under the
constant scheme the commitment to twelve equals the commitment to
twenty, which is exactly its hiding leg and its binding failure. -/
theorem witness_1890 :
    identityCommitment.commit canonicalWitness.quantity 7 = 12 ∧
    identityCommitment.verifyOpen 12 12 7 = true ∧
    identityCommitment.verifyOpen 12 20 7 = false ∧
    constantCommitment.commit canonicalWitness.quantity 7 =
      constantCommitment.commit 20 99 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- NEGATIVE (Test B, dropped hypothesis: each security leg in turn).
Identity hiding fails with advantage one (distinguisher: equals
twelve); constant binding fails with success probability one
(adversary opens the constant commitment to twelve and to twenty).
Dropping either interface leg allows a scheme with the other leg
perfect and this leg wholly absent. -/
theorem binding_hiding_drop_NEGATIVE :
    ¬ HidingBound identityCommitment [0] (1 / 2) ∧
    ¬ BindingBound constantCommitment [0] 1 (1 / 2) := by
  constructor
  · intro h
    have := h 12 20 (fun c => c == 12)
    simp [identityCommitment, probEvent] at this
    norm_num at this
  · intro h
    have := h ⟨fun _ => (0, 12, 0, 20, 0), 0⟩ (by decide)
    simp [constantCommitment, bindingSuccess, probEvent] at this
    norm_num at this

/-- Hollow audit (Test D): perfect binding plus honest-opening
correctness forces distinct messages to distinct commitments at fixed
randomness -- the binding interface has operative content and is not
a renamed field. -/
theorem binding_not_hollow {Msg Rand Com : Type}
    (scheme : CommitmentScheme Msg Rand Com)
    (hcorrect : CommitmentCorrect scheme)
    (hbinding : PerfectlyBinding scheme)
    (m₁ m₂ : Msg) (r : Rand) (hne : m₁ ≠ m₂) :
    scheme.commit m₁ r ≠ scheme.commit m₂ r := by
  intro heq
  apply hne
  apply hbinding (scheme.commit m₁ r) m₁ m₂ r r (hcorrect m₁ r)
  rw [heq]
  exact hcorrect m₂ r

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.commitmentSchemeAbstraction1890_PARTIAL
#print axioms InstitutionalAccessControl.witness_1890
#print axioms InstitutionalAccessControl.binding_hiding_drop_NEGATIVE
#print axioms InstitutionalAccessControl.binding_not_hollow
