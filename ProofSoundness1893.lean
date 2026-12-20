/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofCompleteness1892

/-!
# Proof soundness with explicit adversary, assumptions and error
(Stage 1893, Wave II)

Plan objective: an adversary cannot make an invalid statement
accepted beyond the specified soundness error. The statement of
soundness here names all three legs the plan requires: the adversary
model (a producing strategy with a query bound), the cryptographic
assumptions (an explicit list of assumption identifiers plus the
predicate saying they hold; Stage 1896 registers them), and the
probability space (the system's explicit coin list, counted by
Stage 1889 `probEvent`). There is no theorem of the form "the proof
is secure": soundness is one bound, conditional on its assumptions.

Composition (exact): Stage 1892 `ProofSystem`,
`witnessRevealingSystem`; Stage 1891 `ValidStatement`,
`checkRelation_iff`; Stage 1889 `probEvent_eq_zero_of_none`.

**Status: PARTIAL.** Soundness interface and consequences
PROVED-CONDITIONAL on the named assumptions; soundness of any
concrete scheme, and knowledge soundness (extraction), are OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- A soundness adversary: a strategy producing a proof for a
statement from its coins, with an explicit query count. The bound on
queries is part of the adversary model, not an afterthought. -/
structure SoundnessAdversary (Proof Coin : Type) where
  produce : PublicStatement → Coin → Proof
  queries : Nat

/-- The assumption leg: a list of assumption identifiers (registered
in Stage 1896) and the explicit predicate asserting each holds.
Soundness is conditional on this leg; dropping it is the NEGATIVE. -/
def AssumptionsHold (assumptions : List Nat) (holds : Nat → Prop) :
    Prop :=
  ∀ i ∈ assumptions, holds i

/-- Soundness with explicit error `eps`: under the named assumptions,
every adversary within the query bound makes an invalid statement
accepted with counted probability at most `eps`. -/
def Soundness {Proof Coin : Type} (sys : ProofSystem Proof Coin)
    (queryBound : Nat) (assumptions : List Nat) (holds : Nat → Prop)
    (eps : Rat) : Prop :=
  AssumptionsHold assumptions holds →
  ∀ (adv : SoundnessAdversary Proof Coin),
    adv.queries ≤ queryBound →
    ∀ x : PublicStatement, ¬ ValidStatement x →
    probEvent sys.coins (fun c => sys.verify x (adv.produce x c)) ≤ eps

/-- Headline (PARTIAL as a stage, PROVED-CONDITIONAL): soundness with
error below one, under its assumptions, has operative content --
against every admissible adversary and every invalid statement there
is an explicit coin on which the verifier rejects; equivalently,
acceptance probability above `eps` forces the statement valid. -/
theorem soundness_exists_rejecting {Proof Coin : Type}
    (sys : ProofSystem Proof Coin) (queryBound : Nat)
    (assumptions : List Nat) (holds : Nat → Prop) (eps : Rat)
    (hsound : Soundness sys queryBound assumptions holds eps)
    (hassump : AssumptionsHold assumptions holds) (heps : eps < 1)
    (adv : SoundnessAdversary Proof Coin)
    (hadv : adv.queries ≤ queryBound)
    (x : PublicStatement) (hinvalid : ¬ ValidStatement x) :
    ∃ c ∈ sys.coins, sys.verify x (adv.produce x c) = false := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ c ∈ sys.coins, sys.verify x (adv.produce x c) = true := by
    intro c hc
    cases hv : sys.verify x (adv.produce x c) with
    | true => rfl
    | false => exact absurd hv (hcon c hc)
  have hprob := probEvent_eq_one_of_all sys.coins
    (fun c => sys.verify x (adv.produce x c)) sys.coins_nonempty hall
  have hbound := hsound hassump adv hadv x hinvalid
  rw [hprob] at hbound
  linarith

theorem soundness_acceptance_forces_valid {Proof Coin : Type}
    (sys : ProofSystem Proof Coin) (queryBound : Nat)
    (assumptions : List Nat) (holds : Nat → Prop) (eps : Rat)
    (hsound : Soundness sys queryBound assumptions holds eps)
    (hassump : AssumptionsHold assumptions holds)
    (adv : SoundnessAdversary Proof Coin)
    (hadv : adv.queries ≤ queryBound) (x : PublicStatement)
    (habove : eps < probEvent sys.coins
      (fun c => sys.verify x (adv.produce x c))) :
    ValidStatement x := by
  by_contra hinvalid
  have := hsound hassump adv hadv x hinvalid
  linarith

/-- The witness-revealing toy system is perfectly sound with no
assumptions at all: acceptance exhibits a witness, so an invalid
statement is accepted with probability zero. Its failure is privacy
(Stage 1894), not soundness -- the properties are separate. -/
theorem witnessRevealing_sound :
    Soundness witnessRevealingSystem 1000000 [] (fun _ => True) 0 := by
  intro _ adv _ x hinvalid
  rw [probEvent_eq_zero_of_none]
  intro c _
  cases hv : witnessRevealingSystem.verify x (adv.produce x c) with
  | false => rfl
  | true =>
    exfalso
    apply hinvalid
    exact ⟨adv.produce x c, (checkRelation_iff x _).mp hv⟩

/-- The threshold-thirteen canonical statement is invalid for the
canonical evidence quantity -- but validity quantifies over all
witnesses, so exhibit invalidity through the access leg instead: a
health-purpose statement to the bank has no witness, because the
relation's access leg cannot hold. -/
def healthPurposeStatement : PublicStatement :=
  { canonicalStatement with
    verifier := bank, purpose := Purpose.healthCare }

theorem healthPurposeStatement_invalid :
    ¬ ValidStatement healthPurposeStatement := by
  rintro ⟨w, h⟩
  exact (by decide : ¬ CanAccess bank DataField.herdOwnership
    Purpose.healthCare) h.2.2.2.2.1

/-- Witness (Test A): against the forging adversary that submits the
canonical witness for the invalid health-purpose statement, the toy
verifier rejects, applying the headline consequence. -/
theorem witness_1893 :
    ∃ c ∈ witnessRevealingSystem.coins,
      witnessRevealingSystem.verify healthPurposeStatement
        ((⟨fun _ _ => canonicalWitness, 0⟩ :
          SoundnessAdversary PrivateWitness Unit).produce
            healthPurposeStatement c) = false :=
  soundness_exists_rejecting witnessRevealingSystem 1000000 []
    (fun _ => True) 0 witnessRevealing_sound (by simp [AssumptionsHold]) (by norm_num)
    ⟨fun _ _ => canonicalWitness, 0⟩ (by decide)
    healthPurposeStatement healthPurposeStatement_invalid

/-- Always-accept verifier: the soundness failure exhibit. -/
def alwaysAcceptSystem : ProofSystem PrivateWitness Unit where
  prove _ w _ := w
  verify _ _ := true
  coins := [()]
  coins_nonempty := by decide

/-- NEGATIVE (Test B, dropped hypotheses: the verifier check, and the
assumption leg). The always-accept system lets an adversary make the
invalid health-purpose statement accepted with probability one, so
soundness fails at every error below one when the assumptions hold;
and with a false assumption predicate the same system satisfies the
conditional soundness statement vacuously while acceptance stays
one -- which is why the assumption leg must be registered and
discharged (Stage 1896), never silently dropped. -/
theorem soundness_drop_NEGATIVE :
    ¬ Soundness alwaysAcceptSystem 1 [1] (fun _ => True) (1 / 2) ∧
    Soundness alwaysAcceptSystem 1 [1] (fun _ => False) 0 ∧
    probEvent alwaysAcceptSystem.coins
        (fun _c => alwaysAcceptSystem.verify healthPurposeStatement
          canonicalWitness) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := h (by intro i _; trivial) ⟨fun _ _ => canonicalWitness, 0⟩ (by decide)
      healthPurposeStatement healthPurposeStatement_invalid
    simp [alwaysAcceptSystem, probEvent] at this
    norm_num at this
  · intro hassump
    exact absurd (hassump 1 (by simp)) (by simp)
  · rw [probEvent_eq_one_of_all]
    · decide
    · intro c _
      cases c
      rfl

/-- Hollow audit (Test D): the query bound is operative -- an
adversary above the bound is outside the soundness claim, and the
error bound is counted over coins, so error zero and error one are
different claims about the same system. -/
theorem soundness_bound_hollow :
    Soundness alwaysAcceptSystem 1 [1] (fun _ => True) 1 ∧
    ¬ Soundness alwaysAcceptSystem 1 [1] (fun _ => True) (1 / 2) := by
  refine ⟨?_, soundness_drop_NEGATIVE.1⟩
  intro _ adv _ x _
  have h := probEvent_le_one alwaysAcceptSystem.coins
    (fun c => alwaysAcceptSystem.verify x (adv.produce x c))
    alwaysAcceptSystem.coins_nonempty
  exact h

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.soundness_exists_rejecting
#print axioms InstitutionalAccessControl.soundness_acceptance_forces_valid
#print axioms InstitutionalAccessControl.witnessRevealing_sound
#print axioms InstitutionalAccessControl.witness_1893
#print axioms InstitutionalAccessControl.soundness_drop_NEGATIVE
