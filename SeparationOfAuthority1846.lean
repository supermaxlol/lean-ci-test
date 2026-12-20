/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AuthorityCapabilityMatrix1845

/-!
# Separation of authority: incompatible combinations (Stage 1846)

Plan objective (Phase E): formalize incompatible combinations of
authority over the Stage 1845 matrix. A pair is incompatible when
co-location destroys a check the pipeline needs: verifying one's own
observation or record, verifying what one recognizes, appealing to
the recognizer, authorizer or enforcer, amending rules one
authorizes or enforces under, and auditing oneself in any operating
power.

Separation is stated twice. Nominal separation: no single institution
holds an incompatible pair. Effective separation: no ultimate
controller effectively holds an incompatible pair through the
institutions it controls (Stage 1839 `Governance`). The plan's
warning is the headline NEGATIVE: the canonical matrix is nominally
separated, yet under captured governance one parent effectively
holds verification and recognition together -- nominal separation of
organizations is not separation of control.

Salvage (audited, 0 keep as-is): nominal/effective distinction of the
superseded separation drafts, rebuilt as an incompatibility relation
over the 1845 matrix; delegation-chain material has no plan slot and
is dropped.

Composition (exact): Stage 1845 `canonicalMatrix` /
`canonical_no_unchecked_holder`, Stage 1839 `Governance` /
`capturedGovernance` / `nominal_not_independent_NEGATIVE`.

**Status: PARTIAL.** Incompatibility set stipulated for this model;
which pairs a real constitution must separate, and the governance
relation itself, are supplied, not derived. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- Incompatible power pairs as a decision table, symmetric by
construction: verifying one's own observation/record/recognition,
appealing to recognizer/authorizer/enforcer, amending rules one
authorizes or enforces under, auditing any operating power. -/
def incompatibleBool : Power → Power → Bool
  | Power.observation, Power.verification => true
  | Power.verification, Power.observation => true
  | Power.recording, Power.verification => true
  | Power.verification, Power.recording => true
  | Power.verification, Power.recognition => true
  | Power.recognition, Power.verification => true
  | Power.recognition, Power.appeal => true
  | Power.appeal, Power.recognition => true
  | Power.authorization, Power.appeal => true
  | Power.appeal, Power.authorization => true
  | Power.enforcement, Power.appeal => true
  | Power.appeal, Power.enforcement => true
  | Power.amendment, Power.authorization => true
  | Power.authorization, Power.amendment => true
  | Power.amendment, Power.enforcement => true
  | Power.enforcement, Power.amendment => true
  | Power.audit, Power.recording => true
  | Power.recording, Power.audit => true
  | Power.audit, Power.recognition => true
  | Power.recognition, Power.audit => true
  | Power.audit, Power.authorization => true
  | Power.authorization, Power.audit => true
  | Power.audit, Power.enforcement => true
  | Power.enforcement, Power.audit => true
  | Power.audit, Power.amendment => true
  | Power.amendment, Power.audit => true
  | Power.audit, Power.appeal => true
  | Power.appeal, Power.audit => true
  | _, _ => false

/-- Incompatibility of two powers, from the decision table. -/
def Incompatible (p q : Power) : Prop :=
  incompatibleBool p q = true

instance (p q : Power) : Decidable (Incompatible p q) :=
  inferInstanceAs (Decidable (incompatibleBool p q = true))

/-- Incompatibility is symmetric, generally. -/
theorem incompatible_symm (p q : Power) (h : Incompatible p q) :
    Incompatible q p := by
  cases p <;> cases q <;> simp [Incompatible, incompatibleBool] at h ⊢

/-- No power is incompatible with itself: separation constrains
combinations, not single holdings. -/
theorem not_incompatible_self (p : Power) : ¬ Incompatible p p := by
  cases p <;> decide

/-- Nominal separation: no institution holds an incompatible pair. -/
def NominallySeparatedMatrix (m : AuthorityMatrix) : Prop :=
  ∀ (i : Institution) (p q : Power), Incompatible p q →
    ¬ (Controls m i p ∧ Controls m i q)

/-- Effective control: ultimate controller `c` effectively controls
`p` when some institution under its control holds `p` in the matrix. -/
def EffectiveControls (gov : Governance) (m : AuthorityMatrix)
    (c : Institution) (p : Power) : Prop :=
  ∃ j : Institution, Controls m j p ∧ gov.controller j = c

/-- Effective separation: no ultimate controller effectively holds an
incompatible pair, however many nominally separate institutions it
acts through. -/
def EffectivelySeparated (gov : Governance) (m : AuthorityMatrix) :
    Prop :=
  ∀ (c : Institution) (p q : Power), Incompatible p q →
    ¬ (EffectiveControls gov m c p ∧ EffectiveControls gov m c q)

/-- Effective separation implies nominal separation, for any
governance and matrix: an institution's own holdings are effectively
held by its controller. -/
theorem effective_imp_nominal (gov : Governance) (m : AuthorityMatrix)
    (h : EffectivelySeparated gov m) : NominallySeparatedMatrix m := by
  intro i p q hpq hboth
  exact h (gov.controller i) p q hpq
    ⟨⟨i, hboth.1, rfl⟩, ⟨i, hboth.2, rfl⟩⟩

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
matrix is nominally separated and, under canonical governance where
each holder controls itself, effectively separated. The proof is by
exhaustion over the nine assignments: any incompatible co-location
would have to appear in the list, and none does. -/
theorem canonical_separation :
    NominallySeparatedMatrix canonicalMatrix ∧
      EffectivelySeparated canonicalGovernance canonicalMatrix := by
  have hnom : NominallySeparatedMatrix canonicalMatrix := by
    intro i p q hpq hboth
    simp [Controls, canonicalMatrix, Prod.ext_iff] at hboth
    rcases hboth.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hboth.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first
        | exact absurd h1 (by decide)
        | exact absurd hpq (by decide)
  refine ⟨hnom, ?_⟩
  intro c p q hpq hboth
  obtain ⟨j, hjp, hjc⟩ := hboth.1
  obtain ⟨k, hkq, hkc⟩ := hboth.2
  simp only [canonicalGovernance] at hjc hkc
  subst hjc
  subst hkc
  exact hnom _ p q hpq ⟨hjp, hkq⟩

/-- Witness: the checks the canonical path relies on are exactly
separated pairs -- verifier against registry recognition, appeal
against bank authorization, auditor against every operating holder,
rule authority against bank enforcement -- composing Stage 1845
holdings and Stage 1839 independence. -/
theorem witness_1846 :
    Incompatible Power.verification Power.recognition ∧
      Incompatible Power.appeal Power.authorization ∧
      Incompatible Power.audit Power.enforcement ∧
      Incompatible Power.amendment Power.authorization ∧
      Controls canonicalMatrix verifierInst Power.verification ∧
      ¬ Controls canonicalMatrix verifierInst Power.recognition ∧
      IndependentOf canonicalGovernance verifierInst registry ∧
      NominallySeparatedMatrix canonicalMatrix :=
  ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, canonical_reviewer_independent,
    canonical_separation.1⟩

/-- NEGATIVE (dropped hypothesis: distinct ultimate control). The
same canonical matrix, nominally separated, is not effectively
separated under captured governance: the single parent effectively
holds verification (through the verifier) and recognition (through
the registry), an incompatible pair. Nominal separation does not
imply effective separation -- the same common-control failure Stage
1839 proved for review, now at matrix level. The concentrated
matrix fails even nominal separation. -/
theorem nominal_not_effective_NEGATIVE :
    NominallySeparatedMatrix canonicalMatrix ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix ∧
      EffectiveControls capturedGovernance canonicalMatrix ⟨9⟩
        Power.verification ∧
      EffectiveControls capturedGovernance canonicalMatrix ⟨9⟩
        Power.recognition ∧
      ¬ NominallySeparatedMatrix concentratedMatrix := by
  refine ⟨canonical_separation.1, ?_, ⟨verifierInst, by decide, rfl⟩,
    ⟨registry, by decide, rfl⟩, ?_⟩
  · intro h
    exact h ⟨9⟩ Power.verification Power.recognition
      (by decide)
      ⟨⟨verifierInst, by decide, rfl⟩, ⟨registry, by decide, rfl⟩⟩
  · intro h
    exact h registry Power.verification Power.recognition
      (by decide) ⟨by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.incompatible_symm
#print axioms InstitutionalAccessControl.not_incompatible_self
#print axioms InstitutionalAccessControl.effective_imp_nominal
#print axioms InstitutionalAccessControl.canonical_separation
#print axioms InstitutionalAccessControl.witness_1846
#print axioms InstitutionalAccessControl.nominal_not_effective_NEGATIVE
