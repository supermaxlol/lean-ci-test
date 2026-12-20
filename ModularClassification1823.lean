/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import GateOutcomeSemantics1822

/-!
# Modular classification: same actor, different institutions (Stage 1823)

Plan objective (Phase B): permit different institutions to classify the
same actor differently. `C_bank(i) ≠ C_employer(i)` is not a contradiction:
the bank classifies on repayment history, the employer on occupational
qualification. There is no universal person-score: a single classification
agreeing with both institutions on the canonical actor is impossible, so
any system forcing one classification per person must misrepresent at
least one institution's mandate-relative judgement.

Headline: bank and employer classify the canonical farmer differently,
both classifications are categorical (eligible / ineligible / review, not
a numerical score), and no universal classifier agrees with both.

Composition (exact): Stage 1815 `admissibility_rule_dependent` (same
evidence, different rulebooks, different admissibility -- the same
modularity one pipeline step earlier); Stage 1818 `witness_1818`
(recognition approved, financing conditional, same claim); common
`canonical_institutions_distinct`. Salvage: none from the superseded 1823
file (gate versioning, renames to a 1825 fragment per remap).

**Status: PARTIAL.** Two institutions, two criteria, supplied actor data;
how data is projected per purpose is 1824, who may access it is 1827.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Canonical employer institution, distinct from registry, bank, verifier. -/
def employer : Institution := ⟨4⟩

/-- Categorical classification. Not a score: no ordering or arithmetic is
defined on classifications, and none is needed for the results. -/
inductive Classification where
  | eligible
  | ineligible
  | review
  deriving DecidableEq, Repr

/-- Actor data as institutions variously see it. Which fields an
institution may use for which purpose is restricted in Stages 1824/1827;
here the full record exists so the two classifiers' different criteria
are visible. -/
structure ActorData where
  actor : Actor
  repayment : Nat
  qualification : Nat
  health : Nat
  income : Nat
  herdQuantity : Nat
  deriving DecidableEq, Repr

/-- A classifier: an institution, its mandate, and its categorical
classification function over actor data. -/
structure Classifier where
  institution : Institution
  mandate : String
  classify : ActorData → Classification

/-- Bank classifier: repayment history against the bank's criterion. -/
def bankClassify (d : ActorData) : Classification :=
  if 5 ≤ d.repayment then Classification.eligible
  else Classification.ineligible

/-- Employer classifier: occupational qualification against the
employer's criterion. -/
def employerClassify (d : ActorData) : Classification :=
  if 5 ≤ d.qualification then Classification.eligible
  else Classification.ineligible

def bankClassifier : Classifier := ⟨bank, "lending", bankClassify⟩

def employerClassifier : Classifier := ⟨employer, "employment", employerClassify⟩

/-- Canonical farmer data on the common path: weak repayment history,
strong qualification, twelve head. The same person, two mandates. -/
def farmerData : ActorData := ⟨farmer, 3, 8, 2, 6, 12⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model):
`C_bank(farmer) ≠ C_employer(farmer)`, with distinct institutions, while
the same modularity already held for evidence admissibility (Stage 1815)
and gate outcomes (Stage 1818) on this path. Different classifications
of one actor are consistent because each is mandate-relative. -/
theorem modular_classification_differs :
    bankClassifier.classify farmerData = Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      bankClassifier.classify farmerData ≠
        employerClassifier.classify farmerData ∧
      bankClassifier.institution ≠ employerClassifier.institution ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence bankRulebook 10 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
          = GateOutcome.approved ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence [] 10).outcome
          = GateOutcome.conditional :=
  ⟨by decide, by decide, by decide, by decide,
    admissibility_rule_dependent.1, admissibility_rule_dependent.2.2,
    witness_1818.1, witness_1818.2.2.1⟩

/-- Headline leg 2: no universal person-classification. There is no
function assigning one classification to the farmer that agrees with both
the bank and the employer: a universal score/classification must override
at least one mandate. -/
theorem no_universal_classification :
    ¬ ∃ universal : ActorData → Classification,
        universal farmerData = bankClassifier.classify farmerData ∧
          universal farmerData = employerClassifier.classify farmerData := by
  rintro ⟨universal, hbank, hemployer⟩
  exact modular_classification_differs.2.2.1 (hbank.symm.trans hemployer)

/-- Witness: the headline applied -- the farmer is simultaneously
ineligible for the bank's mandate and eligible for the employer's, and
this coexists with approved ownership recognition on the same path. -/
theorem witness_1823 :
    bankClassifier.classify farmerData = Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      ActorAuthorized recognitionGateSpec canonicalApplication [] :=
  ⟨modular_classification_differs.1, modular_classification_differs.2.1,
    witness_1821.1⟩

/-- NEGATIVE (dropped hypothesis: institution-specific criteria). Force
one shared criterion -- say both institutions must use the bank's
repayment rule -- and the employer's eligible classification of the
farmer is destroyed on the same model: modularity is load-bearing, not
decoration. -/
theorem universal_criterion_drop_NEGATIVE :
    bankClassify farmerData = Classification.ineligible ∧
      employerClassify farmerData = Classification.eligible ∧
      ¬ ∃ shared : ActorData → Classification,
          shared farmerData = Classification.ineligible ∧
            shared farmerData = Classification.eligible := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨shared, h1, h2⟩
  exact absurd (h1.symm.trans h2) (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.modular_classification_differs
#print axioms InstitutionalAccessControl.no_universal_classification
#print axioms InstitutionalAccessControl.witness_1823
#print axioms InstitutionalAccessControl.universal_criterion_drop_NEGATIVE
