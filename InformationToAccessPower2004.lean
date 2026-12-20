/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WealthToInstitutionalInfluence2003

/-!
# Information to access power (Stage 2004, Wave VI)

Plan: model how information and classifications determine
access. The credit-score loop of Wave III is the conversion:
data observed, classification produced, access decided by the
operative gate, outcome feeding the next classification
(Stage 1980 `accessUnder` / `creditStep`, composed through the
1984 capstone). The same farmer data is ineligible under the
bank classifier and eligible under the employer classifier;
access converts only when the classification is an operative
input to the gate -- drop operativity and both classifiers
deny alike. Denied access leaves repayment history unchanged,
so the next classification is again ineligible: exclusion
reproduces itself in-model. Information does not convert to
access automatically, and classification without an operative
gate is inert (plan Wave III theorem target, Part VII).

Overlap audit (exact): Stage 1980 `accessUnder` / `creditStep`
/ `bankClassify` / `employerClassify` / `farmerData`, Stage
2001 `classificationAccessChannel`; no new data, classifier or
gate type is defined. The herd-quantity field is proved inert
in the bank classification (Stage 1980), carried here.

**Status: PARTIAL (conditional).** Access conversion proved
in-model over stipulated data and classifiers; real scoring,
data truth and legitimacy of the criteria are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture

/-- Access units delivered by a classification at a gate: one
when operative access is granted, zero otherwise. -/
def accessUnits (operative : Bool)
    (classify : ActorData → Classification)
    (d : ActorData) : Nat :=
  if accessUnder operative classify d then 1 else 0

/-- Headline (PARTIAL as a stage, proved in-model): the bank
classification denies the farmer access (0 units) while the
employer classification of the same data grants it (1 unit);
with operativity dropped both deny; the denied farmer's data
is a fixed point of the credit step and reclassifies
ineligible; the Stage 2001 classification channel converts
with gain 3, and the herd claim stays recognised throughout
-- recognition without access. -/
theorem informationToAccessPower2004_PARTIAL :
    accessUnder true bankClassify farmerData = false ∧
      accessUnits true bankClassify farmerData = 0 ∧
      accessUnder true employerClassify farmerData = true ∧
      accessUnits true employerClassify farmerData = 1 ∧
      accessUnder false bankClassify farmerData = false ∧
      accessUnder false employerClassify farmerData = false ∧
      creditStep farmerData = farmerData ∧
      bankClassify (creditStep farmerData) =
        Classification.ineligible ∧
      Converts classificationAccessChannel ∧
      channelGain classificationAccessChannel = 3 ∧
      RecognizedClaim herdClaim rulebookV1 10 := by
  refine ⟨classificationPower1980_PARTIAL.1, rfl,
    classificationPower1980_PARTIAL.2.1, rfl,
    by decide,
    operative_gate_drop_NEGATIVE.2.1,
    credit_recursion_exclusion_fixed_point.1,
    credit_recursion_exclusion_fixed_point.2.1,
    powerConversionRelation2001_PARTIAL.2.2.1,
    powerConversionRelation2001_PARTIAL.2.2.2.1,
    witness_1817.1⟩

/-- Witness (Test A): the farmer end to end -- recognised at
the gate, classified ineligible by the operative bank rule,
denied financing access, unchanged next period (Stage 1984
witness composed). -/
theorem witness_2004 :
    (evaluate recognitionGateSpec herdClaim canonicalEvidence
        [] 10).outcome = GateOutcome.approved ∧
      bankClassify farmerData = Classification.ineligible ∧
      accessUnits true bankClassify farmerData = 0 ∧
      creditStep farmerData = farmerData :=
  ⟨witness_1984.1, witness_1984.2.2.1,
    informationToAccessPower2004_PARTIAL.2.1,
    witness_1984.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: operativity). Drop
the operative leg and classification converts to no access
under either classifier; change herd quantity and the bank
classification does not move. Information alone, however
controlled, is not access power. -/
theorem information_not_access_NEGATIVE :
    accessUnits false employerClassify farmerData = 0 ∧
      accessUnits false bankClassify farmerData = 0 ∧
      bankClassify { farmerData with herdQuantity := 0 } =
        bankClassify farmerData ∧
      accessUnder true bankClassify farmerData = false :=
  ⟨rfl, rfl, classificationPower1980_PARTIAL.2.2.2.2,
    informationToAccessPower2004_PARTIAL.1⟩

/-- Hollow audit (Test D): access is not a data field. The
same farmer data grants 1 unit under the employer classifier
and 0 under the bank classifier, and 0 under both once
operativity drops; only classifier and gate flip it. -/
theorem access_not_data_hollow :
    accessUnits true employerClassify farmerData = 1 ∧
      accessUnits true bankClassify farmerData = 0 ∧
      accessUnits false employerClassify farmerData =
        accessUnits false bankClassify farmerData ∧
      farmerData.repayment = 3 :=
  ⟨informationToAccessPower2004_PARTIAL.2.2.2.1,
    informationToAccessPower2004_PARTIAL.2.1, rfl, rfl⟩

end PowerConversion

#print axioms PowerConversion.informationToAccessPower2004_PARTIAL
#print axioms PowerConversion.witness_2004
#print axioms PowerConversion.information_not_access_NEGATIVE
#print axioms PowerConversion.access_not_data_hollow
