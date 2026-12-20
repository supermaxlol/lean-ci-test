/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RecursivePoliticalEconomyCapstone1880
import EpistemicPowerCapstone1984

/-!
# Contractual and legal power (Stage 1985, Wave IV)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave IV): creation,
interpretation and enforcement of contractual rights. A contractual
right here is not a supplied status: it is enforceable exactly when
the claim is recognised (Stage 1817), a facility authorises it
(Stage 1817 `FinancingAuthorized`), the interpreter holds the
recognition power and the enforcer holds the enforcement power in
the Stage 1845 matrix, and interpreter and enforcer differ.
Creation, interpretation and enforcement are therefore three
separate legs held by separate institutions on the common path:
the farmer holds the rights bundle, the registry interprets /
recognises, the bank enforces.

Overlap audit (exact): reuses Stage 1817 `RecognizedClaim`,
`rightsOf`, `Facility`, `FinancingAuthorized`,
`recognition_not_financing`, `financing_authorized_by_facility`,
`witness_1817`; Stage 1845 `Controls`, `canonicalMatrix`,
`Power.recognition`, `Power.enforcement`; Stage 1880 capstone
the import cone. No second contract, claim or rights type is defined;
`ContractualArrangement` only names the three roles over the
existing `Claim`. Part V: same claim, facility and institutions
as 1813-1880. Part VII negatives: a legal right does not imply
practical capacity (recognised, no facility, not enforceable).

Cross-wave join (rewire 7.3, done): the Stage 1984 epistemic
capstone is imported here and composed at Stage 1992, whose
final conjunct is its headline; the 1880 capstone cone is
unchanged and no parallel identity/gate/contract system is
introduced.

**Status: PARTIAL (conditional).** Enforceability proved in-model
over supplied recognition, facility list and matrix; legal
validity in any real jurisdiction, contract formation, consent
and normative legitimacy are OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main;
not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl EpistemicPower

/-- A contractual arrangement over an existing claim: who interprets
(recognises) it and who enforces it. Roles only; the claim, rights
and facility are the Stage 1817 objects. -/
structure ContractualArrangement where
  claim : Claim
  interpreter : Institution
  enforcer : Institution
  deriving DecidableEq, Repr

/-- Enforceable contractual right: recognised claim, authorising
facility, interpreter holding recognition, enforcer holding
enforcement, and the two roles separated. -/
def EnforceableContract (m : AuthorityMatrix)
    (facilities : List Facility) (a : ContractualArrangement) :
    Prop :=
  RecognizedClaim a.claim rulebookV1 10 ∧
    FinancingAuthorized facilities a.claim ∧
    Controls m a.interpreter Power.recognition ∧
    Controls m a.enforcer Power.enforcement ∧
    a.interpreter ≠ a.enforcer

/-- Canonical arrangement: registry interprets, bank enforces, over
the herd claim. -/
def canonicalContract : ContractualArrangement :=
  ⟨herdClaim, registry, bank⟩

/-- Canonical facility list: the bank facility of Stage 1817. -/
def canonicalFacilities : List Facility := [⟨bank, herdClaim, 6⟩]

/-- Enforceability implies recognition and authorisation, generally:
neither leg is created by the arrangement itself. -/
theorem enforceable_imp_recognized_authorized
    {m : AuthorityMatrix} {facilities : List Facility}
    {a : ContractualArrangement}
    (h : EnforceableContract m facilities a) :
    RecognizedClaim a.claim rulebookV1 10 ∧
      FinancingAuthorized facilities a.claim :=
  ⟨h.1, h.2.1⟩

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
contract is enforceable, and the rights bundle it enforces names
the farmer as owner with duty quantity twelve (Stage 1817). -/
theorem contractualLegalPower1985_PARTIAL :
    EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      (rightsOf herdClaim).owner = farmer ∧
      (rightsOf herdClaim).dutyQuantity = 12 ∧
      canonicalContract.interpreter ≠ canonicalContract.enforcer :=
  ⟨⟨recognition_not_financing.1,
      financing_authorized_by_facility.1, by decide, by decide,
      by decide⟩,
    witness_1817.2.1, witness_1817.2.2.1, by decide⟩

/-- Witness (Test A): headline applied on the common path with the
Stage 1817 witness legs explicit -- recognised, rights attached,
facility-authorised, enforceable. -/
theorem witness_1985 :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      FinancingAuthorized canonicalFacilities herdClaim ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      Controls canonicalMatrix registry Power.recognition ∧
      Controls canonicalMatrix bank Power.enforcement :=
  ⟨witness_1817.1, financing_authorized_by_facility.1,
    contractualLegalPower1985_PARTIAL.1, by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the facility
and the recognised right is not enforceable (legal right without
practical capacity, Part VII); make the bank its own interpreter
or the registry its own enforcer and the role legs fail on the
same claim and facility list. -/
theorem contract_leg_drop_NEGATIVE :
    ¬ EnforceableContract canonicalMatrix [] canonicalContract ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ EnforceableContract canonicalMatrix canonicalFacilities
          ⟨herdClaim, bank, bank⟩ ∧
      ¬ EnforceableContract canonicalMatrix canonicalFacilities
          ⟨herdClaim, registry, registry⟩ := by
  refine ⟨?_, recognition_not_financing.1, ?_, ?_⟩
  · intro h
    exact recognition_not_financing.2 h.2.1
  · intro h
    exact (by decide : ¬ Controls canonicalMatrix bank
      Power.recognition) h.2.2.1
  · intro h
    exact (by decide : ¬ Controls canonicalMatrix registry
      Power.enforcement) h.2.2.2.1

/-- Hollow audit (Test D): enforceability is not a field of the
claim or arrangement. The same arrangement over the same claim
flips with the facility list alone, and recognition holds in both
cases. -/
theorem contract_not_supplied_hollow :
    EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      ¬ EnforceableContract canonicalMatrix [] canonicalContract ∧
      canonicalContract.claim = herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨contractualLegalPower1985_PARTIAL.1,
    contract_leg_drop_NEGATIVE.1, rfl, witness_1817.1⟩

/-- Bridge witness (Test A): Stage 1984 epistemic headline
applied -- registry observes, operative bank classification
denies -- beside the enforceable contract on the same path. -/
theorem epistemic1984_contract_bridge_witness :
    ObservesEvent [canonicalObservation] registry herdEvent ∧
      accessUnder true bankClassify farmerData = false ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract :=
  ⟨epistemicPowerCapstone1984_PARTIAL.1,
    epistemicPowerCapstone1984_PARTIAL.2.2.2.2.2.1,
    contractualLegalPower1985_PARTIAL.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named:
observation infrastructure, facility). Same model: no
observations, nobody observes; no facility, the recognised
right is not enforceable. -/
theorem epistemic1984_contract_bridge_NEGATIVE :
    ¬ ObservesEvent [] registry herdEvent ∧
      ¬ EnforceableContract canonicalMatrix [] canonicalContract ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨epistemic_leg_drop_NEGATIVE.1, contract_leg_drop_NEGATIVE.1,
    contract_leg_drop_NEGATIVE.2.1⟩

/-- Bridge hollow audit (Test D): access flips with the
classifier and enforceability flips with the facility list,
claim and data fixed. -/
theorem epistemic1984_contract_bridge_hollow :
    accessUnder true bankClassify farmerData ≠
        accessUnder true employerClassify farmerData ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      ¬ EnforceableContract canonicalMatrix [] canonicalContract :=
  ⟨epistemic_capstone_not_supplied_hollow.2.2.1,
    contract_not_supplied_hollow.1,
    contract_not_supplied_hollow.2.1⟩

end InstitutionalPower

#print axioms InstitutionalPower.enforceable_imp_recognized_authorized
#print axioms InstitutionalPower.epistemic1984_contract_bridge_witness
#print axioms InstitutionalPower.epistemic1984_contract_bridge_NEGATIVE
#print axioms InstitutionalPower.epistemic1984_contract_bridge_hollow
#print axioms InstitutionalPower.contractualLegalPower1985_PARTIAL
#print axioms InstitutionalPower.witness_1985
#print axioms InstitutionalPower.contract_leg_drop_NEGATIVE
#print axioms InstitutionalPower.contract_not_supplied_hollow
