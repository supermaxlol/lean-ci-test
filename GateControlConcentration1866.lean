/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalControlResources1865

/-!
# Gate control concentration (Stage 1866)

Plan objective (Phase H): measure concentration of control over
critical access gates. The plan names the gates whose control
can generate advantage without ownership of the underlying
productive asset: market admission, payment infrastructure, asset
registration, essential certification, data standards,
procurement eligibility and financing authorization. Those seven
kinds are the denominator here; control assignments over them on
the common path are counted exactly as Stage 1851 counts power
assignments, and the two measures are compared, not identified:
Gamma (1851) is concentration over nine institutional powers,
gate concentration is concentration over seven access gates, and
the canonical values differ (1/3 against 2/7).

Criticality is not asserted by the assignment list: the financing
gate is critical because Stage 1834 proved node 7 separates
entry from market access in `canonicalNetwork`, and the NEGATIVE
composes Stage 1834's bypass result -- add one alternative route
and the same assignment list no longer describes control over a
critical gate. Nominal dispersion also does not imply effective
dispersion: under captured governance (Stage 1839) one parent
effectively controls all seven gates while the nominal measure
still reports 2/7, composing Stage 1851's capture NEGATIVE.

Overlap audit (exact): Stage 1851 `gamma` / `gamma_canonical` /
`gamma_misses_capture_NEGATIVE`, Stage 1834
`criticalGateIdentification1834_PARTIAL` /
`bypass_destroys_criticality_NEGATIVE`, Stage 1845
`canonicalHolders`, Stage 1865 resource profiles composed.
Earlier repo concentration (`CaptureConcentration.herf`,
`ConcentrationBounds.herf_eq_hhi`, `PowerConcentration`
share dynamics) measures supplied ownership-share weights, a
different ontology from counted gate-control assignments; not
imported, not identified with gate concentration (bridge only:
both are concentration measures, over different objects).
Superseded index draft `WealthAccess1866`: 0 keep as-is.

**Status: PARTIAL.** Assignments stipulated on the canonical
path; gate criticality proved only for the financing gate in
the canonical network, other gates' route structure, veto and
dependencies not modelled. Counts 0/2/10 unchanged. No
publish/merge/push.
-/

namespace InstitutionalAccessControl

/-- The seven access-gate kinds named in the plan whose control
can confer advantage without productive-asset ownership. -/
inductive GateKind where
  | marketAdmission
  | paymentInfrastructure
  | assetRegistration
  | certification
  | dataStandards
  | procurementEligibility
  | financingAuthorization
  deriving DecidableEq, Repr

/-- All seven gate kinds, each exactly once: the denominator. -/
def allGateKinds : List GateKind :=
  [GateKind.marketAdmission, GateKind.paymentInfrastructure,
    GateKind.assetRegistration, GateKind.certification,
    GateKind.dataStandards, GateKind.procurementEligibility,
    GateKind.financingAuthorization]

/-- Gate-control assignments on the common path: the bank holds
financing authorization (its Stage 1834 critical gate) and
payment infrastructure; the registry holds asset registration
and data standards; the verifier holds certification; the rule
authority holds market admission; the auditor holds procurement
eligibility. No holder has more than two of seven. -/
def canonicalGateControl : List (Institution × GateKind) :=
  [(bank, GateKind.financingAuthorization),
    (bank, GateKind.paymentInfrastructure),
    (registry, GateKind.assetRegistration),
    (registry, GateKind.dataStandards),
    (verifierInst, GateKind.certification),
    (ruleAuthority, GateKind.marketAdmission),
    (auditorInst, GateKind.procurementEligibility)]

/-- Assignment belongs to a named holder (named predicate, as in
Stage 1845 `assignedTo`). -/
def gateAssignedTo (i : Institution)
    (a : Institution × GateKind) : Bool :=
  decide (a.1 = i)

/-- Gates controlled by one institution, counted from the list. -/
def gateCount (control : List (Institution × GateKind))
    (i : Institution) : Nat :=
  (control.filter (gateAssignedTo i)).length

/-- Largest gate holding among a holder list. -/
def largestGateCount (control : List (Institution × GateKind)) :
    List Institution → Nat
  | [] => 0
  | i :: rest => max (gateCount control i)
      (largestGateCount control rest)

/-- Gate-control concentration: largest holder's gates over all
gate assignments, as a rational. Distinct measure from Stage
1851 `gamma` (different denominator, different ontology). -/
def gateConcentration (control : List (Institution × GateKind))
    (holders : List Institution) : Rat :=
  (largestGateCount control holders : Rat) /
    (control.length : Rat)

/-- Effective gate control under a governance structure: gates
whose nominal holder is ultimately controlled by `c` (Stage 1846
controller relation, applied to gates). -/
def gateEffective (gov : Governance) (c : Institution)
    (a : Institution × GateKind) : Bool :=
  decide (gov.controller a.1 = c)

def effectiveGateCount (gov : Governance)
    (control : List (Institution × GateKind))
    (c : Institution) : Nat :=
  (control.filter (gateEffective gov c)).length

/-- Canonical gate concentration computed: largest holding two
of seven. -/
theorem gate_concentration_canonical :
    gateConcentration canonicalGateControl canonicalHolders =
      2 / 7 := by
  norm_num [gateConcentration,
    show largestGateCount canonicalGateControl canonicalHolders = 2
      from by decide,
    show canonicalGateControl.length = 7 from rfl]

/-- Headline (PARTIAL as a stage, proved in-model): canonical
gate concentration is 2/7, strictly below Gamma's 1/3 over
powers (Stage 1851) and below one half; every gate kind is
controlled by exactly one canonical holder; and the financing
gate in the list is the Stage 1834 critical gate operated by
the bank, so at least one counted gate is route-critical, not
merely listed. -/
theorem gateControlConcentration1866_PARTIAL :
    gateConcentration canonicalGateControl canonicalHolders =
        2 / 7 ∧
      gateConcentration canonicalGateControl canonicalHolders <
        gamma canonicalMatrix canonicalHolders ∧
      gateCount canonicalGateControl bank = 2 ∧
      gateCount canonicalGateControl registry = 2 ∧
      gateCount canonicalGateControl verifierInst = 1 ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank ∧
      bankResources.infraControl > registryResources.infraControl := by
  refine ⟨gate_concentration_canonical, ?_, by decide, by decide,
    by decide, criticalGateIdentification1834_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.2.2.1, by decide⟩
  rw [gate_concentration_canonical, gamma_canonical]
  norm_num

/-- Witness (Test A): no canonical holder controls half the
gates, and under canonical governance effective gate control
equals nominal holding for the bank -- dispersion counted on
the common path, with Stage 1865 resources behind it. -/
theorem witness_1866 :
    gateConcentration canonicalGateControl canonicalHolders <
        1 / 2 ∧
      effectiveGateCount canonicalGovernance canonicalGateControl
          bank = gateCount canonicalGateControl bank ∧
      largestGateCount canonicalGateControl canonicalHolders = 2 ∧
      canonicalGateControl.length = allGateKinds.length := by
  refine ⟨?_, by decide, by decide, rfl⟩
  rw [gate_concentration_canonical]
  norm_num

/-- NEGATIVE (Test B, dropped hypotheses: distinct ultimate
control, and no bypass route). Nominal gate concentration
reports 2/7 under captured governance while the single parent
effectively controls all seven gates (composing Stage 1851's
capture NEGATIVE over powers); and the financing gate's
criticality itself is destroyed by one bypass edge (Stage
1834), so the same assignment list then measures control over
a gate that no longer separates entry from market access.
Concentration over listed gates is neither effective control
nor criticality. -/
theorem gate_concentration_misses_capture_NEGATIVE :
    gateConcentration canonicalGateControl canonicalHolders =
        2 / 7 ∧
      effectiveGateCount capturedGovernance canonicalGateControl
          ⟨9⟩ = 7 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8 := by
  refine ⟨gate_concentration_canonical, by decide,
    gamma_misses_capture_NEGATIVE.1,
    gamma_misses_capture_NEGATIVE.2.2.2.2,
    bypass_destroys_criticality_NEGATIVE.1,
    bypass_destroys_criticality_NEGATIVE.2⟩

-- Hollow audit (Test D): gate concentration is not Gamma
-- renamed. The canonical values differ, the denominators differ
-- (7 gates against 9 powers), and a holder can lead on gates
-- while trailing on powers: the bank holds 2 gates and 2 powers,
-- the registry 2 gates and 3 powers.
theorem gate_concentration_not_gamma_hollow :
    gateConcentration canonicalGateControl canonicalHolders ≠
        gamma canonicalMatrix canonicalHolders ∧
      canonicalGateControl.length = 7 ∧
      canonicalMatrix.assignments.length = 9 ∧
      holderCount canonicalMatrix registry = 3 ∧
      gateCount canonicalGateControl registry = 2 := by
  refine ⟨?_, rfl, rfl, by decide, by decide⟩
  rw [gate_concentration_canonical, gamma_canonical]
  norm_num

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.gate_concentration_canonical
#print axioms InstitutionalAccessControl.gateControlConcentration1866_PARTIAL
#print axioms InstitutionalAccessControl.witness_1866
#print axioms InstitutionalAccessControl.gate_concentration_misses_capture_NEGATIVE
#print axioms InstitutionalAccessControl.gate_concentration_not_gamma_hollow
