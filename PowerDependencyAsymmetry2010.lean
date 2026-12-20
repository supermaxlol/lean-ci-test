/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MultilayerPowerNetwork2009

/-!
# Power dependency asymmetry (Stage 2010, Wave VII)

Plan: represent differences in outside options and
dependency. Who has viable alternatives, and who can
replace a service, decides whether a relationship is power
over the dependent party: the farmer depends on the bank's
financing gate with no alternative route (Stage 1834
criticality), while the bank can replace one farmer among
many, and at the verifier layer the farmer does have
alternatives (Stage 1831). Dependency is therefore
asymmetric and layer-specific, not a symmetric adjacency
and not a property of an actor alone.

Overlap audit (exact): outside options at the financing
layer are grounded in Stage 1834 `CriticalGate` (no route
avoiding node 7) and at the verifier layer in Stage 1831
`AlternativeAccess`; the typed dependsOn edge is Stage
2009's. Stage 1973 material dependency (Wave II) and Stage
1983 epistemic dependency are domain-specific dependency
ontologies bridged by subject only, not imported or
identified with this network asymmetry relation. No
dependency type is duplicated: `Dependency` here carries
outside options and switching cost over Stage 1961 power
objects, which no earlier stage defines.

**Status: PARTIAL (conditional).** Asymmetry proved
in-model from stipulated option counts grounded in route
structure; real outside options, switching costs and
bargaining outcomes are OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- A dependency of one power object on another, with the
dependent party's outside options (viable alternatives)
and switching cost. Both counts are supplied primitives;
the route facts grounding the canonical values are Stage
1834 criticality (zero financing alternatives) and Stage
1831 alternative access (verifier alternatives exist). -/
structure Dependency where
  dependent : PowerObject
  provider : PowerObject
  outsideOptions : Nat
  switchingCost : Nat
  deriving DecidableEq, Repr

/-- `x` is more dependent than `y` (the reverse dependency
of the same pair): fewer outside options and higher
switching cost. Asymmetry is the conjunction, so equal
outside options alone defeat it (NEGATIVE below). -/
def MoreDependent (x y : Dependency) : Prop :=
  x.outsideOptions < y.outsideOptions ∧
    y.switchingCost < x.switchingCost

instance (x y : Dependency) : Decidable (MoreDependent x y) :=
  inferInstanceAs (Decidable (x.outsideOptions <
    y.outsideOptions ∧ y.switchingCost < x.switchingCost))

/-- Farmer on bank at the financing layer: zero outside
options, because node 7 separates entry from market
access (Stage 1834); high switching cost. -/
def farmerOnBank : Dependency :=
  ⟨farmerObj, bankObj, 0, 9⟩

/-- Bank on farmer: four outside options (other borrowers),
low switching cost. The same pair, reversed. -/
def bankOnFarmer : Dependency :=
  ⟨bankObj, farmerObj, 4, 1⟩

/-- Farmer on verifier at the verification layer: two
outside options, because three alternative verifiers exist
(Stage 1831). Dependency differs by layer for the same
dependent party. -/
def farmerOnVerifier : Dependency :=
  ⟨farmerObj, verifierObj, 2, 2⟩

/-- Headline (PARTIAL as a stage, proved in-model): the
farmer is more dependent on the bank than the bank is on
the farmer, and not conversely; the zero outside options
are grounded in the critical financing gate; alternatives
exist at the verifier layer, so the farmer's dependency
there is strictly weaker; and the typed dependsOn edge of
Stage 2009 carries the same pair. -/
theorem powerDependencyAsymmetry2010_PARTIAL :
    MoreDependent farmerOnBank bankOnFarmer ∧
      ¬ MoreDependent bankOnFarmer farmerOnBank ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      farmerOnBank.outsideOptions <
        farmerOnVerifier.outsideOptions ∧
      countKind RelKind.dependsOn canonicalTypedEdges = 1 := by
  refine ⟨⟨by decide, by decide⟩, by decide,
    criticalGateIdentification1834_PARTIAL.1,
    alternativeGatePaths1831_PARTIAL.2.2.1, by decide,
    by decide⟩

/-- Witness (Test A): headline applied -- asymmetry on the
canonical pair, with the farmer still claimant of the herd
claim: dependency is not loss of ownership. -/
theorem witness_2010 :
    MoreDependent farmerOnBank bankOnFarmer ∧
      herdClaim.claimant = farmer ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank :=
  ⟨powerDependencyAsymmetry2010_PARTIAL.1, rfl,
    criticalGateIdentification1834_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named). Equal
outside options defeat asymmetry even at higher switching
cost: options, not cost alone, carry the relation. And
adding one bypass route destroys the criticality grounding
the zero-options value (Stage 1834), so the dependency
premise itself is route-dependent, not an actor trait. -/
theorem equal_options_no_asymmetry_NEGATIVE :
    ¬ MoreDependent ⟨farmerObj, bankObj, 4, 9⟩
        bankOnFarmer ∧
      MoreDependent farmerOnBank bankOnFarmer ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8 := by
  refine ⟨by decide,
    powerDependencyAsymmetry2010_PARTIAL.1,
    bypass_destroys_criticality_NEGATIVE.1,
    bypass_destroys_criticality_NEGATIVE.2⟩

/-- Hollow audit (Test D): asymmetry flips under a named
change to outside options alone, same pair and same
switching costs, so no leg is a supplied field read back. -/
theorem asymmetry_not_supplied_hollow :
    MoreDependent farmerOnBank bankOnFarmer ∧
      ¬ MoreDependent ⟨farmerObj, bankObj, 5, 9⟩
        bankOnFarmer ∧
      farmerOnBank.switchingCost =
        (⟨farmerObj, bankObj, 5, 9⟩ : Dependency).switchingCost := by
  refine ⟨powerDependencyAsymmetry2010_PARTIAL.1, by decide,
    rfl⟩

end PowerNetwork

#print axioms PowerNetwork.powerDependencyAsymmetry2010_PARTIAL
#print axioms PowerNetwork.witness_2010
#print axioms PowerNetwork.equal_options_no_asymmetry_NEGATIVE
#print axioms PowerNetwork.asymmetry_not_supplied_hollow
