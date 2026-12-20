/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FinancialPower1971

/-!
# Infrastructural power (Stage 1972, Wave II)

Plan: control over essential networks, platforms, compute
and physical facilities. The machinery of Stage 1969 runs
only with compute access (operated by the verifier), energy
(supplied by the rule authority) and market-platform access
(operated by the bank, which excludes the registry). An
operator who controls an essential facility decides who
may produce through it, without owning the machinery.

Overlap audit (exact): Stage 1865 `canonicalResources`
infrastructure-control stocks and Stage 1866
`gateConcentration` / `gate_concentration_canonical`
composed -- gate concentration on the common path is 2/7,
and this stage adds which material facilities are essential
and who is granted access to each. Stage 1969
`maxFeasibleOutput` is the production quantity access
gates. Platform, compute and energy operators are the same
canonical holders, not new institutions.

**Status: PARTIAL (conditional).** Access lists are
stipulated; how access is priced, contested or made
interoperable is OPEN (Waves VII and IX). Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- Infrastructure control: an operator, a facility asset,
whether the facility is essential to production, and the
list of actors granted access. Access is a decision of the
operator, recorded explicitly, not derived from ownership
of the facility or of the machinery. -/
structure InfrastructureControl where
  operator : Institution
  facility : MaterialAsset
  essential : Bool
  grantedTo : List Institution
  deriving DecidableEq, Repr

/-- Access: the actor is on the operator's granted list. -/
def HasAccess (c : InfrastructureControl)
    (a : Institution) : Prop :=
  a ∈ c.grantedTo

instance (c : InfrastructureControl) (a : Institution) :
    Decidable (HasAccess c a) := by
  unfold HasAccess
  infer_instance

/-- Operable output: capacity produces only through granted
access to an essential facility; without access the same
capacity operates at zero. -/
def operableOutput (c : InfrastructureControl)
    (cap : ProductiveCapacity) (a : Institution) : Nat :=
  if a ∈ c.grantedTo then maxFeasibleOutput cap else 0

/-- Canonical compute control: the verifier operates the
essential compute cluster and grants the registry and the
bank access. -/
def computeControl : InfrastructureControl :=
  ⟨verifierInst, MaterialAsset.computeCluster, true,
    [registry, bank]⟩

/-- Canonical platform control: the bank operates the
essential market platform and grants only itself access;
the machinery's majority residual owner is excluded from
the market route. -/
def platformControl : InfrastructureControl :=
  ⟨bank, MaterialAsset.marketPlatform, true, [bank]⟩

/-- Canonical energy control: the rule authority supplies
essential energy to all three material actors. -/
def energyControl : InfrastructureControl :=
  ⟨ruleAuthority, MaterialAsset.energySupply, true,
    [registry, bank, verifierInst]⟩

/-- General theorem: granted access makes the full feasible
output operable; access is sufficient in-model. -/
theorem operable_of_access (c : InfrastructureControl)
    (cap : ProductiveCapacity) (a : Institution)
    (h : HasAccess c a) :
    operableOutput c cap a = maxFeasibleOutput cap := by
  unfold operableOutput HasAccess at *
  simp only [h, ↓reduceIte]

/-- General theorem: without access operable output is
zero, whatever the capacity. -/
theorem operable_zero_without_access
    (c : InfrastructureControl) (cap : ProductiveCapacity)
    (a : Institution) (h : ¬ HasAccess c a) :
    operableOutput c cap a = 0 := by
  unfold operableOutput HasAccess at *
  simp only [h, ↓reduceIte]

/-- Headline (PARTIAL as a stage, proved in-model): all
three canonical facilities are essential; the registry has
compute and energy access and operates at full feasible
output 2 through them, is excluded from the bank's market
platform, and gate concentration on the common path stands
at 2/7 (Stage 1866). Infrastructural power is the access
decision over essential facilities. -/
theorem infrastructuralPower1972_canonical_check_PARTIAL :
    computeControl.essential = true ∧
      platformControl.essential = true ∧
      energyControl.essential = true ∧
      HasAccess computeControl registry ∧
      HasAccess energyControl registry ∧
      ¬ HasAccess platformControl registry ∧
      operableOutput computeControl machineryCapacity
          registry = 2 ∧
      gateConcentration canonicalGateControl
          canonicalHolders = 2 / 7 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide,
    rfl, gate_concentration_canonical⟩

/-- Witness (Test A): through compute access the registry
operates the machinery at 2; through the platform it
operates at 0, on the same capacity and the same day. -/
theorem witness_1972 :
    operableOutput computeControl machineryCapacity
        registry = 2 ∧
      operableOutput platformControl machineryCapacity
        registry = 0 ∧
      operableOutput platformControl machineryCapacity
        bank = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- NEGATIVE (Test B, dropped hypothesis: granted access).
Remove the registry from the compute granted list and the
same machinery, majority-owned by the registry, operates
at zero: productive capacity and ownership together do not
produce without infrastructural access. -/
theorem access_removed_NEGATIVE :
    operableOutput
          { computeControl with grantedTo := [bank] }
          machineryCapacity registry = 0 ∧
      maxFeasibleOutput machineryCapacity = 2 ∧
      500 < registryMachineryClaim.residualShare := by
  exact ⟨rfl, rfl, by decide⟩

/-- Hollow audit (Test D): the infrastructure-control stock
is not the access decision. The bank holds the larger
Stage 1865 infrastructure stock and excludes the registry
from its platform, while the verifier holds the smaller
stock and grants access; no headline conclusion is the
stock field unfolded. -/
theorem infra_stock_not_access_hollow :
    (canonicalResources bank).infraControl = 5 ∧
      (canonicalResources verifierInst).infraControl = 1 ∧
      ¬ HasAccess platformControl registry ∧
      HasAccess computeControl registry := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- General headline (Stage 1972, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `infrastructuralPower1972_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem infrastructuralPower1972_PARTIAL (c : InfrastructureControl)
    (cap : ProductiveCapacity) (a : Institution) :
    (HasAccess c a → operableOutput c cap a = maxFeasibleOutput cap) ∧
      (¬ HasAccess c a → operableOutput c cap a = 0) :=
  ⟨operable_of_access c cap a, operable_zero_without_access c cap a⟩

#print axioms MaterialPower.infrastructuralPower1972_canonical_check_PARTIAL
#print axioms MaterialPower.infrastructuralPower1972_PARTIAL
#print axioms MaterialPower.access_removed_NEGATIVE
#print axioms MaterialPower.witness_1972

end MaterialPower
