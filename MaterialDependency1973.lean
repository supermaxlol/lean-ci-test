/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InfrastructuralPower1972

/-!
# Material dependency (Stage 1973, Wave II)

Plan: dependence of actors on other actors' resources and
infrastructure. The registry, majority residual owner of
the machinery, depends on the bank for financing and market
access, on the verifier for compute and on the rule
authority for energy. A dependency is critical when the
need is positive, the provider is another actor, and no
alternative route exists; only then can withholding block
production.

Overlap audit (exact): Stage 1971 `canonicalFinancingTerms`
(the financing need and its limit), Stage 1972
`computeControl` / `platformControl` / `energyControl`
(the facilities depended on) and Stage 1969
`maxFeasibleOutput` composed over the same assets and
actors. Stage 1866 gate concentration and Stage 1834
critical-gate identification are the institutional
counterparts; material dependency here is over resources
and facilities, bridged to them by the shared bank and
financing gate, not identified with gate criticality.

**Status: PARTIAL (conditional).** Needs and alternative
counts are stipulated; how alternatives are created,
priced or made interoperable is OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- A material dependency: a dependent actor, a provider,
the asset or facility needed, the size of the need, and
the number of alternative routes to the same need. -/
structure MaterialDependency where
  dependent : Institution
  provider : Institution
  asset : MaterialAsset
  need : Nat
  alternatives : Nat
  deriving DecidableEq, Repr

/-- Critical dependency: positive need, another actor as
provider, and no alternative route. All three conditions
are load-bearing in the NEGATIVE below. -/
def CriticalDependency (d : MaterialDependency) : Prop :=
  0 < d.need ∧ d.dependent ≠ d.provider ∧
    d.alternatives = 0

instance (d : MaterialDependency) :
    Decidable (CriticalDependency d) := by
  unfold CriticalDependency
  infer_instance

/-- Output when the provider withholds: a critical
dependency withheld blocks production entirely; any other
dependency withheld leaves feasible output intact, because
an alternative route or no real need stands behind it. -/
def outputIfWithheld (d : MaterialDependency)
    (cap : ProductiveCapacity) : Nat :=
  if d.alternatives = 0 ∧ 0 < d.need then 0
  else maxFeasibleOutput cap

/-- Canonical financing dependency: the registry needs 5
financing against the machinery from the bank, with no
alternative financier on the path. The need equals the
Stage 1971 credit limit. -/
def financingDependency : MaterialDependency :=
  ⟨registry, bank, MaterialAsset.machinery, 5, 0⟩

/-- Canonical compute dependency: the registry needs the
verifier's compute cluster, with no alternative. -/
def computeDependency : MaterialDependency :=
  ⟨registry, verifierInst, MaterialAsset.computeCluster,
    2, 0⟩

/-- Canonical platform dependency: the registry needs the
bank's market platform, but one alternative route exists,
so this dependency is not critical. -/
def platformDependency : MaterialDependency :=
  ⟨registry, bank, MaterialAsset.marketPlatform, 1, 1⟩

/-- Canonical energy dependency: the registry needs the
rule authority's energy supply, with no alternative. -/
def energyDependency : MaterialDependency :=
  ⟨registry, ruleAuthority, MaterialAsset.energySupply,
    8, 0⟩

/-- The canonical dependency set on the common path. -/
def canonicalDependencies : List MaterialDependency :=
  [financingDependency, computeDependency,
    platformDependency, energyDependency]

/-- General theorem: withholding a critical dependency
blocks output entirely, whatever the capacity. -/
theorem critical_withholding_blocks
    (d : MaterialDependency) (cap : ProductiveCapacity)
    (h : CriticalDependency d) :
    outputIfWithheld d cap = 0 := by
  unfold outputIfWithheld
  simp only [h.2.2, h.1, and_self, ↓reduceIte]

/-- General theorem: with an alternative route, withholding
does not block output; the alternative carries production. -/
theorem alternative_prevents_blocking
    (d : MaterialDependency) (cap : ProductiveCapacity)
    (h : 0 < d.alternatives) :
    outputIfWithheld d cap = maxFeasibleOutput cap := by
  unfold outputIfWithheld
  have hne : ¬ (d.alternatives = 0 ∧ 0 < d.need) := by
    intro hc
    omega
  simp only [hne, ↓reduceIte]

/-- Headline (PARTIAL as a stage, proved in-model): three
of the four canonical dependencies are critical and the
platform dependency is not; the financing need equals the
Stage 1971 limit and the compute and energy needs match
the Stage 1972 essential facilities. The machinery's
majority owner stands in critical dependence on three
other actors. -/
theorem materialDependency1973_canonical_check_PARTIAL :
    CriticalDependency financingDependency ∧
      CriticalDependency computeDependency ∧
      CriticalDependency energyDependency ∧
      ¬ CriticalDependency platformDependency ∧
      financingDependency.need =
        canonicalFinancingTerms.creditLimit ∧
      computeDependency.asset = computeControl.facility ∧
      energyDependency.asset = energyControl.facility ∧
      canonicalDependencies.length = 4 := by
  refine ⟨by decide, by decide, by decide, ?_, rfl, rfl,
    rfl, rfl⟩
  intro h
  have halt := h.2.2
  exact absurd halt (by decide)

/-- Witness (Test A): withholding financing, compute or
energy each blocks the machinery at zero, while withholding
the platform leaves feasible output 2 through the
alternative route. -/
theorem witness_1973 :
    outputIfWithheld financingDependency
        machineryCapacity = 0 ∧
      outputIfWithheld computeDependency
          machineryCapacity = 0 ∧
      outputIfWithheld energyDependency
          machineryCapacity = 0 ∧
      outputIfWithheld platformDependency
          machineryCapacity = 2 := by
  refine ⟨critical_withholding_blocks _ _
      materialDependency1973_canonical_check_PARTIAL.1,
    critical_withholding_blocks _ _
      materialDependency1973_canonical_check_PARTIAL.2.1,
    critical_withholding_blocks _ _
      materialDependency1973_canonical_check_PARTIAL.2.2.1,
    ?_⟩
  have h := alternative_prevents_blocking
    platformDependency machineryCapacity (by decide)
  rw [h]
  rfl

/-- NEGATIVE (Test B, dropped hypothesis: no alternative).
Give the financing dependency one alternative route and
withholding no longer blocks production, with need,
provider and capacity unchanged: criticality is the absence
of alternatives, not the size of the need. -/
theorem alternative_breaks_criticality_NEGATIVE :
    ¬ CriticalDependency
        { financingDependency with alternatives := 1 } ∧
      outputIfWithheld
          { financingDependency with alternatives := 1 }
          machineryCapacity = 2 ∧
      outputIfWithheld financingDependency
          machineryCapacity = 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  have halt := h.2.2
  exact absurd halt (by decide)

/-- Whether a dependency's dependent actor is the bank,
as a named predicate for list filtering. -/
def dependentIsBank (d : MaterialDependency) : Bool :=
  decide (d.dependent = bank)

/-- Hollow audit (Test D): dependency count is not
criticality, and need size is not criticality. The largest
need (energy, 8) and a smaller need (compute, 2) are both
critical, while the platform need is not; and the bank,
provider in two dependencies, is dependent in none of the
canonical set, so asymmetry is computed from the list, not
supplied as a field. -/
theorem dependency_count_not_criticality_hollow :
    energyDependency.need > computeDependency.need ∧
      CriticalDependency computeDependency ∧
      ¬ CriticalDependency platformDependency ∧
      (canonicalDependencies.filter dependentIsBank).length = 0 := by
  exact ⟨by decide, by decide,
    materialDependency1973_canonical_check_PARTIAL.2.2.2.1, by decide⟩

/-- General headline (Stage 1973, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `materialDependency1973_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem materialDependency1973_PARTIAL (d : MaterialDependency)
    (cap : ProductiveCapacity) :
    (CriticalDependency d → outputIfWithheld d cap = 0) ∧
      (0 < d.alternatives → outputIfWithheld d cap = maxFeasibleOutput cap) :=
  ⟨critical_withholding_blocks d cap, alternative_prevents_blocking d cap⟩

#print axioms MaterialPower.materialDependency1973_canonical_check_PARTIAL
#print axioms MaterialPower.materialDependency1973_PARTIAL
#print axioms MaterialPower.alternative_breaks_criticality_NEGATIVE
#print axioms MaterialPower.witness_1973

end MaterialPower
