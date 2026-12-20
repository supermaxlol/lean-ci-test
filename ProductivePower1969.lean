/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InformationPowerAccumulation1868
import ProductionSavingDecision1811
import PowerTaxonomyCapstone1968

/-!
# Productive power (Stage 1969, Wave II)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave II): productive
capacities, labour, technology, energy and output control.
Wave objective: formalise the material basis of economic
power, on the same productive assets, agents and contracts as
the economics model (Part V), under the Part VII closure
protocol (canonical definitions, positive and negative
witnesses, composition on one path, counterexample and hollow
audits, causal and empirical discipline).

Cross-wave join (rewire 7.1, done): `PowerTaxonomyCapstone1968`
is imported and its headline
`power_taxonomy_capstone1968_PARTIAL` composed; the taxonomy
legs below are stated against Wave I's `PowerDomain` /
`allDomains` / `domainFamily` types, with the four material
domains derived as the material-economic family of the
16-domain taxonomy. No interface proposition stands in for
the 1968 capstone. ESC Stages 1953-1960 are drafted, but
their schema carries no residual/income/control shares and
no credit-limit/risk-share fields, so deriving the 1970/1971
terms from it would require new supplied outcome fields;
that derivation stays OPEN named (kill criterion met, no
parameter-fitting) and contract objects here remain
stipulated terms, labelled PARTIAL for exactly that reason.

Overlap audit (exact): Stage 1811
`ProductionSavingDecision1811.headline_witness` (Cobb-Douglas
output 2 at labour 16) and `restatement_NEGATIVE` (zero
compute, zero output) composed, not redefined; the Nat
capacity cap below is stipulated to the witness value and is
not identified with the real-valued production function
(translation loss recorded in the stage note). Stages
1865-1868 `ControlResources` / `canonicalResources` /
`bankResources` / `registryResources` and
`institutionalControlResources1865_PARTIAL` composed: the
same five canonical holders carry the material roles of this
wave (registry operates and holds title to the machinery,
bank finances it, verifierInst operates compute, ruleAuthority
supplies energy). No second actor, asset or resource type is
invented. Productive capacity itself (labour, technology,
energy, output cap as separate essential inputs) did not
exist in 1865-1880, whose resources are institutional stocks;
that is this stage's new object.

**Status: PARTIAL (conditional).** Capacities are stipulated
Nat stocks on the canonical path; how labour, technology and
energy are produced, priced or maintained, and any real
firm's capacity, are OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl PowerArchitecture

/-- The four material domains of the Wave I 16-domain
taxonomy (Stage 1963 `PowerDomain`), derived as the
material-economic family of `allDomains` by `domainFamily`,
not a parallel domain type. Wave II formalises exactly
these; the other twelve domains are Waves III-V. -/
def materialDomains : List PowerDomain :=
  allDomains.filter
    (fun d => decide
      (domainFamily d = DomainFamily.materialEconomic))

/-- Bridge witness (Test A): the Stage 1968 capstone headline
applied -- sixteen domains, the bank profile spanning the
financial and classificatory domains across families -- with
the financial domain in this wave's material family. -/
theorem taxonomy1968_bridge_witness :
    allDomains.length = 16 ∧
      PowerDomain.financial ∈ materialDomains ∧
      PowerDomain.financial ∈ bankProfile ∧
      domainFamily PowerDomain.financial ≠
        domainFamily PowerDomain.classificatory :=
  ⟨power_taxonomy_capstone1968_PARTIAL.1, by decide,
    power_taxonomy_capstone1968_PARTIAL.2.1,
    power_taxonomy_capstone1968_PARTIAL.2.2.2.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypothesis: material
family membership). Same model: the classificatory domain
is not in the material family, and neither canonical 1968
profile dominates the other, so the material wave does not
absorb the epistemic domains or rank profiles totally. -/
theorem taxonomy1968_bridge_leg_drop_NEGATIVE :
    PowerDomain.classificatory ∉ materialDomains ∧
      materialDomains.length = 4 ∧
      ¬ Dominates bankProfile ruleAuthorityProfile ∧
      ¬ Dominates ruleAuthorityProfile bankProfile :=
  ⟨by decide, by decide,
    power_taxonomy_capstone1968_PARTIAL.2.2.2.2.1,
    power_taxonomy_capstone1968_PARTIAL.2.2.2.2.2.1⟩

/-- Bridge hollow audit (Test D): the material family is
computed from `domainFamily`, not supplied; the
informational-epistemic family is a different four domains
on the same `allDomains` list. -/
theorem taxonomy1968_bridge_not_supplied_hollow :
    materialDomains =
        [PowerDomain.productive, PowerDomain.ownership,
          PowerDomain.financial,
          PowerDomain.infrastructural] ∧
      PowerDomain.observational ∉ materialDomains ∧
      PowerDomain.productive ∈ materialDomains := by
  decide

/-- Material assets on the one common path. The same assets
carry ownership (1970), financing (1971), infrastructure
control (1972), dependency (1973), title versus control
(1974) and conversion (1975). -/
inductive MaterialAsset where
  | machinery
  | land
  | computeCluster
  | energySupply
  | transportNetwork
  | marketPlatform
  deriving DecidableEq, Repr

/-- Productive capacity: labour, technology and energy as
separate essential inputs beside an output cap. No input
substitutes for another in this stage; substitution is a
technology question left OPEN, not assumed away. -/
structure ProductiveCapacity where
  asset : MaterialAsset
  labour : Nat
  technology : Nat
  energy : Nat
  outputCap : Nat
  deriving DecidableEq, Repr

/-- Largest feasible output: bounded by every essential
input and by the output cap. -/
def maxFeasibleOutput (c : ProductiveCapacity) : Nat :=
  min c.outputCap (min c.labour (min c.technology c.energy))

/-- Output control: an output level is under the operator's
control exactly when it is feasible. -/
def FeasibleOutput (c : ProductiveCapacity) (q : Nat) : Prop :=
  q ≤ maxFeasibleOutput c

/-- Canonical machinery capacity on the common path: labour
16 and output cap 2 match the Stage 1811 Cobb-Douglas
witness values (labour 16, output 2) as stipulated Nat
units, without identifying the two production ontologies. -/
def machineryCapacity : ProductiveCapacity :=
  ⟨MaterialAsset.machinery, 16, 4, 8, 2⟩

/-- The canonical operator of the machinery: the registry,
the same holder as Stages 1845/1865, here in its enterprise
role. Role assignment is stipulated; identity is reused. -/
def machineryOperator : Institution := registry

/-- General theorem: feasible output is bounded by each
essential input separately, so raising one input alone
cannot raise output past another input's bound. -/
theorem feasible_bounded_by_each_input
    (c : ProductiveCapacity) (q : Nat)
    (h : FeasibleOutput c q) :
    q ≤ c.outputCap ∧ q ≤ c.labour ∧ q ≤ c.technology ∧
      q ≤ c.energy := by
  unfold FeasibleOutput maxFeasibleOutput at h
  omega

/-- General theorem: any output within every bound is
feasible; the bounds are jointly sufficient in-model. -/
theorem feasible_of_within_bounds
    (c : ProductiveCapacity) (q : Nat)
    (hcap : q ≤ c.outputCap) (hlab : q ≤ c.labour)
    (htech : q ≤ c.technology) (hen : q ≤ c.energy) :
    FeasibleOutput c q := by
  unfold FeasibleOutput maxFeasibleOutput
  omega

/-- Headline (PARTIAL as a stage, proved in-model): the
Wave I taxonomy has sixteen domains with four material
ones (Stage 1968 capstone composed); the machinery's
maximum feasible output is 2, matching
the Stage 1811 witness output value at labour 16; and the
operator's resource profile remains incomparable with the
bank's (Stage 1865), so productive capacity is not ordered
by institutional resources. -/
theorem productivePower1969_canonical_check_PARTIAL :
    allDomains.length = 16 ∧
      materialDomains.length = 4 ∧
      maxFeasibleOutput machineryCapacity = 2 ∧
      ProductionSavingDecision1811.productionOutput
          1 (1 / 2) (1 / 4) 1 16 1 = 2 ∧
      ¬ ResourceDominates bankResources registryResources ∧
      ¬ ResourceDominates registryResources bankResources := by
  refine ⟨power_taxonomy_capstone1968_PARTIAL.1, by decide,
    rfl, ProductionSavingDecision1811.headline_witness.1,
    institutionalControlResources1865_PARTIAL.2.2.1,
    institutionalControlResources1865_PARTIAL.2.2.2.1⟩

/-- Witness (Test A): output 2 is feasible for the canonical
machinery and output 3 is not; the headline bound is
applied, not merely stated. -/
theorem witness_1969 :
    FeasibleOutput machineryCapacity 2 ∧
      ¬ FeasibleOutput machineryCapacity 3 ∧
      machineryCapacity.labour = 16 ∧
      machineryOperator = registry := by
  refine ⟨feasible_of_within_bounds machineryCapacity 2
      (by decide) (by decide) (by decide) (by decide),
    ?_, rfl, rfl⟩
  intro h
  have hle := (feasible_bounded_by_each_input
    machineryCapacity 3 h).1
  exact absurd hle (by decide)

/-- NEGATIVE (Test B, dropped hypothesis: energy supply).
The same machinery with energy removed produces nothing,
however much labour and technology it holds; likewise with
technology removed. Essential inputs do not substitute.
This is the Nat counterpart of Stage 1811's zero-compute
restatement NEGATIVE, composed below. -/
theorem essential_input_removed_NEGATIVE :
    maxFeasibleOutput
        { machineryCapacity with energy := 0 } = 0 ∧
      maxFeasibleOutput
        { machineryCapacity with technology := 0 } = 0 ∧
      ProductionSavingDecision1811.productionOutput
          1 (1 / 2) (1 / 4) 1 16 0 = 0 := by
  refine ⟨rfl, rfl,
    ProductionSavingDecision1811.restatement_NEGATIVE.1⟩

/-- Hollow audit (Test D): total input stock is not
productive power. Two capacities with equal input totals
have different maximum feasible outputs, so no headline
conclusion is a sum of fields unfolded. -/
theorem capacity_total_not_power_hollow :
    (⟨MaterialAsset.machinery, 16, 0, 0, 2⟩ :
        ProductiveCapacity).labour +
        (⟨MaterialAsset.machinery, 16, 0, 0, 2⟩ :
          ProductiveCapacity).energy =
      (⟨MaterialAsset.machinery, 8, 0, 8, 2⟩ :
        ProductiveCapacity).labour +
        (⟨MaterialAsset.machinery, 8, 0, 8, 2⟩ :
          ProductiveCapacity).energy ∧
      maxFeasibleOutput
          ⟨MaterialAsset.machinery, 16, 4, 0, 2⟩ = 0 ∧
      maxFeasibleOutput machineryCapacity = 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- General headline (Stage 1969, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `productivePower1969_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem productivePower1969_PARTIAL (c : ProductiveCapacity) (q : Nat) :
    FeasibleOutput c q ↔
      q ≤ c.outputCap ∧ q ≤ c.labour ∧ q ≤ c.technology ∧ q ≤ c.energy :=
  ⟨feasible_bounded_by_each_input c q,
   fun h => feasible_of_within_bounds c q h.1 h.2.1 h.2.2.1 h.2.2.2⟩

#print axioms MaterialPower.taxonomy1968_bridge_witness
#print axioms MaterialPower.taxonomy1968_bridge_leg_drop_NEGATIVE
#print axioms MaterialPower.taxonomy1968_bridge_not_supplied_hollow
#print axioms MaterialPower.productivePower1969_canonical_check_PARTIAL
#print axioms MaterialPower.productivePower1969_PARTIAL
#print axioms MaterialPower.essential_input_removed_NEGATIVE
#print axioms MaterialPower.witness_1969

end MaterialPower
