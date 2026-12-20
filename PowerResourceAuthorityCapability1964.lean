/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerTargetAndDomain1963

/-!
# Power resource, authority, capability (Stage 1964, Wave I)

Plan: separate resources, capabilities and formal authority.
Part I: a resource supports exercise; a capability is what an
actor can potentially do; authority is an institutionally
recognised right to decide. Wealth without legal authority,
authority without enforcement capacity, and platform control
without asset ownership must all be representable. Required
results 3 (formal authority and practical control can differ)
and 5 (one resource supports several forms of power) live here;
resource possession alone does not imply power over another.

Overlap audit (exact): authority is bridged to Stage 1845
`Controls`/`canonicalMatrix`/`Power` -- formal authority over a
pipeline function is exactly matrix control, not a second
authority type. Resources reuse canonical `Asset`/`herd`;
holders reuse Stage 1962 `Agent`. `Capability` and `Endowment`
are new: no earlier module separates the three coordinates.

**Status: PARTIAL.** Separation proved in-model on stipulated
endowments; derivation of capabilities/authorities from law,
ownership or technology is OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- A capability: holder agent, action index, domain. Potential,
not exercise (Stage 1965). -/
structure Capability where
  holder : Agent
  action : Nat
  domain : PowerDomain
  deriving DecidableEq, Repr

/-- An endowment: three separate coordinates. Holding a resource
puts nothing in the capability or authority coordinate. -/
structure Endowment where
  resources : List Asset
  capabilities : List Capability
  authorityFunctions : List Power
  deriving DecidableEq, Repr

/-- Formal authority bridge: an institution agent has formal
authority over a pipeline function exactly when Stage 1845's
canonical matrix assigns it that function. -/
def hasFormalAuthority (i : Institution) (p : Power) : Prop :=
  Controls canonicalMatrix i p

instance (i : Institution) (p : Power) :
    Decidable (hasFormalAuthority i p) :=
  inferInstanceAs (Decidable (Controls canonicalMatrix i p))

/-- The farmer's endowment: the herd resource and a productive
capability, no formal authority functions. -/
def farmerEndowment : Endowment :=
  ⟨[herd], [⟨farmerAgent, 1, PowerDomain.productive⟩], []⟩

/-- The rule authority's endowment: amendment authority, no
resources and no practical capability coordinate filled. -/
def ruleAuthorityEndowment : Endowment :=
  ⟨[], [], [Power.amendment]⟩

/-- One resource, several supported capabilities: the herd
supports productive, ownership and financial capabilities
(required result 5). -/
def herdSupportedCapabilities : List Capability :=
  [⟨farmerAgent, 1, PowerDomain.productive⟩,
    ⟨farmerAgent, 2, PowerDomain.ownership⟩,
    ⟨farmerAgent, 3, PowerDomain.financial⟩]

/-- Headline (PARTIAL as a stage): resource, capability and
authority coordinates vary independently on the canonical path;
the bank has formal authorization authority (Stage 1845 bridge)
while the farmer, holding the herd, has none; the rule
authority holds amendment authority with empty resource and
capability coordinates (required result 3). -/
theorem resource_authority_capability1964_PARTIAL :
    herd ∈ farmerEndowment.resources ∧
      farmerEndowment.authorityFunctions = [] ∧
      hasFormalAuthority bank Power.authorization ∧
      ¬ hasFormalAuthority bank Power.recognition ∧
      hasFormalAuthority ruleAuthority Power.amendment ∧
      ruleAuthorityEndowment.resources = [] ∧
      ruleAuthorityEndowment.capabilities = [] ∧
      herdSupportedCapabilities.length = 3 := by
  exact ⟨by decide, rfl, witness_1845.2.1,
    canonical_matrix_coverage.2.2.2.2.2.2.2.2.2.2.1,
    witness_1845.2.2.2.2.1, rfl, rfl, rfl⟩

/-- Witness (Test A): applies the headline; the three
herd-supported capabilities lie in three distinct domains. -/
theorem witness_1964 :
    herdSupportedCapabilities.map Capability.domain =
        [PowerDomain.productive, PowerDomain.ownership,
          PowerDomain.financial] ∧
      hasFormalAuthority bank Power.authorization ∧
      bankFinanceRelation.domain = PowerDomain.financial :=
  ⟨rfl, resource_authority_capability1964_PARTIAL.2.2.1,
    power_target_domain1963_PARTIAL.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped leg: authority coordinate; Part
VII negative). Same model: resource possession does not create
authority -- the farmer holds the herd and a capability yet the
authority coordinate is empty, and no endowment coordinate
implies another. -/
theorem resource_not_authority_NEGATIVE :
    herd ∈ farmerEndowment.resources ∧
      farmerEndowment.capabilities ≠ [] ∧
      farmerEndowment.authorityFunctions = [] ∧
      ruleAuthorityEndowment.authorityFunctions ≠ [] ∧
      ruleAuthorityEndowment.resources = [] ∧
      ¬ hasFormalAuthority registry Power.amendment := by
  exact ⟨by decide, by decide, rfl, by decide, rfl,
    canonical_matrix_coverage.2.2.2.2.2.2.2.2.2.1⟩

/-- Hollow audit (Test D): coordinates are computed list
contents; adding an authority function changes the endowment,
and formal authority flips across institutions for one
function. -/
theorem endowment_not_supplied_hollow :
    farmerEndowment ≠
      ⟨[herd], [⟨farmerAgent, 1, PowerDomain.productive⟩],
        [Power.authorization]⟩ ∧
      hasFormalAuthority bank Power.authorization ∧
      ¬ hasFormalAuthority registry Power.authorization := by
  refine ⟨by decide, witness_1845.2.1, by decide⟩

#print axioms PowerArchitecture.resource_authority_capability1964_PARTIAL
#print axioms PowerArchitecture.resource_not_authority_NEGATIVE
#print axioms PowerArchitecture.witness_1964

end PowerArchitecture
