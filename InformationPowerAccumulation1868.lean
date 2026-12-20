/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AccessRentMechanics1867

/-!
# Information power accumulation (Stage 1868)

Plan objective (Phase H): formalize accumulation of
information, classification and organizational capability. This
closes the extended converter of the plan on the one common
path:

  W -> information and infrastructure control -> access
  authority -> rule influence -> W'

with each leg composed from its stage: wealth converted into
infrastructure control (1865), gate control counted and the
financing gate route-critical (1866, 1834), access rent raising
the controller's wealth above its starting stock despite the
conversion spend (1867), and information stock accumulating
when inflow exceeds decay, raising classification capability
(info stock plus organizational capacity). The rule-influence
leg is stated honestly as a boundary: accumulated information
and rent-funded infrastructure do not by themselves confer
amendment power -- the registry holds the largest information
stock and zero amendment assignments, the rule authority holds
amendment (Stage 1851) -- so conversion into rule-writing
influence remains Phase I (Stage 1869), not assumed here.

Overlap audit (exact): Stage 1865 `convertWealthToInfra` /
`bankResources` / `registryResources`, Stage 1866 `gateCount`,
Stage 1867 `accessRent` / `wealthAfterRent` /
`canonicalFinancingGateEconomics`, Stage 1851 `dimensionCount`
/ `canonical_concentration`, Stage 1834
`criticalGateIdentification1834_PARTIAL` composed. Earlier repo
information/classification results in the Phase B rebuild
(1823-1826 modular classification) concern classification of
claims under rule versions, not accumulation of an actor's
information stock; bridged by subject, not identified.
Superseded index draft `WealthCapstone1868`: 0 keep as-is.

**Status: PARTIAL.** Inflow/decay stipulated; where information
comes from, classification accuracy and conversion into rule
influence (Phase I) not modelled. Counts 0/2/10 unchanged. No
publish/merge/push.
-/

namespace InstitutionalAccessControl

/-- One period of information accumulation: stock rises by
inflow, falls by decay (obsolescence, staff loss, record
rot). Other resource components unchanged. -/
def accumulateInfo (r : ControlResources) (inflow decay : Nat) :
    ControlResources :=
  ⟨r.wealth, r.orgCapacity, r.infoStock + inflow - decay,
    r.infraControl⟩

/-- Accumulation iterated over periods. -/
def accumulateSteps (r : ControlResources) (inflow decay : Nat) :
    Nat → ControlResources
  | 0 => r
  | n + 1 => accumulateInfo (accumulateSteps r inflow decay n)
      inflow decay

/-- Classification capability: information stock made usable by
organizational capacity. Neither component alone is the
capability (hollow audit below). -/
def classificationCapability (r : ControlResources) : Nat :=
  r.infoStock + r.orgCapacity

/-- Closed form: when inflow covers decay, after `n` periods
the information stock is the initial stock plus `n` times the
net inflow. Accumulation is arithmetic, proved by induction,
not asserted. -/
theorem accumulate_info_closed_form (r : ControlResources)
    (inflow decay n : Nat) (h : decay ≤ inflow) :
    (accumulateSteps r inflow decay n).infoStock =
      r.infoStock + n * (inflow - decay) := by
  induction n with
  | zero => simp [accumulateSteps]
  | succ k ih =>
    show (accumulateInfo (accumulateSteps r inflow decay k)
        inflow decay).infoStock = _
    unfold accumulateInfo
    simp only
    rw [ih]
    have hexp : (k + 1) * (inflow - decay) =
        k * (inflow - decay) + (inflow - decay) := Nat.succ_mul k _
    omega

/-- Accumulation leaves organizational capacity unchanged:
information inflow is not organizational building. -/
theorem accumulate_org (r : ControlResources) (inflow decay : Nat) :
    ∀ n : Nat, (accumulateSteps r inflow decay n).orgCapacity =
      r.orgCapacity
  | 0 => rfl
  | n + 1 => accumulate_org r inflow decay n

/-- Net-positive inflow strictly grows classification
capability over any positive number of periods. -/
theorem capability_grows (r : ControlResources)
    (inflow decay n : Nat) (h : decay < inflow) (hn : 0 < n) :
    classificationCapability r <
      classificationCapability (accumulateSteps r inflow decay n) := by
  unfold classificationCapability
  have hinfo := accumulate_info_closed_form r inflow decay n
    (Nat.le_of_lt h)
  have horg : (accumulateSteps r inflow decay n).orgCapacity =
      r.orgCapacity := accumulate_org r inflow decay n
  rw [hinfo, horg]
  have hpos : 0 < n * (inflow - decay) :=
    Nat.mul_pos hn (Nat.sub_pos_of_lt h)
  omega

/-- Rule influence on the common path, measured as Stage 1851
amendment assignments. Information accumulation does not move
this count; Phase I must model that conversion. -/
def ruleInfluence (i : Institution) : Nat :=
  dimensionCount canonicalMatrix i [Power.amendment]

/-- Headline (PARTIAL as a stage, proved in-model): the full
converter chain on the common path. The bank converts 4 wealth
into infrastructure (infra 5 -> 9, Stage 1865), controls two
gates including the route-critical financing gate (1866,
1834), earns rent 12 (1867) and ends with wealth 18, above its
starting 10 -- W' > W through gate control, without owning
the herd claim. Simultaneously the registry accumulates
information (stock 8 -> 18 over five periods at net +2) and
its classification capability rises, while rule influence
stays with the rule authority alone. -/
theorem informationPowerAccumulation1868_PARTIAL :
    (convertWealthToInfra bankResources 4).infraControl = 9 ∧
      gateCount canonicalGateControl bank = 2 ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      accessRent canonicalFinancingGateEconomics = 12 ∧
      (wealthAfterRent (convertWealthToInfra bankResources 4)
        canonicalFinancingGateEconomics).wealth = 18 ∧
      bankResources.wealth <
        (wealthAfterRent (convertWealthToInfra bankResources 4)
          canonicalFinancingGateEconomics).wealth ∧
      herdClaim.claimant = farmer ∧
      (accumulateSteps registryResources 3 1 5).infoStock = 18 ∧
      classificationCapability registryResources <
        classificationCapability
          (accumulateSteps registryResources 3 1 5) ∧
      ruleInfluence ruleAuthority = 1 ∧
      ruleInfluence bank = 0 ∧
      ruleInfluence registry = 0 := by
  refine ⟨by decide, by decide,
    criticalGateIdentification1834_PARTIAL.1, by decide, by decide,
    by decide, rfl, by decide,
    capability_grows registryResources 3 1 5 (by decide)
      (by decide),
    by decide, by decide, by decide⟩

/-- Witness (Test A): closed form applied -- registry
information after five periods is 8 + 5 * (3 - 1) = 18 by the
induction theorem, and capability rises 13 -> 23. -/
theorem witness_1868 :
    (accumulateSteps registryResources 3 1 5).infoStock =
        registryResources.infoStock + 5 * (3 - 1) ∧
      classificationCapability registryResources = 13 ∧
      classificationCapability
          (accumulateSteps registryResources 3 1 5) = 23 := by
  refine ⟨accumulate_info_closed_form registryResources 3 1 5
    (by decide), by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypotheses: net-positive inflow,
and amendment authority). When decay meets or exceeds inflow
the stock does not grow however long accumulation runs; and
the registry's accumulated information -- the largest stock on
the path -- confers zero rule influence, while the bank's rent
and infrastructure likewise confer none. Information power is
not rule power; that conversion is Phase I's open leg. -/
theorem accumulation_not_rule_power_NEGATIVE :
    (accumulateSteps registryResources 1 1 5).infoStock =
        registryResources.infoStock ∧
      (accumulateSteps registryResources 1 3 2).infoStock ≤
        registryResources.infoStock ∧
      registryResources.infoStock > bankResources.infoStock ∧
      ruleInfluence registry = 0 ∧
      ruleInfluence bank = 0 ∧
      dimensionCount canonicalMatrix ruleAuthority
          [Power.amendment] = 1 ∧
      ¬ ResourceDominates registryResources bankResources := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    canonical_concentration.2.2.2.2.2.2.2.1,
    institutionalControlResources1865_PARTIAL.2.2.2.1⟩

-- Hollow audit (Test D): capability is not the information
-- field renamed. Equal information stocks with different
-- organizational capacity give different capability, and equal
-- capability can hide opposite compositions.
theorem capability_not_info_field_hollow :
    classificationCapability ⟨0, 0, 10, 0⟩ = 10 ∧
      classificationCapability ⟨0, 5, 10, 0⟩ = 15 ∧
      classificationCapability ⟨0, 10, 0, 0⟩ =
        classificationCapability ⟨0, 0, 10, 0⟩ ∧
      (⟨0, 10, 0, 0⟩ : ControlResources).infoStock ≠
        (⟨0, 0, 10, 0⟩ : ControlResources).infoStock := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.accumulate_info_closed_form
#print axioms InstitutionalAccessControl.capability_grows
#print axioms InstitutionalAccessControl.informationPowerAccumulation1868_PARTIAL
#print axioms InstitutionalAccessControl.witness_1868
#print axioms InstitutionalAccessControl.accumulation_not_rule_power_NEGATIVE
#print axioms InstitutionalAccessControl.capability_not_info_field_hollow
