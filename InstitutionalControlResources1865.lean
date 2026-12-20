/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalChecksAndBalances1852
import GateNetworkComposition1836

/-!
# Institutional control resources (Stage 1865)

Plan objective (Phase H, wealth and control-infrastructure
accumulation): represent economic and organizational resources
available to institutional actors. This opens the extended
wealth-to-power converter of the plan,

  W -> information and infrastructure control -> access authority
    -> rule influence -> W',

whose later legs are Stages 1866-1868. Here only the resource
stock and its first conversion leg (wealth spent into
infrastructure control) are formalized, on the one common path:
the five canonical holders of Stage 1845 (registry, verifierInst,
bank, auditorInst, ruleAuthority) with the canonical matrix and
checks-and-balances of Stages 1851-1852 unchanged.

Resources are a four-component profile (wealth, organizational
capacity, information stock, infrastructure control), not a
scalar: the headline shows registry and bank are incomparable
(bank wealthier, registry better informed), so no single total
orders institutional power. Conversion is budget-bound: spending
wealth into infrastructure preserves the profile total and cannot
exceed wealth held; unaffordable conversion is the identity, so
control is not created from nothing.

Overlap audit (exact): Stage 1845 `canonicalHolders` /
`canonicalMatrix`, Stage 1851 `gamma_canonical`, Stage 1852
`canonical_checks_and_balances` composed, not redefined. Earlier
repo wealth results (`EndogenousWealthDistribution.wealthOf`,
share-times-value over supplied shares; `PowerConcentration`
ratio dynamics over supplied weights) are a different ontology
(ownership shares, not institutional resource profiles) and are
not imported or identified. Superseded index draft
`WealthInfrastructure1865` (batch1861-1868): 0 keep as-is;
registered-share conservation is not this stage's objective.

**Status: PARTIAL.** Profiles are stipulated stocks on the
canonical path; how wealth is earned, prices of conversion and
real organizational data are not modelled (rent leg is Stage
1867, information accumulation Stage 1868). Counts 0
closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.

-/

namespace InstitutionalAccessControl

/-- Resource profile of an institutional actor: economic wealth,
organizational capacity, information stock and infrastructure
control as four distinct stocks. Collapsing them into one scalar
is exactly what the headline refuses. -/
structure ControlResources where
  wealth : Nat
  orgCapacity : Nat
  infoStock : Nat
  infraControl : Nat
  deriving DecidableEq, Repr

/-- Total resources, for accounting only: equal totals do not
imply equal power (hollow audit below). -/
def totalResources (r : ControlResources) : Nat :=
  r.wealth + r.orgCapacity + r.infoStock + r.infraControl

/-- Componentwise dominance: at least as much of every resource. -/
def ResourceDominates (r s : ControlResources) : Prop :=
  s.wealth ≤ r.wealth ∧ s.orgCapacity ≤ r.orgCapacity ∧
    s.infoStock ≤ r.infoStock ∧ s.infraControl ≤ r.infraControl

/-- Canonical resource profiles on the common path. The bank is
the wealthiest holder and operates the critical financing gate
(Stage 1834); the registry holds the largest information stock
(observation/recording/recognition, Stage 1845); the auditor
controls no infrastructure. -/
def registryResources : ControlResources := ⟨2, 5, 8, 3⟩

def bankResources : ControlResources := ⟨10, 6, 4, 5⟩

def verifierResources : ControlResources := ⟨3, 4, 7, 1⟩

def auditorResources : ControlResources := ⟨2, 3, 6, 0⟩

def ruleAuthorityResources : ControlResources := ⟨1, 5, 5, 2⟩

/-- Resource profile of a canonical holder, by identity. -/
def canonicalResources (i : Institution) : ControlResources :=
  if i = registry then registryResources
  else if i = bank then bankResources
  else if i = verifierInst then verifierResources
  else if i = auditorInst then auditorResources
  else ruleAuthorityResources

/-- First converter leg: spend wealth to acquire infrastructure
control. Budget-bound: spending more than wealth held converts
nothing. -/
def convertWealthToInfra (r : ControlResources) (spend : Nat) :
    ControlResources :=
  if spend ≤ r.wealth then
    ⟨r.wealth - spend, r.orgCapacity, r.infoStock,
      r.infraControl + spend⟩
  else r

/-- Affordable conversion preserves the profile total: wealth is
transformed into control, not created or destroyed, in-model. -/
theorem convert_total_preserved (r : ControlResources) (spend : Nat)
    (h : spend ≤ r.wealth) :
    totalResources (convertWealthToInfra r spend) =
      totalResources r := by
  simp only [convertWealthToInfra, totalResources, h, ↓reduceIte]
  omega

/-- Affordable conversion strictly raises infrastructure control
when positive wealth is spent: the W -> infrastructure leg of the
converter actually moves the stock it names. -/
theorem convert_raises_infra (r : ControlResources) (spend : Nat)
    (h : spend ≤ r.wealth) (hpos : 0 < spend) :
    r.infraControl < (convertWealthToInfra r spend).infraControl := by
  simp only [convertWealthToInfra, h, ↓reduceIte]
  omega

/-- Headline (PARTIAL as a stage, proved in-model): on the common
path the bank is wealthier and controls more infrastructure than
the registry while the registry holds the larger information
stock, so neither dominates the other; the five holders' profiles
are the Stage 1845 holders under the Stage 1852 checks and
balances, with Gamma still 1/3 (Stage 1851) -- resource
asymmetry coexists with dispersed formal authority. -/
theorem institutionalControlResources1865_PARTIAL :
    bankResources.wealth > registryResources.wealth ∧
      registryResources.infoStock > bankResources.infoStock ∧
      ¬ ResourceDominates bankResources registryResources ∧
      ¬ ResourceDominates registryResources bankResources ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 := by
  refine ⟨by decide, by decide, ?_, ?_, gamma_canonical,
    canonical_checks_and_balances.1⟩
  · intro h
    have hle : (8 : Nat) ≤ 4 := h.2.2.1
    omega
  · intro h
    have hle : (10 : Nat) ≤ 2 := h.1
    omega

/-- Witness (Test A): the bank spends 4 of its 10 wealth into
infrastructure control on the common path; infra control rises
5 -> 9, wealth falls 10 -> 6, total is preserved, and the bank
remains the operator of the critical financing gate (Stage
1834) -- conversion leg applied, not merely defined. -/
theorem witness_1865 :
    (convertWealthToInfra bankResources 4).infraControl = 9 ∧
      (convertWealthToInfra bankResources 4).wealth = 6 ∧
      totalResources (convertWealthToInfra bankResources 4) =
        totalResources bankResources ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank := by
  refine ⟨by decide, by decide,
    convert_total_preserved bankResources 4 (by decide),
    criticalGateIdentification1834_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: affordability). Wealth
alone does not convert: attempting to spend more than wealth
held is the identity, so a wealthy-but-unconverted profile gains
no infrastructure control, and the auditor's zero infrastructure
control is not remedied by its information stock. Control must
be bought within budget or built; it is not implied by holding
another resource. -/
theorem unaffordable_conversion_NEGATIVE :
    convertWealthToInfra bankResources 11 = bankResources ∧
      (convertWealthToInfra bankResources 11).infraControl =
        bankResources.infraControl ∧
      auditorResources.infraControl = 0 ∧
      auditorResources.infoStock > bankResources.infoStock := by
  refine ⟨by decide, by decide, by decide, by decide⟩

-- Hollow audit (Test D): the total is not the power. Two profiles
-- with equal totals differ in every component that matters for
-- the converter, and the canonical registry/bank pair is
-- incomparable despite ordered totals, so no headline conclusion
-- is the total field unfolded.
theorem total_not_power_hollow :
    totalResources ⟨10, 0, 0, 0⟩ = totalResources ⟨0, 0, 0, 10⟩ ∧
      ¬ ResourceDominates ⟨10, 0, 0, 0⟩ ⟨0, 0, 0, 10⟩ ∧
      totalResources bankResources > totalResources registryResources ∧
      ¬ ResourceDominates bankResources registryResources := by
  refine ⟨by decide, ?_, by decide,
    institutionalControlResources1865_PARTIAL.2.2.1⟩
  intro h
  have hle : (10 : Nat) ≤ 0 := h.2.2.2
  omega

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.convert_total_preserved
#print axioms InstitutionalAccessControl.convert_raises_infra
#print axioms InstitutionalAccessControl.institutionalControlResources1865_PARTIAL
#print axioms InstitutionalAccessControl.witness_1865
#print axioms InstitutionalAccessControl.unaffordable_conversion_NEGATIVE
#print axioms InstitutionalAccessControl.total_not_power_hollow
