/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GateControlConcentration1866

/-!
# Access rent mechanics (Stage 1867)

Plan objective (Phase H): model economic benefits arising from
control over scarce access infrastructure, investigating the
conditions under which gatekeeping generates rents rather than
assuming every access restriction generates an economic rent.
The headline is therefore an exact characterization, not an
assumption: rent is positive if and only if the gate is
essential (no eligible route without it, in the Stage 1834
sense), no alternative route exists, the fee exceeds the cost
of operating the gate, and users actually pass. Drop any one
condition and rent is zero -- a restriction with an alternative,
a fee that only recovers cost, or a gate nobody uses generates
no rent in-model, however restrictive it looks.

Rent accrues to the gate controller without ownership of the
underlying productive asset: on the common path the farmer is
claimant of the herd claim (Stage 1813 canonical objects), the
bank controls the critical financing gate (Stages 1834, 1866),
and rent raises the bank's wealth stock (Stage 1865 profile),
closing the W -> infrastructure control -> access authority ->
W' leg of the converter before rule influence (Stage 1868).

Overlap audit (exact): Stage 1866 `canonicalGateControl` /
`gateCount`, Stage 1834 `criticalGateIdentification1834_PARTIAL`
/ `bypass_destroys_criticality_NEGATIVE`, Stage 1865
`bankResources`, Phase A `herdClaim` / `farmer` composed.
Earlier repo rent results (`TiedBottleneckRentAllocation`
Stage 1160: tied grid/compute bottleneck rent pinned in
aggregate over supplied capacities and shadow prices) concern
rent to owners of productive capacity; access rent here is
rent to a gate controller who owns no underlying asset -- a
different ontology, bridged by the bottleneck idea only, not
imported or identified. Superseded index draft
`WealthMaintenance1867`: 0 keep as-is.

**Status: PARTIAL.** Fee, cost and user count stipulated;
demand response, fee-setting behaviour and welfare effects not
modelled; essentiality proved in-model only for the canonical
financing gate. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Economics of one access gate: fee charged per user, cost of
operating the gate per user, number of users, whether the gate
is essential (separates entry from the activity, Stage 1834)
and whether an alternative route exists. -/
structure AccessGateEconomics where
  fee : Nat
  cost : Nat
  users : Nat
  essential : Bool
  hasAlternative : Bool
  deriving DecidableEq, Repr

/-- Rent per user: the fee-cost margin, but only when the gate
is essential and no alternative route exists. Otherwise the
margin is competed or routed away and rent is zero. -/
def rentPerUser (g : AccessGateEconomics) : Nat :=
  if g.essential = true ∧ g.hasAlternative = false then
    g.fee - g.cost
  else 0

/-- Total access rent over all users. -/
def accessRent (g : AccessGateEconomics) : Nat :=
  rentPerUser g * g.users

/-- The four rent conditions, named so the characterization
below is a theorem about them, not a definition of rent. -/
def RentConditions (g : AccessGateEconomics) : Prop :=
  g.essential = true ∧ g.hasAlternative = false ∧
    g.cost < g.fee ∧ 0 < g.users

/-- Headline (PARTIAL as a stage, proved in-model): access rent
is positive if and only if all four conditions hold --
essential gate, no alternative, fee above cost, users present.
Gatekeeping does not automatically generate rent; scarcity of
the route and a margin over cost do, jointly. -/
theorem accessRentMechanics1867_PARTIAL (g : AccessGateEconomics) :
    0 < accessRent g ↔ RentConditions g := by
  unfold accessRent rentPerUser RentConditions
  constructor
  · intro h
    by_cases hcond : g.essential = true ∧ g.hasAlternative = false
    · simp only [hcond] at h
      have hfee : g.cost < g.fee := by
        by_contra hle
        have hz : g.fee - g.cost = 0 := by omega
        rw [hz] at h
        simp at h
      have husers : 0 < g.users := by
        by_contra hle
        have hz : g.users = 0 := by omega
        rw [hz] at h
        simp at h
      exact ⟨hcond.1, hcond.2, hfee, husers⟩
    · simp only [hcond] at h
      simp at h
  · rintro ⟨hess, halt, hfee, husers⟩
    have hcond : g.essential = true ∧ g.hasAlternative = false :=
      ⟨hess, halt⟩
    simp only [hcond]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hfee) husers

/-- Canonical financing-gate economics on the common path:
essential (Stage 1834 criticality), no alternative route, fee
5 against cost 2, four users. Rent is 3 per user, 12 total. -/
def canonicalFinancingGateEconomics : AccessGateEconomics :=
  ⟨5, 2, 4, true, false⟩

/-- Wealth after rent: the W' leg of the converter. Rent raises
the controller's wealth stock; other components unchanged. -/
def wealthAfterRent (r : ControlResources)
    (g : AccessGateEconomics) : ControlResources :=
  ⟨r.wealth + accessRent g, r.orgCapacity, r.infoStock,
    r.infraControl⟩

/-- Witness (Test A): canonical rent is 12, it accrues to the
bank as controller of the critical financing gate while the
farmer -- not the bank -- is claimant of the herd claim, and
the bank's wealth rises 10 -> 22 with no productive-asset
ownership anywhere in the leg. -/
theorem witness_1867 :
    accessRent canonicalFinancingGateEconomics = 12 ∧
      RentConditions canonicalFinancingGateEconomics ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank ∧
      herdClaim.claimant = farmer ∧
      (wealthAfterRent bankResources
        canonicalFinancingGateEconomics).wealth = 22 ∧
      bankResources.wealth <
        (wealthAfterRent bankResources
          canonicalFinancingGateEconomics).wealth := by
  refine ⟨by decide, ⟨rfl, rfl, by decide, by decide⟩,
    criticalGateIdentification1834_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.2.2.1, rfl, by decide,
    by decide⟩

/-- NEGATIVE (Test B, dropped conditions, one at a time). An
alternative route destroys rent at the same fee and cost
(composing Stage 1834: the bypass that destroys criticality is
the alternative that destroys rent); a fee equal to cost is
cost recovery, not rent; a non-essential gate and an unused
gate each earn zero. Not every access restriction generates
an economic rent. -/
theorem restriction_not_always_rent_NEGATIVE :
    accessRent ⟨5, 2, 4, true, true⟩ = 0 ∧
      accessRent ⟨2, 2, 4, true, false⟩ = 0 ∧
      accessRent ⟨5, 2, 4, false, false⟩ = 0 ∧
      accessRent ⟨5, 2, 0, true, false⟩ = 0 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8 ∧
      accessRent canonicalFinancingGateEconomics = 12 := by
  refine ⟨by decide, by decide, by decide, by decide,
    bypass_destroys_criticality_NEGATIVE.2, by decide⟩

-- Hollow audit (Test D): rent is not the fee, and not the
-- margin, renamed. The same fee-cost margin yields rent 12 or
-- rent 0 depending only on route structure, and the
-- characterization theorem is an iff over independently stated
-- conditions, so no leg of the headline is a field unfolded.
theorem rent_not_margin_hollow :
    canonicalFinancingGateEconomics.fee -
        canonicalFinancingGateEconomics.cost = 3 ∧
      accessRent ⟨5, 2, 4, true, true⟩ = 0 ∧
      accessRent canonicalFinancingGateEconomics = 12 ∧
      (0 < accessRent ⟨5, 2, 4, true, true⟩ ↔
        RentConditions ⟨5, 2, 4, true, true⟩) := by
  refine ⟨by decide, by decide, by decide,
    accessRentMechanics1867_PARTIAL ⟨5, 2, 4, true, true⟩⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.accessRentMechanics1867_PARTIAL
#print axioms InstitutionalAccessControl.witness_1867
#print axioms InstitutionalAccessControl.restriction_not_always_rent_NEGATIVE
#print axioms InstitutionalAccessControl.rent_not_margin_hollow
