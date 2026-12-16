/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution

/-!
# Economic actor ontology (Stage 1517)

TEER roadmap 1517--1616, Stage 1517: `EconomicActorOntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ActorLedger` and `totalActorClaims` / `actorSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** typed claim totals by actor kind.
**Derived:** aggregate claims, slack over obligations, NEGATIVE.

**Built on.** `OwnershipDistribution.total_wealth`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim that actor kinds are legally recognised anywhere. Witness numbers are stated numbers, not measurements.
-/

namespace EconomicActorOntology

noncomputable section

structure ActorLedger where
  /-- claims held by households. -/
  householdClaims : ℝ
  /-- claims held by firms. -/
  firmClaims : ℝ
  /-- claims held by cooperatives. -/
  cooperativeClaims : ℝ
  /-- claims held by public institutions. -/
  publicClaims : ℝ
  /-- claims held by autonomous agents. -/
  autonomousClaims : ℝ
  /-- obligations currently due. -/
  obligationsDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalActorClaims (a : ActorLedger) : ℝ :=
  a.householdClaims + a.firmClaims + a.cooperativeClaims + a.publicClaims + a.autonomousClaims

/-- Aggregate minus the final due quantity. -/
def actorSlack (a : ActorLedger) : ℝ :=
  totalActorClaims a - a.obligationsDue

theorem total_eq (a : ActorLedger) :
    totalActorClaims a = a.householdClaims + a.firmClaims + a.cooperativeClaims + a.publicClaims + a.autonomousClaims := rfl

theorem slack_pos_iff (a : ActorLedger) :
    0 < actorSlack a ↔ a.obligationsDue < totalActorClaims a := by
  unfold actorSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ActorLedger)
    (h : a.obligationsDue ≤ totalActorClaims a) : 0 ≤ actorSlack a := by
  unfold actorSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < totalActorClaims ⟨10, 10, 10, 10, 10, 60⟩ ∧ actorSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [totalActorClaims, actorSlack]; norm_num

inductive ActorKind where
  | household
  | firm
  | cooperative
  | publicInstitution
  | autonomousAgent

/-- Claims are read by kind; kinds are distinct constructors, not numbers. -/
def claimsOfKind (a : ActorLedger) : ActorKind → ℝ
  | .household => a.householdClaims
  | .firm => a.firmClaims
  | .cooperative => a.cooperativeClaims
  | .publicInstitution => a.publicClaims
  | .autonomousAgent => a.autonomousClaims

theorem household_ne_firm : ActorKind.household ≠ ActorKind.firm := by intro h; cases h

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    ∑ h : Unit, OwnershipDistribution.wealth (Function.const Unit 5) (Function.const Unit 1) 7 h = (∑ h : Unit, Function.const Unit 5 h) + 7 :=
  OwnershipDistribution.total_wealth (Function.const Unit 5) (Function.const Unit 1) 7 (by simp)

theorem headline (a : ActorLedger) (h : a.obligationsDue < totalActorClaims a) :
    0 < actorSlack a ∧ ∑ h : Unit, OwnershipDistribution.wealth (Function.const Unit 5) (Function.const Unit 1) 7 h = (∑ h : Unit, Function.const Unit 5 h) + 7 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < actorSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ actorSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [totalActorClaims, actorSlack]; norm_num

end

end EconomicActorOntology

#print axioms EconomicActorOntology.ActorLedger
#print axioms EconomicActorOntology.totalActorClaims
#print axioms EconomicActorOntology.actorSlack
#print axioms EconomicActorOntology.total_eq
#print axioms EconomicActorOntology.slack_pos_iff
#print axioms EconomicActorOntology.slack_nonneg_of_due_le_total
#print axioms EconomicActorOntology.positive_total_negative_slack_NEGATIVE
#print axioms EconomicActorOntology.cited_leg
#print axioms EconomicActorOntology.headline
#print axioms EconomicActorOntology.witness_concrete
