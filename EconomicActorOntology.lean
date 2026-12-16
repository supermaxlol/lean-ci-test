/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdState

/-!
# Economic actor ontology (Stage 1517)

TEER roadmap 1517--1616, Stage 1517: `EconomicActorOntology`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ActorLedger` and `totalActorClaims` / `actorSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hdue_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `HouseholdState.wealth_sum`)
* `witness_concrete` (concrete headline instance)

**Supplied:** typed claim totals by actor kind.
**Derived:** aggregate claims, slack over obligations, NEGATIVE.


**Built on.** `HouseholdState.wealth_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- Concrete valid economy for the witness and the NEGATIVE. One
household type holds all of the capital stock `50`. -/
def witnessEconomy : HouseholdState.Economy (Fin 1) where
  hh := fun _ => ⟨1, 50, 1, 1, 1 / 2, 1 / 2⟩
  K := 50

theorem witnessEconomy_valid : witnessEconomy.Valid where
  hh_valid := fun _ => ⟨by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy], by norm_num [witnessEconomy],
    by norm_num [witnessEconomy]⟩
  K_pos := by norm_num [witnessEconomy]
  simplex := ⟨fun _ => by norm_num [witnessEconomy, HouseholdState.shares],
    by norm_num [witnessEconomy, HouseholdState.shares]⟩
  wealth_eq := fun _ => by norm_num [witnessEconomy]

/-- NEGATIVE: same valid economy and same link, with `hdue` dropped.
Obligations due `60` exceed capital `50`, and slack is not positive. -/
theorem hdue_drop_NEGATIVE :
    witnessEconomy.Valid ∧
      totalActorClaims ⟨10, 10, 10, 10, 10, 60⟩ =
        ∑ i, (witnessEconomy.hh i).wealth ∧
      ¬ (⟨10, 10, 10, 10, 10, 60⟩ : ActorLedger).obligationsDue <
        witnessEconomy.K ∧
      ¬ 0 < actorSlack ⟨10, 10, 10, 10, 10, 60⟩ := by
  have hlink : totalActorClaims ⟨10, 10, 10, 10, 10, 60⟩ =
      ∑ i, (witnessEconomy.hh i).wealth := by
    norm_num [totalActorClaims, witnessEconomy, Fin.sum_univ_one]
  refine ⟨witnessEconomy_valid, hlink, ?_, ?_⟩ <;>
    norm_num [actorSlack, totalActorClaims, witnessEconomy]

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

theorem headline {I : Type*} [Fintype I] (a : ActorLedger)
    (E : HouseholdState.Economy I) (hE : E.Valid)
    (hlink : totalActorClaims a = ∑ i, (E.hh i).wealth)
    (hdue : a.obligationsDue < E.K) : 0 < actorSlack a := by
  have h := HouseholdState.wealth_sum E hE
  rw [slack_pos_iff]
  linarith

theorem witness_concrete :
    witnessEconomy.Valid ∧
      totalActorClaims ⟨10, 10, 10, 10, 10, 40⟩ =
        ∑ i, (witnessEconomy.hh i).wealth ∧
      (⟨10, 10, 10, 10, 10, 40⟩ : ActorLedger).obligationsDue <
        witnessEconomy.K ∧
      0 < actorSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  have hlink : totalActorClaims ⟨10, 10, 10, 10, 10, 40⟩ =
      ∑ i, (witnessEconomy.hh i).wealth := by
    norm_num [totalActorClaims, witnessEconomy, Fin.sum_univ_one]
  have hdue : (⟨10, 10, 10, 10, 10, 40⟩ : ActorLedger).obligationsDue <
      witnessEconomy.K := by norm_num [witnessEconomy]
  exact ⟨witnessEconomy_valid, hlink, hdue,
    headline _ witnessEconomy witnessEconomy_valid hlink hdue⟩

end

end EconomicActorOntology

#print axioms EconomicActorOntology.ActorLedger
#print axioms EconomicActorOntology.totalActorClaims
#print axioms EconomicActorOntology.actorSlack
#print axioms EconomicActorOntology.total_eq
#print axioms EconomicActorOntology.slack_pos_iff
#print axioms EconomicActorOntology.slack_nonneg_of_due_le_total
#print axioms EconomicActorOntology.hdue_drop_NEGATIVE
#print axioms EconomicActorOntology.headline
#print axioms EconomicActorOntology.witness_concrete
#print axioms EconomicActorOntology.witnessEconomy
#print axioms EconomicActorOntology.witnessEconomy_valid
