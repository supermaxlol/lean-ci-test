/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdPlan

/-!
# Household decision correspondence (Stage 1557)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1557: `HouseholdDecisionCorrespondence`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive household labour, consumption, saving, portfolio and ownership decisions from budgets and preferences.

Overlap: landed `HouseholdPlan`, `HouseholdBestResponseCorrespondence` and `HouseholdSaving` already derive household decisions; this file is a bridge/interface layer joining a scalar budget split to the landed consumption identity. Preferences are not re-derived here.

**Results.**

* `consumptionOf`
* `budget_identity`
* `consumption_le_income`
* `dissaving_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** income, saving, and the return, wage, hours and asset paths in the cited leg.
**Derived:** consumption, the budget identity, the saving bound, and the NEGATIVE.

**Built on.** `HouseholdPlan`: `HouseholdPlan.cons_eq`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the stated saving choice is optimal, that preferences are known, or that credit is available. Witness numbers are stated numbers, not measurements.
-/

namespace HouseholdDecisionCorrespondence

noncomputable section

def consumptionOf (income saving : ℝ) : ℝ := income - saving

theorem budget_identity (income saving : ℝ) :
    consumptionOf income saving + saving = income := by
  unfold consumptionOf; ring

theorem consumption_le_income (income saving : ℝ) (h : 0 ≤ saving) :
    consumptionOf income saving ≤ income := by
  unfold consumptionOf; linarith

/-- NEGATIVE: negative saving pushes consumption above income; the
budget identity records borrowing, it does not forbid it. -/
theorem dissaving_NEGATIVE :
    consumptionOf 100 (-20) = 120 ∧ 100 < consumptionOf 100 (-20) := by
  unfold consumptionOf; norm_num

/-- Cited landed leg: household consumption equals asset and labour
income minus next assets (`HouseholdPlan.cons_eq`), cited whole. -/
theorem cited_leg (R wage hours a : ℕ → ℝ) (t : ℕ) :
    HouseholdPlan.cons R wage hours a t =
      R t * a t + wage t * hours t - a (t + 1) :=
  HouseholdPlan.cons_eq R wage hours a t

theorem headline (R wage hours a : ℕ → ℝ) (t : ℕ)
    (income saving : ℝ) (h : 0 ≤ saving) :
    consumptionOf income saving ≤ income ∧
    HouseholdPlan.cons R wage hours a t =
      R t * a t + wage t * hours t - a (t + 1) :=
  ⟨consumption_le_income income saving h, cited_leg R wage hours a t⟩

theorem witness_concrete :
    consumptionOf 100 25 = 75 ∧ consumptionOf 100 25 + 25 = 100 := by
  unfold consumptionOf; norm_num

#print axioms HouseholdDecisionCorrespondence.consumptionOf
#print axioms HouseholdDecisionCorrespondence.budget_identity
#print axioms HouseholdDecisionCorrespondence.consumption_le_income
#print axioms HouseholdDecisionCorrespondence.dissaving_NEGATIVE
#print axioms HouseholdDecisionCorrespondence.cited_leg
#print axioms HouseholdDecisionCorrespondence.headline
#print axioms HouseholdDecisionCorrespondence.witness_concrete

end

end HouseholdDecisionCorrespondence
