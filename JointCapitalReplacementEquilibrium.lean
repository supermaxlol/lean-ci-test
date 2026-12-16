/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapacityReplacement

/-!
# Joint capital replacement (Stage 1534)

TEER roadmap 1517--1616, Stage 1534: `JointCapitalReplacementEquilibrium`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `JointReplacement` and `jointTotal` / `jointSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** sector stocks and replacements.
**Derived:** joint total, slack over joint due, NEGATIVE.

**Built on.** `CapacityReplacement.gap_closed`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim sectors replace simultaneously in practice. Witness numbers are stated numbers, not measurements.
-/

namespace JointCapitalReplacementEquilibrium

noncomputable section

structure JointReplacement where
  /-- sector one stock. -/
  sectorOneStock : ℝ
  /-- sector two stock. -/
  sectorTwoStock : ℝ
  /-- sector one replacement. -/
  sectorOneReplacement : ℝ
  /-- sector two replacement. -/
  sectorTwoReplacement : ℝ
  /-- shared inputs. -/
  sharedInputs : ℝ
  /-- joint replacement due. -/
  jointDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def jointTotal (a : JointReplacement) : ℝ :=
  a.sectorOneStock + a.sectorTwoStock + a.sectorOneReplacement + a.sectorTwoReplacement + a.sharedInputs

/-- Aggregate minus the final due quantity. -/
def jointSlack (a : JointReplacement) : ℝ :=
  jointTotal a - a.jointDue

theorem total_eq (a : JointReplacement) :
    jointTotal a = a.sectorOneStock + a.sectorTwoStock + a.sectorOneReplacement + a.sectorTwoReplacement + a.sharedInputs := rfl

theorem slack_pos_iff (a : JointReplacement) :
    0 < jointSlack a ↔ a.jointDue < jointTotal a := by
  unfold jointSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : JointReplacement)
    (h : a.jointDue ≤ jointTotal a) : 0 ≤ jointSlack a := by
  unfold jointSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < jointTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ jointSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [jointTotal, jointSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    CapacityReplacement.K (1 / 10) 2 20 2 - 2 / (1 / 10 : ℝ) =
      (1 - 1 / 10) ^ 2 * (20 - 2 / (1 / 10)) :=
  CapacityReplacement.gap_closed (by norm_num) 2 20 2

theorem headline (a : JointReplacement) (h : a.jointDue < jointTotal a) :
    0 < jointSlack a ∧ CapacityReplacement.K (1 / 10) 2 20 2 - 2 / (1 / 10 : ℝ) =
      (1 - 1 / 10) ^ 2 * (20 - 2 / (1 / 10)) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < jointSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ jointSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [jointTotal, jointSlack]; norm_num

end

end JointCapitalReplacementEquilibrium

#print axioms JointCapitalReplacementEquilibrium.JointReplacement
#print axioms JointCapitalReplacementEquilibrium.jointTotal
#print axioms JointCapitalReplacementEquilibrium.jointSlack
#print axioms JointCapitalReplacementEquilibrium.total_eq
#print axioms JointCapitalReplacementEquilibrium.slack_pos_iff
#print axioms JointCapitalReplacementEquilibrium.slack_nonneg_of_due_le_total
#print axioms JointCapitalReplacementEquilibrium.positive_total_negative_slack_NEGATIVE
#print axioms JointCapitalReplacementEquilibrium.cited_leg
#print axioms JointCapitalReplacementEquilibrium.headline
#print axioms JointCapitalReplacementEquilibrium.witness_concrete
