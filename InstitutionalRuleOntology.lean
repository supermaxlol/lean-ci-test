/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionTransition

/-!
# Institutional rule ontology (Stage 1523)

TEER roadmap 1517--1616, Stage 1523: `InstitutionalRuleOntology`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `RuleLedger` and `totalRules` / `ruleSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `ConstitutionTransition.d_le_sum`)

**Supplied:** rule totals by type.
**Derived:** aggregate rules, slack over lapsed, NEGATIVE.


**Built on.** `ConstitutionTransition.d_le_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim rules are legitimate or stable; typing only. Witness numbers are stated numbers, not measurements.
-/

namespace InstitutionalRuleOntology

noncomputable section

structure RuleLedger where
  /-- allocation rules in force. -/
  allocationRules : ℝ
  /-- governance procedures. -/
  governanceProcedures : ℝ
  /-- enforcement powers. -/
  enforcementPowers : ℝ
  /-- amendment mechanisms. -/
  amendmentRules : ℝ
  /-- contest procedures. -/
  contestProcedures : ℝ
  /-- rules lapsed. -/
  rulesLapsed : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalRules (a : RuleLedger) : ℝ :=
  a.allocationRules + a.governanceProcedures + a.enforcementPowers + a.amendmentRules + a.contestProcedures

/-- Aggregate minus the final due quantity. -/
def ruleSlack (a : RuleLedger) : ℝ :=
  totalRules a - a.rulesLapsed

theorem total_eq (a : RuleLedger) :
    totalRules a = a.allocationRules + a.governanceProcedures + a.enforcementPowers + a.amendmentRules + a.contestProcedures := rfl

theorem slack_pos_iff (a : RuleLedger) :
    0 < ruleSlack a ↔ a.rulesLapsed < totalRules a := by
  unfold ruleSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : RuleLedger)
    (h : a.rulesLapsed ≤ totalRules a) : 0 ≤ ruleSlack a := by
  unfold ruleSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < totalRules ⟨10, 10, 10, 10, 10, 60⟩ ∧ ruleSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [totalRules, ruleSlack]; norm_num

theorem headline (a : RuleLedger) (x : ℕ → ℝ) (t : ℕ)
    (hlink : totalRules a = RepeatedShocks.d x t) :
    ruleSlack a ≤ (∑ s ∈ Finset.range t, max (x s) 0) - a.rulesLapsed := by
  have h := ConstitutionTransition.d_le_sum x t
  unfold ruleSlack
  linarith

theorem witness_concrete :
    0 < ruleSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ ruleSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [totalRules, ruleSlack]; norm_num

end

end InstitutionalRuleOntology

#print axioms InstitutionalRuleOntology.RuleLedger
#print axioms InstitutionalRuleOntology.totalRules
#print axioms InstitutionalRuleOntology.ruleSlack
#print axioms InstitutionalRuleOntology.total_eq
#print axioms InstitutionalRuleOntology.slack_pos_iff
#print axioms InstitutionalRuleOntology.slack_nonneg_of_due_le_total
#print axioms InstitutionalRuleOntology.positive_total_negative_slack_NEGATIVE
#print axioms InstitutionalRuleOntology.headline
#print axioms InstitutionalRuleOntology.witness_concrete
