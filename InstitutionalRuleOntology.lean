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
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** rule totals by type.
**Derived:** aggregate rules, slack over lapsed, NEGATIVE.

**Built on.** `ConstitutionTransition.d_le_sum`, instantiated as `cited_leg` and used in `headline`.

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

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    ∀ t, RepeatedShocks.d (Function.const ℕ (1 : ℝ)) t ≤
      ∑ s ∈ Finset.range t, max (Function.const ℕ (1 : ℝ) s) 0 :=
  ConstitutionTransition.d_le_sum (Function.const ℕ (1 : ℝ))

theorem headline (a : RuleLedger) (h : a.rulesLapsed < totalRules a) :
    0 < ruleSlack a ∧ ruleSlack a = totalRules a - a.rulesLapsed := by
  have hc := cited_leg
  have _hc2 := hc
  exact ⟨(slack_pos_iff a).2 h, rfl⟩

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
#print axioms InstitutionalRuleOntology.cited_leg
#print axioms InstitutionalRuleOntology.headline
#print axioms InstitutionalRuleOntology.witness_concrete
