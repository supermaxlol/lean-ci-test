/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GovernanceFeedbackAndAmendment

/-!
# InstitutionalMaintenanceAndCost (Stage 1578)

TEER roadmap 1517--1616, Stage 1578: `InstitutionalMaintenanceAndCost`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `GovernanceFeedbackAndAmendment.audit_attest_feedback` (imported from `GovernanceFeedbackAndAmendment`): it is the below-threshold audit-budget leg: an audit budget under the deterrence threshold leaves an under-audited job with positive scalable cheating profit. The earlier gate-parameter identity leg was definitional and has been replaced. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: gain `2`, penalty `2`, unit cost `1`, budget `0` below threshold `1`, zero allocation.

**NEGATIVE.** `audit_budget_threshold_NEGATIVE` is a same-model hypothesis-drop counterexample: budget `2` is not below threshold and the required allocation leaves no under-audited job.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `audit_budget_threshold_NEGATIVE` above. Composition: the `headline` proof applies `GovernanceFeedbackAndAmendment.audit_attest_feedback`. Hollow test: the earlier definitional gate-parameter headline was replaced by the substantive below-threshold leg of the same imported theorem.

**Results.** `headline`, `audit_budget_threshold_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `InstitutionalBudget`, `budgetResidual`, `budgetResidual_nonneg`, `costs_le_of_residual_nonneg`, `budgetResidual_eq_zero`; replaced `maintenance_unfunded_NEGATIVE` with `audit_budget_threshold_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; changed the `headline` statement as described above.

**Supplied:** the hypotheses of `GovernanceFeedbackAndAmendment.audit_attest_feedback` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `GovernanceFeedbackAndAmendment`: `GovernanceFeedbackAndAmendment.audit_attest_feedback`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving institutional maintenance budgets from the canonical economy.

**Not claimed.** No new proof of `GovernanceFeedbackAndAmendment.audit_attest_feedback`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace InstitutionalMaintenanceAndCost

/-- Headline bridge/interface corollary: applies
`GovernanceFeedbackAndAmendment.audit_attest_feedback` to the same objects. -/
theorem headline {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket I)
        (c' : ComputeConstitutionalAmendments.Constitution),
      0 < m.penalty → 0 < m.unitCost →
        c'.auditBudget
          < m.unitCost * (∑ i, m.gain i) / m.penalty →
        ∀ alloc : I → ℝ,
          ComputeAuditBudgetEquilibrium.auditSpend m alloc
            ≤ c'.auditBudget →
          ∃ i, alloc i
              < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
            0 < m.gain i - alloc i * m.penalty ∧
            ∀ bound : ℝ, ∃ n : ℕ,
              bound < n * (m.gain i - alloc i * m.penalty) :=
  GovernanceFeedbackAndAmendment.audit_attest_feedback.2.1
/-- NEGATIVE (hypothesis drop): with gain `2`, penalty `2` and
unit cost `1`, the deterrence threshold is `1`. Raising the audit
budget to `2` breaks the below-threshold hypothesis, and at the
required audit allocation no job is under-audited, so the headline
conclusion fails. -/
theorem audit_budget_threshold_NEGATIVE :
    (¬ (⟨0, 1 / 2, 2 / 3, 1, 2, 0, 0, 0⟩ :
          ComputeConstitutionalAmendments.Constitution).auditBudget
        < 1 * (∑ i : Fin 1, (⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)).gain i) / 2) ∧
      ¬ ∃ i : Fin 1,
          ComputeAuditBudgetEquilibrium.requiredAudit
              ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ i
            < ComputeAuditBudgetEquilibrium.requiredAudit
              ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ i ∧
            0 < (⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ :
                ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)).gain i
              - ComputeAuditBudgetEquilibrium.requiredAudit
                  ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ i * 2 ∧
            ∀ bound : ℝ, ∃ n : ℕ,
              bound < n * ((⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ :
                  ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)).gain i
                - ComputeAuditBudgetEquilibrium.requiredAudit
                    ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ i * 2) := by
  constructor
  · norm_num [Fin.sum_univ_one]
  · rintro ⟨i, h, -⟩
    exact lt_irrefl _ h

/-- Non-vacuity witness: one job with gain `2`, penalty `2`, unit
cost `1`, audit budget `0` below the deterrence threshold `1`, and
zero audit allocation. `headline` gives an under-audited job with
positive scalable cheating profit. -/
theorem witness_concrete :
    ∃ i : Fin 1,
      (fun _ : Fin 1 => (0 : ℝ)) i
          < ComputeAuditBudgetEquilibrium.requiredAudit
              ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ i ∧
        0 < (⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)).gain i
          - (fun _ : Fin 1 => (0 : ℝ)) i * 2 ∧
        ∀ bound : ℝ, ∃ n : ℕ,
          bound < n * ((⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩ :
              ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)).gain i
            - (fun _ : Fin 1 => (0 : ℝ)) i * 2) := by
  apply headline (I := Fin 1)
    ⟨fun _ : Fin 1 => (2 : ℝ), 2, 1, 0⟩
    ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩
    (by norm_num) (by norm_num) (by norm_num [Fin.sum_univ_one])
    (fun _ : Fin 1 => (0 : ℝ))
  norm_num [ComputeAuditBudgetEquilibrium.auditSpend]

end InstitutionalMaintenanceAndCost

#print axioms InstitutionalMaintenanceAndCost.headline
#print axioms InstitutionalMaintenanceAndCost.audit_budget_threshold_NEGATIVE
#print axioms InstitutionalMaintenanceAndCost.witness_concrete
