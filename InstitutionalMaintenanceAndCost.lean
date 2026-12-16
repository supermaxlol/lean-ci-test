/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCIntegratedSettlementEquilibrium

/-!
# InstitutionalMaintenanceAndCost (Stage 1578)

TEER roadmap 1517--1616, Stage 1578: `InstitutionalMaintenanceAndCost`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed institutional-cost accounting is the bridge leg; ESC settlement is not redefined.

**Results.**

* `InstitutionalBudget`
* `budgetResidual`
* `budgetResidual_nonneg`
* `costs_le_of_residual_nonneg`
* `budgetResidual_eq_zero`
* `maintenance_unfunded_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** institutional budget and monitoring, enforcement and dispute costs.
**Derived:** the residual budget after maintenance costs, the NEGATIVE, and the witness arithmetic.

**Built on.** `ESCIntegratedSettlementEquilibrium`: `package_institutional_cost` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that the supplied budget is raised endogenously from economic surplus. Witness numbers are stated numbers,
not measurements.
-/

namespace InstitutionalMaintenanceAndCost

noncomputable section

structure InstitutionalBudget where
  budget : ℝ
  monitoringCost : ℝ
  enforcementCost : ℝ
  disputeCost : ℝ

def budgetResidual (s : InstitutionalBudget) : ℝ :=
  s.budget - s.monitoringCost - s.enforcementCost - s.disputeCost

theorem budgetResidual_nonneg (s : InstitutionalBudget) :
    s.monitoringCost + s.enforcementCost + s.disputeCost ≤ s.budget → 0 ≤ budgetResidual s :=
  by intro h; unfold budgetResidual; linarith

theorem costs_le_of_residual_nonneg (s : InstitutionalBudget) :
    0 ≤ budgetResidual s → s.monitoringCost + s.enforcementCost + s.disputeCost ≤ s.budget :=
  by intro h; unfold budgetResidual at h; linarith

theorem budgetResidual_eq_zero (s : InstitutionalBudget) :
    s.monitoringCost + s.enforcementCost + s.disputeCost = s.budget → budgetResidual s = 0 :=
  by intro h; unfold budgetResidual; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem maintenance_unfunded_NEGATIVE :
    budgetResidual ⟨6, 3, 3, 2⟩ = -2 ∧ ¬ 0 ≤ budgetResidual ⟨6, 3, 3, 2⟩ :=
  by unfold budgetResidual; norm_num

/-- Cited landed leg, whole: `ESCIntegratedSettlementEquilibrium.package_institutional_cost`, imported not
re-derived. -/
abbrev cited_leg := @ESCIntegratedSettlementEquilibrium.package_institutional_cost

theorem headline (s : InstitutionalBudget) :
    s.monitoringCost + s.enforcementCost + s.disputeCost ≤ s.budget → 0 ≤ budgetResidual s ∧ s.monitoringCost + s.enforcementCost + s.disputeCost ≤ s.budget := by
  intro h; exact ⟨budgetResidual_nonneg s h, costs_le_of_residual_nonneg s (budgetResidual_nonneg s h)⟩

theorem witness_concrete : budgetResidual ⟨10, 3, 4, 2⟩ = 1 ∧ 0 ≤ budgetResidual ⟨10, 3, 4, 2⟩ :=
  by unfold budgetResidual; norm_num

#print axioms InstitutionalMaintenanceAndCost.InstitutionalBudget
#print axioms InstitutionalMaintenanceAndCost.budgetResidual
#print axioms InstitutionalMaintenanceAndCost.budgetResidual_nonneg
#print axioms InstitutionalMaintenanceAndCost.costs_le_of_residual_nonneg
#print axioms InstitutionalMaintenanceAndCost.budgetResidual_eq_zero
#print axioms InstitutionalMaintenanceAndCost.maintenance_unfunded_NEGATIVE
#print axioms InstitutionalMaintenanceAndCost.cited_leg
#print axioms InstitutionalMaintenanceAndCost.headline
#print axioms InstitutionalMaintenanceAndCost.witness_concrete

end

end InstitutionalMaintenanceAndCost
