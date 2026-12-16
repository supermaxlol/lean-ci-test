/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SupplierFee

/-!
# Supplier maintenance participation (Stage 1559)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1559: `SupplierMaintenanceParticipation`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive suppliers' willingness to maintain and replace assets from payment rights, incentives and risk.

Overlap: landed `SupplierFee` and `CapacityReplacement`, and the separate draft `MachineMaintenanceAndDepreciation`, already treat supplier fees and maintenance; this file is a bridge/interface layer joining a participation threshold to the landed supplier value bound.

**Results.**

* `supplierNet`
* `participates_iff`
* `net_mono_fee`
* `fee_below_cost_NEGATIVE`
* `headline` (proof uses `SupplierFee.fee_exists`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the maintenance fee, maintenance cost, and the supplier state quantities and fee in the headline.
**Derived:** supplier net gain, the participation threshold, fee monotonicity, and the NEGATIVE.

**Built on.** `SupplierFee.fee_exists`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that suppliers are risk-neutral, that fees are paid on time, or that maintenance quality is observable. Witness numbers are stated numbers, not measurements.
-/

namespace SupplierMaintenanceParticipation

noncomputable section

def supplierNet (fee cost : ℝ) : ℝ := fee - cost

theorem participates_iff (fee cost : ℝ) :
    0 ≤ supplierNet fee cost ↔ cost ≤ fee := by
  unfold supplierNet
  constructor <;> intro h <;> linarith

theorem net_mono_fee (f₁ f₂ cost : ℝ) (h : f₁ ≤ f₂) :
    supplierNet f₁ cost ≤ supplierNet f₂ cost := by
  unfold supplierNet; linarith

/-- NEGATIVE: a fee below maintenance cost leaves a negative net gain;
the supplier does not participate at a loss in this layer. -/
theorem fee_below_cost_NEGATIVE :
    supplierNet 40 55 = -15 ∧ supplierNet 40 55 < 0 := by
  unfold supplierNet; norm_num

theorem headline {Sx : Type*} [Fintype Sx] {π n : Sx → ℝ} {W0 c : ℝ}
    (hn : ∀ s, 0 ≤ n s) (hcW : c < W0) (hc0 : 0 < c)
    (hπ : ∑ s, π s = 1)
    (hG : Real.log W0 ≤ ∑ s, π s * Real.log (W0 - c + n s)) :
    ∃ f ∈ Set.Icc (0 : ℝ) (∑ s, n s),
      SupplierFee.g π n W0 c f = Real.log W0 ∧ supplierNet f c ≤ (∑ s, n s) - c := by
  obtain ⟨f, hf, hg⟩ := SupplierFee.fee_exists hn hcW hc0 hπ hG
  refine ⟨f, hf, hg, ?_⟩
  unfold supplierNet
  have hle : f ≤ ∑ s, n s := (Set.mem_Icc.mp hf).2
  linarith

theorem witness_concrete :
    supplierNet 70 55 = 15 ∧ 0 ≤ supplierNet 70 55 := by
  unfold supplierNet; norm_num

#print axioms SupplierMaintenanceParticipation.supplierNet
#print axioms SupplierMaintenanceParticipation.participates_iff
#print axioms SupplierMaintenanceParticipation.net_mono_fee
#print axioms SupplierMaintenanceParticipation.fee_below_cost_NEGATIVE
#print axioms SupplierMaintenanceParticipation.headline
#print axioms SupplierMaintenanceParticipation.witness_concrete

end

end SupplierMaintenanceParticipation
