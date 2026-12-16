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
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the maintenance fee, maintenance cost, and the supplier state quantities and fee in the cited leg.
**Derived:** supplier net gain, the participation threshold, fee monotonicity, and the NEGATIVE.

**Built on.** `SupplierFee`: `SupplierFee.g_le_full`, cited whole through
`cited_leg` and composed in `headline`.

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

/-- Cited landed leg: supplier value at a fee is at most the full
pass-through value (`SupplierFee.g_le_full`), cited whole. -/
theorem cited_leg {Sx : Type*} [Fintype Sx] {π n : Sx → ℝ} {W0 c f : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) (hc : c < W0)
    (hf : 0 ≤ f) :
    SupplierFee.g π n W0 c f ≤
      ∑ s, π s * Real.log (W0 - c + n s) :=
  SupplierFee.g_le_full hπ hn hc hf

theorem headline {Sx : Type*} [Fintype Sx] {π n : Sx → ℝ} {W0 c f : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) (hc : c < W0)
    (hf : 0 ≤ f) (fee cost : ℝ) :
    (0 ≤ supplierNet fee cost ↔ cost ≤ fee) ∧
    SupplierFee.g π n W0 c f ≤
      ∑ s, π s * Real.log (W0 - c + n s) :=
  ⟨participates_iff fee cost, cited_leg hπ hn hc hf⟩

theorem witness_concrete :
    supplierNet 70 55 = 15 ∧ 0 ≤ supplierNet 70 55 := by
  unfold supplierNet; norm_num

#print axioms SupplierMaintenanceParticipation.supplierNet
#print axioms SupplierMaintenanceParticipation.participates_iff
#print axioms SupplierMaintenanceParticipation.net_mono_fee
#print axioms SupplierMaintenanceParticipation.fee_below_cost_NEGATIVE
#print axioms SupplierMaintenanceParticipation.cited_leg
#print axioms SupplierMaintenanceParticipation.headline
#print axioms SupplierMaintenanceParticipation.witness_concrete

end

end SupplierMaintenanceParticipation
