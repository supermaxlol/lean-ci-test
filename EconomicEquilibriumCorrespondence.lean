/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EquilibriumCorrespondenceRegularity

/-!
# EconomicEquilibriumCorrespondence (Stage 1565)

TEER roadmap 1517--1616, Stage 1565: `EconomicEquilibriumCorrespondence`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly`)
* `empty_factor_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace EconomicEquilibriumCorrespondence

noncomputable section

theorem headline {X V W : Type*} [TopologicalSpace X]
    [TopologicalSpace V] [TopologicalSpace W]
    (Φ : X → Set V) (Ψ : X → Set W)
    (hΦ : closedGraph Φ) (hΨ : closedGraph Ψ) :
    closedGraph (fun x => Ψ x ×ˢ Φ x) :=
  EquilibriumCorrespondenceRegularity.closedGraph_prod_assembly Ψ Φ hΨ hΦ


/-- NEGATIVE: an empty factor makes the product correspondence
empty at every state, even when the other factor is a singleton.
Nonemptiness is not supplied by closed graph alone. -/
theorem empty_factor_NEGATIVE :
    ((∅ : Set ℝ) ×ˢ ({0} : Set ℝ)) = ∅ ∧
    ¬ ((0, 0) ∈ (∅ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
  simp


theorem witness_concrete :
    closedGraph (fun x : ℝ => ({x + 1} : Set ℝ) ×ˢ ({x} : Set ℝ)) ∧
    ((1, 0) : ℝ × ℝ) ∈ ({0 + 1} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
  have hΦ : closedGraph (fun x : ℝ => ({x} : Set ℝ)) :=
    EquilibriumCorrespondenceRegularity.singleton_closedGraph_of_continuous
      (fun x : ℝ => x) continuous_id
  have hΨ : closedGraph (fun x : ℝ => ({x + 1} : Set ℝ)) :=
    EquilibriumCorrespondenceRegularity.singleton_closedGraph_of_continuous
      (fun x : ℝ => x + 1) (continuous_id.add continuous_const)
  exact ⟨headline (fun x : ℝ => ({x} : Set ℝ))
    (fun x : ℝ => ({x + 1} : Set ℝ)) hΦ hΨ, by simp⟩

#print axioms EconomicEquilibriumCorrespondence.headline
#print axioms EconomicEquilibriumCorrespondence.empty_factor_NEGATIVE
#print axioms EconomicEquilibriumCorrespondence.witness_concrete

end

end EconomicEquilibriumCorrespondence
