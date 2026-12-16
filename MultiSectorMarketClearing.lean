/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointGoodsLabourComputeClearing

/-!
# MultiSectorMarketClearing (Stage 1563)

TEER roadmap 1517--1616, Stage 1563: `MultiSectorMarketClearing`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `JointGoodsLabourComputeClearing.joint_clearing_consistent` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `JointGoodsLabourComputeClearing.joint_clearing_consistent`)
* `oversplit_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace MultiSectorMarketClearing

noncomputable section

theorem headline {κ : Type*} [Fintype κ]
    (A α γ K L C w r p cons invG Mh : ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hp : 0 < p)
    (h : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p cons invG Mh q a) :
    cons + invG = GoodsComputeResourceConstraint.netOutput A α γ K L C q a := by
  have hc := JointGoodsLabourComputeClearing.joint_clearing_consistent
    A α γ K L C w r p cons invG Mh q a hA hK hL hγ hγ1 hp h
  linarith [hc.2.1, hc.2.2.2.1]


/-- NEGATIVE: same joint clearing as the witness, with consumption
raised by one and every clearing leg otherwise unchanged. The
raised split no longer equals net output. -/
theorem oversplit_NEGATIVE :
    ∃ w r p C cons invG : ℝ,
      JointGoodsLabourComputeClearing.JointClearing
        1 (1 / 4) (1 / 4) 1 1 C w r p cons invG ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ∧
      0 < C ∧
      (cons + 1) + invG =
        GoodsComputeResourceConstraint.netOutput
          1 (1 / 4) (1 / 4) 1 1 C (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) + 1 ∧
      (cons + 1) + invG ≠
        GoodsComputeResourceConstraint.netOutput
          1 (1 / 4) (1 / 4) 1 1 C (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) := by

  obtain ⟨w, r, p, C, cons, invG, hclear, hC, hsplit⟩ :=
    JointGoodsLabourComputeClearing.existence_conditional
      (κ := Fin 1) 1 (1 / 4) (1 / 4) 1 1 ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        simp [JointComputeFactorChoice.unitCost])
      rfl
  have hp : 0 < p := by
    rw [hclear.price_cost]
    simp [JointComputeFactorChoice.unitCost]
  have hhead := headline (κ := Fin 1) 1 (1 / 4) (1 / 4) 1 1 C w r p
    cons invG ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))))) (fun _ : Fin 1 => (1 : ℝ))
    (fun _ : Fin 1 => (1 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp hclear

  refine ⟨w, r, p, C, cons, invG, hclear, hC, ?_, ?_⟩ <;>
    linarith [hhead]


theorem witness_concrete :
    ∃ w r p C cons invG : ℝ,
      JointGoodsLabourComputeClearing.JointClearing
        1 (1 / 4) (1 / 4) 1 1 C w r p cons invG ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ∧
      0 < C ∧ p = 1 ∧
      cons + invG =
        GoodsComputeResourceConstraint.netOutput
          1 (1 / 4) (1 / 4) 1 1 C (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) := by

  obtain ⟨w, r, p, C, cons, invG, hclear, hC, hsplit⟩ :=
    JointGoodsLabourComputeClearing.existence_conditional
      (κ := Fin 1) 1 (1 / 4) (1 / 4) 1 1 ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by
        simp [JointComputeFactorChoice.unitCost])
      rfl
  have hp : 0 < p := by
    rw [hclear.price_cost]
    simp [JointComputeFactorChoice.unitCost]
  have hhead := headline (κ := Fin 1) 1 (1 / 4) (1 / 4) 1 1 C w r p
    cons invG ((1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 4) (1 / 4) 1 1 (FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 4) 1 1 (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))))) (fun _ : Fin 1 => (1 : ℝ))
    (fun _ : Fin 1 => (1 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp hclear

  refine ⟨w, r, p, C, cons, invG, hclear, hC, ?_, hhead⟩
  rw [hclear.price_cost]
  simp [JointComputeFactorChoice.unitCost]

#print axioms MultiSectorMarketClearing.headline
#print axioms MultiSectorMarketClearing.oversplit_NEGATIVE
#print axioms MultiSectorMarketClearing.witness_concrete

end

end MultiSectorMarketClearing
