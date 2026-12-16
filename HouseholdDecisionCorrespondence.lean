/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdBestResponseCorrespondence

/-!
# HouseholdDecisionCorrespondence (Stage 1557)

TEER roadmap 1517--1616, Stage 1557: `HouseholdDecisionCorrespondence`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `HouseholdBestResponseCorrespondence.crraDemandBR_membership` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `HouseholdBestResponseCorrespondence.crraDemandBR_membership`)
* `positive_goods_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace HouseholdDecisionCorrespondence

noncomputable section

theorem headline {σ θ p e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p) (he : 0 < e) :
    CRRAComputeHouseholds.goodsDemand σ θ p e =
      e - p * CRRAComputeHouseholds.computeDemand σ θ p e := by
  have h := HouseholdBestResponseCorrespondence.crraDemandBR_membership
    hσ hσ1 hθ0 hθ1 hp he
  linarith [h.2.1]


/-- NEGATIVE: at the witness parameters goods demand is positive,
so compute spending alone does not exhaust expenditure. -/
theorem positive_goods_NEGATIVE :
    0 < CRRAComputeHouseholds.goodsDemand 2 (1 / 2) 1 10 ∧
    (1 : ℝ) * CRRAComputeHouseholds.computeDemand 2 (1 / 2) 1 10 ≠
      10 := by
  have h := CRRAComputeHouseholds.crra_demand (σ := 2) (θ := 1 / 2)
    (p := 1) (e := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.2.1, ?_⟩
  intro hEq
  linarith [h.1, h.2.1]


theorem witness_concrete :
    CRRAComputeHouseholds.goodsDemand 2 (1 / 2) 1 10 =
      10 - 1 * CRRAComputeHouseholds.computeDemand 2 (1 / 2) 1 10 ∧
    CRRAComputeHouseholds.goodsDemand 2 (1 / 2) 1 10 +
        1 * CRRAComputeHouseholds.computeDemand 2 (1 / 2) 1 10 =
      10 := by
  have h := headline (σ := 2) (θ := 1 / 2) (p := 1) (e := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h, by linarith⟩

#print axioms HouseholdDecisionCorrespondence.headline
#print axioms HouseholdDecisionCorrespondence.positive_goods_NEGATIVE
#print axioms HouseholdDecisionCorrespondence.witness_concrete

end

end HouseholdDecisionCorrespondence
