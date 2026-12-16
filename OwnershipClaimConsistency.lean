/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RightsObligations

/-!
# OwnershipClaimConsistency (Stage 1545)

TEER roadmap 1517--1616, Stage 1545: `OwnershipClaimConsistency`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `RightsObligations.duty_eq_right` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `RightsObligations.duty_eq_right`)
* `per_person_gap_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace OwnershipClaimConsistency

noncomputable section

theorem headline {P : Type*} [DecidableEq P] [Fintype P]
    (os : List (EscPrimitives.Obligation P)) :
    (((∑ p, RightsObligations.duty os p) : ℕ) : ℤ) -
        (((∑ p, RightsObligations.right os p) : ℕ) : ℤ) = 0 := by
  have h := RightsObligations.duty_eq_right os
  rw [h]
  simp


/-- NEGATIVE: aggregate duty equals aggregate right in the headline,
but not person by person. In this one-obligation book person zero
owes five and is owed nothing, while person one is owed five. -/
theorem per_person_gap_NEGATIVE :
    RightsObligations.duty
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) 0 = 5 ∧
    RightsObligations.right
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) 0 = 0 ∧
    RightsObligations.right
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) 1 = 5 ∧
    RightsObligations.duty
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) 0 ≠
      RightsObligations.right
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) 0 := by
  decide


theorem witness_concrete :
    (((∑ p, RightsObligations.duty
        ([⟨0, 1, 5, 7⟩] :
          List (EscPrimitives.Obligation (Fin 2))) p) : ℕ) : ℤ) -
        (((∑ p, RightsObligations.right
          ([⟨0, 1, 5, 7⟩] :
            List (EscPrimitives.Obligation (Fin 2))) p) : ℕ) : ℤ) = 0 ∧
    (∑ p, RightsObligations.duty
      ([⟨0, 1, 5, 7⟩] :
        List (EscPrimitives.Obligation (Fin 2))) p) = 5 ∧
    (∑ p, RightsObligations.right
      ([⟨0, 1, 5, 7⟩] :
        List (EscPrimitives.Obligation (Fin 2))) p) = 5 := by
  exact ⟨headline [⟨0, 1, 5, 7⟩], by decide, by decide⟩

#print axioms OwnershipClaimConsistency.headline
#print axioms OwnershipClaimConsistency.per_person_gap_NEGATIVE
#print axioms OwnershipClaimConsistency.witness_concrete

end

end OwnershipClaimConsistency
