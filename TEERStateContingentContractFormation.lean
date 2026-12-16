/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentContractFormation

/-!
# StateContingentContractFormation (Stage 1552)

TEER roadmap 1517--1616, Stage 1552: `StateContingentContractFormation`. Separate draft, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `StateContingentContractFormation.obligations_form_claims` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `StateContingentContractFormation.obligations_form_claims`)
* `not_over_owed_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace TEERStateContingentContractFormation

noncomputable section

theorem headline {P S J : Type*}
    (pkg : StateContingentContractFormation.FormationPackage P S J) (t : ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold] (funder : P) :
    FinancingClaims.total
        ((EscPrimitives.triggered
          (ComputeEventStateContracts.useContract pkg.book.buyer pkg.book.op pkg.book.price)
          (pkg.book.hist t) (pkg.book.state t).recog).map FinancingClaims.ofOblig) -
      RecognisedReceipts.owedDone pkg.book t = 0 := by
  have h := (StateContingentContractFormation.obligations_form_claims
    pkg t sold funder).1
  rw [h]
  simp

/-- NEGATIVE boundary for the bridge statement. -/
theorem not_over_owed_NEGATIVE {P S J : Type*}
    (pkg : StateContingentContractFormation.FormationPackage P S J) (t : ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold] (funder : P) :
    FinancingClaims.total
        ((EscPrimitives.triggered
          (ComputeEventStateContracts.useContract pkg.book.buyer pkg.book.op pkg.book.price)
          (pkg.book.hist t) (pkg.book.state t).recog).map FinancingClaims.ofOblig) ≠
      RecognisedReceipts.owedDone pkg.book t + 1 := by
  have h := (StateContingentContractFormation.obligations_form_claims
    pkg t sold funder).1
  rw [h]
  simp

theorem witness_concrete {P S J : Type*}
    (pkg : StateContingentContractFormation.FormationPackage P S J) (t : ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold] (funder : P) :
    FinancingClaims.total
        ((EscPrimitives.triggered
          (ComputeEventStateContracts.useContract pkg.book.buyer pkg.book.op pkg.book.price)
          (pkg.book.hist t) (pkg.book.state t).recog).map FinancingClaims.ofOblig) =
      RecognisedReceipts.owedDone pkg.book t :=
  (StateContingentContractFormation.obligations_form_claims pkg t sold funder).1

#print axioms TEERStateContingentContractFormation.headline
#print axioms TEERStateContingentContractFormation.not_over_owed_NEGATIVE
#print axioms TEERStateContingentContractFormation.witness_concrete

end

end TEERStateContingentContractFormation
