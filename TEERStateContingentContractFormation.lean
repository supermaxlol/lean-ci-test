/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentContractFormation

/-!
# StateContingentContractFormation (Stage 1552)

TEER roadmap 1517--1616, Stage 1552: `StateContingentContractFormation`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `StateContingentContractFormation.obligations_form_claims` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `StateContingentContractFormation.obligations_form_claims`)
* `unrecognised_claims_NEGATIVE` (NEGATIVE)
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


/-- NEGATIVE: same formation package shape as the witness. Claims
formed from the empty recognised set total zero, while the amount
owed at the recognised set is five. Recognition is doing the work. -/
theorem unrecognised_claims_NEGATIVE :
    ∃ pkg : StateContingentContractFormation.FormationPackage
        (Fin 2) (Fin 1) (Fin 1),
      FinancingClaims.total
          ((EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price)
            (pkg.book.hist 0) ∅).map FinancingClaims.ofOblig) = 0 ∧
      RecognisedReceipts.owedDone pkg.book 0 = 5 ∧
      FinancingClaims.total
          ((EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price)
            (pkg.book.hist 0) ∅).map FinancingClaims.ofOblig) ≠
        RecognisedReceipts.owedDone pkg.book 0 := by
  set pkg : StateContingentContractFormation.FormationPackage
      (Fin 2) (Fin 1) (Fin 1) :=
    { book :=
        { buyer := 0, op := 1, price := 5, penalty := 2,
          hist := fun _ =>
            [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
          state := fun _ => ⟨{7}, {7}, ∅, ∅⟩ },
      holder := 0, share := 1 / 2, dateOf := fun _ => 0,
      statePrice := fun _ => 1,
      gates := { quality := 1, audit := 1, attest := 1 },
      quantities :=
        { p := 1, C := 1, labour := 1, wage := 1, inputBill := 1,
          maintenance := 1, capex := 1, financeIn := 1,
          distributions := 1, resale := 1, reserveIn := 1,
          reserveDraw := 1, escrowIn := 1, escrowOut := 1,
          falseSettled := 1, nextServiceable := fun _ => 1,
          newEvents := [], nextDispute := DisputeFinality.init },
      stocks :=
        { cash := 1, reserve := 1, receivables := 1, escrow := 1,
          serviceable := fun _ => 1, hist := [],
          dispute := DisputeFinality.init },
      lines := StateContingentContractFormation.zeroLines,
      escrow := 0, haircut := 0 } with hpkg
  have htotal : FinancingClaims.total
        ((EscPrimitives.triggered
          (ComputeEventStateContracts.useContract pkg.book.buyer
            pkg.book.op pkg.book.price)
          (pkg.book.hist 0) ∅).map FinancingClaims.ofOblig) = 0 := by
    rw [hpkg]
    decide
  have howed : RecognisedReceipts.owedDone pkg.book 0 = 5 := by
    rw [hpkg]
    decide
  exact ⟨pkg, htotal, howed, by rw [htotal, howed]; norm_num⟩


theorem witness_concrete :
    ∃ pkg : StateContingentContractFormation.FormationPackage
        (Fin 2) (Fin 1) (Fin 1),
      pkg.book.price = 5 ∧
      RecognisedReceipts.owedDone pkg.book 0 = 5 ∧
      FinancingClaims.total
          ((EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price)
            (pkg.book.hist 0) (pkg.book.state 0).recog).map
            FinancingClaims.ofOblig) = 5 ∧
      FinancingClaims.total
          ((EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price)
            (pkg.book.hist 0) (pkg.book.state 0).recog).map
            FinancingClaims.ofOblig) - RecognisedReceipts.owedDone pkg.book 0 = 0 := by
  set pkg : StateContingentContractFormation.FormationPackage
      (Fin 2) (Fin 1) (Fin 1) :=
    { book :=
        { buyer := 0, op := 1, price := 5, penalty := 2,
          hist := fun _ =>
            [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩],
          state := fun _ => ⟨{7}, {7}, ∅, ∅⟩ },
      holder := 0, share := 1 / 2, dateOf := fun _ => 0,
      statePrice := fun _ => 1,
      gates := { quality := 1, audit := 1, attest := 1 },
      quantities :=
        { p := 1, C := 1, labour := 1, wage := 1, inputBill := 1,
          maintenance := 1, capex := 1, financeIn := 1,
          distributions := 1, resale := 1, reserveIn := 1,
          reserveDraw := 1, escrowIn := 1, escrowOut := 1,
          falseSettled := 1, nextServiceable := fun _ => 1,
          newEvents := [], nextDispute := DisputeFinality.init },
      stocks :=
        { cash := 1, reserve := 1, receivables := 1, escrow := 1,
          serviceable := fun _ => 1, hist := [],
          dispute := DisputeFinality.init },
      lines := StateContingentContractFormation.zeroLines,
      escrow := 0, haircut := 0 } with hpkg
  have howed : RecognisedReceipts.owedDone pkg.book 0 = 5 := by
    rw [hpkg]
    decide
  have htotal : FinancingClaims.total
          ((EscPrimitives.triggered
            (ComputeEventStateContracts.useContract pkg.book.buyer
              pkg.book.op pkg.book.price)
            (pkg.book.hist 0) (pkg.book.state 0).recog).map
            FinancingClaims.ofOblig) = 5 := by
    rw [hpkg]
    decide
  refine ⟨pkg, ?_, howed, htotal,
    headline pkg 0 (fun _ => False) 0⟩
  rw [hpkg]

#print axioms TEERStateContingentContractFormation.headline
#print axioms TEERStateContingentContractFormation.unrecognised_claims_NEGATIVE
#print axioms TEERStateContingentContractFormation.witness_concrete

end

end TEERStateContingentContractFormation
