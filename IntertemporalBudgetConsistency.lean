/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntertemporalBudgetAndTVC

/-!
# IntertemporalBudgetConsistency (Stage 1571)

TEER roadmap 1517--1616, Stage 1571: `IntertemporalBudgetConsistency`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `IntertemporalBudgetAndTVC.intertemporal_budget` (imported from `IntertemporalBudgetAndTVC`): it is the intertemporal budget identity along a linked budget path. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: the imported linked-path witness at horizon `1`.

**NEGATIVE.** `perturbed_identity_NEGATIVE` is a same-model hypothesis-drop counterexample: the headline has no separate hypothesis; perturbing the identity by `1` fails for every linked path, and dropping the stock-step field leaves the linked-path type.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `perturbed_identity_NEGATIVE` above. Composition: the `headline` proof applies `IntertemporalBudgetAndTVC.intertemporal_budget`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `perturbed_identity_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `IntertemporalAccount`, `terminalWealth`; replaced `spending_exceeds_resources_NEGATIVE` with `perturbed_identity_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `IntertemporalBudgetAndTVC.intertemporal_budget` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `IntertemporalBudgetAndTVC`: `IntertemporalBudgetAndTVC.intertemporal_budget`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** a hypothesis-drop counterexample inside the linked-path type, and derivation of the path from primitives; this remains a duplicate bridge.

**Not claimed.** No new proof of `IntertemporalBudgetAndTVC.intertemporal_budget`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace IntertemporalBudgetConsistency

/-- Headline bridge/interface corollary: applies
`IntertemporalBudgetAndTVC.intertemporal_budget` to the same objects. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (L : @IntertemporalBudgetAndTVC.LinkedBudgetPath I κ J P inst inst_1 inst_2 inst_3 inst_4) (T : ℕ) :
    (L.eq.state T).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).wages + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).capex + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).distributions) = (L.eq.state 0).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).receipts + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).resaleProceeds + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).financeIn) :=
  (@IntertemporalBudgetAndTVC.intertemporal_budget I κ J P inst inst_1 inst_2 inst_3 inst_4 L T).1
/-- NEGATIVE (term drop; the headline has no hypothesis beyond the
linked path itself, whose stock-step field is part of its type):
the intertemporal identity with the right side perturbed by `1`
fails for every linked budget path at horizon `1`. -/
theorem perturbed_identity_NEGATIVE :
    ∀ L : IntertemporalBudgetAndTVC.LinkedBudgetPath (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      ¬ ((L.eq.state 1).stocks.cash
            + ∑ t ∈ Finset.range 1,
                ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).wages
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).capex
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).distributions)
          = (L.eq.state 0).stocks.cash
            + ∑ t ∈ Finset.range 1,
                ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).receipts
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).resaleProceeds
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).financeIn)
            + 1) := by
  intro L h
  rw [headline L 1] at h
  linarith

/-- Non-vacuity witness: the imported intertemporal witness
supplies parameters, menu, bounds and a linked budget path; the
headline identity holds for that path at horizon `1`. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (_menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (_b : InvariantDomainAndTruncation.DomainBounds)
        (L : IntertemporalBudgetAndTVC.LinkedBudgetPath (I := Fin 1)
          (κ := Fin 1) (J := Fin 1) (P := Unit)),
      L.par = par ∧
        (L.eq.state 1).stocks.cash
            + ∑ t ∈ Finset.range 1,
                ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).wages
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).capex
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).distributions)
          = (L.eq.state 0).stocks.cash
            + ∑ t ∈ Finset.range 1,
                ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).receipts
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).resaleProceeds
                  + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).financeIn) := by
  obtain ⟨par, -, menu, b, L, hpar, -, -, -, -, -, -⟩ :=
    IntertemporalBudgetAndTVC.intertemporal_witness
  exact ⟨par, menu, b, L, hpar, headline L 1⟩

end IntertemporalBudgetConsistency

#print axioms IntertemporalBudgetConsistency.headline
#print axioms IntertemporalBudgetConsistency.perturbed_identity_NEGATIVE
#print axioms IntertemporalBudgetConsistency.witness_concrete
