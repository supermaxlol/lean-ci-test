/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure
import EndogenousFactorPriceClearing

/-!
# Price-viability join (Stage 1695)

Roadmap closure 1667--1696, Milestone 48, Stage 1695:
`PriceViabilityJoin`. Separate draft; not integrated and not
published. Classified COMPOSE by the overlap audit. Stage 1656
joins kernel-selected viability with the unit-cost pin at one
tuple; Stage 1320 gives the general clearing price at named
primitives; Stage 1324 gives the viability kernel good and
maximal. This stage joins general price with viability in one
statement and names the remaining identification gap exactly:
the clearing tuple is not identified with a kernel path date.

**Results.** `price_viability_join_PARTIAL`: the successor
viability kernel is good and maximal (Stage 1324 composed), and
at named compute primitives a clearing tuple exists with general
price -- floor, regime, uniqueness (Stage 1320 composed).

**Built on.** Stage 1324 `kernel_good`, `kernel_maximal`,
`feasible_not_viable_kernel`, `kernel_nonempty_witness`; Stage
1320 `endogenous_clearing_exists`, `clearing_price_floor`,
`clearing_regimes`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Tuple parameters/menu/bounds; compute primitives/capacities | Supplied, separately |
| Kernel good and maximal | Derived (Stage 1324) |
| General clearing price at compute primitives | Derived (Stage 1320) |
| Identification of compute primitives with a kernel path date's primitives | Not supplied, not claimed -- the join residual |
| Binding price inside the Stage 1656 tuple | Not claimed |

**NEGATIVE.** `feasible_not_viable_NEGATIVE`: a domain-feasible
zero-hours state is outside the kernel (Stage 1324). Viability
selection is load-bearing; price clearing at primitives does not
select viable initial states.

**Non-vacuity.** `witness_concrete`: kernel inhabited at unit
stocks (Stage 1324) and binding clearing inhabited (Stage 1320).

**Status: PARTIAL (COMPOSE).** General price and viability now
stand in one statement with the identification gap named. Closing
it needs a theorem feeding binding-regime prices into the tuple
selection, which no stage here supplies.

**Not claimed.** Same-tuple binding price, or viability of
clearing-tuple states.
-/

namespace PriceViabilityJoin

open EndogenousFactorPriceClearing

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

omit [Nonempty I] in
/-- **Headline (COMPOSE, PARTIAL).** Kernel good/maximal joined to
general clearing price at named primitives; identification of the
two is the named residual, not part of the claim. -/
theorem price_viability_join_PARTIAL
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hcapPos : 0 < ∑ j, cap j) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b) ∧
    ∃ w r p C cons invG Mh : ℝ, ∃ x : J → ℝ,
      FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x ∧
      JointComputeFactorChoice.unitCost q a ≤ p ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧
          (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
          C ≤ ∑ j, cap j) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
          0 < (p - JointComputeFactorChoice.unitCost q a) * C)) := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, -, -⟩ :=
    endogenous_clearing_exists A α γ K L q a cap hA hK hL hγ hγ1
      huc hcap hcapPos
  exact ⟨WholeDomainSuccessorClosure.kernel_good (P := P) par menu b,
    fun S hS =>
      WholeDomainSuccessorClosure.kernel_maximal (P := P) par menu b S hS,
    w, r, p, C, cons, invG, Mh, x, hclear,
    clearing_price_floor A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear,
    clearing_regimes A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear⟩

/-- **NEGATIVE.** Feasible is not viable (Stage 1324 composed). -/
theorem feasible_not_viable_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∉
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
        EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu
        EndogenousDateConsistency.witnessBounds :=
  WholeDomainSuccessorClosure.feasible_not_viable_kernel.2.2.1

/-- **Non-vacuity witness.** Kernel inhabited; binding clearing
inhabited. -/
theorem witness_concrete :
    (∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1) ∧
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) := by
  obtain ⟨par, menu, b, s0, hs0, -, hK, hKc⟩ :=
    WholeDomainSuccessorClosure.kernel_nonempty_witness
  exact ⟨⟨par, menu, b, s0, hs0, hK, hKc⟩, witness_clearing.1⟩

end PriceViabilityJoin

#print axioms PriceViabilityJoin.price_viability_join_PARTIAL
#print axioms PriceViabilityJoin.feasible_not_viable_NEGATIVE
#print axioms PriceViabilityJoin.witness_concrete
