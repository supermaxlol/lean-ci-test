/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import WholeDomainSuccessorClosure
import StochasticWorkerOwnerGEPartialDepreciation
import EndToEnd

/-!
# Closure capstone (Stage 1716)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `closure_capstone_PARTIAL` conjoins kernel existence (1708 leg), stochastic factor exhaustion (1193) and Stage 1028 ten components. Honest label PARTIAL: paths not identified (1700), κ/s not derived on path (1712), retained/institutional coordinates supplied relative to admissibility/split (1701/1702), price at unit-cost pin, supergradients interior-only (1634), no unconditional joint fixed point.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible-not-selected (1324).

**Non-vacuity.** Kernel nonempty witness.

**Status: PARTIAL (COMPOSE capstone). Every gap in the headline doc remains; quoting without them overclaims.**
-/

namespace ClosureCapstone

/-- **Headline (COMPOSE, PARTIAL capstone).** Kernel existence,
stochastic exhaustion and Stage 1028 components, not identified
with each other. -/
theorem closure_capstone_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (e : ProductiveOwnershipEconomy I) (Ve : e.Valid)
    (hl : e.lam < 1) :
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T, eq.eq.state 0 = s0) ∧
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) ∧
    (EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧
      EndToEnd.RepresentativePlanner e) := by
  obtain ⟨hfin, -⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_exists (P := P)
      par V menu b (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
      (WholeDomainSuccessorClosure.kernel_good (P := P) par menu b)
      s0 hs0 hbK hbKc
  exact ⟨fun T => by obtain ⟨eq, h0, -⟩ := hfin T; exact ⟨eq, h0⟩,
    fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2, EndToEnd.productive_ownership Ve hl⟩

theorem feasible_not_selected_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  obtain ⟨-, -, hnot, -, -, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨hnot, hclauses⟩

theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
        s0 ∈ InvariantDomainAndTruncation.InvariantStates
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1 :=
  WholeDomainSuccessorClosure.kernel_nonempty_witness

end ClosureCapstone

#print axioms ClosureCapstone.closure_capstone_PARTIAL
#print axioms ClosureCapstone.feasible_not_selected_NEGATIVE
#print axioms ClosureCapstone.witness_concrete
