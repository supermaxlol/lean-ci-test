/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Infinite viability, stochastic leg (Stage 1705)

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

**Headline.** `infinite_viability_stochastic_PARTIAL` joins Stage 1324 `mem_kernel_iff_path` (infinite derived path from kernel membership) with Stage 1193 factor exhaustion at every history. The deterministic viability path and stochastic histories are not identified.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible zero-hours state outside kernel; whole-domain closure fails (Stage 1324).

**Non-vacuity.** Kernel nonempty witness (Stage 1324).

**Status: PARTIAL (COMPOSE). Infinite viability and stochastic clearing joined, not identified.**
-/

namespace InfiniteViabilityStochastic

/-- **Headline (COMPOSE, PARTIAL).** Infinite derived viability
path from kernel membership, plus stochastic factor exhaustion. -/
theorem infinite_viability_stochastic_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b)
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    (∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            (P := P) par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (state t) (sel t) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
          (state t) (state (t + 1))) ∧
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) :=
  ⟨(WholeDomainSuccessorClosure.mem_kernel_iff_path (P := P)
      par menu b s).mp hs, fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2⟩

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

end InfiniteViabilityStochastic

#print axioms InfiniteViabilityStochastic.infinite_viability_stochastic_PARTIAL
#print axioms InfiniteViabilityStochastic.feasible_not_selected_NEGATIVE
#print axioms InfiniteViabilityStochastic.witness_concrete
