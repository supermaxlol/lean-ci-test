/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure
import Entrenchment
import OwnerSavingPath

/-!
# NEGATIVE atlas (Stage 1713)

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

**Headline.** `negative_atlas` conjoins three load-bearing negatives: feasible-not-selected (1324), capture-without-floor (1659 base), and constant-share obstruction (1117). Each blocks a distinct overclaim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible-not-selected component restated.

**Non-vacuity.** Kernel nonempty: negatives coexist with inhabited kernel.

**Status: PROVED as stated (COMPOSE of negatives); it proves no positive equilibrium claim.**
-/

namespace NegativeAtlas

/-- **Headline (COMPOSE).** Three negatives in one statement. -/
theorem negative_atlas :
    (WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds) ∧
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        VotingPower.Decisive x q {0} ∧ x 1 < (1 - q) / 2) ∧
    ∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  obtain ⟨-, -, hnot, -, -, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  refine ⟨⟨hnot, hclauses⟩, Entrenchment.no_floor_fixed_quota_fails, ?_⟩
  intro α s β δ K1 Y1 r1 K2 Y2 r2 hβ1 hδ1 hY1 hY2 h1 h2 hne ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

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

end NegativeAtlas

#print axioms NegativeAtlas.negative_atlas
#print axioms NegativeAtlas.feasible_not_selected_NEGATIVE
#print axioms NegativeAtlas.witness_concrete
