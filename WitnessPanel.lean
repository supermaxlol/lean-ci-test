/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure
import Entrenchment
import FinalCapstone

/-!
# Witness panel, non-vacuity (Stage 1714)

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

**Headline.** `witness_panel` conjoins kernel nonemptiness at unit stocks (1324) with the entrenchment witness components (1659 base); the flagship package witness is the separate witness theorem.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Feasible-not-selected: panel does not make every feasible state viable.

**Non-vacuity.** Entrenchment witness components.

**Status: PROVED as stated (COMPOSE of witnesses); non-vacuity only, no new equilibrium claim.**
-/

namespace WitnessPanel

/-- **Headline (COMPOSE).** Kernel witness and entrenchment
witness components together. -/
theorem witness_panel :
    (∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
        s0 ∈ InvariantDomainAndTruncation.InvariantStates
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1) ∧
    (∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i) ∧
    (∑ i, AmendmentCycles.cycleShares i = 1) ∧
    Entrenchment.NonParalysing AmendmentCycles.cycleShares (3 / 4) ∧
    Entrenchment.Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) := by
  obtain ⟨hfloor, hsum, -, hnonpar, -, habs, -⟩ :=
    Entrenchment.entrenchment_witness
  exact ⟨WholeDomainSuccessorClosure.kernel_nonempty_witness,
    hfloor, hsum, hnonpar, habs⟩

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
    (∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i) ∧
    (∑ i, AmendmentCycles.cycleShares i = 1) ∧
    Entrenchment.NonParalysing AmendmentCycles.cycleShares (3 / 4) ∧
    Entrenchment.Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) := by
  obtain ⟨hfloor, hsum, -, hnonpar, -, habs, -⟩ :=
    Entrenchment.entrenchment_witness
  exact ⟨hfloor, hsum, hnonpar, habs⟩

end WitnessPanel

#print axioms WitnessPanel.witness_panel
#print axioms WitnessPanel.feasible_not_selected_NEGATIVE
#print axioms WitnessPanel.witness_concrete
