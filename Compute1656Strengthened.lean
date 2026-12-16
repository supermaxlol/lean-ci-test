/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DeterministicEndogenousEquilibrium
import WholeDomainSuccessorClosure
import GovernanceProductionFeedback

/-!
# Compute Stage 1656 strengthened (Stage 1711)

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

**Headline.** `compute1656_strengthened_PARTIAL` joins kernel existence (Stage 1708 leg) with the governed tuple (Stage 1657 base) at the game menu. The governed and deterministic tuples are not identified, and 1656 residuals (κ scale, unit-cost pin, supplied fields) remain.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Wrong-version constitution unreachable.

**Non-vacuity.** Concrete regime witness `γ = lam = 1/2`.

**Status: PARTIAL (COMPOSE). Strengthened by governance leg; tuple identification and 1656 residuals remain.**
-/

namespace Compute1656Strengthened

/-- **Headline (COMPOSE, PARTIAL).** Kernel finite-horizon
existence at the game menu plus governed tuple with subgame
perfection. -/
theorem compute1656_strengthened_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P) par game.menu b)
    (hGood : Good ⊆ InvariantDomainAndTruncation.InvariantStates
      (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0' : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : GovernanceProductionFeedback.FeedbackClosure (I := I)
      (κ := κ) (J := J) (P := P) par b game Good)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par game.menu b T, eq.eq.state 0 = s0) ∧
    ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (I := I)
        (κ := κ) (J := J) (P := P) par b game,
      ge.eq.state 0 = s0 ∧
      AmendmentBackwardInduction.SubgamePerfect (I := I)
        (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J)
          game ge.eq.state)
        (AmendmentBackwardInduction.govPath (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P)
            (J := J) game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access) := by
  obtain ⟨hfin, -⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_exists (P := P)
      par V game.menu b
      (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par game.menu b)
      (WholeDomainSuccessorClosure.kernel_good (P := P) par game.menu b)
      s0 hs0 hbK hbKc
  obtain ⟨ge, hge0, hsub, -⟩ :=
    GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure
      par V b game Good s0 hGood hs0' hx0 hclose hbK hbKc
  exact ⟨fun T => by obtain ⟨eq, h0, -⟩ := hfin T; exact ⟨eq, h0⟩,
    ge, hge0, hsub⟩

theorem version_mismatch_no_governed_step_NEGATIVE
    {I κ J P : Type*} [Fintype I] [Fintype κ]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (c' : ComputeConstitutionalAmendments.Constitution)
    (hver : c'.version ≠ s.constitution.version)
    (hver1 : c'.version ≠ s.constitution.version + 1) :
    ¬ ∃ (sel : EndogenousDateConsistency.DerivedSelection J)
        (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ)
          (J := J) (P := P) par sel s s' ∧ s'.constitution = c' := by
  rintro ⟨sel, s', hstep, hconst⟩
  exact GovernanceProductionFeedback.negative_version_mismatch_blocks
    par sel s s' c' hstep hconst hver hver1

theorem witness_concrete :
    ∃ γ lam : ℝ, 0 < γ ∧ 0 ≤ lam ∧ lam < 1 ∧ lam ≠ 1 := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end Compute1656Strengthened

#print axioms Compute1656Strengthened.compute1656_strengthened_PARTIAL
#print axioms Compute1656Strengthened.version_mismatch_no_governed_step_NEGATIVE
#print axioms Compute1656Strengthened.witness_concrete
