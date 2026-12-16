/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernanceProductionFeedback
import CaptureConcentration

/-!
# Governance and P9 coordinates in the tuple (Stage 1703)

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

**Headline.** `governance_p9_coordinates_PARTIAL` joins Stage 1657 base `governed_equilibrium_of_feedback_closure` (governed tuple, subgame perfection) with Stage 1658 base Herfindahl bounds at three supplied P9 distributions. The distributions are not derived from the tuple shares.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Wrong-version constitution unreachable (Stage 1657 NEGATIVE base).

**Non-vacuity.** Concrete Herfindahl witness `![3/4,1/4]`/`![1/2,1/2]`.

**Status: PARTIAL (COMPOSE). Governance inside tuple plus P9 reading; P9 distributions and feedback closure supplied.**
-/

namespace GovernanceP9Coordinates

/-- **Headline (COMPOSE, PARTIAL).** Governed equilibrium tuple
plus P9 concentration bounds at supplied distributions. -/
theorem governance_p9_coordinates_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hGood : Good ⊆ InvariantDomainAndTruncation.InvariantStates
      (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0 : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : GovernanceProductionFeedback.FeedbackClosure (I := I)
      (κ := κ) (J := J) (P := P) par b game Good)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (x w v : I → ℝ)
    (hx0' : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    (∃ ge : GovernedEconomyFinite.GovernedEquilibrium (I := I)
        (κ := κ) (J := J) (P := P) par b game,
      ge.eq.state 0 = s0 ∧
      AmendmentBackwardInduction.SubgamePerfect (I := I)
        (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J)
          game ge.eq.state)
        (AmendmentBackwardInduction.govPath (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P)
            (J := J) game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access)) ∧
    (1 / (Fintype.card I : ℝ) ≤ CaptureConcentration.herf x ∧
      CaptureConcentration.herf x ≤ 1) ∧
    (1 / (Fintype.card I : ℝ) ≤ CaptureConcentration.herf w ∧
      CaptureConcentration.herf w ≤ 1) ∧
    (1 / (Fintype.card I : ℝ) ≤ CaptureConcentration.herf v ∧
      CaptureConcentration.herf v ≤ 1) := by
  obtain ⟨ge, hge0, hsub, -⟩ :=
    GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure
      par V b game Good s0 hGood hs0 hx0 hclose hbK hbKc
  exact ⟨⟨ge, hge0, hsub⟩,
    ⟨CaptureConcentration.herfindahl_ge hx1,
      CaptureConcentration.herfindahl_le_one hx0' hx1⟩,
    ⟨CaptureConcentration.herfindahl_ge hw1,
      CaptureConcentration.herfindahl_le_one hw0 hw1⟩,
    ⟨CaptureConcentration.herfindahl_ge hv1,
      CaptureConcentration.herfindahl_le_one hv0 hv1⟩⟩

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
    CaptureConcentration.herf ![3 / 4, 1 / 4] = 5 / 8 ∧
    CaptureConcentration.herf ![1 / 2, 1 / 2] = 1 / 2 ∧
    ¬ (1 / 2 : ℝ) < ![1 / 2, 1 / 2] 0 := by
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

end GovernanceP9Coordinates

#print axioms GovernanceP9Coordinates.governance_p9_coordinates_PARTIAL
#print axioms GovernanceP9Coordinates.version_mismatch_no_governed_step_NEGATIVE
#print axioms GovernanceP9Coordinates.witness_concrete
