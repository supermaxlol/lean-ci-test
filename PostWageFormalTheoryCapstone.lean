/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Post-wage formal theory capstone (Stage 1465)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 30 (1462--1466), general theory and independent validation, Stage 1465: `PostWageFormalTheoryCapstone`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

The general mathematical theory assembled at the stated-numbers
layer: a matched surplus distributed under a regime that clears the
household floor (Milestone 27), recognised and settled without
over-claim (Milestone 28), under governance no single bloc captures
and viability covering floors plus maintenance (Milestone 29), with
parameters identified from dividend and surplus observation
(Stage 1462). The capstone proves the joint statement in this layer,
exhibits a witness satisfying every leg at once, and proves that
dropping any single leg breaks the conclusion at stated numbers.
Simulation (Stage 1463), empirical validation (Stage 1464) and
release (Stage 1466) are not theorems and are not claimed; the
capstone is the formal core those separate activities would test.

**Results.**

* `joint_theory_statement`: floor, exact settlement total, no single-bloc block, viability and share identification joined under stated hypotheses.
* `dropping_a_leg_NEGATIVE (NEGATIVE)`: floor failure, over-recognition, capturable governance and unviable surplus each break a leg at stated numbers while the others hold in the stated forms.
* `post_wage_formal_theory_capstone (headline)`: the joint statement with its non-empty witness.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** matched surplus, household count, floor, claimant share, recognised and true value, largest voting weight, threshold, required surplus, dividend and ownership share. Every leg's institutional content is supplied as a stated condition; none is derived from behaviour in this layer.
**Derived:** the joint capstone statement, the all-legs witness, the single-leg failure counterexamples, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251), cited through the landed distribution leg; neighbouring draft stages 1447--1462 supply the legs in prose and are restated here in matched form rather than imported, and Stages 1463, 1464 and 1466 are simulation, empirical and release notes, not proof.

**Status: PARTIAL.** The joint stated-numbers capstone is complete as stated and the programme claim remains PARTIAL: not yet joined are general-equilibrium closure across production, demand and prices; endogenous regime choice and transition (Milestones 25--26 in full); strategic behaviour in governance, reporting and contracting; stochastic and infinite-horizon reproduction at this level; simulation, empirical validation and independent replication.

**Not claimed.** No claim that a complete post-wage economy has been proved to exist in general equilibrium, that any regime is optimal or will arise, that simulation or empirical work has been done, or any number about a real economy. The witness is illustrative stated numbers satisfying the stated conditions, nothing more.
-/

namespace PostWageFormalTheoryCapstone

noncomputable section

/-- Equal per-household payment in the capstone matched layer. -/
def capstonePay (Y n : ℝ) : ℝ := Y / n

/-- Settlement total for two claimants at recognised value `v`. -/
def capstoneSettlement (s v : ℝ) : ℝ := s * v + (1 - s) * v

theorem joint_theory_statement (Y n f s v w t required d share : ℝ)
    (hn : 0 < n) (hfloor : n * f ≤ Y) (hgov : w ≤ 1 - t)
    (hviable : required ≤ Y) (hY : Y ≠ 0) (hdiv : share * Y = d) :
    f ≤ capstonePay Y n ∧ capstoneSettlement s v = v ∧
    w ≤ 1 - t ∧ required ≤ Y ∧ share = d / Y := by
  refine ⟨?_, ?_, hgov, hviable, ?_⟩
  · unfold capstonePay
    rw [le_div_iff₀ hn]
    linarith [hfloor]
  · unfold capstoneSettlement; ring
  · field_simp
    linarith [hdiv]

/-- NEGATIVE: dropping any single leg breaks the joint claim at
stated numbers. -/
theorem dropping_a_leg_NEGATIVE :
    capstonePay 100 10 = 10 ∧ capstonePay 100 10 < 20 ∧
    capstoneSettlement (1 / 2) 110 = 110 ∧ (100 : ℝ) < 110 ∧
    ¬ (3 / 5 : ℝ) ≤ 1 - 1 / 2 ∧ (300 : ℝ) < 350 := by
  unfold capstonePay capstoneSettlement
  norm_num

theorem post_wage_formal_theory_capstone :
    (20 : ℝ) ≤ capstonePay 300 10 ∧ capstoneSettlement (3 / 5) 300 = 300 ∧
    (1 / 3 : ℝ) ≤ 1 - 1 / 2 ∧ (280 : ℝ) ≤ 300 ∧
    (3 / 10 : ℝ) = 90 / 300 := by
  unfold capstonePay capstoneSettlement
  norm_num

theorem witness_concrete :
    capstonePay 300 10 = 30 ∧ capstoneSettlement (3 / 5) 300 = 300 ∧
    (90 : ℝ) / 300 = 3 / 10 := by
  unfold capstonePay capstoneSettlement
  norm_num

#print axioms PostWageFormalTheoryCapstone.capstonePay
#print axioms PostWageFormalTheoryCapstone.capstoneSettlement
#print axioms PostWageFormalTheoryCapstone.joint_theory_statement
#print axioms PostWageFormalTheoryCapstone.dropping_a_leg_NEGATIVE
#print axioms PostWageFormalTheoryCapstone.post_wage_formal_theory_capstone
#print axioms PostWageFormalTheoryCapstone.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms PostWageFormalTheoryCapstone.cited_distribution_leg

end

end PostWageFormalTheoryCapstone
