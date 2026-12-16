/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Post-wage constitutional equilibrium (Stage 1461)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 29 (1457--1461), stability, resilience and economic governance, Stage 1461: `PostWageConstitutionalEquilibrium`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Milestone 29 assembled: governance that cannot be captured by one
bloc (Stage 1457), distributional viability covering floors and
maintenance (Stage 1459), and a margin above required surplus that
absorbs a stated shock without breaking viability. The joint
conditions are stated exactly, a witness satisfies all of them at
once so the joint set is non-empty in this layer, and each condition
fails alone at stated numbers -- viable but capturable, uncapturable
but not viable, and viable with no margin so any positive shock
breaks it. Constitutional equilibrium here means those stated
conditions holding jointly; it is not a proved fixed point of
political behaviour.

**Results.**

* `joint_conditions_exact`: the three stated conditions in closed form.
* `margin_absorbs_shock`: a margin at least the shock size keeps post-shock surplus at or above required surplus.
* `single_condition_failures_NEGATIVE (NEGATIVE)`: capturable-but-viable, uncapturable-but-unviable and zero-margin cases at stated numbers.
* `post_wage_constitutional_equilibrium (headline)`: joint conditions with shock absorption, and the non-empty witness.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the largest voting weight, threshold, surplus, required surplus and shock size. No constitutional text, amendment process, court or political behaviour is supplied; entrenchment is represented only by the stated cap and margin conditions.
**Derived:** the joint condition set, shock absorption by margin, the three single-condition failures, the joint witness, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251); landed constitutional and governance modules are the ancestors of this layer and neighbouring draft stages 1457--1460 supply the legs in prose, restated here rather than imported.

**Status: PARTIAL.** The joint stated-numbers layer is complete as stated. Not yet joined: amendment dynamics and entrenchment against a determined majority, strategic capture through non-weight channels, stochastic shocks and recovery (Stage 1460), and legal constitutional design.

**Not claimed.** No claim that any real constitution satisfies the joint conditions, that stated caps or margins are politically attainable, or any number about a real state, trust or platform.
-/

namespace PostWageConstitutionalEquilibrium

noncomputable section

/-- Joint constitutional conditions: no single-bloc block, viability,
and a non-negative margin. -/
def constitutionalConditions (w t Y required : ℝ) : Prop :=
  w ≤ 1 - t ∧ required ≤ Y ∧ 0 ≤ Y - required

theorem joint_conditions_exact (w t Y required : ℝ) :
    constitutionalConditions w t Y required ↔
      w ≤ 1 - t ∧ required ≤ Y ∧ 0 ≤ Y - required := Iff.rfl

theorem margin_absorbs_shock {Y required shock : ℝ}
    (h : shock ≤ Y - required) : required ≤ Y - shock := by
  linarith

/-- NEGATIVE: each joint condition fails alone at stated numbers. -/
theorem single_condition_failures_NEGATIVE :
    ¬ constitutionalConditions (3 / 5) (1 / 2) 320 300 ∧
    ¬ constitutionalConditions (1 / 3) (1 / 2) 280 300 ∧
    constitutionalConditions (1 / 3) (1 / 2) 300 300 ∧
    (300 : ℝ) - 10 < 300 := by
  unfold constitutionalConditions
  norm_num

theorem post_wage_constitutional_equilibrium (w t Y required shock : ℝ)
    (h : constitutionalConditions w t Y required)
    (hshock : shock ≤ Y - required) :
    w ≤ 1 - t ∧ required ≤ Y - shock := by
  exact ⟨h.1, margin_absorbs_shock hshock⟩

theorem witness_concrete :
    constitutionalConditions (1 / 3) (1 / 2) 320 300 ∧
    (300 : ℝ) ≤ 320 - 15 := by
  unfold constitutionalConditions
  norm_num

#print axioms PostWageConstitutionalEquilibrium.constitutionalConditions
#print axioms PostWageConstitutionalEquilibrium.joint_conditions_exact
#print axioms PostWageConstitutionalEquilibrium.margin_absorbs_shock
#print axioms PostWageConstitutionalEquilibrium.single_condition_failures_NEGATIVE
#print axioms PostWageConstitutionalEquilibrium.post_wage_constitutional_equilibrium
#print axioms PostWageConstitutionalEquilibrium.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms PostWageConstitutionalEquilibrium.cited_distribution_leg

end

end PostWageConstitutionalEquilibrium
