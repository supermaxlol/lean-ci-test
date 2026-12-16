/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing

/-!
# Slack/binding disjunction (Stage 1688)

Roadmap closure 1667--1696, Milestone 48, Stage 1688:
`SlackBindingDisjunction`. Separate draft; not integrated and not
published. Classified COMPOSE/BRIDGE by the overlap audit: Stage
1320 `clearing_regimes` is the disjunction; the new content is
exclusivity and the rent-sign dichotomy, i.e. the disjunction is a
partition, so regime case analysis in later stages is exhaustive
and non-overlapping.

**Results.** `slack_xor_binding`: every clearing tuple is slack
(price at unit cost, zero rent, quantity within capacity) or
binding (price above unit cost, all operators at capacity,
quantity equal total capacity, positive rent), and not both.
`rent_sign_dichotomy`: rent is zero in slack, positive in binding.

**Built on.** Stage 1320 `clearing_regimes` and `witness_clearing`
composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives and a clearing tuple `h` | Supplied |
| Regime disjunction | Derived (Stage 1320) |
| Exclusivity of the regimes; rent sign by regime | Derived here |
| Which regime occurs at given primitives | Determined by Stage 1320 existence/uniqueness (1687), not by this partition alone |
| Regime of a Stage 1321 tuple date | Not claimed |

**NEGATIVE.** `binding_not_slack_NEGATIVE`: the Stage 1320 binding
witness has price `2 ≠ 1 = unit cost`, so the slack pin does not
clear every economy; quoting the pin as the general price fails
exactly in binding.

**Non-vacuity.** `witness_concrete`: the binding witness satisfies
the binding disjunct with rent `1 / 4`.

**Status: PROVED (COMPOSE/BRIDGE).** Slack/binding is a partition
of clearing with rent sign attached. The Stage 1656 unit-cost pin
is thereby located as one cell of a partition, not the price
theorem.

**Not claimed.** A slack witness at the binding primitives, or
regime selection dynamics.
-/

namespace SlackBindingDisjunction

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Headline (COMPOSE).** The regime disjunction is exclusive. -/
theorem slack_xor_binding (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    ((p = JointComputeFactorChoice.unitCost q a ∧
        (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
        C ≤ ∑ j, cap j) ∨
      (JointComputeFactorChoice.unitCost q a < p ∧
        (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
        0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
    ¬ ((p = JointComputeFactorChoice.unitCost q a) ∧
      JointComputeFactorChoice.unitCost q a < p) := by
  refine ⟨clearing_regimes A α γ K L q a cap w r p C cons invG Mh x
    hA hK hL hγ h, fun ⟨hslack, hbind⟩ => by
    rw [hslack] at hbind
    exact lt_irrefl _ hbind⟩

/-- **Rent-sign dichotomy.** Rent `(p - unitCost) * C` is zero or
positive, by regime, never negative at clearing. -/
theorem rent_sign_dichotomy (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∨
      0 < (p - JointComputeFactorChoice.unitCost q a) * C := by
  rcases (slack_xor_binding A α γ K L q a cap w r p C cons invG Mh x
    hA hK hL hγ h).1 with ⟨-, hrent, -⟩ | ⟨-, -, -, hrent⟩
  · exact Or.inl hrent
  · exact Or.inr hrent

/-- **NEGATIVE.** The binding witness is not slack: price `2`,
unit cost `1`. -/
theorem binding_not_slack_NEGATIVE :
    ¬ (2 : ℝ) = JointComputeFactorChoice.unitCost
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
  rw [witness_unit_cost]
  norm_num

/-- **Non-vacuity witness.** Binding disjunct at the Stage 1320
witness, rent `1 / 4`. -/
theorem witness_concrete :
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) ∧
      (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4) = 1 / 4 :=
  ⟨witness_clearing.1, witness_clearing.2.2.1⟩

end SlackBindingDisjunction

#print axioms SlackBindingDisjunction.slack_xor_binding
#print axioms SlackBindingDisjunction.rent_sign_dichotomy
#print axioms SlackBindingDisjunction.binding_not_slack_NEGATIVE
#print axioms SlackBindingDisjunction.witness_concrete
