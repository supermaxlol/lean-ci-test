/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OverlapMultipleEquilibria
import CoordinationLockIn
import CRRAMultiplicity
import ComputeEquilibriumMultiplicityBoundaries

/-!
# Joint equilibrium multiplicity, NEGATIVE (Stage 1652)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1652:
`JointEquilibriumMultiplicityNegative`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: multiplicity exhibits already exist, and
this file constructs no fresh example. It maps the named regimes
onto one statement, with each leg kept at exactly the strength the
base proves. In particular the audit's Stage 1283 citation is
carried at its proved strength, not its title: the base itself
downgrades `CRRAMultiplicity.multiplicity_exhibit` to two zeros of a
scalar excess-demand function and proves by `walras_gap` that
neither zero is an equilibrium of the stated endowment economy.
Quoting it as equilibrium multiplicity would overclaim, so the
downgrade is inside the headline. Genuine equilibrium multiplicity
is carried by the overlapping-payoff exhibit, whose certificate is
actual global household optimality with exact budgets and clearing.

**Headline.** `joint_multiplicity_negative` composes, inside its
proof, `OwnershipMultiplicity.two_actual_equilibria` (two actual
equilibria of one two-household, two-asset, four-state economy, with
distinct prices and distinct holdings),
`CoordinationLockIn.two_equilibria` (Stage 1305: under a supplied
threshold value function, all-stay and all-leave are both equilibria
and all-leave pays every agent strictly more),
`CRRAMultiplicity.multiplicity_exhibit` with
`CRRAMultiplicity.walras_gap` (two distinct positive scalar zeros,
each with goods excess demand exactly half its price, hence not
equilibria of the stated economy), and
`ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation`
(Stage 1245: the second equilibrium's price vector is outside the
identified set of the first, so the multiplicity is not an
identification artefact). No identification between these regimes
and a Stage 1647--1650 joint tuple is supplied or claimed; they
share no common tuple in the base.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Overlapping-payoff economy data `OwnershipMultiplicity.D`, `endowment`, `initial`, `supply`, and its two price/holding pairs | Supplied concrete exhibit in the base; budgets, clearing and global optimality are proved there, not assumed |
| Coordination values `vA, exitCost, vB`, non-negative exit cost, lone-switcher and full-coordination inequalities | Supplied (Stage 1305 hypotheses); the threshold form of `vB` is a modelling choice in the base |
| Scalar exhibit parameters (curvature `2`, taste `1 / 2`, fixed supply `3 / 2`) | Supplied inside `CRRAMultiplicity.exhibitExcess`; the fixed supply is not the stated households' endowment, which is exactly the Walras gap |
| Two actual equilibria with distinct prices and holdings | Derived (`OwnershipMultiplicity.two_actual_equilibria`) |
| All-stay and all-leave equilibria, all-leave strictly better for every agent | Derived (Stage 1305 `two_equilibria`) |
| Two distinct positive scalar zeros; goods excess at each zero equal to half its price and positive | Derived (Stage 1283 `multiplicity_exhibit`, `walras_gap`) |
| Second price vector outside the first's identified set | Derived (Stage 1245 `fibre_characterisation` at the exhibit prices) |
| Multiplicity of one Stage 1647--1650 joint equilibrium tuple; equilibrium multiplicity in the scalar CRRA exhibit; selection or welfare ranking across regimes; no-equilibrium regimes | Not claimed; the scalar leg is explicitly not equilibria, and no-joint-equilibrium is Stage 1626's question, not this stage's |

**NEGATIVE.** `uniqueness_and_canonical_selection_false_NEGATIVE`:
unconditional market-price uniqueness is false in the
overlapping-payoff class (`OwnershipMultiplicity.
market_price_uniqueness_false`), and the scalar zero predicate does
not canonically select a price (`CRRAMultiplicity.
selection_not_canonical`). Any uniqueness or selection claim for
the joint programme must therefore carry its regime conditions, as
Stage 1651 does.

**Non-vacuity.** `witness_concrete` reuses Stage 1305
`coordination_witness`: three agents, incumbent value `10`,
alternative value `8 + 2 * m`, exit cost `1`, where all-stay and
all-leave are both equilibria with numbers, alongside the distinct
exhibit prices.

**Status: PARTIAL (BRIDGE).** Multiplicity is proved as stated in
each named regime from the base theorems, including the scalar
leg's downgrade. This is not multiplicity of one joint equilibrium
tuple, because the base contains no identification of these regimes
with that tuple, and none is invented here.
-/

namespace JointEquilibriumMultiplicityNegative

/-- **Headline (BRIDGE, NEGATIVE).** Multiplicity by regime, at base
strength: two actual equilibria with distinct prices and holdings in
the overlapping-payoff economy; all-stay and all-leave coordination
equilibria with all-leave strictly better; two distinct positive
scalar excess-demand zeros that are not equilibria of the stated
economy (goods excess half the price); and the second price vector
outside the first's identified set. -/
theorem joint_multiplicity_negative {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    (OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply (OwnershipMultiplicity.prices 0)
        (OwnershipMultiplicity.current 0)
        (OwnershipMultiplicity.holdings 0) ∧
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply (OwnershipMultiplicity.prices 1)
        (OwnershipMultiplicity.current 1)
        (OwnershipMultiplicity.holdings 1) ∧
      OwnershipMultiplicity.prices 0 ≠ OwnershipMultiplicity.prices 1 ∧
      OwnershipMultiplicity.holdings 0
        ≠ OwnershipMultiplicity.holdings 1) ∧
    (CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => true) ∧
      (∀ i : I, CoordinationLockIn.payoff vA exitCost vB
          (fun _ => false) i
        < CoordinationLockIn.payoff vA exitCost vB (fun _ => true) i)) ∧
    (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      CRRAMultiplicity.exhibitExcess p₁ = 0 ∧
      CRRAMultiplicity.exhibitExcess p₂ = 0 ∧
      CRRAMultiplicity.goodsExcess p₁ = p₁ / 2 ∧
      0 < CRRAMultiplicity.goodsExcess p₁ ∧
      CRRAMultiplicity.goodsExcess p₂ = p₂ / 2 ∧
      0 < CRRAMultiplicity.goodsExcess p₂) ∧
    (1 : Fin 2) ∉ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
      OwnershipMultiplicity.prices (OwnershipMultiplicity.prices 0) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hpne, hex₁, hex₂, -, -, -, -, -⟩ :=
    CRRAMultiplicity.multiplicity_exhibit
  obtain ⟨hgap₁, hpos₁⟩ := CRRAMultiplicity.walras_gap hp₁ hex₁
  obtain ⟨hgap₂, hpos₂⟩ := CRRAMultiplicity.walras_gap hp₂ hex₂
  obtain ⟨hstay, hleave, hbetter, -⟩ :=
    CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone hfull
  have hfibre :=
    (ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation
      OwnershipMultiplicity.prices OwnershipMultiplicity.prices 0 0).2.1 1
  refine ⟨OwnershipMultiplicity.two_actual_equilibria,
    ⟨hstay, hleave, hbetter⟩,
    ⟨p₁, p₂, hp₁, hp₂, hpne, hex₁, hex₂, hgap₁, hpos₁, hgap₂, hpos₂⟩,
    fun hmem => OwnershipMultiplicity.distinct_prices
      (hfibre.mp hmem).symm⟩

/-- **NEGATIVE.** Unconditional market-price uniqueness is false in
the overlapping-payoff class, and the scalar zero predicate selects
no canonical price. Uniqueness and selection claims must carry
their regime conditions. -/
theorem uniqueness_and_canonical_selection_false_NEGATIVE :
    (¬ ∀ (q r c d : Fin 2 → ℝ) (a b : Fin 2 → Fin 2 → ℝ),
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply q c a →
      OwnershipPositive.IsEquilibrium OwnershipMultiplicity.D
        OwnershipMultiplicity.endowment OwnershipMultiplicity.initial
        OwnershipMultiplicity.supply r d b → q = r) ∧
    ¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0 :=
  ⟨OwnershipMultiplicity.market_price_uniqueness_false,
    CRRAMultiplicity.selection_not_canonical⟩

/-- **Non-vacuity witness.** Stage 1305 `coordination_witness` at
three agents with values `10`, `8 + 2 * m` and exit cost `1`: both
profiles are equilibria, and the overlapping-payoff exhibit prices
are distinct. -/
theorem witness_concrete :
    CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
    CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) ∧
    OwnershipMultiplicity.prices 0 ≠ OwnershipMultiplicity.prices 1 :=
  ⟨CoordinationLockIn.coordination_witness.1,
    CoordinationLockIn.coordination_witness.2.1,
    OwnershipMultiplicity.distinct_prices⟩

end JointEquilibriumMultiplicityNegative

#print axioms JointEquilibriumMultiplicityNegative.joint_multiplicity_negative
#print axioms JointEquilibriumMultiplicityNegative.uniqueness_and_canonical_selection_false_NEGATIVE
#print axioms JointEquilibriumMultiplicityNegative.witness_concrete
