/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple
import EndToEnd
import JointUnique
import IntegratedStability
import CoordinationLockIn
import WelfareComparison
import CanonicalJointTuple

/-!
# Uniqueness / multiplicity dichotomy (Stage 1775)

Roadmap 1770--1781, residual 6 (joint uniqueness vs multiplicity,
class C: the unconditional claim is false and the NEGATIVE
boundary is the closure). Integrated in v2.34. Canonical discipline: primitives (economy parameters,
validity, `lam`, coordination payoffs, welfare criterion) are
supplied; equilibrium paths, stationary coordinates and ballot /
adoption coordinates are constrained state coordinates of the
named equilibrium predicates, never free outcome fields. The
uniqueness and coordination multiplicity legs are stated on the
base equilibrium predicates. Stage 1770 is imported, and
`canonical_tuple_multiplicity` states multiplicity at the
canonical tuple itself: two distinct joint equilibria at the
same witness primitives, both with ballot equal to shares and
saving fractions at the normalisation level, applying Stage
1770 `equilibrium_not_unique_NEGATIVE` and
`equilibrium_derived_coordinates`. Identification of the base
uniqueness predicates with the canonical tuple is OPEN: the
base predicates have no ballot, floor, retained, ESC, sector
or active-set coordinates, so their uniqueness conclusion does
not transport to the full canonical coordinates, and the
canonical multiplicity exhibit differs in capital scale, not
in an institutional coordinate.
`canonical_tuple_bridge` records the Stage 1770 strong joint
equilibrium witness as non-vacuity only.

**Results.** The dichotomy, both sides at full equilibrium level
(not scalar zeros):
`conditional_economic_uniqueness`: at supplied valid primitives
the productive-ownership economy has exactly one infinite-horizon
equilibrium path and, for `lam < 1`, exactly one stationary
equilibrium (Stage 1028 `EndToEnd.uniqueEquilibrium` /
`stationaryUnique` composed in proof), and any two stationary
candidate pairs `(k, L)`, `(k', L')` satisfying the patient-holder
Euler condition and the labour fixed point at the same primitives
coincide (Stage 977 `JointUnique.unique` applied to each).
`multiplicity_two_equilibria_ranked`: in the coordination regime
all-stay and all-leave are both equilibria -- true equilibria of
`CoordinationLockIn.Equilibrium`, not zeros of a scalar excess
function -- all-leave Pareto-dominates all-stay and ranks strictly
higher under the named payoff-sum criterion (Stage 1305
`CoordinationLockIn.two_equilibria` composed in proof).

**Built on.** Stage 1028 `EndToEnd.uniqueEquilibrium`,
`stationaryUnique`, `productive_ownership`; Stage 977
`JointUnique.unique`; Stage 1016
`IntegratedStability.lambda_one_continuum`; Stage 1305
`CoordinationLockIn.two_equilibria`; Stage 1299
`WelfareComparison.no_general_ranking`. All composed in proof;
no equilibrium predicate is redefined.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e`, validity, `lam < 1` for stationary uniqueness | Supplied primitives / named condition |
| Stationary candidate pairs with Euler + labour equations | Constrained state coordinates satisfying the named equations |
| Uniqueness of economic equilibrium and stationary coordinates | Derived under the named conditions |
| Coordination payoffs `vA exitCost vB`, ranking criterion (Pareto / payoff sum) | Supplied primitives / named criterion |
| Two distinct equilibria, Pareto ranking, sum ranking | Derived |
| Unconditional uniqueness across regimes / institutions | False; NEGATIVE below |
| Criterion-free welfare ranking of regimes | False; NEGATIVE below |
| Multiplicity at the Stage 1770 tuple, with derived ballot and kappa coordinates | Derived there, composing Stage 1770 |
| Identification of base uniqueness with the Stage 1770 tuple; uniqueness of its full joint coordinates incl. institutional ones | OPEN, for the coordinate mismatch stated above |

**NEGATIVE.** `full_sale_continuum_NEGATIVE`: at `lam = 1` with
equal saving fractions every simplex split is stationary
(Stage 1016), so two distinct splits are two distinct stationary
distributions -- the `lam < 1` condition is load-bearing, not
technical. `no_criterion_free_ranking_NEGATIVE`: Pareto dominance
between regimes runs in both directions on Stage 1299 exhibits,
so multiplicity cannot be ranked without a named criterion.

**Non-vacuity.** `witness_concrete`: the Stage 1028 ten-component
productive-ownership conclusion (including both uniqueness legs)
at valid primitives with `lam < 1`, and the concrete coordination
numbers (three agents, payoffs `10` all-stay against `13`
all-leave, both equilibria).

**Status: PARTIAL.** The dichotomy is proved at base-predicate
level: conditional economic uniqueness, true two-equilibrium
multiplicity with ranking under a named criterion, and NEGATIVE
boundaries where the conditions fail. Remaining: uniqueness on the Stage 1770 canonical tuple under
named conditions (multiplicity there is now stated directly,
but the exhibit differs in capital scale, not institutionally),
and any uniqueness claim for institutional coordinates, which
the NEGATIVEs bound permanently.

**Kill criterion.** A capstone claiming uniqueness without its
conditions, or a multiplicity exhibit that is scalar zeros rather
than equilibria, fails this stage's gate.

**Not claimed.** Unconditional joint uniqueness (proved false in
this class), selection of one equilibrium by the theory, or a
criterion-free welfare ranking.
-/

namespace UniquenessMultiplicityDichotomy

/-- **Conditional economic uniqueness (COMPOSE).** Exactly one
equilibrium path, exactly one stationary equilibrium for
`lam < 1`, and two stationary candidate pairs at the same
primitives coincide. -/
theorem conditional_economic_uniqueness {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1)
    (α A β δ φ Lw k L k' L' : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hφ : 0 < φ) (hk : 0 < k) (hk' : 0 < k')
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hR' : β * DepreciationGolden.rgross α A δ k' = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (hL' : L' = Lw + LabourChoice.lstar (WageGrant.wage α A k')
      ((DepreciationGolden.rgross α A δ k' - 1) * k' * L') φ) :
    EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.StationaryUnique e ∧ k = k' ∧ L = L' := by
  obtain ⟨hk_eq, hL_eq⟩ := JointUnique.unique α A β δ φ Lw k L
    hα hα1 hA hβ hβ1 hδ0 hφ hk hR hL
  obtain ⟨hk'_eq, hL'_eq⟩ := JointUnique.unique α A β δ φ Lw k' L'
    hα hα1 hA hβ hβ1 hδ0 hφ hk' hR' hL'
  exact ⟨EndToEnd.uniqueEquilibrium V,
    EndToEnd.stationaryUnique V hl,
    hk_eq.trans hk'_eq.symm, hL_eq.trans hL'_eq.symm⟩

/-- **Multiplicity: two true equilibria, ranked (COMPOSE).**
All-stay and all-leave are both coordination equilibria,
all-leave Pareto-dominates all-stay, and the named payoff-sum
criterion ranks all-leave strictly higher. -/
theorem multiplicity_two_equilibria_ranked {I : Type*} [Fintype I]
    [Nonempty I] [DecidableEq I] (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) :
    CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := I) vA exitCost vB
        (fun _ => true) ∧
      (fun _ : I => false) ≠ (fun _ : I => true) ∧
      WelfareComparison.ParetoDominates (ι := I)
        (CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => true))
        (CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => false)) ∧
      (∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB
          (fun _ => false) i)
        < ∑ i, CoordinationLockIn.payoff (I := I) vA exitCost vB
            (fun _ => true) i := by
  obtain ⟨hstay, hleave, hbetter, -⟩ :=
    CoordinationLockIn.two_equilibria vA exitCost vB hcost hlone
      hfull
  refine ⟨hstay, hleave, ?_, ⟨fun i => (hbetter i).le, ?_⟩, ?_⟩
  · intro h
    have h0 := congrFun h (Classical.arbitrary I)
    simp at h0
  · exact ⟨Classical.arbitrary I, hbetter (Classical.arbitrary I)⟩
  · exact Finset.sum_lt_sum (s := (Finset.univ : Finset I))
      (f := CoordinationLockIn.payoff (I := I) vA exitCost vB
        (fun _ => false))
      (g := CoordinationLockIn.payoff (I := I) vA exitCost vB
        (fun _ => true))
      (fun i _ => (hbetter i).le)
      ⟨Classical.arbitrary I, Finset.mem_univ _,
        hbetter (Classical.arbitrary I)⟩

/-- **NEGATIVE: uniqueness fails at full sale.** With `lam = 1`
and equal saving fractions, two distinct simplex splits are both
stationary (Stage 1016 `lambda_one_continuum` in proof). -/
theorem full_sale_continuum_NEGATIVE {I : Type*} [Fintype I]
    (γ' c : ℝ) (hγ' : 0 ≤ γ') (hc : 0 < c)
    (y z : I → ℝ) (hy : VotedOwnership.Simplex y)
    (hz : VotedOwnership.Simplex z) (hyz : y ≠ z) :
    ConstrainedShares.stepK γ' 1 (fun _ => c) y = y ∧
      ConstrainedShares.stepK γ' 1 (fun _ => c) z = z ∧ y ≠ z :=
  ⟨IntegratedStability.lambda_one_continuum γ' c hγ' hc y hy,
    IntegratedStability.lambda_one_continuum γ' c hγ' hc z hz, hyz⟩

/-- **NEGATIVE: no criterion-free ranking.** Pareto dominance
between regimes runs in both directions (Stage 1299 exhibits), so
ranking multiplicity needs a named criterion. -/
theorem no_criterion_free_ranking_NEGATIVE :
    WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption :=
  ⟨WelfareComparison.no_general_ranking.1,
    WelfareComparison.no_general_ranking.2.1⟩

/-- **Non-vacuity witness.** Stage 1028 productive ownership
(including both uniqueness legs) at valid primitives, and the
concrete coordination multiplicity numbers. -/
theorem witness_concrete {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    (EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.StationaryUnique e) ∧
      CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) ∧
      CoordinationLockIn.Equilibrium (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) := by
  obtain ⟨-, huniq, -, hstat, -⟩ := EndToEnd.productive_ownership
    V hl
  obtain ⟨hstay, hleave, -⟩ :=
    CoordinationLockIn.coordination_witness
  exact ⟨⟨huniq, hstat⟩, hstay, hleave⟩

/-- **Canonical tuple bridge (non-vacuity only).** Stage 1770
has a strong joint equilibrium witness. This does not identify
the headline above with that tuple. Identification is OPEN. -/
theorem canonical_tuple_bridge :
    CanonicalJointTuple.StrongJointEquilibrium
      CanonicalJointTuple.witnessPrimitives
      (fun _ => CanonicalJointTuple.witnessState (1 / 2)) :=
  CanonicalJointTuple.witness_strong_equilibrium

/-- **Multiplicity at the Stage 1770 canonical tuple.** The
witness primitives admit two distinct joint equilibria, and at
both, at every date, ballot weights equal ownership shares and
saving fractions sum to derived FOC sum 1/3. This applies
Stage 1770 `equilibrium_not_unique_NEGATIVE` and
`equilibrium_derived_coordinates`. Unconditional uniqueness on
the canonical tuple is therefore false; conditional uniqueness
there is not proved by this stage. -/
theorem canonical_tuple_multiplicity :
    ∃ z z' : ℕ → CanonicalJointTuple.JointState (Fin 1) (Fin 1)
        (Fin 1),
      CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z ∧
        CanonicalJointTuple.JointEquilibrium
          CanonicalJointTuple.witnessPrimitives z' ∧ z ≠ z' ∧
        ∀ t, (z t).ballot = (z t).x ∧ (z' t).ballot = (z' t).x ∧
          ∑ i, (z t).kappaS i
            = (1 / 3 : ℝ) ∧
          ∑ i, (z' t).kappaS i
            = (1 / 3 : ℝ) := by
  obtain ⟨z, z', hz, hz', hne⟩ :=
    CanonicalJointTuple.equilibrium_not_unique_NEGATIVE
  refine ⟨z, z', hz, hz', hne, fun t => ?_⟩
  obtain ⟨-, -, hb, -, -, hs⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates hz t
  obtain ⟨-, -, hb', -, -, hs'⟩ :=
    CanonicalJointTuple.equilibrium_derived_coordinates hz' t
  refine ⟨hb, hb', ?_, ?_⟩
  · rw [hs]; norm_num [CanonicalJointTuple.witnessPrimitives]
  · rw [hs']; norm_num [CanonicalJointTuple.witnessPrimitives]

#print axioms
  UniquenessMultiplicityDichotomy.canonical_tuple_multiplicity

end UniquenessMultiplicityDichotomy

#print axioms
  UniquenessMultiplicityDichotomy.conditional_economic_uniqueness
#print axioms
  UniquenessMultiplicityDichotomy.multiplicity_two_equilibria_ranked
#print axioms
  UniquenessMultiplicityDichotomy.full_sale_continuum_NEGATIVE
#print axioms
  UniquenessMultiplicityDichotomy.no_criterion_free_ranking_NEGATIVE
#print axioms UniquenessMultiplicityDichotomy.witness_concrete
#print axioms UniquenessMultiplicityDichotomy.canonical_tuple_bridge
