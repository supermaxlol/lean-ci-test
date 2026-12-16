/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnershipDynamicsRegimes
import LeviesAndInheritance

/-!
# Ownership transition, joint reading (Stage 1640)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 43,
Stage 1640: `OwnershipTransitionJoint`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: the issuance share successor already
exists (Stage 1257), the interest-transfer saving step already
exists (Stage 1297), and the levy/inheritance successor already
exists (Stage 1261). This file defines no new share dynamics. It
names one next-distribution map over the joint tuple as the
composition of those existing steps -- transfer-augmented saving,
then issuance at the used rule, then levy redistribution -- and
reads its simplex and floor properties off the three named base
theorems in one headline. Where the issuance rate comes from is
Stage 1638; that ownership reproduces at a common fixed point is
Stage 1646; neither is claimed here.

**Headline.** `next_distribution_joint` composes, inside its proof,
`OwnershipDynamicsRegimes.transferStep_simplex` (Stage 1297, with
the positive carried-wealth witness derived from simplex shares
and positive patience, not supplied),
`OwnershipShareMap.successor_simplex_floor` (Stage 1257) and
`LeviesAndInheritance.levySuccessor_simplex_floor` (Stage 1261,
at the derived log weights and the used rule). The composed map
`nextDistribution` is `levyStep` after `regimeSuccessor` and
nothing else; at zero interest transfer it is identified, by
Stage 1297 `zero_interest_recovers`, with the Stage 1261
`levySuccessor` at the used rule and derived weights, so the
zero-interest next distribution is the landed successor with a
levy appended, not a second dynamics. The general-interest
simplex and levy floor are read off the transfer step through
issuance and the levy step.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, constitution `c`, low-rule range `hlo0`, `hlo1` | Supplied (Stage 1257 objects) |
| Issuance rate `γi`, interest transfer `interest`, levy rate `τ`, lender type | Supplied; deriving `γi` from derived saving is Stage 1638, the levy rule is a policy choice, not derived |
| Current shares `x` on the simplex | Supplied |
| Saving weights `weightsOf par` (patience by type) | Derived in Stage 1257; read off here, and their positivity comes from `V.hβi` |
| Used issuance rule `lamUsed c x` and its range in `[0, 1]` | Derived (Stage 1253 rule, Stage 1257 `lamUsed_mem_Icc`) |
| Transfer step on the simplex | Derived (Stage 1297 `transferStep_simplex`) |
| Issuance successor on the simplex, equal-part floor, strict positivity when `γi > 0` and the used rule is not full pro rata | Derived (Stage 1257 `successor_simplex_floor`) |
| Levy successor on the simplex with floor `τ / card I` | Derived (Stage 1261 `levySuccessor_simplex_floor`) |
| Composed next distribution on the simplex with the levy floor, and its zero-interest identification with the levy successor | Derived here by composition only |
| Ownership reproducing at the joint fixed point; issuance supply from derived saving; dilution priced at clearing prices | Not claimed; Stages 1638, 1643, 1646 |

**NEGATIVE.** `zero_issuance_no_equal_part_floor_NEGATIVE`: at
zero issuance the equal-part floor of the Stage 1257 successor is
not positive, by the exact characterisation inside
`successor_simplex_floor`. Issuance alone creates no floor when
nothing is issued; in the composed map any unconditional floor
must come from a positive levy `τ`, and asserting one from the
issuance leg at `γi = 0` is false.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness` and Stage 1261 `levy_witness`: valid witness
parameters, equal shares on the simplex, successor `(3/8, 5/8)`
at issuance rate `1/4`, and levy successor `(1/8, 7/8)` from
`(0, 1)` at `τ = 1/4`, so the hypotheses and both successor legs
of the headline are inhabited at concrete values.

**Status: PARTIAL (BRIDGE).** The one-map identification is
proved as stated from the three named base theorems. This is not
new ownership dynamics, not a derivation of the issuance rate or
the levy rule, and not the firm/issuance/ownership fixed point:
those remain supplied or later-stage objects exactly as tabled
above.
-/

namespace OwnershipTransitionJoint

/-- The one next-distribution map over the tuple: the Stage 1297
regime successor (transfer-augmented saving, then issuance at the
used rule) followed by the Stage 1261 levy step. Composition of
existing steps only; no new dynamics is defined. -/
noncomputable def nextDistribution {I κ J : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi interest : ℝ) (lender : I) (τ : ℝ) (x : I → ℝ) : I → ℝ :=
  LeviesAndInheritance.levyStep τ
    (OwnershipDynamicsRegimes.regimeSuccessor par c γi interest
      lender x)

/-- **Headline (BRIDGE).** The composed next distribution stays on
the simplex with every share at least the levy floor `τ / card I`;
at zero interest transfer it is exactly the Stage 1261 levy
successor at the used rule and the derived log weights; and the
two legs are read off alongside: the Stage 1261 levy successor on
the simplex with its floor, the Stage 1257 issuance successor on
the simplex with its equal-part floor and conditional strict
positivity, and the Stage 1297 transfer step on the simplex. -/
theorem next_distribution_joint {I κ J : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J]
    [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (γi interest τ : ℝ) (hγi : 0 ≤ γi) (hint : 0 ≤ interest)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (lender : I) (x : I → ℝ) (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex
        (nextDistribution par c γi interest lender τ x) ∧
      (∀ i, τ / (Fintype.card I : ℝ)
        ≤ nextDistribution par c γi interest lender τ x i) ∧
      nextDistribution par c γi 0 lender τ x
        = LeviesAndInheritance.levySuccessor γi
            (GovernanceFeedbackAndAmendment.lamUsed c x)
            (OwnershipShareMap.weightsOf par) τ x ∧
      VotedOwnership.Simplex
        (LeviesAndInheritance.levySuccessor γi
          (GovernanceFeedbackAndAmendment.lamUsed c x)
          (OwnershipShareMap.weightsOf par) τ x) ∧
      (∀ i, τ / (Fintype.card I : ℝ)
        ≤ LeviesAndInheritance.levySuccessor γi
            (GovernanceFeedbackAndAmendment.lamUsed c x)
            (OwnershipShareMap.weightsOf par) τ x i) ∧
      VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor par c γi x) ∧
      (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * γi
            / (Fintype.card I : ℝ) / (1 + γi)
          ≤ OwnershipShareMap.shareSuccessor par c γi x i) ∧
      (0 < γi → GovernanceFeedbackAndAmendment.lamUsed c x < 1 →
        ∀ i, 0 < OwnershipShareMap.shareSuccessor par c γi x i) ∧
      VotedOwnership.Simplex
        (OwnershipDynamicsRegimes.transferStep par interest lender
          x) := by
  obtain ⟨i0, hi0x⟩ : ∃ i, 0 < x i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, x i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hx.1 i)
    rw [hx.2] at hsum
    norm_num at hsum
  have htransfer :=
    OwnershipDynamicsRegimes.transferStep_simplex par hint lender
      (fun i => (V.hβi i).le) hx.1 (mul_pos (V.hβi i0) hi0x)
  have hlam := OwnershipShareMap.lamUsed_mem_Icc c x hlo0 hlo1
  have hregime : VotedOwnership.Simplex
      (OwnershipDynamicsRegimes.regimeSuccessor par c γi interest
        lender x) :=
    VotedOwnership.issue_simplex γi
      (GovernanceFeedbackAndAmendment.lamUsed c x) _ hγi hlam.1
      hlam.2 htransfer
  obtain ⟨hnext_simplex, hnext_floor⟩ :=
    LeviesAndInheritance.levyStep_simplex_floor hτ0 hτ1 hregime
  have hzero_id : nextDistribution par c γi 0 lender τ x
      = LeviesAndInheritance.levySuccessor γi
          (GovernanceFeedbackAndAmendment.lamUsed c x)
          (OwnershipShareMap.weightsOf par) τ x := by
    unfold nextDistribution LeviesAndInheritance.levySuccessor
    congr 1
    exact OwnershipDynamicsRegimes.zero_interest_recovers par c γi
      lender x
  obtain ⟨hlevy_simplex, hlevy_floor⟩ :=
    LeviesAndInheritance.levySuccessor_simplex_floor hγi hlam.1
      hlam.2 hτ0 hτ1 (fun i => V.hβi i) hx
  obtain ⟨hsucc_simplex, hsucc_floor, -, hsucc_pos⟩ :=
    OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1 γi
      hγi x hx
  exact ⟨hnext_simplex, hnext_floor, hzero_id, hlevy_simplex,
    hlevy_floor, hsucc_simplex, hsucc_floor, hsucc_pos, htransfer⟩

/-- **NEGATIVE.** At zero issuance the equal-part floor of the
Stage 1257 successor is not positive: the floor characterisation
inside `successor_simplex_floor` would force `0 < 0`. Any
unconditional floor in the composed map must come from the levy
leg, not from issuance that does not happen. -/
theorem zero_issuance_no_equal_part_floor_NEGATIVE {I κ J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J]
    [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (x : I → ℝ) (hx : VotedOwnership.Simplex x) :
    ¬ 0 < (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * (0 : ℝ)
        / (Fintype.card I : ℝ) / (1 + 0) := by
  intro hpos
  obtain ⟨-, -, hiff, -⟩ :=
    OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1 0
      le_rfl x hx
  exact lt_irrefl 0 (hiff.mp hpos).1

/-- **Non-vacuity witness.** Stage 1257 `share_map_witness` and
Stage 1261 `levy_witness` at concrete values: valid parameters,
equal shares on the simplex, issuance successor `(3/8, 5/8)`,
levy successor `(1/8, 7/8)` from `(0, 1)`. -/
theorem witness_concrete :
    DynamicComputeEquilibriumState.ParamsValid
        (OwnershipShareMap.witnessParamsOf 1) ∧
      VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      OwnershipShareMap.shareSuccessor
          (OwnershipShareMap.witnessParamsOf 1)
          OwnershipShareMap.witnessConstitution (1 / 4)
          ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
      LeviesAndInheritance.levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6]
          (1 / 4) ![0, 1] = ![1 / 8, 7 / 8] := by
  obtain ⟨hV, -, hsimplex, -, -, -, -, hsucc, -, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  exact ⟨hV, hsimplex, hsucc, LeviesAndInheritance.levy_witness.1⟩

end OwnershipTransitionJoint

#print axioms OwnershipTransitionJoint.next_distribution_joint
#print axioms
  OwnershipTransitionJoint.zero_issuance_no_equal_part_floor_NEGATIVE
#print axioms OwnershipTransitionJoint.witness_concrete
