/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import UnequalPatienceComputeGE
import UnequalPatienceLimit
import HeterogeneousCRRA

/-!
# Heterogeneous-patience household closure (Stage 1635)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1635:
`HeterogeneousPatienceHouseholdClosure`. Separate draft; not integrated
into the formal library and not published. Classified BRIDGE by the
overlap audit: heterogeneous-patience dynamics already exist (Stage
1181), their identification with the joint saving path already exists
(Stage 1259), and heterogeneous-CRRA equilibrium uniqueness already
exists (Stage 478). This file redefines no patience profile, share
path, aggregate demand or equilibrium notion. It transports those
objects into the household block of Milestone 42 without collapsing
them to a representative household: the aggregate saving weight stays
the share-weighted mean of the distinct type weights, each type keeps
its own Euler factor, and the CRRA households keep their own wealth,
elasticity and demand weights. Closure of the household block itself
is Stage 1636.

**Headline.** `heterogeneous_patience_household_bridge` composes,
inside its proof, `UnequalPatienceComputeGE.aggregate_saving_heterogeneous`
(Stage 1181), `UnequalPatienceLimit.sharePath_eq_jointPath`
(Stage 1259, at the same patience weights and initial shares) and
`HeterogeneousCRRA.hetero_unique` (Stage 478). The vertex clauses are
the anti-collapse content: concentrating ownership on type `i` gives
aggregate weight `β i`, concentrating on type `j` gives `β j`, and
when `β i ≠ β j` those aggregates differ, so no single representative
patience reproduces the aggregate law at both distributions.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Patience profile `β`, initial shares `x` on the simplex, bounds `b`, `B` | Supplied |
| Issuance parameters `γ`, `lam` and date `t` in the share path | Supplied; the rule is not chosen here (Stage 1638) |
| CRRA data `θ`, `K`, wealth `W`, elasticities `σ` with `1 ≤ σ h`, weights `a`, and the two joint equilibria at `q`, `q'` | Supplied (Stage 478 hypotheses) |
| Aggregate saving weight `aggPatience β x` trapped in `[b, B]` | Derived (Stage 1181) |
| Vertex aggregates `= β i`, `= β j`, distinct when `β i ≠ β j` | Derived (Stage 1181); representative collapse excluded |
| Per-type Euler growth at each type's own factor `β i` along the Stage 1177 policy | Derived (Stage 1181, fifth clause) |
| Share path at weights `β` equals the Stage 885 joint path at the same weights | Derived (Stage 1259 identification) |
| Uniqueness `q = q'` of the heterogeneous-CRRA joint equilibrium | Derived (Stage 478) |
| Derivation of `β` itself, of `s_t`, `κ_i,t`, `m_i,t` at one equilibrium tuple, or of prices clearing against this aggregate | Not claimed; Stage 1636 and Gate B |

**NEGATIVE.** `no_interior_stationary_representative_NEGATIVE`: under
full sale (`lam = 1`), an interior division with every type holding a
positive share is not stationary when two types differ in patience,
and any type more patient than the share-weighted average strictly
gains share in one step (Stage 1181
`no_interior_stationary_unequal`). A stationary representative-household
reading of the heterogeneous block is therefore false in this regime;
stationarity under unequal patience needs the equal-grant floor or a
corner, neither of which is asserted here.

**Non-vacuity.** `witness_concrete`: at patience `![1/2, 3/4]` and
equal shares `![1/2, 1/2]` on the simplex, the aggregate weight is
`5/8`, strictly between the two type weights, so the heterogeneous
aggregate is inhabited and is neither type's weight.

**Status: PARTIAL (BRIDGE).** The transport is proved as stated from
the three named base theorems. This is not household closure: the
patience profile, issuance rule and CRRA data remain supplied, the
aggregate is not yet fed into issuance, prices or ownership at one
tuple, and `κ_i` identification is Stage 1630/1636, exactly as tabled.
-/

namespace HeterogeneousPatienceHouseholdClosure

open Classical in
/-- **Headline (BRIDGE).** Heterogeneous patience transported into the
household block without representative collapse: the aggregate saving
weight at shares `x` lies between the supplied bounds on `β`, the
vertex aggregates recover the distinct type weights `β i ≠ β j`, each
type's Stage 1177 policy consumption grows at its own Euler factor
`β i`, the Stage 1181 share path at weights `β` is the Stage 885 joint
path at the same weights, and the heterogeneous-CRRA joint equilibrium
price is unique. -/
theorem heterogeneous_patience_household_bridge {I J Hh : Type*}
    [Fintype I] [Fintype J] [Nonempty J] [Fintype Hh]
    (β x : I → ℝ) (hx : VotedOwnership.Simplex x)
    (b B γ lam : ℝ) (hb : ∀ i, b ≤ β i) (hB : ∀ i, β i ≤ B)
    (i j : I) (hij : β i ≠ β j) (t : ℕ)
    (θ K : J → ℝ) (hθ : ∀ k, 0 < θ k) (hK : ∀ k, 0 < K k)
    (W σ : Hh → ℝ) (a : Hh → J → ℝ)
    (hW : ∀ h, 0 ≤ W h) (hσ : ∀ h, 1 ≤ σ h)
    (ha : ∀ h k, 0 < a h k) (q q' : J → ℝ)
    (h1 : MultiIssueEquilibrium.MultiJoint θ K
      (HeterogeneousCRRA.aggDemand W σ a) q)
    (h2 : MultiIssueEquilibrium.MultiJoint θ K
      (HeterogeneousCRRA.aggDemand W σ a) q') :
    b ≤ UnequalPatienceComputeGE.aggPatience β x ∧
      UnequalPatienceComputeGE.aggPatience β x ≤ B ∧
      UnequalPatienceComputeGE.aggPatience β
          (fun k => if k = i then (1 : ℝ) else 0) = β i ∧
      UnequalPatienceComputeGE.aggPatience β
          (fun k => if k = j then (1 : ℝ) else 0) = β j ∧
      UnequalPatienceComputeGE.aggPatience β
          (fun k => if k = i then (1 : ℝ) else 0) ≠
        UnequalPatienceComputeGE.aggPatience β
          (fun k => if k = j then (1 : ℝ) else 0) ∧
      (∀ (A α γc δ a0 : ℝ) (L C : ℕ → ℝ) (s : ℕ) (k : I),
        PartialDepreciationHouseholdSaving.policyCons A α γc (β k) δ a0
            L C (s + 1) =
          β k * PartialDepreciationHouseholdSaving.grossReturn A α γc δ
              (PartialDepreciationHouseholdSaving.policyWealth A α γc
                (β k) δ a0 L C s) (L s) (C s) *
            PartialDepreciationHouseholdSaving.policyCons A α γc (β k) δ
              a0 L C s) ∧
      UnequalPatienceComputeGE.sharePath γ lam β x t =
        GrantSaving.jointPath γ lam β x t ∧
      q = q' := by
  classical
  obtain ⟨hupper, hlower, hvertex, hdistinct, heuler⟩ :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous (β := β)
  exact ⟨hlower x hx b hb, hupper x hx B hB,
    hvertex i, hvertex j, hdistinct i j hij, heuler,
    UnequalPatienceLimit.sharePath_eq_jointPath γ lam β x t,
    HeterogeneousCRRA.hetero_unique θ K hθ hK hW hσ ha h1 h2⟩

/-- **NEGATIVE.** No interior stationary division under unequal
patience at full sale: the division moves, and every type more
patient than the share-weighted average strictly gains share. -/
theorem no_interior_stationary_representative_NEGATIVE {I : Type*}
    [Fintype I] [Nonempty I] (γ : ℝ) (β x : I → ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ i, 0 < β i)
    (hx : VotedOwnership.Simplex x) (hxpos : ∀ i, 0 < x i)
    (i j : I) (hij : β i ≠ β j) :
    ConstrainedShares.stepK γ 1 β x ≠ x ∧
      ∀ k, UnequalPatienceComputeGE.aggPatience β x < β k →
        x k < ConstrainedShares.stepK γ 1 β x k := by
  obtain ⟨hmove, hgains⟩ :=
    UnequalPatienceComputeGE.no_interior_stationary_unequal hγ hβ hx hxpos
  exact ⟨hmove i j hij, hgains⟩

/-- **Non-vacuity witness.** Patience `![1/2, 3/4]` at equal shares:
the shares are on the simplex and the aggregate weight `5/8` lies
strictly between the two distinct type weights. -/
theorem witness_concrete :
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      UnequalPatienceComputeGE.aggPatience (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 ∧
      (1 / 2 : ℝ) < 5 / 8 ∧ (5 / 8 : ℝ) < 3 / 4 := by
  refine ⟨⟨fun k => by fin_cases k <;> norm_num,
    by norm_num [Fin.sum_univ_two]⟩, ?_, by norm_num, by norm_num⟩
  norm_num [UnequalPatienceComputeGE.aggPatience, Fin.sum_univ_two]

end HeterogeneousPatienceHouseholdClosure

#print axioms HeterogeneousPatienceHouseholdClosure.heterogeneous_patience_household_bridge
#print axioms HeterogeneousPatienceHouseholdClosure.no_interior_stationary_representative_NEGATIVE
#print axioms HeterogeneousPatienceHouseholdClosure.witness_concrete
