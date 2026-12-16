/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnerSavingPath
import PartialDepreciationHouseholdSaving
import UnequalPatienceComputeGE
import HouseholdSaving

/-!
# Derived aggregate saving share (Stage 1631)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1631: `DerivedAggregateSavingShare`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: derive `s_t` from heterogeneous
household rules along the transition, with Stage 1106's stationary
pin recovered as the special case. The pieces exist at separate
tuples in the base; the aggregation at one aggregate patience does
not.

The boundary being closed is the supplied constant `e.s` of the
Stage 1024 economy in Stage 1028. Stage 1106
`HouseholdSaving.saving_pinned` pins `s = sstar` only at a
stationary state. Stage 1117 `OwnerSavingPath.saving_share` and
`share_eq_sstar_iff` derive the nonconstant owner share
`αβ - (1-β)(1-δ)K/Y` along the transition at one patience `β`.
Stage 1177 `PartialDepreciationHouseholdSaving.saving_share_partial`
and `stationary_share` carry the same share to compute-augmented
output under partial depreciation. Stage 1181
`UnequalPatienceComputeGE.aggregate_saving_heterogeneous` gives
the aggregate saving weight `aggPatience βi x = ∑ i, βi i * x i`
of heterogeneous types, trapped between the extreme patience
weights, with each type obeying its own Euler equation. This
stage joins them at `βbar := aggPatience βi x`: the exact
share-weighted carry fraction of the heterogeneous household
rules, fed into the Stage 1117/1177 share formula, with the
Stage 1106 pin recovered when the stationary Euler equation holds
at `βbar`. No new saving-share object is defined; `s_t` below is
Stage 1177 `saveShare α βbar δ K_t Y_t` itself.

**Headline.** `derived_aggregate_saving_share_PARTIAL` composes,
inside its proof, Stage 1181 `aggregate_saving_heterogeneous`
(bounds on `βbar` from the type bounds, and the per-type Euler
equations), Stage 1177 `saving_share_partial` (next policy wealth
is the derived share of compute-augmented output plus surviving
capital, at `βbar`), Stage 1177 `stationary_share` (the share
equals `sstar α βbar δ` exactly at the stationary
capital-output ratio, exactly where `βbar * R = 1`), Stage 1117
`saving_share` and `share_eq_sstar_iff` (the same derived share
along the owner path of the non-compute economy, equalling
`sstar` exactly at the same ratio), and Stage 1106
`saving_pinned` (at a stationary state with the same `α, δ`, the
Euler equation at `βbar` holds exactly when the stationary
saving share is `sstar α βbar δ`). One aggregate patience,
derived from the heterogeneous rules and the current distribution,
carries every leg; the stationary pin is the `βbar * R = 1`
special case, not a separate constant.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Type patience `βi`, distribution `x` on the simplex, bounds `b ≤ βi i ≤ B` with `0 < b`, `B < 1` | Supplied; the distribution is the current shares, its law is Stages 1181/1630/1640 |
| Technology and depreciation `A, α, γ, δ` with `0 < A`, `0 < α`, `0 < δ < 1`; labour/compute paths `L, C` positive; initial wealth `a0` through the positivity hypothesis on the policy path | Supplied |
| Owner-path data `μ, m, φ, i0` with Stage 1006 `Hyp`, initial capital `K0 > 0` | Supplied; `m_i` here is still the Stage 1006 income data, endogenised at Stages 1628/1636, not here |
| Stationary tuple `S` (Stage 1015 `IsStationary`, same `α, δ`, its own `s, lam, K, L, w, r, γ, ℓ, x`) with `0 < s` | Supplied; identified with the transition only through `α, δ, βbar`, not claimed to be the transition's limit state |
| Aggregate patience `βbar = aggPatience βi x`, with `b ≤ βbar ≤ B`, hence `0 < βbar < 1` | Derived (Stage 1181 bounds in the headline proof) |
| Per-type Euler equations at own patience `βi i` | Derived (Stage 1181) |
| Transition share `s_t = saveShare α βbar δ K_t Y_t` and next-wealth equation at `βbar` | Derived (Stage 1177 `saving_share_partial`) |
| `s_t = sstar α βbar δ` iff `K_t / Y_t = sstar α βbar δ / δ` iff `βbar * R_t = 1` | Derived (Stage 1177 `stationary_share`) |
| Owner-path share formula and its `sstar` characterisation at `βbar` | Derived (Stage 1117 `saving_share`, `share_eq_sstar_iff`) |
| Stationary pin `βbar * (1 - δ + r) = 1 ↔ s = sstar α βbar δ` | Derived (Stage 1106 `saving_pinned` at `βbar`) |
| Aggregate capital path of the heterogeneous economy equals the representative policy path at `βbar`; convergence `s_t → sstar`; distribution-free aggregate share | Not claimed; `βbar` moves with the distribution (NEGATIVE below), limit is Stage 1654, joint path is Stages 1636/1650 |

**NEGATIVE.** `aggregate_share_distribution_dependent_NEGATIVE`:
with two types of unequal patience, the aggregate saving weight
at the vertex distribution on one type differs from that at the
vertex on the other, each equalling that type's patience
(Stage 1181). There is no distribution-free aggregate saving
share under heterogeneous patience: `s_t` derived above is a
function of the current distribution through `βbar`, and any
constant-`s` reading of it off the stationary state is false in
exactly this way, complementing Stage 1117
`constant_share_negative` at one patience.

**Non-vacuity.** `witness_concrete`: patience `(1/2, 3/4)` at
equal shares is on the simplex, every type patience lies in
`[1/2, 3/4]`, the aggregate patience is `5/8`, and the derived
share at `α = δ = 1/2`, `K = Y = 1` is `1/8` -- strictly inside
the type bounds and different from both type weights, so the
aggregation is inhabited away from the vertices. The path and
stationary hypotheses of the headline remain supplied data.

**Status: PARTIAL (COMPOSE).** The join is proved as stated from
the named base theorems. What is derived is the aggregate share
formula at the distribution-weighted patience `βbar`, its bounds,
its stationary special case recovering Stage 1106, and its exact
distribution dependence. What is not derived is that the
heterogeneous economy's aggregate capital follows the
representative path at the moving `βbar`, nor convergence to
`sstar`; those need the household closure of Stage 1636, the
transition path of Stage 1650 and the stability of Stage 1654.
Gate B inherits this residual exactly as tabled.
-/

namespace DerivedAggregateSavingShare

/-- **Headline (COMPOSE, PARTIAL).** From heterogeneous household
rules at distribution `x`, the aggregate patience
`aggPatience βi x` lies between the type bounds, each type obeys
its own Euler equation, and at that aggregate patience the
transition saving share is Stage 1177 `saveShare` of
compute-augmented output (next wealth equation included), equals
`sstar` exactly at the stationary capital-output ratio exactly
where the Euler equation holds, the Stage 1117 owner path carries
the same share with the same `sstar` characterisation, and the
Stage 1106 stationary pin is recovered at the aggregate
patience. -/
theorem derived_aggregate_saving_share_PARTIAL
    {I : Type*} [Fintype I]
    {βi x : I → ℝ} {b B A α γ δ a0 : ℝ} {L C : ℕ → ℝ}
    {μ m φ κ : I → ℝ} {i0 : I} {K0 : ℝ}
    {s lam Kstat Lstat w r γs : ℝ} {ℓ xstat : I → ℝ}
    (hx : VotedOwnership.Simplex x)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (hb0 : 0 < b) (hB1 : B < 1)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : ∀ t, 0 < PartialDepreciationHouseholdSaving.policyWealth
      A α γ (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
    (hL : ∀ t, 0 < L t) (hC : ∀ t, 0 < C t) (t : ℕ)
    (H : LabourCorners.Hyp μ m φ A α i0) (hK0 : 0 < K0)
    (S : IntegratedStationary.IsStationary μ m φ κ A α s δ lam
      Kstat Lstat w r γs ℓ xstat)
    (hs : 0 < s) :
    b ≤ UnequalPatienceComputeGE.aggPatience βi x ∧
    UnequalPatienceComputeGE.aggPatience βi x ≤ B ∧
    (∀ i : I,
      PartialDepreciationHouseholdSaving.policyCons A α γ (βi i) δ
          a0 L C (t + 1)
        = βi i
          * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
              (PartialDepreciationHouseholdSaving.policyWealth
                A α γ (βi i) δ a0 L C t) (L t) (C t)
          * PartialDepreciationHouseholdSaving.policyCons A α γ
              (βi i) δ a0 L C t) ∧
    PartialDepreciationHouseholdSaving.policyWealth A α γ
        (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C (t + 1)
      = PartialDepreciationHouseholdSaving.saveShare α
          (UnequalPatienceComputeGE.aggPatience βi x) δ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t))
        * ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t)
        + (1 - δ)
          * PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t ∧
    (PartialDepreciationHouseholdSaving.saveShare α
        (UnequalPatienceComputeGE.aggPatience βi x) δ
        (PartialDepreciationHouseholdSaving.policyWealth A α γ
          (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
        (ComputeAugmentedProduction.Y A α γ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (L t) (C t))
      = LabourConverge.sstar α
          (UnequalPatienceComputeGE.aggPatience βi x) δ
      ↔ PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t
          / ComputeAugmentedProduction.Y A α γ
              (PartialDepreciationHouseholdSaving.policyWealth A α γ
                (UnequalPatienceComputeGE.aggPatience βi x) δ a0
                L C t) (L t) (C t)
        = LabourConverge.sstar α
            (UnequalPatienceComputeGE.aggPatience βi x) δ / δ) ∧
    (UnequalPatienceComputeGE.aggPatience βi x
        * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0
              L C t) (L t) (C t)
      = 1
      ↔ PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t
          / ComputeAugmentedProduction.Y A α γ
              (PartialDepreciationHouseholdSaving.policyWealth A α γ
                (UnequalPatienceComputeGE.aggPatience βi x) δ a0
                L C t) (L t) (C t)
        = LabourConverge.sstar α
            (UnequalPatienceComputeGE.aggPatience βi x) δ / δ) ∧
    (let K := OwnerSavingPath.Ko μ m φ A α
        (UnequalPatienceComputeGE.aggPatience βi x) δ K0 t
     let Y := OwnerSavingPath.Yk μ m φ A α K
     OwnerSavingPath.Ko μ m φ A α
          (UnequalPatienceComputeGE.aggPatience βi x) δ K0 (t + 1)
        = (α * UnequalPatienceComputeGE.aggPatience βi x
            - (1 - UnequalPatienceComputeGE.aggPatience βi x)
              * (1 - δ) * K / Y) * Y + (1 - δ) * K) ∧
    (α * UnequalPatienceComputeGE.aggPatience βi x
        - (1 - UnequalPatienceComputeGE.aggPatience βi x)
          * (1 - δ)
          * (OwnerSavingPath.Ko μ m φ A α
              (UnequalPatienceComputeGE.aggPatience βi x) δ K0 t
            / OwnerSavingPath.Yk μ m φ A α
                (OwnerSavingPath.Ko μ m φ A α
                  (UnequalPatienceComputeGE.aggPatience βi x) δ
                  K0 t))
      = LabourConverge.sstar α
          (UnequalPatienceComputeGE.aggPatience βi x) δ
      ↔ OwnerSavingPath.Ko μ m φ A α
            (UnequalPatienceComputeGE.aggPatience βi x) δ K0 t
          / OwnerSavingPath.Yk μ m φ A α
              (OwnerSavingPath.Ko μ m φ A α
                (UnequalPatienceComputeGE.aggPatience βi x) δ K0 t)
        = LabourConverge.sstar α
            (UnequalPatienceComputeGE.aggPatience βi x) δ / δ) ∧
    (UnequalPatienceComputeGE.aggPatience βi x * (1 - δ + r) = 1
      ↔ s = LabourConverge.sstar α
          (UnequalPatienceComputeGE.aggPatience βi x) δ) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  have hlower : b ≤ UnequalPatienceComputeGE.aggPatience βi x :=
    hagg.2.1 x hx b hb
  have hupper : UnequalPatienceComputeGE.aggPatience βi x ≤ B :=
    hagg.1 x hx B hB
  have hβbar : 0 < UnequalPatienceComputeGE.aggPatience βi x :=
    lt_of_lt_of_le hb0 hlower
  have hβbar1 : UnequalPatienceComputeGE.aggPatience βi x < 1 :=
    lt_of_le_of_lt hupper hB1
  have hstationary :=
    PartialDepreciationHouseholdSaving.stationary_share (γ := γ) hβbar
      hβbar1 hδ hδ1 hA hα (hK t) (hL t) (hC t)
  exact ⟨hlower, hupper,
    fun i => hagg.2.2.2.2 A α γ δ a0 L C t i,
    PartialDepreciationHouseholdSaving.saving_share_partial hA hK
      hL hC t,
    hstationary.1, hstationary.2,
    OwnerSavingPath.saving_share H hβbar hδ1.le hK0 t,
    OwnerSavingPath.share_eq_sstar_iff (α := α) hβbar hβbar1 hδ
      hδ1,
    HouseholdSaving.saving_pinned S hs hβbar hβbar1 hδ⟩

open Classical in
/-- **NEGATIVE: no distribution-free aggregate saving share.**
Under unequal patience the aggregate saving weight at the vertex
distribution on type `i` is `βi i`, at the vertex on type `j` is
`βi j`, and the two differ (Stage 1181). The derived aggregate
share moves with the distribution through the aggregate patience;
it is not a constant of the economy. -/
theorem aggregate_share_distribution_dependent_NEGATIVE
    {I : Type*} [Fintype I] {βi : I → ℝ} {i j : I}
    (hij : βi i ≠ βi j) :
    UnequalPatienceComputeGE.aggPatience βi
        (fun k => if k = i then (1 : ℝ) else 0) = βi i ∧
    UnequalPatienceComputeGE.aggPatience βi
        (fun k => if k = j then (1 : ℝ) else 0) = βi j ∧
    UnequalPatienceComputeGE.aggPatience βi
        (fun k => if k = i then (1 : ℝ) else 0)
      ≠ UnequalPatienceComputeGE.aggPatience βi
          (fun k => if k = j then (1 : ℝ) else 0) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  exact ⟨hagg.2.2.1 i, hagg.2.2.1 j, hagg.2.2.2.1 i j hij⟩

/-- **Non-vacuity witness.** Patience `(1/2, 3/4)` at equal
shares: simplex distribution, type patience in `[1/2, 3/4]`,
aggregate patience `5/8`, derived share `1/8` at
`α = δ = 1/2`, `K = Y = 1`. -/
theorem witness_concrete :
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
    (∀ i, 1 / 2 ≤ (![1 / 2, 3 / 4] : Fin 2 → ℝ) i
      ∧ (![1 / 2, 3 / 4] : Fin 2 → ℝ) i ≤ 3 / 4) ∧
    UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 ∧
    PartialDepreciationHouseholdSaving.saveShare (1 / 2)
        (UnequalPatienceComputeGE.aggPatience
          (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (1 / 2) 1 1 = 1 / 8 := by
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩,
    fun i => by fin_cases i <;> norm_num, hagg, ?_⟩
  rw [hagg]
  norm_num [PartialDepreciationHouseholdSaving.saveShare]

end DerivedAggregateSavingShare

#print axioms
  DerivedAggregateSavingShare.derived_aggregate_saving_share_PARTIAL
#print axioms
  DerivedAggregateSavingShare.aggregate_share_distribution_dependent_NEGATIVE
#print axioms DerivedAggregateSavingShare.witness_concrete
