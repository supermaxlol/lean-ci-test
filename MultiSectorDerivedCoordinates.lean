/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MultiSectorProductionNetwork
import JointGoodsLabourComputeClearing
import PartialDepreciationHouseholdSaving
import UnequalPatienceComputeGE

/-!
# Multi-sector restated in derived coordinates (Stage 1723)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
network, clearing or saving object and imports no separate draft.

**Headline.** `multi_sector_derived_coordinates_PARTIAL` restates
Stage 1660 `multi_sector_joint_equilibrium_bridge` with the
consumption/investment coordinates substituted by derived
expressions: with derived aggregate saving share
`sDer = PartialDepreciationHouseholdSaving.saveShare α
(UnequalPatienceComputeGE.aggPatience βi dist) δ K Y`
(Stage 1177 share at Stage 1181 distribution-weighted patience,
the Stage 1670 derived-`s` object written out from base, since
drafts are not imported), consumption is
`(1 - sDer) * (w * L + r * K)` and investment is
`sDer * (w * L + r * K)`. Aggregate patience lies between the
type bounds (Stage 1181
`aggregate_saving_heterogeneous`), the sector gross output is
the unique non-negative serving vector dominating final demand,
and the scalar clearing identities hold at the substituted
coordinates. The substitution is definitional in the statement;
no second tuple is conjoined.

**Kill criterion applied.** The `JointClearing` hypothesis at
the substituted coordinates, the network final demand, and
admissibility remain supplied: deriving final demand from
household choices at sector prices, sector prices themselves,
derived `m_i` dividend incomes inside the sector tuple, and
identification of gross output with scalar output would each
need new supplied fields. Per the kill criterion the stage
stops at PARTIAL and does not conjoin those unidentified legs.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Network `N`, admissibility, final demand; scalar `A α γ K L C w r p Mh q a` and positivity | Supplied |
| Patience `βi`, distribution `dist` on the simplex, bounds `b ≤ βi i ≤ B`, depreciation `δ` | Supplied |
| `JointClearing` at the substituted consumption/investment coordinates | Supplied hypothesis; kill-criterion residual |
| Aggregate patience between type bounds; `sDer` as explicit function of `dist` | Derived (Stages 1181/1177) |
| Consumption/investment as `(1 - sDer)`/`sDer` shares of factor incomes | Derived by substitution in the statement |
| Unique gross output, sectorwise domination, scalar clearing identities | Derived in-proof (Stages 1347/1174, the Stage 1660 bridge legs) |
| Sector prices, derived final demand, `m_i` in-tuple, gross = scalar output identification | Not claimed; PARTIAL residual |

**NEGATIVE.** Productivity is not feasibility (Stage 1347
`negative_productive_not_feasible`, Stage 1660 NEGATIVE): the admissible gate-failure
network has no feasible gross output, in derived coordinates
exactly as before.

**Non-vacuity.** Two-sector witness network (Stage 1347
`witness_two_sector`) and derived share `1/8` at patience
`(1/2, 3/4)`, equal distribution, `α = δ = 1/2`, `K = Y = 1`
(Stage 1670 witness values, recomputed from base).

**Status: PARTIAL (BRIDGE restatement). Multi-sector bridge in
derived `s` coordinates; clearing tuple and final demand still
supplied, by the kill criterion.**
-/

namespace MultiSectorDerivedCoordinates

/-- **Headline (BRIDGE, PARTIAL).** Stage 1660 multi-sector
bridge with consumption/investment substituted by the derived
aggregate saving share at distribution-weighted patience, and
aggregate patience between the type bounds. -/
theorem multi_sector_derived_coordinates_PARTIAL
    {ι κ θ I : Type*} [Fintype ι] [Fintype κ] [Fintype θ]
    [Fintype I]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N)
    (A α γ K L C w r p Mh δ b B : ℝ) (q a : θ → ℝ)
    (βi dist : I → ℝ)
    (hdist : VotedOwnership.Simplex dist)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p)
    (hJoint : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p
      ((1 - PartialDepreciationHouseholdSaving.saveShare α
          (UnequalPatienceComputeGE.aggPatience βi dist) δ K
          (ComputeAugmentedProduction.Y A α γ K L C))
        * (w * L + r * K))
      (PartialDepreciationHouseholdSaving.saveShare α
          (UnequalPatienceComputeGE.aggPatience βi dist) δ K
          (ComputeAugmentedProduction.Y A α γ K L C)
        * (w * L + r * K))
      Mh q a) :
    b ≤ UnequalPatienceComputeGE.aggPatience βi dist ∧
    UnequalPatienceComputeGE.aggPatience βi dist ≤ B ∧
    ∃ x : ι → ℝ, (∀ j : ι, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves N x ∧
      (∀ j : ι, N.finalDemand j ≤ x j) ∧
      (∀ y : ι → ℝ, (∀ j : ι, 0 ≤ y j) →
        MultiSectorProductionNetwork.Serves N y → y = x) ∧
      (w * L + r * K + p * C
          = ComputeAugmentedProduction.Y A α γ K L C ∧
        w * L + r * K
          = GoodsComputeResourceConstraint.netOutput
              A α γ K L C q a ∧
        Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
        (1 - PartialDepreciationHouseholdSaving.saveShare α
            (UnequalPatienceComputeGE.aggPatience βi dist) δ K
            (ComputeAugmentedProduction.Y A α γ K L C))
          * (w * L + r * K)
        + PartialDepreciationHouseholdSaving.saveShare α
            (UnequalPatienceComputeGE.aggPatience βi dist) δ K
            (ComputeAugmentedProduction.Y A α γ K L C)
          * (w * L + r * K)
          = w * L + r * K ∧
        NetOutputAfterComputeCosts.inputDiversion q a C = Mh) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  obtain ⟨x, hx, huniq⟩ :=
    MultiSectorProductionNetwork.gross_exists_unique N hN
  have hclear :=
    JointGoodsLabourComputeClearing.joint_clearing_consistent
      A α γ K L C w r p _ _ Mh q a hA hK hL hγ hγ1 hp hJoint
  exact ⟨hagg.2.1 dist hdist b hb, hagg.1 dist hdist B hB,
    x, hx.1, hx.2,
    fun j => MultiSectorProductionNetwork.gross_ge_final
      N hN.A_nonneg x hx.1 hx.2 j,
    fun y hy0 hyserves => huniq y ⟨hy0, hyserves⟩, hclear⟩

/-- **NEGATIVE.** Productivity is not feasibility (Stage 1660):
the admissible gate-failure network has no feasible gross
output. -/
theorem productive_not_feasible_NEGATIVE :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.gateFailureNetwork ∧
      ¬ ∃ x : Unit → ℝ,
        MultiSectorProductionNetwork.Feasible
          MultiSectorProductionNetwork.gateFailureNetwork x :=
  MultiSectorProductionNetwork.negative_productive_not_feasible

/-- **Non-vacuity witness.** Two-sector witness network with
unique serving gross output, and derived share `1/8` at the
Stage 1670 witness values. -/
theorem witness_concrete :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.witnessNetwork ∧
    (∃! x : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        MultiSectorProductionNetwork.witnessNetwork x) ∧
    PartialDepreciationHouseholdSaving.saveShare (1 / 2)
        (UnequalPatienceComputeGE.aggPatience
          (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (1 / 2) 1 1 = 1 / 8 := by
  obtain ⟨hadm, -, -, -, -⟩ :=
    MultiSectorProductionNetwork.witness_two_sector
  have huniq :=
    MultiSectorProductionNetwork.gross_exists_unique
      MultiSectorProductionNetwork.witnessNetwork hadm
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨hadm, huniq, ?_⟩
  rw [hagg]
  norm_num [PartialDepreciationHouseholdSaving.saveShare]

end MultiSectorDerivedCoordinates

#print axioms
  MultiSectorDerivedCoordinates.multi_sector_derived_coordinates_PARTIAL
#print axioms
  MultiSectorDerivedCoordinates.productive_not_feasible_NEGATIVE
#print axioms MultiSectorDerivedCoordinates.witness_concrete
