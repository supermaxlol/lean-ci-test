/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MultiSectorProductionNetwork
import JointGoodsLabourComputeClearing

/-!
# Multi-sector joint equilibrium (Stage 1660)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1660: `MultiSectorJointEquilibrium`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: multi-sector gross-output
existence/uniqueness is already proved (Stage 1347), and joint
goods/labour/compute clearing is already proved (Stage 1174). This
file sector-indexes the equilibrium coordinates without redefining
the core tuple, the network, or either clearing object. Drafts 1527,
1563 and 1597 are names only and are not composed; the near-name
published module is Stage 1347 `MultiSectorProductionNetwork`, whose
objects are read off here unchanged.

**Headline.** `multi_sector_joint_equilibrium_bridge` composes,
inside its proof, `MultiSectorProductionNetwork.gross_exists_unique`
(Stage 1347) and
`JointGoodsLabourComputeClearing.joint_clearing_consistent`
(Stage 1174, at the supplied scalar clearing tuple): an admissible
network has a non-negative gross output serving final demand in
every sector, dominating final demand sector by sector
(`MultiSectorProductionNetwork.gross_ge_final`), and it is the only
such gross output, while at the same time the scalar clearing
identities hold -- Euler exhaustion on gross output, factor incomes
exhausting net output, household compute spending pinned to
compute's Euler share, the consumption/investment split dividing
factor incomes, and the priced input bill equal to household
spending. No identification of the sector gross-output vector with
the scalar output, consumption or investment coordinates is supplied
or claimed, since the two models share no common state in the base;
sector-indexing the tuple is the bridge, and deriving final demand
from household choices at sector prices is not done here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Sector type `ι`, primary-factor type `κ`, compute-input type `θ` | Supplied; no identification of `κ` with `θ` is made |
| Network `N`: intermediate coefficients `N.A`, factor requirements `N.B`, factor supplies `N.supply`, final demand `N.finalDemand` | Supplied (Stage 1347 `Network` fields) |
| Admissibility `hN`: non-negative coefficients, demand and supplies, productive `N.A` | Supplied hypothesis, not derived |
| Scalar clearing coordinates `A`, `α`, `γ`, `K`, `L`, `C`, `w`, `r`, `p`, `cons`, `invG`, `Mh`, input prices/requirements `q`, `a`, positivity hypotheses, and the `JointClearing` tuple `hJoint` | Supplied (Stage 1174 hypotheses) |
| Gross output `x`, non-negative, serving final demand sector by sector | Derived (Stage 1347 `gross_exists_unique`) |
| Uniqueness of that gross output among non-negative serving vectors | Derived (Stage 1347 `gross_exists_unique`) |
| Sectorwise domination `N.finalDemand j ≤ x j` | Derived (Stage 1347 `gross_ge_final`) |
| Scalar clearing identities: Euler exhaustion, factor incomes exhaust net output, `Mh = γ * Y`, split divides factor incomes, input bill `= Mh` | Derived (Stage 1174 `joint_clearing_consistent`) |
| Factor feasibility of `x` inside `N.supply`; sector prices; derivation of `N.finalDemand` from household saving/consumption; identification of `x` with scalar coordinates; common fixed point | Not claimed; the supply gate is the NEGATIVE below, prices and derived demand are later work, the fixed point is Stage 1656 |

**NEGATIVE.** `productive_not_feasible_NEGATIVE` is Stage 1347
`negative_productive_not_feasible` transported unchanged: a
productive one-sector network with unit factor requirement, unit
factor supply and final demand two is admissible, yet no feasible
gross output exists, because the factor gate fails. Productivity and
gross-output uniqueness do not imply multi-sector equilibrium
feasibility; the primary-factor supply hypotheses cannot be dropped
from any joint-equilibrium reading.

**Non-vacuity.** `witness_concrete` reuses Stage 1347
`witness_two_sector` and `gross_exists_unique` at the two-sector
witness network: admissibility holds with every hypothesis proved,
gross output two in each sector is feasible, intermediate demand is
one in each sector, and the non-negative serving gross output is
unique, so the network leg of the headline is inhabited with real
intermediate transactions. The Stage 1174 scalar clearing hypotheses
remain supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The sector-indexed coordinate
identification is proved as stated from the two named base theorems.
This is not a new multi-sector equilibrium existence theorem, not a
derivation of final demand or sector prices, and not the joint fixed
point: final demand, admissibility, factor feasibility and the scalar
clearing tuple remain supplied or later-stage objects exactly as
tabled above.
-/

namespace MultiSectorJointEquilibrium

/-- **Headline (BRIDGE).** At an admissible Stage 1347 network
alongside a supplied Stage 1174 joint-clearing tuple, the
sector-indexed coordinates are read off in one statement: a unique
non-negative gross output serving final demand in every sector and
dominating it sector by sector, with the scalar Euler-exhaustion,
net-output, Euler-share, split and input-bill identities holding at
the clearing tuple. No identification between the gross-output
vector and the scalar coordinates is claimed. -/
theorem multi_sector_joint_equilibrium_bridge {ι κ θ : Type*}
    [Fintype ι] [Fintype κ] [Fintype θ]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N)
    (A α γ K L C w r p cons invG Mh : ℝ) (q a : θ → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p)
    (hJoint : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p cons invG Mh q a) :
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
        cons + invG = w * L + r * K ∧
        NetOutputAfterComputeCosts.inputDiversion q a C = Mh) := by
  obtain ⟨x, hx, huniq⟩ :=
    MultiSectorProductionNetwork.gross_exists_unique N hN
  have hclear :=
    JointGoodsLabourComputeClearing.joint_clearing_consistent
      A α γ K L C w r p cons invG Mh q a hA hK hL hγ hγ1 hp hJoint
  exact ⟨x, hx.1, hx.2,
    fun j => MultiSectorProductionNetwork.gross_ge_final
      N hN.A_nonneg x hx.1 hx.2 j,
    fun y hy0 hyserves => huniq y ⟨hy0, hyserves⟩, hclear⟩

/-- **NEGATIVE (productivity is not feasibility).** Stage 1347
`negative_productive_not_feasible`, transported unchanged: the
one-sector gate-failure network is admissible yet has no feasible
gross output, so the factor-supply gate cannot be dropped. -/
theorem productive_not_feasible_NEGATIVE :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.gateFailureNetwork ∧
      ¬ ∃ x : Unit → ℝ,
        MultiSectorProductionNetwork.Feasible
          MultiSectorProductionNetwork.gateFailureNetwork x :=
  MultiSectorProductionNetwork.negative_productive_not_feasible

/-- **Non-vacuity witness.** Stage 1347 `witness_two_sector` with
`gross_exists_unique` at the two-sector witness network:
admissibility, feasibility of gross output two in each sector,
unit intermediate demand in each sector, and uniqueness of the
non-negative serving gross output. -/
theorem witness_concrete :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.witnessNetwork ∧
    MultiSectorProductionNetwork.Feasible
        MultiSectorProductionNetwork.witnessNetwork
        (fun _ : Fin 2 => 2) ∧
    (∀ i : Fin 2,
      MultiSectorProductionNetwork.intermediate
        MultiSectorProductionNetwork.witnessNetwork
        (fun _ : Fin 2 => 2) i = 1) ∧
    ∃! x : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        MultiSectorProductionNetwork.witnessNetwork x := by
  obtain ⟨hadm, hfeas, hinter, -, -⟩ :=
    MultiSectorProductionNetwork.witness_two_sector
  exact ⟨hadm, hfeas, hinter,
    MultiSectorProductionNetwork.gross_exists_unique
      MultiSectorProductionNetwork.witnessNetwork hadm⟩

end MultiSectorJointEquilibrium

#print axioms MultiSectorJointEquilibrium.multi_sector_joint_equilibrium_bridge
#print axioms MultiSectorJointEquilibrium.productive_not_feasible_NEGATIVE
#print axioms MultiSectorJointEquilibrium.witness_concrete
