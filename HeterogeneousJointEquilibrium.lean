/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HeterogeneousIssuance
import HeterogeneousFirmTechnology
import HeterogeneousHouseholdWelfare

/-!
# Heterogeneous joint equilibrium (Stage 1661)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1661: `HeterogeneousJointEquilibrium`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: the separate heterogeneity layers exist
-- heterogeneous issuance/owners (Stage 356), heterogeneous firm
technology (Stage 1368), heterogeneous household welfare (Stage
1353), heterogeneous patience transported in draft Stage 1635
(`heterogeneous_patience_household_bridge`, a draft, cited by name
only and not imported), and draft Stage 1598
`HeterogeneousOwnershipAgents` (name only, not imported). What is new
here is only their composition at one tuple: the same household
saving/wealth profile `(s, x)` whose wealth-weighted aggregate
`B s x` clears the units market and generates the post-trade owner
shares, the same access institution `A` flooring every household's
next share, a firm population selected firm-by-firm at common prices
`(p, w)`, and household allocations compared type-by-type. No
representative household, firm or owner is introduced, and no new
state, correspondence or equilibrium notion is defined.

**Headline.** `heterogeneous_joint_equilibrium_composition` composes,
inside its proof, `HeterogeneousIssuance.B_ge` and
`HeterogeneousIssuance.B_le` (the aggregate saving rate trapped
between the lowest and highest type rates),
`HeterogeneousIssuance.clearing_exists` (Stage 356, at
`b = B s x`: the units market clears at `Q = B s x * D / (1 - B s x)`),
`HeterogeneousIssuance.post_sum` and
`HeterogeneousIssuance.post_nonneg` (post-trade owner shares are a
distribution), `HeterogeneousIssuance.floor_every_step` (the access
institution `A` with equal-issuance fraction `σ` floors every next
share at `g * σ * c / (1 + g)`, whatever a household's patience or
access), `HeterogeneousFirmTechnology.active_iff_cutoff` (Stage 1368,
per firm: active exactly when productivity clears that firm's own
cutoff `w / (p - fixedCost j / capacity j)`) and
`HeterogeneousHouseholdWelfare.pareto_trans` (Stage 1353: Pareto
dominance across types is transitive).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Household saving rates `s`, wealth shares `x`, rate bounds `lo`, `hi` with `hi < 1` | Supplied; `s` is not derived from patience/utility here (draft Stage 1635 / Stage 1636 territory) |
| Dividends `D`, issuance growth `g`, equal fraction `σ`, equal share `c`, access set `A` | Supplied institution/issuance data; the rule is not chosen here |
| Firm population `P` (productivity, fixed cost, capacity, entry, salvage per firm) and common prices `p`, `w` | Supplied; prices are not derived from clearing against household demand here |
| Type utilities `u` and allocations `cAlloc`, `dAlloc`, `eAlloc` with the two Pareto dominances | Supplied; the criterion is chosen, not derived (Stage 1353) |
| Aggregate `B s x ∈ [lo, hi]` | Derived (Stage 356 `B_ge`, `B_le`) |
| Clearing value `Q = B s x * D / (1 - B s x)` with `B s x * (Q + D) = Q` | Derived (Stage 356 `clearing_exists` at `b = B s x`) |
| Post-trade owner shares nonnegative, summing to `1` | Derived (Stage 356 `post_nonneg`, `post_sum`) |
| Next-share floor `g * σ * c / (1 + g)` for every household | Derived (Stage 356 `floor_every_step`) |
| Per-firm active/cutoff characterisation at `(p, w)` | Derived (Stage 1368 `active_iff_cutoff`) |
| Transitivity of the type-wise Pareto ranking | Derived (Stage 1353 `pareto_trans`) |
| One common fixed point deriving `s`, `x`, `p`, `w`, `D` and the allocations jointly; heterogeneous institutions beyond the access set `A` | Not claimed; Stage 1656 capstone and Stages 1657--1659 |

**NEGATIVE.** `heterogeneous_consumption_share_not_wealth_share_NEGATIVE`:
a household whose saving rate differs from the aggregate `B s x`
does not have consumption share equal to wealth share, by Stage 356
`consumption_share_iff`. The Stage 250 representative link between
consumption share and wealth share therefore fails exactly where
heterogeneity bites; collapsing `(s, x)` to one representative type
would assert the false equality.

**Non-vacuity.** `witness_concrete`: two households saving `1 / 2`
and `1 / 4` at equal wealth shares give aggregate `B = 3 / 8`,
distinct type rates, and units-market clearing at dividends `5`, so
the heterogeneity and clearing hypotheses are inhabited at concrete
coordinates.

**Status: PARTIAL (COMPOSE).** The composition is proved as stated
from the named base theorems. This is not a heterogeneous joint
fixed-point existence theorem: saving rates, wealth shares, prices,
dividends, the access institution and the allocations remain supplied
exactly as tabled above, and joining them into the single endogenous
tuple is Stage 1656, not this stage.
-/

namespace HeterogeneousJointEquilibrium

/-- **Headline (COMPOSE).** At one heterogeneous tuple, the aggregate
saving rate is trapped between the type bounds, the units market
clears at the Stage 356 value, post-trade owner shares form a
distribution, the access institution floors every next share, each
firm is active exactly above its own productivity cutoff, and the
type-wise Pareto ranking is transitive. -/
theorem heterogeneous_joint_equilibrium_composition
    {H J : Type*} [Fintype H] [DecidableEq H]
    (s x : H → ℝ) (lo hi D g σ c p w : ℝ) (A : Finset H)
    (P : HeterogeneousFirmTechnology.FirmPopulation J)
    (u : H → ℝ → ℝ) (cAlloc dAlloc eAlloc : H → ℝ)
    (hlo : ∀ h, lo ≤ s h) (hhi : ∀ h, s h ≤ hi) (hhi1 : hi < 1)
    (hs0 : ∀ h, 0 ≤ s h) (hx0 : ∀ h, 0 ≤ x h)
    (hxsum : ∑ h, x h = 1) (hBne : HeterogeneousIssuance.B s x ≠ 0)
    (hg : 0 < g) (hσ : σ ≤ 1)
    (hθ : ∀ j, 0 < P.productivity j)
    (hcap : ∀ j, 0 < P.capacity j)
    (hd : ∀ j, 0 < p - P.fixedCost j / P.capacity j)
    (hcd : HeterogeneousHouseholdWelfare.ParetoDominates u cAlloc dAlloc)
    (hde : HeterogeneousHouseholdWelfare.ParetoDominates u dAlloc eAlloc) :
    (lo ≤ HeterogeneousIssuance.B s x ∧
      HeterogeneousIssuance.B s x ≤ hi) ∧
    HeterogeneousIssuance.B s x *
        (HeterogeneousIssuance.B s x * D /
          (1 - HeterogeneousIssuance.B s x) + D) =
      HeterogeneousIssuance.B s x * D /
        (1 - HeterogeneousIssuance.B s x) ∧
    (∑ h, HeterogeneousIssuance.post s x h = 1) ∧
    (∀ h, 0 ≤ HeterogeneousIssuance.post s x h) ∧
    (∀ h, g * σ * c / (1 + g) ≤
      HeterogeneousIssuance.step g σ c A s x h) ∧
    (∀ j, HeterogeneousFirmTechnology.Active P p w j ↔
      w / (p - P.fixedCost j / P.capacity j) ≤ P.productivity j) ∧
    HeterogeneousHouseholdWelfare.ParetoDominates u cAlloc eAlloc :=
  ⟨⟨HeterogeneousIssuance.B_ge s x lo hlo hx0 hxsum,
      HeterogeneousIssuance.B_le s x hi hhi hx0 hxsum⟩,
    HeterogeneousIssuance.clearing_exists (HeterogeneousIssuance.B s x) D
      (lt_of_le_of_lt
        (HeterogeneousIssuance.B_le s x hi hhi hx0 hxsum) hhi1),
    HeterogeneousIssuance.post_sum s x hBne,
    HeterogeneousIssuance.post_nonneg s x hs0 hx0,
    HeterogeneousIssuance.floor_every_step g σ c A s x hg hσ hs0 hx0,
    by
      intro j
      exact HeterogeneousFirmTechnology.active_iff_cutoff P p w j
        (hθ j) (hcap j) (hd j),
    HeterogeneousHouseholdWelfare.pareto_trans hcd hde⟩

/-- **NEGATIVE.** A household saving at a rate different from the
aggregate does not consume in proportion to its wealth share: the
representative-household consumption/wealth-share link fails under
heterogeneity (Stage 356 `consumption_share_iff`). -/
theorem heterogeneous_consumption_share_not_wealth_share_NEGATIVE
    {H : Type*} [Fintype H] [DecidableEq H]
    (s x : H → ℝ) (k : H) (hxk : x k ≠ 0)
    (hB : 1 - HeterogeneousIssuance.B s x ≠ 0)
    (hne : s k ≠ HeterogeneousIssuance.B s x) :
    (1 - s k) * x k / (1 - HeterogeneousIssuance.B s x) ≠ x k := by
  intro heq
  exact hne
    ((HeterogeneousIssuance.consumption_share_iff s x k hxk hB).mp heq)

/-- **Non-vacuity witness.** Two households with distinct saving rates
`1 / 2`, `1 / 4` at equal wealth shares: aggregate `3 / 8` and
units-market clearing at dividends `5`. -/
theorem witness_concrete :
    ∃ (s x : Fin 2 → ℝ) (D : ℝ),
      s 0 ≠ s 1 ∧ HeterogeneousIssuance.B s x = 3 / 8 ∧
      HeterogeneousIssuance.B s x *
          (HeterogeneousIssuance.B s x * D /
            (1 - HeterogeneousIssuance.B s x) + D) =
        HeterogeneousIssuance.B s x * D /
          (1 - HeterogeneousIssuance.B s x) := by
  have hB : HeterogeneousIssuance.B ![1 / 2, 1 / 4] ![1 / 2, 1 / 2] =
      3 / 8 := by
    norm_num [HeterogeneousIssuance.B, Fin.sum_univ_two]
  refine ⟨![1 / 2, 1 / 4], ![1 / 2, 1 / 2], 5, by norm_num, hB, ?_⟩
  rw [hB]
  exact HeterogeneousIssuance.clearing_exists (3 / 8) 5 (by norm_num)

end HeterogeneousJointEquilibrium

#print axioms
  HeterogeneousJointEquilibrium.heterogeneous_joint_equilibrium_composition
#print axioms
  HeterogeneousJointEquilibrium.heterogeneous_consumption_share_not_wealth_share_NEGATIVE
#print axioms HeterogeneousJointEquilibrium.witness_concrete
