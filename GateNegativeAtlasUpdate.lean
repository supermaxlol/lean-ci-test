/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ShareConvergence
import OwnerSavingPath
import EndogenousPriceDiscovery
import WelfareComparison
import CRRAMultiplicity
import CoordinationLockIn

/-!
# Gate NEGATIVE atlas update (Stage 1728)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Stage 1713 atlased three
negatives (feasible-not-selected, capture-without-floor,
constant-share obstruction). Stages 1725--1727 each stopped at the
kill criterion: a new supplied field or identification would have
been needed to claim more. This gate updates the atlas with the
negatives that forced those stops, composed from published base
theorems only (no separate draft is imported), so the gate verdict
rests on base proofs, not on draft claims.

**Gate verdict: NOT PASSED for unconditional closure.** Each leg
below blocks one named overclaim, in its own regime; the atlas is
a conjunction of negatives, not a joint equilibrium claim, and no
leg is identified with another leg's tuple.

1. Ownership stability is rule-conditional: at `lam = 1` shares
   are frozen (Stage 435 `pro_rata_fixed`), so convergence to the
   equal share fails from any unequal start. Blocks: unconditional
   ownership stability (Stage 1725 residual).
2. A constant saving share cannot track the owners' rule at two
   dates with different capital-output ratios (Stage 1117
   `constant_share_negative`). Blocks: constant-`s` transition as
   the owner path; `s_t → s*` still needs ratio convergence on
   `Ko`, which the base does not prove (Stage 1725 residual).
3. Tâtonnement is speed-conditional and calibration-conditional:
   gap flip at twice critical speed, frozen price at zero speed
   (Stage 1388 `adjustment_instability_NEGATIVE`), and shifting
   the demand intercept shifts the limit, so the compute price
   does not determine its discovering market (Stage 1726 residual).
4. No criterion-free welfare ranking of regimes exists: Pareto
   dominance runs in both directions across Stage 1299 exhibits
   (`no_general_ranking`). Blocks: selection by welfare without a
   supplied criterion (Stage 1727 residual).
5. Multiplicity does not select: the Stage 1283 scalar zero
   predicate has no canonical selected price
   (`selection_not_canonical`), and in the coordination regime no
   individual escape reaches the Pareto-superior equilibrium
   (Stage 1305 `no_individual_escape`). Blocks: selection read
   off multiplicity or ranking alone.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Each leg's regime hypotheses (issuance path, market, exhibits, coordination values) | Supplied, per leg, in that leg's regime only |
| The five negatives | Derived in-proof from the named base theorems |
| Any identification between legs, or with the Stage 1656 tuple; any positive closure claim | Not claimed; gate not passed |

**NEGATIVE.** The atlas itself; `dominated_equilibrium_persists_NEGATIVE`
restates leg 5's escape obstruction as the gate's sharpest form:
ranking the equilibria (Stage 1727) does not move the economy.

**Non-vacuity.** `witness_concrete`: the negatives coexist with
inhabited positive content — Stage 1388 witness market clears at
`20`, and Stage 1305 witness has both equilibria with payoffs
`10` against `13`.

**Status: PARTIAL gate (COMPOSE of negatives).** Proved as stated;
it proves no positive equilibrium claim and the unconditional
closure gate remains not passed. Survivors after 1725--1728:
owner-path ratio convergence, derived (not calibrated) compute
price discovery, and a supplied welfare criterion with selection
dynamics for the joint tuple.
-/

namespace GateNegativeAtlasUpdate

open Filter Topology

/-- **Headline (COMPOSE of negatives, gate not passed).** The five
updated atlas legs, each in its own regime. -/
theorem negative_atlas_update :
    (∀ (γ : ℕ → ℝ), (∀ t, 0 ≤ γ t) → ∀ n x0 : ℝ, x0 ≠ 1 / n →
      ¬ Tendsto (ShareConvergence.path γ 1 n x0) atTop (𝓝 (1 / n))) ∧
    (∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2)) ∧
    (∀ (m : EndogenousPriceDiscovery.PriceMarket),
      0 < m.demandSlope → 0 < m.supplySlope →
      ∀ p : ℝ, p ≠ EndogenousPriceDiscovery.clearingPrice m →
      (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
        EndogenousPriceDiscovery.nextPrice m p
          ≠ EndogenousPriceDiscovery.clearingPrice m) ∧
      (m.adjustmentSpeed = 0 →
        EndogenousPriceDiscovery.nextPrice m p = p ∧
          EndogenousPriceDiscovery.excess m p ≠ 0) ∧
      EndogenousPriceDiscovery.clearingPrice { m with
          demandIntercept := m.demandIntercept
            + (m.demandSlope + m.supplySlope) }
        = EndogenousPriceDiscovery.clearingPrice m + 1) ∧
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
      WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption) ∧
    (¬ ∃! p : ℝ, 0 < p ∧ CRRAMultiplicity.exhibitExcess p = 0) := by
  refine ⟨fun γ hγ n x0 hx h => ?_, fun α s β δ K1 Y1 r1 K2 Y2 r2
    hβ1 hδ1 hY1 hY2 h1 h2 hne ⟨e1, e2⟩ =>
    hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
      h1 h2 e1 e2), fun m hb hd p hp => ?_,
    ⟨WelfareComparison.no_general_ranking.1,
      WelfareComparison.no_general_ranking.2.1⟩,
    CRRAMultiplicity.selection_not_canonical⟩
  · have hconst : ShareConvergence.path γ 1 n x0 = fun _ => x0 :=
      funext fun t => ShareConvergence.pro_rata_fixed γ hγ n x0 t
    rw [hconst] at h
    exact hx (tendsto_nhds_unique (l := (atTop : Filter ℕ))
      (tendsto_const_nhds (x := x0) (f := (atTop : Filter ℕ))) h)
  · obtain ⟨hflip, -, hzero⟩ :=
      EndogenousPriceDiscovery.adjustment_instability_NEGATIVE
        m hb hd p hp
    refine ⟨fun h => (hflip h).2.2, hzero, ?_⟩
    have hS : m.demandSlope + m.supplySlope ≠ 0 := by
      have : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
      exact this.ne'
    unfold EndogenousPriceDiscovery.clearingPrice
    simp only []
    field_simp
    ring

/-- **NEGATIVE.** The Pareto-dominated equilibrium persists: no
individual escape reaches the superior equilibrium (Stage 1305
composed). Ranking is not selection. -/
theorem dominated_equilibrium_persists_NEGATIVE
    {I : Type*} [Fintype I] [DecidableEq I]
    (vA exitCost : ℝ) (vB : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card I)
    (hlone : vB 1 - exitCost ≤ vA)
    (hfull : vA < vB (Fintype.card I) - exitCost) (i : I) :
    CoordinationLockIn.payoff (I := I) vA exitCost vB
        (Function.update (fun _ : I => false) i true) i
      < CoordinationLockIn.payoff (I := I) vA exitCost vB
        (fun _ : I => true) i ∧
    Function.update (fun _ : I => false) i true ≠ (fun _ : I => true) :=
  ⟨(CoordinationLockIn.no_individual_escape vA exitCost vB hcard
      hlone hfull).1 i,
    (CoordinationLockIn.no_individual_escape vA exitCost vB hcard
      hlone hfull).2 i⟩

/-- **Non-vacuity witness.** Negatives coexist with inhabited
positive content: witness market clears at `20`; coordination
witness payoffs `10` against `13`. -/
theorem witness_concrete :
    EndogenousPriceDiscovery.clearingPrice
        EndogenousPriceDiscovery.witnessMarket = 20 ∧
    (∀ i : Fin 3, CoordinationLockIn.payoff (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => false) i = 10) ∧
    (∀ i : Fin 3, CoordinationLockIn.payoff (I := Fin 3) 10 1
        (fun m => 8 + 2 * (m : ℝ)) (fun _ => true) i = 13) :=
  ⟨EndogenousPriceDiscovery.witness_concrete.1,
    CoordinationLockIn.coordination_witness.2.2.1,
    CoordinationLockIn.coordination_witness.2.2.2.1⟩

end GateNegativeAtlasUpdate

#print axioms GateNegativeAtlasUpdate.negative_atlas_update
#print axioms
  GateNegativeAtlasUpdate.dominated_equilibrium_persists_NEGATIVE
#print axioms GateNegativeAtlasUpdate.witness_concrete
