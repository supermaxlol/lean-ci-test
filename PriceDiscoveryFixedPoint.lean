/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousPriceDiscovery

/-!
# Price discovery fixed point (Stage 1690)

Roadmap closure 1667--1696, Milestone 48, Stage 1690:
`PriceDiscoveryFixedPoint`. Separate draft; not integrated and not
published. Classified COMPOSE/BRIDGE by the overlap audit. Stage
1388 `EndogenousPriceDiscovery` proves clearing existence,
uniqueness and tatonnement dynamics in the scalar linear market;
the new content is the fixed-point characterisation of the
revision map: clearing price is its unique fixed point at nonzero
adjustment speed, so price discovery and clearing coincide exactly
there.

**Results.** `clearing_is_unique_fixed_point`: at positive slopes
and nonzero speed, `nextPrice m p = p ↔ p = clearingPrice m`, and
excess demand vanishes exactly at that price.
`gap_contraction`: inside the stability band one revision strictly
shrinks the gap (Stage 1388 composed).

**Built on.** Stage 1388 `clearing_existence_uniqueness`,
`tatonnement_dynamics`, `adjustment_instability_NEGATIVE`,
`witness_concrete`, composed in proof; `nextPrice`/`excess`
unfolded for the fixed-point equivalence.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Market schedules, slopes positive, speed nonzero | Supplied |
| Fixed point = clearing price, uniqueness, excess sign | Derived |
| Convergence from arbitrary speed | False; NEGATIVE |
| Discovery in the compute market of Stage 1320 | Not claimed; scalar linear market only |
| Real-market discovery | Not claimed |

**NEGATIVE.** `speed_destroys_discovery_NEGATIVE`: at twice the
critical speed revision flips the gap at unchanged magnitude and
never reaches clearing from off it; at zero speed price never
moves despite nonzero excess (Stage 1388). The fixed point exists
regardless; reaching it is speed-conditional.

**Non-vacuity.** `witness_concrete`: Stage 1388 witness market,
clearing price `20`, quantity `80`, excess zero there.

**Status: PROVED (COMPOSE/BRIDGE).** Price discovery's fixed point
is exactly clearing in the scalar market. This does not give
discovery dynamics for the Stage 1320 compute price; that gap is
named, not closed.

**Not claimed.** Tatonnement in the joint tuple, or stability at
arbitrary adjustment speed.
-/

namespace PriceDiscoveryFixedPoint

open EndogenousPriceDiscovery

/-- **Headline (COMPOSE).** Clearing price is the unique fixed
point of price revision at nonzero speed. -/
theorem clearing_is_unique_fixed_point (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk : m.adjustmentSpeed ≠ 0) :
    (∀ p : ℝ, nextPrice m p = p ↔ p = clearingPrice m) ∧
    excess m (clearingPrice m) = 0 ∧
    (∀ p : ℝ, excess m p = 0 → p = clearingPrice m) := by
  obtain ⟨hexcess, -, -, huniq, -, -⟩ :=
    clearing_existence_uniqueness m hb hd
  refine ⟨fun p => ?_, hexcess, huniq⟩
  unfold nextPrice
  constructor
  · intro hfix
    have hex : excess m p = 0 := by
      have : m.adjustmentSpeed * excess m p = 0 := by linarith [hfix]
      exact (mul_eq_zero.mp this).resolve_left hk
    exact huniq p hex
  · intro hp
    rw [hp, hexcess, mul_zero, add_zero]

/-- **Gap contraction inside the stability band** (Stage 1388
`tatonnement_dynamics` composed). -/
theorem gap_contraction (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk0 : 0 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
    (hk1 : m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 1)
    (p : ℝ) (hp : p ≠ clearingPrice m) :
    |nextPrice m p - clearingPrice m| < |p - clearingPrice m| :=
  ((tatonnement_dynamics m hb hd).2.2.1 p hk0 hk1 hp).1

/-- **NEGATIVE.** Speed can destroy discovery (Stage 1388
composed): gap flips at twice critical speed; zero speed never
moves. -/
theorem speed_destroys_discovery_NEGATIVE (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) (p : ℝ)
    (hp : p ≠ clearingPrice m) :
    (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
      nextPrice m p ≠ clearingPrice m) ∧
    (m.adjustmentSpeed = 0 → nextPrice m p = p ∧ excess m p ≠ 0) := by
  obtain ⟨hflip, -, hzero⟩ :=
    adjustment_instability_NEGATIVE m hb hd p hp
  exact ⟨fun h => (hflip h).2.2, hzero⟩

/-- **Non-vacuity witness.** Stage 1388 witness market clearing. -/
theorem witness_concrete :
    clearingPrice witnessMarket = 20 ∧
      clearingQty witnessMarket = 80 ∧
      excess witnessMarket 20 = 0 := by
  obtain ⟨h1, h2, -, -, h5, -⟩ :=
    EndogenousPriceDiscovery.witness_concrete
  exact ⟨h1, h2, h5⟩

end PriceDiscoveryFixedPoint

#print axioms
  PriceDiscoveryFixedPoint.clearing_is_unique_fixed_point
#print axioms PriceDiscoveryFixedPoint.gap_contraction
#print axioms
  PriceDiscoveryFixedPoint.speed_destroys_discovery_NEGATIVE
#print axioms PriceDiscoveryFixedPoint.witness_concrete
