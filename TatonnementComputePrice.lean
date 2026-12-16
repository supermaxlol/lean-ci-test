/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousPriceDiscovery
import EndogenousFactorPriceClearing

/-!
# Tâtonnement for the compute price (Stage 1726)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Stage 1690 proved the Stage 1388
scalar revision map has clearing as its unique fixed point and
contracts the gap in one step inside the stability band; it named
discovery dynamics for the Stage 1320 compute price as the gap.
This stage proves the limit statement and then applies the kill
criterion to the compute-price identification.

**Results.** `tatonnement_tendsto_clearing`: inside the full band
`0 < adjustmentSpeed * (demandSlope + supplySlope) < 2`, iterated
Stage 1388 revision converges to the clearing price from every
starting price (composing Stage 1388 `tatonnement_dynamics` gap
formula). This extends Stage 1690's one-step contraction, which
only covered the no-overshoot sub-band `< 1`, to the overshooting
sub-band `1 < · < 2` as well.
`compute_price_tatonnement_PARTIAL`: given a Stage 1320
`FactorPriceClearing` tuple with price `p` (slack at unit cost or
binding above it, by Stage 1320 `clearing_regimes`) and a Stage 1388
market *calibrated* so its clearing price is `p`, revision converges
to `p`.

**Kill criterion applied.** The calibration
`demandIntercept = supplyBase + (demandSlope + supplySlope) * p`
is a new supplied condition that encodes the target price `p`
itself: Stage 1320 compute demand `Cstar` is nonlinear in price
(Stage 1169 `demand_strictAntiOn_price`), and no base theorem
identifies its excess demand with the linear excess of Stage 1388.
Deriving the linear schedules from compute primitives would need
exactly that supplied identification, so the compute-price claim is
labelled PARTIAL and stops there. This stage does not conjoin the
scalar convergence and the compute clearing into a claim that
tâtonnement discovers the compute price endogenously.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1388 market schedules, slopes positive, adjustment speed in band | Supplied (base hypotheses) |
| Stage 1320 clearing tuple and its price `p` | Supplied tuple; regime (slack/binding) derived by `clearing_regimes` |
| Calibration of demand intercept to `p` | **Supplied; encodes the target. Kill criterion: PARTIAL** |
| Convergence of iterated revision to clearing price in the full band | Derived |
| Endogenous discovery of the Stage 1320 price from compute excess demand; nonlinear tâtonnement on `Cstar p - ∑ cap` | Not claimed |

**NEGATIVE.** `calibration_not_derived_NEGATIVE`: shifting the
demand intercept by `demandSlope + supplySlope` (same slopes, same
speed, same supply) moves the tâtonnement limit by exactly `1`, so
the compute price alone does not determine the market whose
revision would discover it. `speed_band_sharp_NEGATIVE` restates
Stage 1388 `adjustment_instability_NEGATIVE`: at twice the critical
speed the gap flips at unchanged magnitude, above it the gap grows,
at zero speed the price never moves.

**Non-vacuity.** `witness_concrete`: Stage 1388 witness market,
band value `1 / 2`, revision from any start converges to `20`.

**Status: PARTIAL.** Scalar tâtonnement convergence is proved in
the full stability band; its application to the compute price is
calibration-conditional, and the calibration is supplied, not
derived.
-/

namespace TatonnementComputePrice

open Filter Topology EndogenousPriceDiscovery

/-- **Headline (scalar leg, proved).** Inside the full stability
band, iterated Stage 1388 price revision converges to the clearing
price from every starting price. -/
theorem tatonnement_tendsto_clearing (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk0 : 0 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
    (hk1 : m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 2)
    (p0 : ℝ) :
    Tendsto (priceIter m p0) atTop (𝓝 (clearingPrice m)) := by
  have hgap := (tatonnement_dynamics m hb hd).2.1 p0
  have hfac : |1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope)|
      < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow : Tendsto (fun n : ℕ =>
        (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope)) ^ n
          * (p0 - clearingPrice m)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hfac
    simpa using h.mul_const (p0 - clearingPrice m)
  have hsum : Tendsto (fun n : ℕ => clearingPrice m +
        (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope)) ^ n
          * (p0 - clearingPrice m))
      atTop (𝓝 (clearingPrice m + 0)) :=
    tendsto_const_nhds.add hpow
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with n
  have hn := hgap n
  linarith [hn]

/-- **Compute-price application (PARTIAL, kill criterion).** A
Stage 1320 clearing price `p` is the tâtonnement limit of a
Stage 1388 market calibrated to `p`; the calibration hypothesis
encodes `p` and is supplied, not derived from compute primitives. -/
theorem compute_price_tatonnement_PARTIAL
    {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hclear : EndogenousFactorPriceClearing.FactorPriceClearing
      A α γ K L q a cap w r p C cons invG Mh x)
    (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk0 : 0 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
    (hk1 : m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 2)
    (hcalib : m.demandIntercept
      = m.supplyBase + (m.demandSlope + m.supplySlope) * p)
    (p0 : ℝ) :
    ((p = JointComputeFactorChoice.unitCost q a ∧
        (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
        C ≤ ∑ j, cap j) ∨
      (JointComputeFactorChoice.unitCost q a < p ∧
        (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
        0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
      Tendsto (priceIter m p0) atTop (𝓝 p) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have htarget : clearingPrice m = p := by
    unfold clearingPrice
    rw [hcalib]
    field_simp
    ring
  refine ⟨EndogenousFactorPriceClearing.clearing_regimes A α γ K L q a
    cap w r p C cons invG Mh x hA hK hL hγ hclear, ?_⟩
  rw [← htarget]
  exact tatonnement_tendsto_clearing m hb hd hk0 hk1 p0

/-- **NEGATIVE.** The compute price does not determine the
discovering market: the same slopes, speed and supply with the
intercept shifted by `demandSlope + supplySlope` give a tâtonnement
limit exactly `1` higher. Calibration is extra data. -/
theorem calibration_not_derived_NEGATIVE (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    clearingPrice { m with
        demandIntercept := m.demandIntercept
          + (m.demandSlope + m.supplySlope) }
      = clearingPrice m + 1 := by
  have hS : m.demandSlope + m.supplySlope ≠ 0 := by positivity
  unfold clearingPrice
  simp only []
  field_simp
  ring

/-- **NEGATIVE.** The stability band is sharp (Stage 1388 composed):
gap flip at twice critical speed, gap growth above it, frozen
price at zero speed. -/
theorem speed_band_sharp_NEGATIVE (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) (p : ℝ)
    (hp : p ≠ clearingPrice m) :
    (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
      nextPrice m p ≠ clearingPrice m) ∧
    (2 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope) →
      |p - clearingPrice m| < |nextPrice m p - clearingPrice m|) ∧
    (m.adjustmentSpeed = 0 → nextPrice m p = p ∧ excess m p ≠ 0) := by
  obtain ⟨hflip, hgrow, hzero⟩ :=
    adjustment_instability_NEGATIVE m hb hd p hp
  exact ⟨fun h => (hflip h).2.2, hgrow, hzero⟩

/-- **Non-vacuity witness.** Stage 1388 witness market: band value
`1 / 2`, revision converges to clearing price `20` from `0`. -/
theorem witness_concrete :
    witnessMarket.adjustmentSpeed
        * (witnessMarket.demandSlope + witnessMarket.supplySlope)
      = 1 / 2 ∧
    Tendsto (priceIter witnessMarket 0) atTop (𝓝 20) := by
  have hclear : clearingPrice witnessMarket = 20 :=
    EndogenousPriceDiscovery.witness_concrete.1
  refine ⟨by norm_num [witnessMarket], ?_⟩
  rw [← hclear]
  refine tatonnement_tendsto_clearing witnessMarket
    (by norm_num [witnessMarket]) (by norm_num [witnessMarket])
    (by norm_num [witnessMarket]) (by norm_num [witnessMarket]) 0

end TatonnementComputePrice

#print axioms TatonnementComputePrice.tatonnement_tendsto_clearing
#print axioms
  TatonnementComputePrice.compute_price_tatonnement_PARTIAL
#print axioms
  TatonnementComputePrice.calibration_not_derived_NEGATIVE
#print axioms TatonnementComputePrice.speed_band_sharp_NEGATIVE
#print axioms TatonnementComputePrice.witness_concrete
