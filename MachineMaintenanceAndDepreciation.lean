/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DepreciationGolden
import CapacityReplacement

/-!
# Machine maintenance and depreciation (Stage 1423)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1423:
maintenance, replacement, obsolescence and physical capital
survival. The milestone target requires this stage: autonomous
capital that is never maintained or replaced is a wasting asset, and
any self-reproduction claim that omits wear is false by arithmetic
before it is false by engineering.

The restricted layer is one stock with three forces on it. Wear at
base rate `δ0` is reduced by maintenance effort `m` to the effective
rate `δ0 / (1 + m)`; investment `I` adds to the stock; obsolescence
is folded into `δ0` as the part of wear maintenance cannot remove,
which is why the effective rate stays positive at every finite
maintenance level when `δ0 > 0`. The law of motion, the exact
replacement requirement, the maintenance comparative static and the
unmaintained decay path are derived.

**Results.**

* `effectiveWear_pos`, `effectiveWear_lt`: effective wear is
  positive at every finite maintenance level when base wear is, and
  strictly below base wear when maintenance is positive.
* `nextStock_eq`: the law of motion in expanded form -- stock, less
  effective wear, plus investment.
* `maintenance_raises_nextStock`: more maintenance, other things
  equal, leaves a strictly larger next stock.
* `replacement_iff`: the stock is exactly maintained,
  `nextStock = K`, exactly when investment equals effective wear on
  the stock. Replacement is a derived quantity, not a choice of
  words.
* `replacement_falls_with_maintenance`: the replacement investment
  required to hold the stock constant falls as maintenance rises;
  maintenance and replacement are substitutes at stated rates.
* `decay_path`: with no maintenance and no investment, the stock
  after `t` periods is `(1 - δ0) ^ t * K0`, by induction.
* `decay_tendsto_zero`: for base wear in `(0, 1)`, the unmaintained,
  unreplaced stock tends to zero.
* `maintenance_alone_cannot_grow` (NEGATIVE): with no investment and
  positive base wear, next stock is strictly below current stock at
  every finite maintenance level. Maintenance slows decline; it does
  not replace investment.
* `no_maintenance_no_investment_shrinks` (NEGATIVE): with neither
  maintenance nor investment and positive wear, the stock strictly
  shrinks in one period.
* `wear_discount_bridge`: by Stage 922's wear arithmetic, the
  patience--wear denominator `1 - β * (1 - δ)` is positive at the
  stated bounds, so wear does not by itself break the stationary
  valuation behind Stage 936.
* `witness_nonvacuous`: stated numbers at which maintenance halves
  effective wear and replacement exactly holds the stock.

**Built on.** Stage 922 (`DepreciationGolden.D_pos`,
`kstar_d_pos` -- depreciation in the stationary stock and its
valuation denominator). Stage 1422 in prose: investment `I` here is
the allocation derived there, split between stocks. Stage 1417 in
prose: the stock whose survival is at issue.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| base wear rate `δ0`, incl. obsolescence | effective wear at each maintenance level |
| maintenance effort `m` | next stock and its comparative statics |
| investment `I`, current stock `K` | exact replacement requirement |
| maintenance technology `δ0 / (1 + m)` | unmaintained decay path and its limit |

**Status: PARTIAL.** One stock's survival arithmetic is proved as
stated. Maintenance cost, the choice of maintenance level, vintage
structure, spare-parts supply chains and failure risk are not in
this layer; the cost of maintenance must be charged against output
before any reproduction claim, which is Stage 1426's accounting.

**Not claimed.** That any real machine wears at these rates, that
maintenance effort is available without human or machine labour, or
any service life.
-/

noncomputable section

namespace MachineMaintenanceAndDepreciation

open Filter Topology

/-- Effective wear rate at base wear `δ0` and maintenance effort
`m`. -/
def effectiveWear (δ0 m : ℝ) : ℝ :=
  δ0 / (1 + m)

/-- Next period's stock: current stock less effective wear, plus
investment. -/
def nextStock (δ0 m I K : ℝ) : ℝ :=
  (1 - effectiveWear δ0 m) * K + I

/-- The stock path with no maintenance and no investment. -/
def decayStock (δ0 K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ0) * decayStock δ0 K0 t

theorem effectiveWear_pos {δ0 m : ℝ} (hδ : 0 < δ0) (hm : 0 ≤ m) :
    0 < effectiveWear δ0 m :=
  div_pos hδ (by linarith)

theorem effectiveWear_lt {δ0 m : ℝ} (hδ : 0 < δ0) (hm : 0 < m) :
    effectiveWear δ0 m < δ0 := by
  unfold effectiveWear
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + m)]
  nlinarith [mul_pos hδ hm]

theorem nextStock_eq (δ0 m I K : ℝ) :
    nextStock δ0 m I K = K - effectiveWear δ0 m * K + I := by
  unfold nextStock
  ring

/-- More maintenance leaves a strictly larger next stock. -/
theorem maintenance_raises_nextStock {δ0 m m' I K : ℝ}
    (hδ : 0 < δ0) (hm : 0 ≤ m) (hmm : m < m') (hK : 0 < K) :
    nextStock δ0 m I K < nextStock δ0 m' I K := by
  unfold nextStock effectiveWear
  have h1 : δ0 / (1 + m') < δ0 / (1 + m) := by
    apply div_lt_div_of_pos_left hδ (by linarith) (by linarith)
  nlinarith [mul_lt_mul_of_pos_right h1 hK]

/-- The stock is exactly maintained exactly when investment equals
effective wear on the stock. -/
theorem replacement_iff (δ0 m I K : ℝ) :
    nextStock δ0 m I K = K ↔ I = effectiveWear δ0 m * K := by
  rw [nextStock_eq]
  constructor <;> intro h <;> linarith

/-- Required replacement investment falls as maintenance rises. -/
theorem replacement_falls_with_maintenance {δ0 m m' K : ℝ}
    (hδ : 0 < δ0) (hm : 0 ≤ m) (hmm : m < m') (hK : 0 < K) :
    effectiveWear δ0 m' * K < effectiveWear δ0 m * K := by
  unfold effectiveWear
  have h1 : δ0 / (1 + m') < δ0 / (1 + m) :=
    div_lt_div_of_pos_left hδ (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_right h1 hK

/-- The unmaintained, unreplaced decay path in closed form. -/
theorem decay_path (δ0 K0 : ℝ) (t : ℕ) :
    decayStock δ0 K0 t = (1 - δ0) ^ t * K0 := by
  induction t with
  | zero => simp [decayStock]
  | succ t ih =>
      simp only [decayStock, ih, pow_succ]
      ring

/-- Unmaintained and unreplaced, the stock tends to zero. -/
theorem decay_tendsto_zero {δ0 K0 : ℝ}
    (hδ0 : 0 < δ0) (hδ1 : δ0 < 1) :
    Tendsto (fun t => decayStock δ0 K0 t) atTop (𝓝 0) := by
  have h : ∀ t, decayStock δ0 K0 t = (1 - δ0) ^ t * K0 :=
    fun t => decay_path δ0 K0 t
  simp_rw [h]
  have hlim : Tendsto (fun t : ℕ => (1 - δ0) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := hlim.mul_const K0
  simpa using this

/-- NEGATIVE: maintenance alone, without investment, cannot grow or
even hold the stock at any finite level. -/
theorem maintenance_alone_cannot_grow {δ0 m K : ℝ}
    (hδ : 0 < δ0) (hm : 0 ≤ m) (hK : 0 < K) :
    nextStock δ0 m 0 K < K := by
  rw [nextStock_eq]
  have h : 0 < effectiveWear δ0 m * K :=
    mul_pos (effectiveWear_pos hδ hm) hK
  linarith

/-- NEGATIVE: neither maintenance nor investment, positive wear, and
the stock strictly shrinks in one period. -/
theorem no_maintenance_no_investment_shrinks {δ0 K : ℝ}
    (hδ : 0 < δ0) (hK : 0 < K) :
    nextStock δ0 0 0 K < K :=
  maintenance_alone_cannot_grow hδ le_rfl hK

/-- Bridge to Stage 922 wear arithmetic. -/
theorem wear_discount_bridge {β δ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    0 < 1 - β * (1 - δ) :=
  DepreciationGolden.D_pos β δ hβ hβ1 hδ0

/-- Non-vacuity: maintenance at `m = 1` halves wear from `1 / 5` to
`1 / 10`, and replacement investment of `10` exactly holds a stock
of `100`. -/
theorem witness_nonvacuous :
    effectiveWear (1 / 5) 1 = 1 / 10 ∧
      nextStock (1 / 5) 1 10 100 = 100 ∧
      nextStock (1 / 5) 0 0 100 = 80 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [nextStock, effectiveWear]


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `CapacityReplacement.replacement_holds`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ (δ K0 : ℝ) (t : ℕ), CapacityReplacement.K δ (δ * K0) K0 t = K0 :=
  @CapacityReplacement.replacement_holds
#print axioms MachineMaintenanceAndDepreciation.headline_bridge

end MachineMaintenanceAndDepreciation

#print axioms MachineMaintenanceAndDepreciation.replacement_iff
#print axioms MachineMaintenanceAndDepreciation.decay_tendsto_zero
#print axioms MachineMaintenanceAndDepreciation.maintenance_alone_cannot_grow
#print axioms MachineMaintenanceAndDepreciation.witness_nonvacuous
