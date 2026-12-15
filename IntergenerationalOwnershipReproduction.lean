/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Inheritance
import ControlInheritance

/-!
# Intergenerational ownership reproduction (Stage 1376)

Roadmap 1367--1416, Milestone 12, Stage 1376: inheritance,
transfers, intergenerational capital accumulation and the
wealth distribution. The landed base has the pieces in
isolation: `Inheritance.division_vanishes` (an estate share
split among `k ≥ 2` heirs vanishes along one line),
`Inheritance.levy_converges` (an estate levy drives shares
to `1 / N`), `Inheritance.no_levy_persists`,
`ControlInheritance.estate_split` (splitting preserves a
dynasty's total) and `ControlInheritance.dynasty_converges`.
What is not joined up is the reproduction of wealth itself:
a dynasty earns a return on inherited capital, saves a share
of its resources, pays estate tax, has the remainder divided
among heirs, is diluted by entrant issuance, and receives
transfers. This stage builds that map and derives what it
does to levels, gaps, relative shares and concentration.

A `DynastyEconomy` has `grossReturn` `R`, `savingRate` `σ`,
`estateTax` `τ`, `heirCount` `k`, `wageIncome` `y`, per-heir
`transfer` `T`, `entrantDilution` `δ` and `householdCount`
`N`. One heir of a dynasty with wealth `W` starts with
`nextWealth W = (1 - δ) * ((1 - τ) * σ * (R * W + y) / k) + T`,
which is affine: `a * W + b` with persistence
`a = (1 - δ) * (1 - τ) * σ * R / k` and intercept
`b = (1 - δ) * (1 - τ) * σ * y / k + T`. Returns and saving
push persistence up; tax, division and dilution push it
down. Whether inherited advantage dies, persists or
compounds is exactly whether `a` is below, at or above one.

**Results.**

* `affine_reproduction`: `nextWealth W = a * W + b`;
  persistence nonnegative under the natural ranges; next
  wealth monotone (strictly if `a > 0`) in inherited wealth;
  the aggregate pool of all heirs is
  `k * nextWealth W = (1 - δ) * (1 - τ) * σ * (R * W + y)
  + k * T` -- division redistributes the pool, it does not
  shrink it.
* `persistence_threshold`: `a < 1` exactly when
  `(1 - δ) * (1 - τ) * σ * R < k`. Persistence falls with
  estate tax, entrant dilution and heir count, and rises
  with the gross return: every lever acts through `a`.
* `accumulation_steady_state`: for `a < 1` a unique steady
  wealth `W* = b / (1 - a)`, deviations contract by exactly
  `a`, dynasties below `W*` accumulate and above it
  decumulate, `W* > 0` when `b > 0`. Long-run wealth is
  wages and transfers amplified by `1 / (1 - a)`, not the
  initial inheritance.
* `path_closed_form`: wealth after `n` generations is
  `W* + a ^ n * (W₀ - W*)`, the two-dynasty gap is
  `a ^ n` times the initial gap, and for `0 ≤ a < 1` every
  dynasty converges to the same `W*`.
* `two_dynasty_distribution`: the mean follows the same
  affine map, the absolute gap is multiplied by exactly
  `a`, and with `b > 0` the rich-to-poor ratio and the top
  share strictly compress. Absolute inequality moves at
  rate `a`; relative inequality moves because the common
  intercept is added to both.
* `concentration_dynamics`: the two-dynasty Herfindahl
  index exceeds `1 / 2` by exactly
  `(W - V) ^ 2 / (2 * (W + V) ^ 2)`, lies in `[1 / 2, 1]`,
  and strictly falls in one generation when `a > 0`,
  `b > 0` and the dynasties differ.
* `transfer_and_wage_incidence`: a transfer increase `ΔT`
  raises next wealth by `ΔT` and steady wealth by
  `ΔT / (1 - a)`; a wage increase `Δy` raises steady wealth
  by `(1 - δ) * (1 - τ) * σ * Δy / (k * (1 - a))`.
  Transfers enter undiluted and untaxed, wages only through
  the saved, taxed, divided share; both are amplified by
  the same multiplier.
* `estate_tax_with_rebate`: without a rebate the tax lowers
  next wealth by exactly the rebated-transfer amount; with
  revenue at mean wealth rebated equally, mean next wealth
  equals the no-tax mean while persistence and the absolute
  gap are strictly smaller. Tax-and-rebate is a pure
  compression device in this map.
* `ownership_share_reproduction`: a share under levy and
  dilution, `x' = (1 - τ - δ) * x + (τ + δ) / N`, has its
  deviation from `1 / N` multiplied by `1 - τ - δ`, shares
  keep summing to one, the closed form is geometric, and
  shares converge to equality for `0 < τ + δ ≤ 1`. Levy and
  dilution are perfect substitutes in the share map.
* `division_alone_NEGATIVE` (NEGATIVE): equal division
  alone does not equalise. With no wages and no transfers
  the intercept is zero, every dynasty scales by the same
  persistence, and the ratio and top share are exactly
  preserved however many heirs each estate is split among.
  Equalisation needs a common additive term, not a common
  divisor.
* `equal_transfers_NEGATIVE` (NEGATIVE): equal lump-sum
  transfers do not close the absolute gap. At any transfer
  level the next gap is exactly `a` times the current gap,
  while steady wealth strictly rises with the transfer.
  Equal transfers lift levels and compress ratios; the
  absolute gap answers only to persistence or to targeted
  transfers.
* `persistence_NEGATIVE` (NEGATIVE): at `a ≥ 1` inherited
  advantage never dies: the gap after `n` generations is at
  least the initial gap, wealth never falls when `b ≥ 0`,
  and for `a > 1`, `b > 0` the only fixed point is negative
  wealth. Time repairs nothing in that region; the
  parameters must move.
* `cited_inheritance_legs`: the landed legs cited whole --
  division vanishing, levy convergence and total
  preservation, no levy no movement, estate splitting
  preserving the dynasty total, dynasty share tracking
  headcount, majority dissolving under equal issuance.
* `witness_concrete`: return `2`, saving `5 / 6`, tax
  `1 / 4`, two heirs, wage `4`, transfer `1`, dilution
  `1 / 5`, four households: `a = 1 / 2`, `b = 2`,
  `W* = 4`; `10 → 7`, `2 → 3`, gap `8 → 4`, ratio
  `5 → 7 / 3`, top share `5 / 6 → 7 / 10`, Herfindahl
  `13 / 18 → 29 / 50`, two generations from `12` reach
  `6`, share `1 / 2 → 31 / 80` toward `1 / 4`, rebated
  transfer at mean `6` is `4 / 3`, transfer `3` gives
  steady wealth `8`.

**Supplied:** return, saving rate, estate tax, heir count,
wage, transfer, dilution, household count; the affine map
(equal division, lump-sum transfer, proportional tax and
dilution); two dynasties for distribution.
**Derived:** persistence and its threshold and comparative
statics, steady state and multiplier, closed-form path and
convergence, gap/ratio/top-share/Herfindahl dynamics,
transfer and wage incidence, the revenue-neutral tax
result, the share map and its convergence, all NEGATIVEs.

**Built on.** `Inheritance` (`division_vanishes`,
`levy_converges`, `levy_total`, `no_levy_persists`),
`ControlInheritance` (`estate_split`, `dynasty_converges`,
`majority_dissolves`). Cited as proved there, not
re-derived. Neighbouring Milestone 12 stages are drafted in
parallel and prose-cited only; nothing is imported from
them.

**Status: PARTIAL.** The scalar affine economy is complete
as stated. Not yet joined: heterogeneous returns or saving
rates across dynasties, stochastic returns and the
stationary distribution they generate, endogenous saving or
bequest response to tax, assortative mating, population
growth with changing household count, general-equilibrium
feedback from aggregate capital to return and wage, and any
join to the landed general equilibrium.

**Not claimed.** No claim the affine map describes any real
inheritance system; no optimal tax, transfer or dilution
rate (behavioural responses are absent by construction);
no claim equal transfers are useless -- they raise levels
and compress relative inequality, only the absolute gap is
untouched; no number about any real wealth distribution.
-/

namespace IntergenerationalOwnershipReproduction

open Filter Topology

/-- A scalar intergenerational reproduction economy. Each
field on its own line with its own type. -/
structure DynastyEconomy where
  grossReturn : ℝ
  savingRate : ℝ
  estateTax : ℝ
  heirCount : ℝ
  wageIncome : ℝ
  transfer : ℝ
  entrantDilution : ℝ
  householdCount : ℝ

#print axioms IntergenerationalOwnershipReproduction.DynastyEconomy

/-- Persistence of inherited wealth: the factor multiplying
a wealth difference in one generation. -/
def persistence (e : DynastyEconomy) : ℝ :=
  (1 - e.entrantDilution) * (1 - e.estateTax) * e.savingRate
    * e.grossReturn / e.heirCount

#print axioms IntergenerationalOwnershipReproduction.persistence

/-- Intercept: heir wealth independent of inherited wealth,
from saved wages plus the transfer. -/
def intercept (e : DynastyEconomy) : ℝ :=
  (1 - e.entrantDilution) * (1 - e.estateTax) * e.savingRate
    * e.wageIncome / e.heirCount + e.transfer

#print axioms IntergenerationalOwnershipReproduction.intercept

/-- Wealth one heir starts the next generation with:
resources saved, taxed, divided among heirs, diluted by
entrant issuance, plus the per-heir transfer. -/
def nextWealth (e : DynastyEconomy) (W : ℝ) : ℝ :=
  (1 - e.entrantDilution)
    * ((1 - e.estateTax) * e.savingRate
      * (e.grossReturn * W + e.wageIncome) / e.heirCount)
    + e.transfer

#print axioms IntergenerationalOwnershipReproduction.nextWealth

/-- Wealth of a dynasty line after `n` generations. -/
def wealthPath (e : DynastyEconomy) (W₀ : ℝ) : ℕ → ℝ
  | 0 => W₀
  | n + 1 => nextWealth e (wealthPath e W₀ n)

#print axioms IntergenerationalOwnershipReproduction.wealthPath

/-- Steady wealth: intercept amplified by `1 / (1 - a)`. -/
def steadyWealth (e : DynastyEconomy) : ℝ :=
  intercept e / (1 - persistence e)

#print axioms IntergenerationalOwnershipReproduction.steadyWealth

/-- The top dynasty's share of a two-dynasty total. -/
def topShare (W : ℝ) (V : ℝ) : ℝ := W / (W + V)

#print axioms IntergenerationalOwnershipReproduction.topShare

/-- The two-dynasty Herfindahl concentration index. -/
def herfindahlTwo (W : ℝ) (V : ℝ) : ℝ :=
  (W ^ 2 + V ^ 2) / (W + V) ^ 2

#print axioms IntergenerationalOwnershipReproduction.herfindahlTwo

/-- Per-heir transfer exactly rebating estate-tax revenue at
mean wealth `m`, net of entrant dilution. -/
def rebatedTransfer (e : DynastyEconomy) (m : ℝ) : ℝ :=
  (1 - e.entrantDilution) * e.estateTax * e.savingRate
    * (e.grossReturn * m + e.wageIncome) / e.heirCount

#print axioms IntergenerationalOwnershipReproduction.rebatedTransfer

/-- An ownership share after one generation of estate levy
and entrant dilution. -/
def shareNext (e : DynastyEconomy) (x : ℝ) : ℝ :=
  (1 - e.estateTax - e.entrantDilution) * x
    + (e.estateTax + e.entrantDilution) / e.householdCount

#print axioms IntergenerationalOwnershipReproduction.shareNext

/-- An ownership share after `n` generations. -/
def sharePath (e : DynastyEconomy) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => shareNext e (sharePath e x₀ n)

#print axioms IntergenerationalOwnershipReproduction.sharePath

/-- The reproduction map in affine form. -/
theorem nextWealth_eq_affine {e : DynastyEconomy}
    (hk : e.heirCount ≠ 0) (W : ℝ) :
    nextWealth e W = persistence e * W + intercept e := by
  unfold nextWealth persistence intercept
  field_simp
  ring

#print axioms IntergenerationalOwnershipReproduction.nextWealth_eq_affine

/-- One generation multiplies a wealth gap by persistence. -/
theorem nextWealth_gap {e : DynastyEconomy}
    (hk : e.heirCount ≠ 0) (W : ℝ) (V : ℝ) :
    nextWealth e W - nextWealth e V
      = persistence e * (W - V) := by
  rw [nextWealth_eq_affine hk W, nextWealth_eq_affine hk V]
  ring

#print axioms IntergenerationalOwnershipReproduction.nextWealth_gap

/-- **The reproduction map is affine**: persistence
nonnegative under the natural ranges, monotonicity in
inherited wealth, and the aggregate heir pool identity --
division redistributes the pool, it does not shrink it. -/
theorem affine_reproduction {e : DynastyEconomy}
    (hδ : e.entrantDilution ≤ 1) (hτ : e.estateTax ≤ 1)
    (hσ : 0 ≤ e.savingRate) (hR : 0 ≤ e.grossReturn)
    (hk : 0 < e.heirCount) :
    (∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e) ∧
    0 ≤ persistence e ∧
    (∀ W : ℝ, ∀ V : ℝ, W ≤ V →
      nextWealth e W ≤ nextWealth e V) ∧
    (0 < persistence e → ∀ W : ℝ, ∀ V : ℝ, W < V →
      nextWealth e W < nextWealth e V) ∧
    (∀ W : ℝ, e.heirCount * nextWealth e W
      = (1 - e.entrantDilution) * (1 - e.estateTax)
          * e.savingRate
          * (e.grossReturn * W + e.wageIncome)
        + e.heirCount * e.transfer) := by
  have hk0 : e.heirCount ≠ 0 := ne_of_gt hk
  have ha : 0 ≤ persistence e := by
    unfold persistence
    exact div_nonneg (by positivity) hk.le
  refine ⟨fun W => nextWealth_eq_affine hk0 W, ha, ?_, ?_, ?_⟩
  · intro W V hWV
    rw [nextWealth_eq_affine hk0 W, nextWealth_eq_affine hk0 V]
    have := mul_le_mul_of_nonneg_left hWV ha
    linarith
  · intro hpos W V hWV
    rw [nextWealth_eq_affine hk0 W, nextWealth_eq_affine hk0 V]
    have := mul_lt_mul_of_pos_left hWV hpos
    linarith
  · intro W
    unfold nextWealth
    field_simp
    ring

#print axioms IntergenerationalOwnershipReproduction.affine_reproduction

/-- **The persistence threshold and its levers**: `a < 1`
exactly when net return and saving fail to outrun heir
division; tax, dilution and heir count lower `a`, return
raises it. Every lever acts through this one coefficient. -/
theorem persistence_threshold {e : DynastyEconomy}
    (hk : 0 < e.heirCount) :
    (persistence e < 1 ↔
      (1 - e.entrantDilution) * (1 - e.estateTax)
          * e.savingRate * e.grossReturn
        < e.heirCount) ∧
    (∀ τ₂ : ℝ, e.estateTax ≤ τ₂ → τ₂ ≤ 1 →
      0 ≤ e.savingRate → 0 ≤ e.grossReturn →
      e.entrantDilution ≤ 1 →
      persistence { e with estateTax := τ₂ }
        ≤ persistence e) ∧
    (∀ δ₂ : ℝ, e.entrantDilution ≤ δ₂ → δ₂ ≤ 1 →
      0 ≤ e.savingRate → 0 ≤ e.grossReturn →
      e.estateTax ≤ 1 →
      persistence { e with entrantDilution := δ₂ }
        ≤ persistence e) ∧
    (∀ k₂ : ℝ, e.heirCount ≤ k₂ → 0 < k₂ →
      0 ≤ (1 - e.entrantDilution) * (1 - e.estateTax)
          * e.savingRate * e.grossReturn →
      persistence { e with heirCount := k₂ }
        ≤ persistence e) ∧
    (∀ R₂ : ℝ, e.grossReturn ≤ R₂ →
      0 ≤ (1 - e.entrantDilution) * (1 - e.estateTax)
          * e.savingRate →
      persistence e
        ≤ persistence { e with grossReturn := R₂ }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold persistence
    rw [div_lt_one hk]
  · intro τ₂ hτ hτ1 hσ hR hδ
    unfold persistence
    apply div_le_div_of_nonneg_right _ hk.le
    have h1 : (1 : ℝ) - τ₂ ≤ 1 - e.estateTax := by linarith
    have h3 : (0 : ℝ) ≤ 1 - e.entrantDilution := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h3,
      mul_nonneg hσ hR]
  · intro δ₂ hδ hδ1 hσ hR hτ
    unfold persistence
    apply div_le_div_of_nonneg_right _ hk.le
    have h1 : (1 : ℝ) - δ₂ ≤ 1 - e.entrantDilution := by
      linarith
    have h3 : (0 : ℝ) ≤ 1 - e.estateTax := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 h3,
      mul_nonneg hσ hR]
  · intro k₂ hk₂ _ hnum
    unfold persistence
    exact div_le_div_of_nonneg_left hnum hk hk₂
  · intro R₂ hR hcoef
    unfold persistence
    apply div_le_div_of_nonneg_right _ hk.le
    nlinarith [mul_le_mul_of_nonneg_left hR hcoef]

#print axioms IntergenerationalOwnershipReproduction.persistence_threshold

/-- **Steady wealth and the multiplier**: unique fixed point
`b / (1 - a)`, exact deviation contraction, accumulation
below and decumulation above it, positivity from a positive
intercept. -/
theorem accumulation_steady_state {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (ha : persistence e < 1) :
    nextWealth e (steadyWealth e) = steadyWealth e ∧
    (∀ W : ℝ, nextWealth e W = W → W = steadyWealth e) ∧
    (∀ W : ℝ, nextWealth e W - steadyWealth e
      = persistence e * (W - steadyWealth e)) ∧
    (0 ≤ persistence e → ∀ W : ℝ, W < steadyWealth e →
      W < nextWealth e W) ∧
    (0 ≤ persistence e → ∀ W : ℝ, steadyWealth e < W →
      nextWealth e W < W) ∧
    (0 < intercept e → 0 < steadyWealth e) := by
  have hk0 : e.heirCount ≠ 0 := ne_of_gt hk
  have h1a : (0 : ℝ) < 1 - persistence e := by linarith
  have hfix : nextWealth e (steadyWealth e)
      = steadyWealth e := by
    rw [nextWealth_eq_affine hk0]
    unfold steadyWealth
    field_simp
    ring
  refine ⟨hfix, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    rw [nextWealth_eq_affine hk0] at hW
    unfold steadyWealth
    rw [eq_div_iff (ne_of_gt h1a)]
    linarith
  · intro W
    have h := hfix
    rw [nextWealth_eq_affine hk0 W,
      nextWealth_eq_affine hk0 (steadyWealth e)] at *
    linarith
  · intro ha0 W hW
    have h := hfix
    rw [nextWealth_eq_affine hk0 W,
      nextWealth_eq_affine hk0 (steadyWealth e)] at *
    nlinarith [mul_le_mul_of_nonneg_left hW.le ha0]
  · intro ha0 W hW
    have h := hfix
    rw [nextWealth_eq_affine hk0 W,
      nextWealth_eq_affine hk0 (steadyWealth e)] at *
    nlinarith [mul_le_mul_of_nonneg_left hW.le ha0]
  · intro hb
    unfold steadyWealth
    exact div_pos hb h1a

#print axioms IntergenerationalOwnershipReproduction.accumulation_steady_state

/-- **The closed-form path**: `W* + a ^ n * (W₀ - W*)`, gap
multiplied by `a ^ n`, convergence to the common steady
wealth for `0 ≤ a < 1`. -/
theorem path_closed_form {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (ha : persistence e < 1) :
    (∀ W₀ : ℝ, ∀ n : ℕ, wealthPath e W₀ n
      = steadyWealth e
        + persistence e ^ n * (W₀ - steadyWealth e)) ∧
    (∀ W₀ : ℝ, ∀ V₀ : ℝ, ∀ n : ℕ,
      wealthPath e W₀ n - wealthPath e V₀ n
        = persistence e ^ n * (W₀ - V₀)) ∧
    (0 ≤ persistence e → ∀ W₀ : ℝ,
      Tendsto (wealthPath e W₀) atTop
        (𝓝 (steadyWealth e))) := by
  have hk0 : e.heirCount ≠ 0 := ne_of_gt hk
  have hdev : ∀ W : ℝ, nextWealth e W - steadyWealth e
      = persistence e * (W - steadyWealth e) := by
    intro W
    rw [nextWealth_eq_affine hk0]
    unfold steadyWealth
    field_simp
    ring
  have hclosed : ∀ W₀ : ℝ, ∀ n : ℕ, wealthPath e W₀ n
      = steadyWealth e
        + persistence e ^ n * (W₀ - steadyWealth e) := by
    intro W₀ n
    induction n with
    | zero => simp [wealthPath]
    | succ m ih =>
      have hstep : wealthPath e W₀ (m + 1)
          = nextWealth e (wealthPath e W₀ m) := rfl
      rw [hstep]
      have h := hdev (wealthPath e W₀ m)
      rw [ih] at h
      rw [pow_succ]
      linarith [h]
  refine ⟨hclosed, ?_, ?_⟩
  · intro W₀ V₀ n
    rw [hclosed W₀ n, hclosed V₀ n]
    ring
  · intro ha0 W₀
    have hp : Tendsto (fun n : ℕ => persistence e ^ n)
        atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha
    have h2 : Tendsto
        (fun n : ℕ => steadyWealth e
          + persistence e ^ n * (W₀ - steadyWealth e))
        atTop (𝓝 (steadyWealth e + 0 * (W₀ - steadyWealth e))) :=
      tendsto_const_nhds.add (hp.mul_const _)
    rw [zero_mul, add_zero] at h2
    exact h2.congr fun n => (hclosed W₀ n).symm

#print axioms IntergenerationalOwnershipReproduction.path_closed_form
