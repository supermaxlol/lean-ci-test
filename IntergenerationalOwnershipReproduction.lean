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

/-- A scalar intergenerational reproduction economy:
`grossReturn` on capital over one generation, `savingRate`
share of resources saved and bequeathed, `estateTax` rate,
`heirCount` among whom each estate is divided equally,
`wageIncome` earned each generation, lump-sum `transfer`
received by each heir, `entrantDilution` share of ownership
newly issued to entrants, and `householdCount` for the
equal-share benchmark. Each field on its own line with its
own type. -/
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

/-- Persistence of inherited wealth: the factor by which one
generation multiplies a wealth difference. Return and saving
raise it; entrant dilution, estate tax and division among
heirs lower it. -/
def persistence (e : DynastyEconomy) : ℝ :=
  (1 - e.entrantDilution) * (1 - e.estateTax) * e.savingRate
    * e.grossReturn / e.heirCount

#print axioms IntergenerationalOwnershipReproduction.persistence

/-- The intercept of the reproduction map: the wealth an heir
starts with independently of inherited wealth, from saved
wages net of tax, dilution and division, plus the transfer. -/
def intercept (e : DynastyEconomy) : ℝ :=
  (1 - e.entrantDilution) * (1 - e.estateTax) * e.savingRate
    * e.wageIncome / e.heirCount + e.transfer

#print axioms IntergenerationalOwnershipReproduction.intercept

/-- Wealth one heir starts the next generation with: the
dynasty's resources `R * W + y`, saved at rate `σ`, taxed at
rate `τ`, divided among `k` heirs, diluted by entrant
issuance `δ`, plus the per-heir transfer `T`. -/
def nextWealth (e : DynastyEconomy) (W : ℝ) : ℝ :=
  (1 - e.entrantDilution)
    * ((1 - e.estateTax) * e.savingRate
      * (e.grossReturn * W + e.wageIncome) / e.heirCount)
    + e.transfer

#print axioms IntergenerationalOwnershipReproduction.nextWealth

/-- Wealth of a dynasty line after `n` generations of the
reproduction map, starting from `W₀`. -/
def wealthPath (e : DynastyEconomy) (W₀ : ℝ) : ℕ → ℝ
  | 0 => W₀
  | n + 1 => nextWealth e (wealthPath e W₀ n)

#print axioms IntergenerationalOwnershipReproduction.wealthPath

/-- Steady wealth: the fixed point of the reproduction map
when persistence is below one, the intercept amplified by
the intergenerational multiplier `1 / (1 - a)`. -/
def steadyWealth (e : DynastyEconomy) : ℝ :=
  intercept e / (1 - persistence e)

#print axioms IntergenerationalOwnershipReproduction.steadyWealth

/-- The top dynasty's share of a two-dynasty total. -/
def topShare (W : ℝ) (V : ℝ) : ℝ :=
  W / (W + V)

#print axioms IntergenerationalOwnershipReproduction.topShare

/-- The two-dynasty Herfindahl concentration index. -/
def herfindahlTwo (W : ℝ) (V : ℝ) : ℝ :=
  (W ^ 2 + V ^ 2) / (W + V) ^ 2

#print axioms IntergenerationalOwnershipReproduction.herfindahlTwo

/-- The per-heir transfer that exactly rebates estate-tax
revenue at mean wealth `m`, net of entrant dilution: the
tax taken from the mean estate, returned equally. -/
def rebatedTransfer (e : DynastyEconomy) (m : ℝ) : ℝ :=
  (1 - e.entrantDilution) * e.estateTax * e.savingRate
    * (e.grossReturn * m + e.wageIncome) / e.heirCount

#print axioms IntergenerationalOwnershipReproduction.rebatedTransfer

/-- An ownership share after one generation of estate levy
and entrant dilution: the share is scaled by
`1 - τ - δ` and topped up by the equal share of what the
levy and the new issuance distribute. -/
def shareNext (e : DynastyEconomy) (x : ℝ) : ℝ :=
  (1 - e.estateTax - e.entrantDilution) * x
    + (e.estateTax + e.entrantDilution) / e.householdCount

#print axioms IntergenerationalOwnershipReproduction.shareNext

/-- An ownership share after `n` generations of levy and
dilution, starting from `x₀`. -/
def sharePath (e : DynastyEconomy) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => shareNext e (sharePath e x₀ n)

#print axioms IntergenerationalOwnershipReproduction.sharePath

/-- **The reproduction map is affine.** An heir's starting
wealth is exactly persistence times inherited wealth plus
the intercept; persistence is nonnegative under the natural
ranges; next wealth is monotone in inherited wealth, and
strictly so when persistence is positive; and the aggregate
pool received by all heirs together is the taxed, diluted
saved resources plus all transfers -- division among heirs
redistributes the pool, it does not shrink it. -/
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
  have ha : 0 ≤ persistence e := by
    unfold persistence
    apply div_nonneg _ hk.le
    positivity
  refine ⟨?_, ha, ?_, ?_, ?_⟩
  · intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  · intro W V hWV
    have h1 : nextWealth e W
        = persistence e * W + intercept e := by
      unfold nextWealth persistence intercept
      field_simp
      ring
    have h2 : nextWealth e V
        = persistence e * V + intercept e := by
      unfold nextWealth persistence intercept
      field_simp
      ring
    rw [h1, h2]
    have := mul_le_mul_of_nonneg_left hWV ha
    linarith
  · intro hpos W V hWV
    have h1 : nextWealth e W
        = persistence e * W + intercept e := by
      unfold nextWealth persistence intercept
      field_simp
      ring
    have h2 : nextWealth e V
        = persistence e * V + intercept e := by
      unfold nextWealth persistence intercept
      field_simp
      ring
    rw [h1, h2]
    have := mul_lt_mul_of_pos_left hWV hpos
    linarith
  · intro W
    unfold nextWealth
    field_simp
    ring

#print axioms IntergenerationalOwnershipReproduction.affine_reproduction

/-- **The persistence threshold and its levers.** Persistence
is below one exactly when return and saving, net of estate
tax and entrant dilution, fail to outrun division among
heirs. Raising the estate tax lowers persistence, raising
entrant dilution lowers it, raising the heir count lowers
it, and raising the gross return raises it. Demography,
taxation, dilution and returns all act on inherited
advantage through this one coefficient. -/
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
    have h2 : (0 : ℝ) ≤ 1 - τ₂ := by linarith
    have h3 : (0 : ℝ) ≤ 1 - e.entrantDilution := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h3,
      mul_nonneg hσ hR, h2]
  · intro δ₂ hδ hδ1 hσ hR hτ
    unfold persistence
    apply div_le_div_of_nonneg_right _ hk.le
    have h1 : (1 : ℝ) - δ₂ ≤ 1 - e.entrantDilution := by
      linarith
    have h2 : (0 : ℝ) ≤ 1 - δ₂ := by linarith
    have h3 : (0 : ℝ) ≤ 1 - e.estateTax := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 h3,
      mul_nonneg hσ hR, h2]
  · intro k₂ hk₂ hk₂pos hnum
    unfold persistence
    exact div_le_div_of_nonneg_left hnum hk hk₂
  · intro R₂ hR hcoef
    unfold persistence
    apply div_le_div_of_nonneg_right _ hk.le
    nlinarith [mul_le_mul_of_nonneg_left hR hcoef]

#print axioms IntergenerationalOwnershipReproduction.persistence_threshold

/-- **Steady wealth and the intergenerational multiplier.**
When persistence is below one, steady wealth
`b / (1 - a)` is a fixed point of the reproduction map and
the only one; deviations contract by exactly persistence
each generation; dynasties below steady wealth accumulate
upward and dynasties above it decumulate; steady wealth is
positive when the intercept is. What a dynasty converges
to is set by wages and transfers, amplified by
`1 / (1 - a)` -- not by where it started. -/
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
  have h1a : (0 : ℝ) < 1 - persistence e := by linarith
  have haff : ∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e := by
    intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  have hfix : nextWealth e (steadyWealth e)
      = steadyWealth e := by
    rw [haff]
    unfold steadyWealth
    field_simp
    ring
  refine ⟨hfix, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    rw [haff] at hW
    unfold steadyWealth
    rw [eq_div_iff (ne_of_gt h1a)]
    linarith
  · intro W
    rw [haff]
    have h := hfix
    rw [haff] at h
    linarith
  · intro ha0 W hW
    rw [haff]
    have h := hfix
    rw [haff] at h
    nlinarith [mul_le_mul_of_nonneg_left hW.le ha0]
  · intro ha0 W hW
    rw [haff]
    have h := hfix
    rw [haff] at h
    nlinarith [mul_le_mul_of_nonneg_left hW.le ha0]
  · intro hb
    unfold steadyWealth
    exact div_pos hb h1a

#print axioms IntergenerationalOwnershipReproduction.accumulation_steady_state

/-- **The closed-form path.** After `n` generations a
dynasty's wealth is steady wealth plus persistence to the
`n` times its initial deviation; the gap between two
dynasties is persistence to the `n` times the initial gap;
and when persistence lies in `[0, 1)` every dynasty
converges to the same steady wealth. Inherited advantage
has an exact half-life and no permanent component. -/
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
  have haff : ∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e := by
    intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  have hdev : ∀ W : ℝ, nextWealth e W - steadyWealth e
      = persistence e * (W - steadyWealth e) := by
    intro W
    rw [haff]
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

/-- **Two dynasties: mean, gap, ratio and top share.** The
mean follows the same affine map as each dynasty; the
absolute gap is multiplied by exactly persistence; and with
a positive intercept the rich-to-poor ratio and the top
share both strictly compress. The common wage-and-transfer
floor added to both dynasties is what moves relative
inequality, while persistence alone moves the absolute
gap. -/
theorem two_dynasty_distribution {e : DynastyEconomy}
    (hk : 0 < e.heirCount) :
    (∀ W : ℝ, ∀ V : ℝ,
      (nextWealth e W + nextWealth e V) / 2
        = persistence e * ((W + V) / 2) + intercept e) ∧
    (∀ W : ℝ, ∀ V : ℝ, nextWealth e W - nextWealth e V
      = persistence e * (W - V)) ∧
    (0 < persistence e → 0 < intercept e →
      ∀ W : ℝ, ∀ V : ℝ, 0 < V → V < W →
      nextWealth e W / nextWealth e V < W / V) ∧
    (0 ≤ persistence e → 0 < intercept e →
      ∀ W : ℝ, ∀ V : ℝ, 0 < V → V < W →
      topShare (nextWealth e W) (nextWealth e V)
        < topShare W V) := by
  have haff : ∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e := by
    intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W V
    rw [haff W, haff V]
    ring
  · intro W V
    rw [haff W, haff V]
    ring
  · intro ha hb W V hV hVW
    rw [haff W, haff V]
    have hden : (0 : ℝ) < persistence e * V + intercept e := by
      positivity
    rw [div_lt_div_iff₀ hden hV]
    nlinarith [mul_pos hb (sub_pos.mpr hVW),
      mul_pos ha hV]
  · intro ha hb W V hV hVW
    have hsum : (0 : ℝ) < W + V := by linarith
    have hnext : nextWealth e W + nextWealth e V
        = persistence e * (W + V) + 2 * intercept e := by
      rw [haff W, haff V]
      ring
    have hden : (0 : ℝ)
        < nextWealth e W + nextWealth e V := by
      rw [hnext]
      nlinarith [mul_nonneg ha hsum.le, hb]
    unfold topShare
    rw [haff W, div_lt_div_iff₀ hden hsum, hnext]
    nlinarith [mul_pos hb (sub_pos.mpr hVW)]

#print axioms IntergenerationalOwnershipReproduction.two_dynasty_distribution

/-- **Concentration dynamics.** The two-dynasty Herfindahl
index exceeds the equal-split value `1 / 2` by exactly the
squared relative gap over two, lies between `1 / 2` and `1`
for nonnegative wealths, and strictly falls after one
generation of reproduction with positive persistence and a
positive intercept whenever the dynasties differ.
Concentration is not a separate force: it is the relative
gap, squared, and the common floor erodes it. -/
theorem concentration_dynamics {e : DynastyEconomy}
    (hk : 0 < e.heirCount) :
    (∀ W : ℝ, ∀ V : ℝ, W + V ≠ 0 →
      herfindahlTwo W V - 1 / 2
        = (W - V) ^ 2 / (2 * (W + V) ^ 2)) ∧
    (∀ W : ℝ, ∀ V : ℝ, 0 ≤ W → 0 ≤ V → 0 < W + V →
      1 / 2 ≤ herfindahlTwo W V ∧ herfindahlTwo W V ≤ 1) ∧
    (0 < persistence e → 0 < intercept e →
      ∀ W : ℝ, ∀ V : ℝ, 0 < W → 0 < V → W ≠ V →
      herfindahlTwo (nextWealth e W) (nextWealth e V)
        < herfindahlTwo W V) := by
  have haff : ∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e := by
    intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  have hident : ∀ W : ℝ, ∀ V : ℝ, W + V ≠ 0 →
      herfindahlTwo W V - 1 / 2
        = (W - V) ^ 2 / (2 * (W + V) ^ 2) := by
    intro W V hsum
    unfold herfindahlTwo
    field_simp
    ring
  refine ⟨hident, ?_, ?_⟩
  · intro W V hW hV hsum
    have h := hident W V (ne_of_gt hsum)
    constructor
    · have hnonneg : (0 : ℝ)
          ≤ (W - V) ^ 2 / (2 * (W + V) ^ 2) := by
        apply div_nonneg (sq_nonneg _)
        positivity
      linarith
    · unfold herfindahlTwo
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg hW hV]
  · intro ha hb W V hW hV hne
    have hsum : (0 : ℝ) < W + V := by linarith
    have hnextsum : nextWealth e W + nextWealth e V
        = persistence e * (W + V) + 2 * intercept e := by
      rw [haff W, haff V]
      ring
    have hnextpos : (0 : ℝ)
        < nextWealth e W + nextWealth e V := by
      rw [hnextsum]
      nlinarith [mul_pos ha hsum, hb]
    have hnextgap : nextWealth e W - nextWealth e V
        = persistence e * (W - V) := by
      rw [haff W, haff V]
      ring
    have h1 := hident (nextWealth e W) (nextWealth e V)
      (ne_of_gt hnextpos)
    have h2 := hident W V (ne_of_gt hsum)
    rw [hnextgap, hnextsum] at h1
    have hd : (0 : ℝ) < (W - V) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hkey : (persistence e * (W + V)) ^ 2
        < (persistence e * (W + V) + 2 * intercept e) ^ 2 := by
      nlinarith [mul_pos ha hsum, hb]
    have hfrac : (persistence e * (W - V)) ^ 2
          / (2 * (persistence e * (W + V)
              + 2 * intercept e) ^ 2)
        < (W - V) ^ 2 / (2 * (W + V) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hkey hd]
    linarith [h1, h2, hfrac]

#print axioms IntergenerationalOwnershipReproduction.concentration_dynamics

/-- **Transfer and wage incidence.** A higher per-heir
transfer raises next wealth one-for-one and steady wealth
by the transfer increase times the intergenerational
multiplier. A higher wage raises steady wealth only through
the saved, taxed, diluted and divided share of the wage
increase, times the same multiplier. Where a flow enters
the reproduction map decides how much of it survives into
long-run wealth. -/
theorem transfer_and_wage_incidence {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (ha : persistence e < 1) :
    (∀ ΔT : ℝ, ∀ W : ℝ,
      nextWealth { e with transfer := e.transfer + ΔT } W
        = nextWealth e W + ΔT) ∧
    (∀ ΔT : ℝ,
      steadyWealth { e with transfer := e.transfer + ΔT }
        = steadyWealth e + ΔT / (1 - persistence e)) ∧
    (∀ Δy : ℝ,
      steadyWealth { e with wageIncome := e.wageIncome + Δy }
        = steadyWealth e
          + (1 - e.entrantDilution) * (1 - e.estateTax)
              * e.savingRate * Δy
            / (e.heirCount * (1 - persistence e))) := by
  have hk0 : e.heirCount ≠ 0 := ne_of_gt hk
  have ha1 : (1 : ℝ) - persistence e ≠ 0 := by
    have : (0 : ℝ) < 1 - persistence e := by linarith
    exact ne_of_gt this
  refine ⟨?_, ?_, ?_⟩
  · intro ΔT W
    unfold nextWealth
    ring
  · intro ΔT
    have hp : persistence
        { e with transfer := e.transfer + ΔT }
        = persistence e := rfl
    have hi : intercept
        { e with transfer := e.transfer + ΔT }
        = intercept e + ΔT := by
      unfold intercept
      ring
    unfold steadyWealth
    rw [hp, hi]
    field_simp
    ring
  · intro Δy
    have hp : persistence
        { e with wageIncome := e.wageIncome + Δy }
        = persistence e := rfl
    have hi : intercept
        { e with wageIncome := e.wageIncome + Δy }
        = intercept e
          + (1 - e.entrantDilution) * (1 - e.estateTax)
              * e.savingRate * Δy / e.heirCount := by
      unfold intercept
      field_simp
      ring
    unfold steadyWealth
    rw [hp, hi]
    field_simp
    ring

#print axioms IntergenerationalOwnershipReproduction.transfer_and_wage_incidence

/-- **The estate tax, with and without its rebate.** Without
a rebate, a positive estate tax lowers next wealth below
the no-tax economy by exactly the rebated-transfer amount
at that wealth. With the revenue at mean wealth rebated
equally to every heir, mean next wealth is exactly the
no-tax mean, while persistence is strictly lower and the
absolute gap between dynasties strictly smaller than under
no tax. The tax-and-rebate pair is a pure compression
device in this map: it moves the distribution, not the
mean. -/
theorem estate_tax_with_rebate {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (hτ : 0 < e.estateTax)
    (hcoef : 0 < (1 - e.entrantDilution) * e.savingRate
      * e.grossReturn)
    (ha0 : 0 ≤ persistence e) :
    (∀ W : ℝ, nextWealth { e with estateTax := 0 } W
      - nextWealth e W = rebatedTransfer e W) ∧
    (∀ m : ℝ,
      nextWealth
          { e with
            transfer := e.transfer + rebatedTransfer e m } m
        = nextWealth { e with estateTax := 0 } m) ∧
    persistence e < persistence { e with estateTax := 0 } ∧
    (∀ W : ℝ, ∀ V : ℝ, W ≠ V →
      |nextWealth
          { e with
            transfer := e.transfer
              + rebatedTransfer e ((W + V) / 2) } W
        - nextWealth
            { e with
              transfer := e.transfer
                + rebatedTransfer e ((W + V) / 2) } V|
      < |nextWealth { e with estateTax := 0 } W
        - nextWealth { e with estateTax := 0 } V|) := by
  have haff : ∀ f : DynastyEconomy, f.heirCount ≠ 0 →
      ∀ W : ℝ, nextWealth f W
        = persistence f * W + intercept f := by
    intro f hf W
    unfold nextWealth persistence intercept
    field_simp
    ring
  have hgap : ∀ f : DynastyEconomy, f.heirCount ≠ 0 →
      ∀ W : ℝ, ∀ V : ℝ,
      nextWealth f W - nextWealth f V
        = persistence f * (W - V) := by
    intro f hf W V
    rw [haff f hf W, haff f hf V]
    ring
  have hpless : persistence e
      < persistence { e with estateTax := 0 } := by
    unfold persistence
    rw [div_lt_div_right hk]
    nlinarith [mul_pos hτ hcoef]
  refine ⟨?_, ?_, hpless, ?_⟩
  · intro W
    unfold nextWealth rebatedTransfer
    field_simp
    ring
  · intro m
    unfold nextWealth rebatedTransfer
    field_simp
    ring
  · intro W V hne
    have hk0 : e.heirCount ≠ 0 := ne_of_gt hk
    rw [hgap _ hk0 W V, hgap _ hk0 W V]
    have hp1 : persistence
        { e with
          transfer := e.transfer
            + rebatedTransfer e ((W + V) / 2) }
        = persistence e := rfl
    rw [hp1]
    have hd : (0 : ℝ) < |W - V| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hp0 : (0 : ℝ)
        ≤ persistence { e with estateTax := 0 } :=
      le_trans ha0 hpless.le
    rw [abs_mul, abs_mul, abs_of_nonneg ha0,
      abs_of_nonneg hp0]
    exact mul_lt_mul_of_pos_right hpless hd

#print axioms IntergenerationalOwnershipReproduction.estate_tax_with_rebate

/-- **Ownership-share reproduction.** Under the estate levy
and entrant dilution a share's deviation from the equal
share `1 / N` is multiplied by exactly `1 - τ - δ` each
generation; shares keep summing to one; the closed form is
geometric in that factor; and shares converge to equality
when the combined levy-and-dilution rate lies in `(0, 1]`.
Levy and dilution are perfect substitutes in the share map:
only their sum sets the decay rate of inherited control. -/
theorem ownership_share_reproduction {e : DynastyEconomy}
    (hN : e.householdCount ≠ 0) :
    shareNext e (1 / e.householdCount)
        = 1 / e.householdCount ∧
    (∀ x : ℝ, shareNext e x - 1 / e.householdCount
      = (1 - e.estateTax - e.entrantDilution)
        * (x - 1 / e.householdCount)) ∧
    (∀ {ι : Type*} [Fintype ι] (x : ι → ℝ),
      (∑ i, x i) = 1 →
      (Fintype.card ι : ℝ) = e.householdCount →
      (∑ i, shareNext e (x i)) = 1) ∧
    (∀ x₀ : ℝ, ∀ n : ℕ, sharePath e x₀ n
      = 1 / e.householdCount
        + (1 - e.estateTax - e.entrantDilution) ^ n
          * (x₀ - 1 / e.householdCount)) ∧
    (0 < e.estateTax + e.entrantDilution →
      e.estateTax + e.entrantDilution ≤ 1 →
      ∀ x₀ : ℝ, Tendsto (sharePath e x₀) atTop
        (𝓝 (1 / e.householdCount))) := by
  have hdev : ∀ x : ℝ, shareNext e x - 1 / e.householdCount
      = (1 - e.estateTax - e.entrantDilution)
        * (x - 1 / e.householdCount) := by
    intro x
    unfold shareNext
    field_simp
    ring
  have hclosed : ∀ x₀ : ℝ, ∀ n : ℕ, sharePath e x₀ n
      = 1 / e.householdCount
        + (1 - e.estateTax - e.entrantDilution) ^ n
          * (x₀ - 1 / e.householdCount) := by
    intro x₀ n
    induction n with
    | zero => simp [sharePath]
    | succ m ih =>
      have hstep : sharePath e x₀ (m + 1)
          = shareNext e (sharePath e x₀ m) := rfl
      rw [hstep]
      have h := hdev (sharePath e x₀ m)
      rw [ih] at h
      rw [pow_succ]
      linarith [h]
  refine ⟨?_, hdev, ?_, hclosed, ?_⟩
  · have h := hdev (1 / e.householdCount)
    simp at h
    linarith [h]
  · intro ι _ x hx hcard
    unfold shareNext
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
    ring
  · intro hpos hle x₀
    have hfac0 : (0 : ℝ)
        ≤ 1 - e.estateTax - e.entrantDilution := by linarith
    have hfac1 : 1 - e.estateTax - e.entrantDilution < 1 := by
      linarith
    have hp : Tendsto
        (fun n : ℕ =>
          (1 - e.estateTax - e.entrantDilution) ^ n)
        atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hfac0 hfac1
    have h2 : Tendsto
        (fun n : ℕ => 1 / e.householdCount
          + (1 - e.estateTax - e.entrantDilution) ^ n
            * (x₀ - 1 / e.householdCount))
        atTop (𝓝 (1 / e.householdCount
          + 0 * (x₀ - 1 / e.householdCount))) :=
      tendsto_const_nhds.add (hp.mul_const _)
    rw [zero_mul, add_zero] at h2
    exact h2.congr fun n => (hclosed x₀ n).symm

#print axioms IntergenerationalOwnershipReproduction.ownership_share_reproduction

/-- **NEGATIVE: equal division alone does not equalise.**
With no wage income and no transfers the intercept is zero,
every dynasty is scaled by the same persistence, and the
rich-to-poor ratio and the top share are exactly preserved
-- however many heirs each estate is divided among, and
however fast levels shrink. Division is a common divisor;
equalisation needs a common additive term. -/
theorem division_alone_NEGATIVE {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (hy : e.wageIncome = 0)
    (hT : e.transfer = 0) (ha : persistence e ≠ 0) :
    intercept e = 0 ∧
    (∀ W : ℝ, nextWealth e W = persistence e * W) ∧
    (∀ W : ℝ, ∀ V : ℝ, V ≠ 0 →
      nextWealth e W / nextWealth e V = W / V) ∧
    (∀ W : ℝ, ∀ V : ℝ, W + V ≠ 0 →
      topShare (nextWealth e W) (nextWealth e V)
        = topShare W V) := by
  have hb : intercept e = 0 := by
    unfold intercept
    rw [hy, hT]
    ring
  have hnext : ∀ W : ℝ, nextWealth e W
      = persistence e * W := by
    intro W
    unfold nextWealth persistence
    rw [hy, hT]
    field_simp
    ring
  refine ⟨hb, hnext, ?_, ?_⟩
  · intro W V hV
    rw [hnext W, hnext V]
    field_simp
  · intro W V hsum
    unfold topShare
    rw [hnext W, hnext V, ← mul_add]
    field_simp

#print axioms IntergenerationalOwnershipReproduction.division_alone_NEGATIVE

/-- **NEGATIVE: equal lump-sum transfers do not close the
absolute gap.** At any transfer level the next generation's
gap is exactly persistence times the current gap, while a
higher transfer strictly raises steady wealth. Equal
transfers lift levels and compress ratios; the absolute
gap answers only to persistence, or to transfers targeted
by wealth. -/
theorem equal_transfers_NEGATIVE {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (ha : persistence e < 1) :
    (∀ T₂ : ℝ, ∀ W : ℝ, ∀ V : ℝ,
      nextWealth { e with transfer := T₂ } W
        - nextWealth { e with transfer := T₂ } V
      = persistence e * (W - V)) ∧
    (∀ T₂ : ℝ, e.transfer < T₂ →
      steadyWealth e
        < steadyWealth { e with transfer := T₂ }) := by
  refine ⟨?_, ?_⟩
  · intro T₂ W V
    unfold nextWealth persistence
    field_simp
    ring
  · intro T₂ hT
    have hp : persistence { e with transfer := T₂ }
        = persistence e := rfl
    have hi : intercept { e with transfer := T₂ }
        = intercept e + (T₂ - e.transfer) := by
      unfold intercept
      ring
    have h1a : (0 : ℝ) < 1 - persistence e := by linarith
    unfold steadyWealth
    rw [hp, hi]
    have hpos : (0 : ℝ) < (T₂ - e.transfer)
        / (1 - persistence e) :=
      div_pos (by linarith) h1a
    have heq : (intercept e + (T₂ - e.transfer))
          / (1 - persistence e)
        = intercept e / (1 - persistence e)
          + (T₂ - e.transfer) / (1 - persistence e) := by
      rw [add_div]
    rw [heq]
    linarith

#print axioms IntergenerationalOwnershipReproduction.equal_transfers_NEGATIVE

/-- **NEGATIVE: at persistence at least one, inherited
advantage never dies.** The gap after `n` generations is
persistence to the `n` times the initial gap and hence at
least the initial gap; wealth never falls along a dynasty
with nonnegative intercept; and when persistence exceeds
one with a positive intercept the only fixed point is
negative wealth, so no dynasty with nonnegative wealth is
resting anywhere. The parameters must move; time alone
repairs nothing in this region. -/
theorem persistence_NEGATIVE {e : DynastyEconomy}
    (hk : 0 < e.heirCount) (ha : 1 ≤ persistence e) :
    (∀ W₀ : ℝ, ∀ V₀ : ℝ, ∀ n : ℕ,
      wealthPath e W₀ n - wealthPath e V₀ n
        = persistence e ^ n * (W₀ - V₀)) ∧
    (∀ W₀ : ℝ, ∀ V₀ : ℝ, V₀ ≤ W₀ → ∀ n : ℕ,
      W₀ - V₀ ≤ wealthPath e W₀ n - wealthPath e V₀ n) ∧
    (0 ≤ intercept e → ∀ W : ℝ, 0 ≤ W →
      W ≤ nextWealth e W) ∧
    (1 < persistence e → 0 < intercept e →
      ∀ W : ℝ, nextWealth e W = W → W < 0) := by
  have haff : ∀ W : ℝ, nextWealth e W
      = persistence e * W + intercept e := by
    intro W
    unfold nextWealth persistence intercept
    field_simp
    ring
  have hgap : ∀ W₀ : ℝ, ∀ V₀ : ℝ, ∀ n : ℕ,
      wealthPath e W₀ n - wealthPath e V₀ n
        = persistence e ^ n * (W₀ - V₀) := by
    intro W₀ V₀ n
    induction n with
    | zero => simp [wealthPath]
    | succ m ih =>
      have hs1 : wealthPath e W₀ (m + 1)
          = nextWealth e (wealthPath e W₀ m) := rfl
      have hs2 : wealthPath e V₀ (m + 1)
          = nextWealth e (wealthPath e V₀ m) := rfl
      rw [hs1, hs2, haff, haff, pow_succ]
      nlinarith [ih]
  refine ⟨hgap, ?_, ?_, ?_⟩
  · intro W₀ V₀ hVW n
    rw [hgap W₀ V₀ n]
    have hpow : (1 : ℝ) ≤ persistence e ^ n :=
      one_le_pow₀ ha
    nlinarith [mul_le_mul_of_nonneg_right hpow
      (sub_nonneg.mpr hVW)]
  · intro hb W hW
    rw [haff]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hW, hb]
  · intro ha1 hb W hW
    rw [haff] at hW
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) hcon, hb]

#print axioms IntergenerationalOwnershipReproduction.persistence_NEGATIVE

/-- **The cited legs, whole.** Landed equal division: an
estate share split among at least two heirs each generation
vanishes along one line. Landed estate levy: shares
converge to the equal share, the levy preserves the total,
and with no levy shares never move. Landed control
inheritance: splitting an estate preserves the dynasty's
total, a dynasty's share tracks its headcount under equal
issuance, and a majority coalition dissolves under positive
equal issuance. These are cited as proved in their stages;
this stage joins them to the wealth reproduction map. -/
theorem cited_inheritance_legs :
    (∀ k : ℝ, 2 ≤ k → ∀ x : ℝ,
      Tendsto (Inheritance.divide k x) atTop (𝓝 0)) ∧
    (∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ N : ℝ, ∀ x : ℝ,
      Tendsto (Inheritance.levy τ N x) atTop (𝓝 (1 / N))) ∧
    (∀ {ι : Type*} [Fintype ι] (x : ι → ℝ),
      (∑ i, x i) = 1 → ∀ τ : ℝ,
      (Fintype.card ι : ℝ) ≠ 0 →
      (∑ i, ((1 - τ) * x i + τ / Fintype.card ι)) = 1) ∧
    (∀ N : ℝ, ∀ x : ℝ, ∀ n : ℕ,
      Inheritance.levy 0 N x n = x) ∧
    (∀ {I : Type*} (s : Finset I) (w : I → ℝ),
      (∑ i ∈ s, w i) = 1 → ∀ x : ℝ,
      (∑ i ∈ s, w i * x) = x) ∧
    (∀ g : ℝ, ∀ σ : ℝ, ∀ c : ℝ, ∀ s0 : ℝ, ∀ m : ℕ,
      0 < g → 0 < σ → σ ≤ 1 →
      Tendsto (ControlInheritance.iter g σ ((m : ℝ) * c) s0)
        atTop (𝓝 ((m : ℝ) * c))) ∧
    (∀ g : ℝ, ∀ σ : ℝ, ∀ cS : ℝ, ∀ s0 : ℝ,
      0 < g → 0 < σ → σ ≤ 1 → cS < 1 / 2 →
      ∀ᶠ n in atTop,
        ControlInheritance.iter g σ cS s0 n < 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk x
    exact Inheritance.division_vanishes (k := k) hk x
  · intro τ hτ0 hτ1 N x
    exact Inheritance.levy_converges (τ := τ) hτ0 hτ1 N x
  · intro ι _ x hx τ hN
    exact Inheritance.levy_total (x := x) hx τ hN
  · intro N x n
    exact Inheritance.no_levy_persists N x n
  · intro I s w hw x
    exact ControlInheritance.estate_split s w hw x
  · intro g σ c s0 m hg hσ hσ1
    exact ControlInheritance.dynasty_converges g σ c s0 m
      hg hσ hσ1
  · intro g σ cS s0 hg hσ hσ1 hcS
    exact ControlInheritance.majority_dissolves g σ cS s0
      hg hσ hσ1 hcS

#print axioms IntergenerationalOwnershipReproduction.cited_inheritance_legs

/-- The witness economy: gross return `2`, saving rate
`5 / 6`, estate tax `1 / 4`, two heirs, wage income `4`,
transfer `1`, entrant dilution `1 / 5`, four households.
Persistence is exactly `1 / 2` and the intercept exactly
`2`, so steady wealth is exactly `4`. -/
def witnessEconomy : DynastyEconomy where
  grossReturn := 2
  savingRate := 5 / 6
  estateTax := 1 / 4
  heirCount := 2
  wageIncome := 4
  transfer := 1
  entrantDilution := 1 / 5
  householdCount := 4

#print axioms IntergenerationalOwnershipReproduction.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers: persistence `1 / 2`, intercept `2`, steady
wealth `4` and a fixed point of the map; wealth `10` goes
to `7` and wealth `2` goes to `3`, so the gap halves from
`8` to `4`, the ratio falls from `5` to `7 / 3`, the top
share falls from `5 / 6` to `7 / 10`, and the Herfindahl
index falls from `13 / 18` to `29 / 50`; two generations
from `12` reach `6`, halfway from the initial deviation to
steady wealth twice over; an ownership share of `1 / 2`
moves to `31 / 80`, toward the equal share `1 / 4`; the
rebated transfer at mean wealth `6` is `4 / 3`; raising the
transfer to `3` raises steady wealth to `8`; and with wages
and transfers switched off the ratio `10 / 2 = 5` is exactly
preserved, as the division NEGATIVE states. The headline
hypotheses are discharged at these numbers in the statement
itself. -/
theorem witness_concrete :
    0 < witnessEconomy.heirCount ∧
    persistence witnessEconomy = 1 / 2 ∧
    persistence witnessEconomy < 1 ∧
    intercept witnessEconomy = 2 ∧
    steadyWealth witnessEconomy = 4 ∧
    nextWealth witnessEconomy 4 = 4 ∧
    nextWealth witnessEconomy 10 = 7 ∧
    nextWealth witnessEconomy 2 = 3 ∧
    nextWealth witnessEconomy 10
        - nextWealth witnessEconomy 2 = 4 ∧
    (10 : ℝ) / 2 = 5 ∧
    nextWealth witnessEconomy 10
        / nextWealth witnessEconomy 2 = 7 / 3 ∧
    topShare 10 2 = 5 / 6 ∧
    topShare (nextWealth witnessEconomy 10)
        (nextWealth witnessEconomy 2) = 7 / 10 ∧
    herfindahlTwo 10 2 = 13 / 18 ∧
    herfindahlTwo (nextWealth witnessEconomy 10)
        (nextWealth witnessEconomy 2) = 29 / 50 ∧
    wealthPath witnessEconomy 12 2 = 6 ∧
    shareNext witnessEconomy (1 / 2) = 31 / 80 ∧
    1 / witnessEconomy.householdCount = 1 / 4 ∧
    rebatedTransfer witnessEconomy 6 = 4 / 3 ∧
    steadyWealth { witnessEconomy with transfer := 3 } = 8 ∧
    nextWealth
        { witnessEconomy with
          wageIncome := 0, transfer := 0 } 10
      / nextWealth
          { witnessEconomy with
            wageIncome := 0, transfer := 0 } 2 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, persistence, intercept,
      steadyWealth, nextWealth, topShare, herfindahlTwo,
      wealthPath, shareNext, rebatedTransfer]

#print axioms IntergenerationalOwnershipReproduction.witness_concrete

end IntergenerationalOwnershipReproduction
