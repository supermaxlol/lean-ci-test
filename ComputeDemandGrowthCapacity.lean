/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicOperatorMarketClearing
import ComputeReplacementPolicy
import ComputeWorkloadScheduling
import ComputeDemandClearing

/-!
# Compute demand growth and capacity response (Stage 1164)

Naming note: the design for this stage used the module name
`LongRunComputeIndustryEquilibrium`, but that name was taken by Stage 1163's
stationary long-run equilibrium. This stage is therefore
`ComputeDemandGrowthCapacity`: it is about demand *growth* and whether
capacity tracks it, not about the stationary representative.

Stage 1155 clears each date with capacity bounded by the register and
investment derived from spending; Stage 1156 gives viability; Stage 1163
gives the stationary long run. None of them says what happens when demand
grows persistently: does capacity track it, lag it, or fall behind, and at
what price? Stage 1133 `long_run_iff` is one-date, fixed cost.

The core is abstract dated sequences. Demand grows at supplied rate `g`,
`D (t+1) = (1 + g) D t`; capacity follows the Stage 1147 transition shape
with constant total outflow rate `δ`, `K (t+1) = (1 - δ) K t + I t`; and
investment is a fixed intensity `ι` per unit of demand, `I t = ι * D t`
(at instantiation `ι * D t` is Stage 1147's derived `inv`, so `ι` is
derived spending per unit demand, not a free choice). The capacity-demand
ratio `K t / D t` then obeys a one-dimensional contraction with fixed point
`ι / (δ + g)`: replacement `δ` and growth `g` enter symmetrically, because
keeping up with growing demand costs exactly as much, per unit of stock, as
replacing outflow.

**Supplied:** growth rate `g`, initial demand and capacity, outflow rate
`δ`, investment intensity `ι` (or its financeable bound `ιmax`), and, for
the price bridges, a Stage 1155 `DynamicEq`. **Derived:** the ratio path in
closed form, its limit, the utilisation limit, eventual slack or shortage,
the price regime that eventually holds, required investment under growth,
and the finance bound beyond which demand cannot be served.

* `demand_explicit`, `ratio_step`, `ratio_explicit`: the ratio path in
  closed form, `K t / D t = ι / (δ + g) + ((1 - δ) / (1 + g))^t *
  (K 0 / D 0 - ι / (δ + g))`.
* `capacity_tracks`: the ratio converges to `ι / (δ + g)`. Capacity tracks
  growing demand at utilisation `(δ + g) / ι` (`utilisation_limit`).
* `eventual_slack_of_intensity_gt`, `eventual_shortage_of_intensity_lt`:
  investment intensity above `δ + g` eventually leaves slack capacity;
  below `δ + g` it eventually leaves demand unserved. The threshold is
  exactly replacement plus growth.
* `slack_price_of_demand_lt_capacity`, `full_price_and_rent`: the dated
  price response, from Stage 1155 `price_regimes` — demand below total
  capacity prices at marginal cost; full dispatch prices at spending over
  capacity, at least marginal cost, with aggregate rent spending minus
  dispatch cost.
* `growth_raises_replacement`: holding the ratio constant while demand
  grows requires investment `(δ + g) K t`, strictly above the stationary
  replacement requirement `δ K t` of Stage 1150 when `g > 0`.
* `stationary_recovers_1133`: at `g = 0` the ratio limit is `ι / δ` and
  Stage 1133's long-run price-cost equality is recovered by citation.
* `growth_outruns_finance` (NEGATIVE): if investment intensity is bounded
  by `ιmax < δ + g` — at instantiation, by the financeable spending share
  `λ θ (1 - αβ) Y / q` per unit demand from Stages 1146/1147 — then
  eventually `K t < D t` with a uniform margin
  (`outrun_margin_eventually`): demand cannot be served, and by Stage 1152
  `persistent_overload_diverges` applied to the shifted schedule the
  backlog then grows at least linearly. Growth in willingness to pay does
  not create hardware faster than the funding identity allows.

**Built on.** Stage 1147 (`stock_flow` transition shape, derived `inv` as
the intensity instantiation), Stage 1150 (`required` replacement), Stage
1152 (`persistent_overload_diverges`, cited for the backlog consequence),
Stage 1155 (`DynamicEq`, `price_regimes`, `clearing_identities`), Stage
1133 (`long_run_iff`), Stage 1163 (the stationary long run this stage
extends to growing demand; not re-proved).

**Status: PARTIAL.** Constant outflow rate `δ` and fixed investment
intensity `ι`; a general time-varying `δc t` path, endogenous growth `g`,
and investment intensity responding to price are not claimed. The price
bridges take a Stage 1155 equilibrium as given and select its regime; they
do not construct one under growth.

**Not claimed.** Any number about a real economy.
-/

namespace ComputeDemandGrowthCapacity

open scoped BigOperators
open Finset Filter Topology

variable {K D I : ℕ → ℝ} {δ g ι : ℝ}

/-- Capacity per unit of demand at date `t`. -/
noncomputable def ratio (K D : ℕ → ℝ) (t : ℕ) : ℝ := K t / D t

/-- Demand per unit of capacity at date `t`: utilisation of the stock. -/
noncomputable def utilisation (K D : ℕ → ℝ) (t : ℕ) : ℝ := D t / K t

/-- **Growing demand in closed form.** -/
theorem demand_explicit (hD : ∀ t, D (t + 1) = (1 + g) * D t) (t : ℕ) :
    D t = (1 + g) ^ t * D 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [hD t, ih]; ring

/-- Demand stays positive along a growing path from a positive start. -/
theorem demand_pos (hg : 0 ≤ g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t) (t : ℕ) : 0 < D t := by
  rw [demand_explicit hD t]
  exact mul_pos (pow_pos (by linarith) t) hD0

/-- **The ratio recursion.** With investment intensity `ι` per unit demand,
next date's capacity-demand ratio is the contracted current ratio plus
intensity, all deflated by demand growth. -/
theorem ratio_step (hg : 0 ≤ g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) (t : ℕ) :
    ratio K D (t + 1) = ((1 - δ) * ratio K D t + ι) / (1 + g) := by
  have hDt : D t ≠ 0 := (demand_pos hg hD0 hD t).ne'
  have hg1 : (1 + g) ≠ 0 := by positivity
  unfold ratio
  rw [hK t, hI t, hD t]
  field_simp

/-- **The ratio path in closed form.** Deviation from the tracking ratio
`ι / (δ + g)` decays by the factor `(1 - δ) / (1 + g)` each date: outflow
shrinks the inherited stock, growth shrinks it relative to demand. -/
theorem ratio_explicit (hδ : 0 < δ) (hg : 0 ≤ g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) (t : ℕ) :
    ratio K D t = ι / (δ + g) +
      ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ι / (δ + g)) := by
  have hδg : δ + g ≠ 0 := by positivity
  have hg1 : (1 + g) ≠ 0 := by positivity
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ratio_step hg hD0 hD hK hI t, ih, pow_succ]
    field_simp
    ring

/-- The contraction factor lies in `[0, 1)` for outflow in `(0, 1]` and
non-negative growth. -/
theorem factor_mem (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 0 ≤ g) :
    0 ≤ (1 - δ) / (1 + g) ∧ (1 - δ) / (1 + g) < 1 := by
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_lt_one (by linarith : (0:ℝ) < 1 + g)]
    linarith

/-- **Capacity tracks growing demand.** The capacity-demand ratio converges
to investment intensity over replacement plus growth. Tracking is not
free: the denominator is `δ + g`, not `δ`. -/
theorem capacity_tracks (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 0 ≤ g)
    (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) :
    Tendsto (fun t => ratio K D t) atTop (𝓝 (ι / (δ + g))) := by
  obtain ⟨ha0, ha1⟩ := factor_mem hδ hδ1 hg
  have hpow : Tendsto (fun t => ((1 - δ) / (1 + g)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hlim : Tendsto
      (fun t => ι / (δ + g) +
        ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ι / (δ + g)))
      atTop (𝓝 (ι / (δ + g) + 0 * (ratio K D 0 - ι / (δ + g)))) :=
    tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  simp only [zero_mul, add_zero] at hlim
  exact hlim.congr (fun t => (ratio_explicit hδ hg hD0 hD hK hI t).symm)

/-- **Utilisation in the tracking limit.** With positive intensity,
utilisation converges to replacement plus growth over intensity: faster
demand growth means a tighter stock at the same investment intensity. -/
theorem utilisation_limit (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hg : 0 ≤ g)
    (hι : 0 < ι) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) :
    Tendsto (fun t => utilisation K D t) atTop (𝓝 ((δ + g) / ι)) := by
  have hlim := capacity_tracks hδ hδ1 hg hD0 hD hK hI
  have hne : ι / (δ + g) ≠ 0 := by positivity
  have hinv := hlim.inv₀ hne
  have heq : (ι / (δ + g))⁻¹ = (δ + g) / ι := by field_simp
  rw [heq] at hinv
  exact hinv.congr (fun t => by unfold utilisation ratio; rw [inv_div])

/-- **Intensity above replacement plus growth eventually leaves slack.**
Capacity exceeds demand at every sufficiently late date, so the Stage 1155
slack regime — price at marginal cost — is the eventual regime. -/
theorem eventual_slack_of_intensity_gt (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : 0 ≤ g) (hι : δ + g < ι) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) :
    ∀ᶠ t in atTop, D t < K t := by
  have hlim := capacity_tracks hδ hδ1 hg hD0 hD hK hI
  have hgt : (1:ℝ) < ι / (δ + g) := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < δ + g)]
    linarith
  filter_upwards [hlim.eventually (Ioi_mem_nhds hgt)] with t ht
  have hDt := demand_pos hg hD0 hD t
  unfold ratio at ht
  rw [lt_div_iff₀ hDt] at ht
  linarith

/-- **Intensity below replacement plus growth eventually leaves demand
unserved.** Capacity falls short of demand at every sufficiently late
date, whatever the starting stock. -/
theorem eventual_shortage_of_intensity_lt (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : 0 ≤ g) (hι : ι < δ + g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t) :
    ∀ᶠ t in atTop, K t < D t := by
  have hlim := capacity_tracks hδ hδ1 hg hD0 hD hK hI
  have hlt : ι / (δ + g) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < δ + g)]
    exact hι
  filter_upwards [hlim.eventually (Iio_mem_nhds hlt)] with t ht
  have hDt := demand_pos hg hD0 hD t
  unfold ratio at ht
  rw [div_lt_iff₀ hDt] at ht
  linarith

variable {J κ : Type*} [Fintype J] [Fintype κ] [DecidableEq J]
variable {c : J → ℕ → ℝ} {a : J → κ → ℝ} {X : κ → ℕ → ℝ}
variable {M I' : ℕ → ℝ} {q : ℝ} {serv : J → ℕ → ℝ}

omit [Fintype κ] [DecidableEq J] in
/-- **Price response, slack side.** In a Stage 1155 equilibrium, demand
below total capacity forces the slack regime: price equals marginal cost
`lam`, and no dispatched operator sells below cost. Combined with
`eventual_slack_of_intensity_gt`, intensity above `δ + g` makes this the
eventual price. -/
theorem slack_price_of_demand_lt_capacity
    (E : DynamicOperatorMarketClearing.DynamicEq c a X M q I' serv) (t : ℕ)
    (hlt : E.D t < ∑ j, E.cap j t) :
    (∃ lam, CostBasedComputeDispatch.MeritOrder (fun j => c j t)
        (fun j => E.cap j t) (fun j => E.x j t) lam ∧ E.p t = lam) ∧
      ∀ j, 0 < E.x j t → c j t ≤ E.p t := by
  rcases DynamicOperatorMarketClearing.price_regimes E t with
    ⟨-, hlam, hcost⟩ | ⟨-, hDcap, -, -⟩
  · exact ⟨hlam, hcost⟩
  · rw [hDcap] at hlt
    exact absurd hlt (lt_irrefl _)

omit [Fintype κ] [DecidableEq J] in
/-- **Price response, binding side.** Full dispatch prices so that price
times total capacity equals spending (product form, as in Stage 1155
`price_regimes`; the division form `p = M / ∑ cap` is false at zero total
capacity and zero spending, where price is unpinned), at least marginal
cost, and aggregate rent is spending minus dispatch cost — the scarcity
premium is exactly what demand growth beyond capacity pays operators. -/
theorem full_price_and_rent
    (E : DynamicOperatorMarketClearing.DynamicEq c a X M q I' serv) (t : ℕ)
    (hfull : ∀ j, E.x j t = E.cap j t) :
    E.D t = ∑ j, E.cap j t ∧ E.p t * ∑ j, E.cap j t = M t ∧
      (∃ lam, CostBasedComputeDispatch.MeritOrder (fun j => c j t)
          (fun j => E.cap j t) (fun j => E.x j t) lam ∧ lam ≤ E.p t) ∧
      ∑ j, (E.p t - c j t) * E.x j t =
        M t - CostBasedComputeDispatch.dispatchCost (fun j => c j t)
          (fun j => E.x j t) := by
  have hrent :=
    (DynamicOperatorMarketClearing.clearing_identities E t).2.2.2
  rcases DynamicOperatorMarketClearing.price_regimes E t with
    ⟨⟨j, hj⟩, -, -⟩ | ⟨-, hDcap, hp, hlam⟩
  · rw [hfull j] at hj
    exact absurd hj (lt_irrefl _)
  · exact ⟨hDcap, hp, hlam, hrent⟩

/-- **Growth raises required investment.** Growing the stock at the demand
growth rate requires investment `(δ + g) K t`: stationary replacement
`δ K t` (Stage 1150 `required` at constant outflow `δ`) plus the growth
term `g K t`, strictly more when `g > 0` and the stock is positive. -/
theorem growth_raises_replacement
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hgrow : ∀ t, K (t + 1) = (1 + g) * K t) (t : ℕ) :
    I t = (δ + g) * K t ∧
      (0 < g → 0 < K t → δ * K t < I t) ∧
      ComputeReplacementPolicy.required K (fun _ => δ) (fun _ => 0)
          (fun _ => 0) t = δ * K t := by
  have hIt : I t = (δ + g) * K t := by
    have h1 := hK t
    have h2 := hgrow t
    linarith
  refine ⟨hIt, fun hg hKt => ?_, ?_⟩
  · rw [hIt]
    have := mul_pos hg hKt
    linarith
  · unfold ComputeReplacementPolicy.required
    ring

/-- **Stationary demand recovers Stage 1133.** At `g = 0` the tracking
ratio is intensity over outflow, and the one-date long run is price equals
cost, quantity equals spending over cost, by Stage 1133 `long_run_iff`. -/
theorem stationary_recovers_1133 (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + (0:ℝ)) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t = ι * D t)
    {c₀ M₀ p Q : ℝ} (hc : 0 < c₀) (hM : 0 < M₀) :
    Tendsto (fun t => ratio K D t) atTop (𝓝 (ι / δ)) ∧
      (ComputeDemandClearing.LongRunEq c₀ M₀ p Q ↔ p = c₀ ∧ Q = M₀ / c₀) := by
  have hlim := capacity_tracks hδ hδ1 (le_refl 0) hD0 hD hK hI
  simp only [add_zero] at hlim
  exact ⟨hlim, ComputeDemandClearing.long_run_iff hc hM⟩

/-- **Ratio bound under a financeable intensity cap.** If investment per
unit demand never exceeds `ιmax`, the ratio never exceeds the capped
tracking ratio plus the decaying initial deviation. -/
theorem ratio_le_of_intensity_le {ιmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : 0 ≤ g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t ≤ ιmax * D t) (t : ℕ) :
    ratio K D t ≤ ιmax / (δ + g) +
      ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g)) := by
  have hδg : δ + g ≠ 0 := by positivity
  have hg1 : (1 + g) ≠ 0 := by positivity
  obtain ⟨ha0, -⟩ := factor_mem hδ hδ1 hg
  induction t with
  | zero => simp
  | succ t ih =>
    have hDt := demand_pos hg hD0 hD t
    have hstep : ratio K D (t + 1) ≤
        ((1 - δ) * ratio K D t + ιmax) / (1 + g) := by
      have hDt' : D t ≠ 0 := hDt.ne'
      have heq1 : ratio K D (t + 1) =
          ((1 - δ) * K t + I t) / ((1 + g) * D t) := by
        unfold ratio
        rw [hK t, hD t]
      have heq2 : ((1 - δ) * ratio K D t + ιmax) / (1 + g) =
          ((1 - δ) * K t + ιmax * D t) / ((1 + g) * D t) := by
        unfold ratio
        field_simp
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_right (by linarith [hI t])
        (mul_nonneg (by linarith) hDt.le)
    have hbound : ((1 - δ) * ratio K D t + ιmax) / (1 + g) ≤
        ιmax / (δ + g) +
          ((1 - δ) / (1 + g)) ^ (t + 1) * (ratio K D 0 - ιmax / (δ + g)) := by
      have hmono : (1 - δ) * ratio K D t ≤
          (1 - δ) * (ιmax / (δ + g) +
            ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g))) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have heq : ((1 - δ) * (ιmax / (δ + g) +
            ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g))) +
            ιmax) / (1 + g) =
          ιmax / (δ + g) +
            ((1 - δ) / (1 + g)) ^ (t + 1) * (ratio K D 0 - ιmax / (δ + g)) := by
        rw [pow_succ]
        field_simp
        ring
      rw [← heq]
      exact div_le_div_of_nonneg_right (by linarith [hmono]) (by linarith)
    exact le_trans hstep hbound

/-- **NEGATIVE: growth outruns finance.** If the financeable investment
intensity is capped below replacement plus growth, capacity eventually
falls short of demand at every later date, whatever the starting stock.
No price path serves demand the funding identity cannot build hardware
for. -/
theorem growth_outruns_finance {ιmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : 0 ≤ g) (hcap : ιmax < δ + g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t ≤ ιmax * D t) :
    ∀ᶠ t in atTop, K t < D t := by
  obtain ⟨ha0, ha1⟩ := factor_mem hδ hδ1 hg
  have hpow : Tendsto (fun t => ((1 - δ) / (1 + g)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hlim : Tendsto
      (fun t => ιmax / (δ + g) +
        ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g)))
      atTop (𝓝 (ιmax / (δ + g))) := by
    have h : Tendsto
        (fun t => ιmax / (δ + g) +
          ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g)))
        atTop (𝓝 (ιmax / (δ + g) + 0 * (ratio K D 0 - ιmax / (δ + g)))) :=
      tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
    simpa using h
  have hlt : ιmax / (δ + g) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < δ + g)]
    exact hcap
  filter_upwards [hlim.eventually (Iio_mem_nhds hlt)] with t ht
  have hbound := ratio_le_of_intensity_le hδ hδ1 hg hD0 hD hK hI t
  have hDt := demand_pos hg hD0 hD t
  have hratio : ratio K D t < 1 := lt_of_le_of_lt hbound ht
  unfold ratio at hratio
  rw [div_lt_iff₀ hDt] at hratio
  linarith

/-- **The outrun margin is uniform.** Under the same finance cap, demand
exceeds capacity by a fixed positive margin at every sufficiently late
date, so Stage 1152's persistent-overload backlog divergence applies to
the shifted schedule: unserved demand accumulates at least linearly. -/
theorem outrun_margin_eventually {ιmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : 0 ≤ g) (hcap : ιmax < δ + g) (hD0 : 0 < D 0)
    (hD : ∀ t, D (t + 1) = (1 + g) * D t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hI : ∀ t, I t ≤ ιmax * D t) :
    ∃ ε > 0, ∀ᶠ t in atTop, K t + ε ≤ D t := by
  obtain ⟨ha0, ha1⟩ := factor_mem hδ hδ1 hg
  have hpow : Tendsto (fun t => ((1 - δ) / (1 + g)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hlim : Tendsto
      (fun t => ιmax / (δ + g) +
        ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g)))
      atTop (𝓝 (ιmax / (δ + g))) := by
    have h : Tendsto
        (fun t => ιmax / (δ + g) +
          ((1 - δ) / (1 + g)) ^ t * (ratio K D 0 - ιmax / (δ + g)))
        atTop (𝓝 (ιmax / (δ + g) + 0 * (ratio K D 0 - ιmax / (δ + g)))) :=
      tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
    simpa using h
  set ρ := (ιmax / (δ + g) + 1) / 2 with hρ
  have hlt : ιmax / (δ + g) < ρ := by
    rw [hρ]
    have h1 : ιmax / (δ + g) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < δ + g)]
      exact hcap
    linarith
  have hρ1 : ρ < 1 := by
    rw [hρ]
    have h1 : ιmax / (δ + g) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < δ + g)]
      exact hcap
    linarith
  refine ⟨(1 - ρ) * D 0, mul_pos (by linarith) hD0, ?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds hlt)] with t ht
  have hbound := ratio_le_of_intensity_le hδ hδ1 hg hD0 hD hK hI t
  have hDt := demand_pos hg hD0 hD t
  have hratio : ratio K D t ≤ ρ := le_of_lt (lt_of_le_of_lt hbound ht)
  unfold ratio at hratio
  rw [div_le_iff₀ hDt] at hratio
  have hDge : D 0 ≤ D t := by
    rw [demand_explicit hD t]
    have hpow1 : (1:ℝ) ≤ (1 + g) ^ t :=
      one_le_pow₀ (by linarith)
    nlinarith
  have hmargin : (1 - ρ) * D 0 ≤ (1 - ρ) * D t :=
    mul_le_mul_of_nonneg_left hDge (by linarith)
  linarith

#print axioms ComputeDemandGrowthCapacity.demand_explicit
#print axioms ComputeDemandGrowthCapacity.demand_pos
#print axioms ComputeDemandGrowthCapacity.ratio_step
#print axioms ComputeDemandGrowthCapacity.ratio_explicit
#print axioms ComputeDemandGrowthCapacity.factor_mem
#print axioms ComputeDemandGrowthCapacity.capacity_tracks
#print axioms ComputeDemandGrowthCapacity.utilisation_limit
#print axioms ComputeDemandGrowthCapacity.eventual_slack_of_intensity_gt
#print axioms ComputeDemandGrowthCapacity.eventual_shortage_of_intensity_lt
#print axioms ComputeDemandGrowthCapacity.slack_price_of_demand_lt_capacity
#print axioms ComputeDemandGrowthCapacity.full_price_and_rent
#print axioms ComputeDemandGrowthCapacity.growth_raises_replacement
#print axioms ComputeDemandGrowthCapacity.stationary_recovers_1133
#print axioms ComputeDemandGrowthCapacity.ratio_le_of_intensity_le
#print axioms ComputeDemandGrowthCapacity.growth_outruns_finance
#print axioms ComputeDemandGrowthCapacity.outrun_margin_eventually

end ComputeDemandGrowthCapacity
