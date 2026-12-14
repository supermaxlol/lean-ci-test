/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeReplacementPolicy

/-!
# Compute capacity cycles (Stage 1162)

Stage 1161 characterises equilibrium investment at a date and Stage 1155
clears each date given capacity. Neither says capacity converges to
equilibrium when investment is chosen myopically date by date against
current scarcity, with a construction lag: capacity ordered when price is
high arrives when price has fallen. That lag is the classic cobweb, and in
this programme it is the dynamic form of Stage 1155's
`price_cannot_create_capacity`: investment bought at `t` enters capacity at
`t + 1`, so scarcity and glut can chase each other indefinitely.

This stage studies the linear investment response around a rest point
`Kstar` (the symmetric Nash capacity of Stage 1161, or the competitive
capacity, are candidate rest points; which one is not decided here).
Additions replace outflow at the rest point and respond with gain `γ` to
the capacity gap,

`I t = δ * Kstar + γ * (Kstar - K t)`,
`K (t + 1) = (1 - δ) * K t + I t`,

with constant outflow rate `δ` (the constant-`δc` specialisation of Stage
1147; dated `δc t` is an extension, not claimed). Price is the Stage 1155
full-regime price `M / K t` at constant spending `M`. The gain `γ` is the
reduced-form response of aggregate additions to scarcity; deriving it from
operator primitives in general is not claimed.

**Supplied:** the rest point `Kstar`, the gain `γ`, constant `δ` and `M`,
the initial capacity `K0`, and the validity region in which the linear rule
is read (non-negative additions and capacity are floors, theorem
`floor_truncates_cycle`, not built into the recursion). **Derived:** the
exact gap dynamics, the stability boundary, the monotone and oscillatory
regimes, the exact two-cycle at the boundary, explosive alternation beyond
it, a concrete floored two-cycle, the stabilising damped rules, and the
two-cycle price accounts.

* `gap_multiplier`: exact dynamics,
  `K t - Kstar = (1 - δ - γ)^t * (K0 - Kstar)` for all `t`. Same proof
  shape as Stage 1073 `gap_closed`, different economics: the multiplier
  contains behaviour `γ`, not only depreciation, and can exceed one in
  modulus, which fixed investment cannot.
* `converges_of_abs_lt_one`: inside the boundary the gap, hence capacity,
  converges to the rest point.
* `stability_boundary`: capacity, full-regime price and additions converge
  (to `Kstar`, `M / Kstar` and replacement-exact `δ * Kstar`, Stage 1150)
  if and only if `|1 - δ - γ| < 1`, i.e. `0 < δ + γ < 2`, for `K0 ≠ Kstar`.
* `regime_signs`: monotone approach when `0 ≤ 1 - δ - γ < 1` from above
  (capacity falls towards the rest point, never below it); damped
  oscillation when `1 - δ - γ < 0` (the gap changes sign every date:
  alternating over- and under-investment).
* `persistent_cycle` (NEGATIVE): at the boundary `γ = 2 - δ` the multiplier
  is `-1` and capacity is an exact two-cycle,
  `K t = Kstar + (-1)^t * (K0 - Kstar)`, `K (t + 2) = K t`; price alternates
  with period two and the Stage 1150 replacement shortfall alternates sign
  and never vanishes. Equilibrium investment therefore does not imply
  convergent investment dynamics under myopic response.
* `explosive_alternation` (NEGATIVE): beyond the boundary, `γ > 2 - δ`, the
  gap magnitude is unbounded: scarcity and glut chase each other with
  growing amplitude until the linear region exits.
* `floor_truncates_cycle`: with the economically necessary floor
  `I t ≥ 0`, explosive alternation cannot continue in its linear form. A
  concrete instance (`δ = 1/2`, `γ = 3`, `Kstar = 10`, above the boundary
  `2 - δ = 3/2`) has an exact floored two-cycle between `140 / 9` and
  `70 / 9`, the floor binding at the glut date. No general floored-cycle
  classification is claimed.
* `damped_rule_stabilises`: replacement-exact additions (`γ = 0`) converge
  for `0 < δ < 2`; the state-contingent partial-adjustment rule
  `I t = δ * K t + θ * (Kstar - K t)` has gap multiplier `1 - θ`
  (depreciation cancels) and converges exactly for `0 < θ < 2`; at `θ = 0`
  it is replacement-exact at the current stock and capacity is constant
  (compare Stage 1147 `replacement_iff`). Reserve-funded smoothing
  (Stages 1149/1150) is the institutional form of a low gain; reserve
  dynamics are not modelled here.
* `cycle_welfare_accounts`: along a two-cycle average capacity is `Kstar`
  but average price strictly exceeds `M / Kstar` (convexity of `M / K`,
  two-point arithmetic), and cumulative replacement shortfall over the
  cycle is zero while per-date shortfall is not. Cycles are not neutral
  for buyers even when capacity averages out. No welfare theorem is
  claimed (Stage 1166).

**Built on.** Stage 1150 (`shortfall`, required replacement; its
persistent one-signed shortfall NEGATIVE is the disjoint regime — here the
shortfall alternates sign), Stage 1147 (stock-flow transition at constant
outflow rate, `replacement_iff`), Stage 1073 (`gap_closed`, `converges`:
fixed-investment geometric decay, cited as the pattern), Stage 1155
(`price_regimes` full-regime price `M / K`, `price_cannot_create_capacity`),
Stage 1161 (candidate rest points; the myopic gain is not derived from its
best responses here).

**Status: PARTIAL.** The linear rule is exact and its stability boundary is
proved both ways, but the rest point and gain are supplied, the outflow
rate is constant, floored dynamics are one concrete instance rather than a
classification, and endogenous gain from primitives, stochastic cycles,
asymmetric multi-operator dynamics and household transition stability
(Stage 1185) are not derived.

**Not claimed.** Any number about a real economy.
-/

namespace ComputeCapacityCycles

open Filter Topology

/-- Capacity path under the linear investment response: additions replace
outflow at the rest point and respond with gain `γ` to the capacity gap
(scarcity `K t < Kstar` induces more investment, arriving next date). -/
def cycleK (δ γ Kstar K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ) * cycleK δ γ Kstar K0 t
      + (δ * Kstar + γ * (Kstar - cycleK δ γ Kstar K0 t))

/-- Additions bought at date `t` under the linear response. They enter
capacity at `t + 1` (Stage 1155: price cannot create capacity at a date). -/
def cycleI (δ γ Kstar K0 : ℝ) (t : ℕ) : ℝ :=
  δ * Kstar + γ * (Kstar - cycleK δ γ Kstar K0 t)

/-- One step of the floored rule: additions cannot be negative, so a glut
cannot be uninstalled through the investment margin. -/
def flooredStep (δ γ Kstar K : ℝ) : ℝ :=
  (1 - δ) * K + max 0 (δ * Kstar + γ * (Kstar - K))

/-- Capacity path under the floored rule, as iterates of `flooredStep`. -/
def flooredK (δ γ Kstar K0 : ℝ) (t : ℕ) : ℝ :=
  (flooredStep δ γ Kstar)^[t] K0

/-- Capacity path under state-contingent partial adjustment,
`I t = δ * K t + θ * (Kstar - K t)`: depreciation is replaced at the
current stock and a fraction `θ` of the gap is closed each date. The
recursion is written after cancelling `(1 - δ) * K t + δ * K t`. -/
def adjustK (θ Kstar K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => adjustK θ Kstar K0 t + θ * (Kstar - adjustK θ Kstar K0 t)

/-- **Exact gap dynamics.** The capacity gap is multiplied by `1 - δ - γ`
each date: depreciation and the investment response both act on the gap,
with opposite economic meanings and the same algebra. Compare Stage 1073
`gap_closed`, where the multiplier `1 - δ` contains no behaviour. -/
theorem gap_multiplier (δ γ Kstar K0 : ℝ) (t : ℕ) :
    cycleK δ γ Kstar K0 t - Kstar
      = (1 - δ - γ) ^ t * (K0 - Kstar) := by
  induction t with
  | zero => simp [cycleK]
  | succ n ih =>
    rw [cycleK, pow_succ]
    linear_combination (1 - δ - γ) * ih

/-- **Inside the boundary, capacity converges to the rest point.** -/
theorem converges_of_abs_lt_one {δ γ Kstar K0 : ℝ}
    (h : |1 - δ - γ| < 1) :
    Tendsto (fun t => cycleK δ γ Kstar K0 t) atTop (𝓝 Kstar) := by
  have hgap : Tendsto (fun t => cycleK δ γ Kstar K0 t - Kstar)
      atTop (𝓝 0) := by
    simp only [gap_multiplier]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const (K0 - Kstar)
    simpa using hlim
  have hK : Tendsto (fun t => Kstar + (cycleK δ γ Kstar K0 t - Kstar))
      atTop (𝓝 (Kstar + 0)) := tendsto_const_nhds.add hgap
  have hfun : (fun t => Kstar + (cycleK δ γ Kstar K0 t - Kstar))
      = fun t => cycleK δ γ Kstar K0 t := by
    funext t
    ring
  rw [hfun] at hK
  simpa using hK

/-- **The stability boundary, both ways.** Capacity, the Stage 1155
full-regime price and additions converge — additions to the
replacement-exact level `δ * Kstar` of Stage 1150 — if and only if
`|1 - δ - γ| < 1`, i.e. `0 < δ + γ < 2`, whenever the economy does not
start at the rest point. -/
theorem stability_boundary {δ γ Kstar K0 M : ℝ}
    (hd : K0 ≠ Kstar) (hKs : Kstar ≠ 0) :
    (Tendsto (fun t => cycleK δ γ Kstar K0 t) atTop (𝓝 Kstar)
      ∧ Tendsto (fun t => M / cycleK δ γ Kstar K0 t) atTop (𝓝 (M / Kstar))
      ∧ Tendsto (fun t => cycleI δ γ Kstar K0 t) atTop (𝓝 (δ * Kstar)))
      ↔ |1 - δ - γ| < 1 := by
  constructor
  · intro h
    by_contra hr
    push Not at hr
    have hd' : 0 < |K0 - Kstar| :=
      abs_pos.mpr (sub_ne_zero.mpr hd)
    have hgap : Tendsto (fun t => cycleK δ γ Kstar K0 t - Kstar)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun t => cycleK δ γ Kstar K0 t - Kstar)
          atTop (𝓝 (Kstar - Kstar)) := h.1.sub tendsto_const_nhds
      simpa using hsub
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgap _ hd'
    have hlt := hN N le_rfl
    rw [dist_zero_right, Real.norm_eq_abs, gap_multiplier, abs_mul,
      abs_pow] at hlt
    have hpow : (1 : ℝ) ≤ |1 - δ - γ| ^ N := one_le_pow₀ hr
    nlinarith [mul_le_mul_of_nonneg_right hpow hd'.le]
  · intro h
    have hK : Tendsto (fun t => cycleK δ γ Kstar K0 t) atTop (𝓝 Kstar) :=
      converges_of_abs_lt_one h
    refine ⟨hK, tendsto_const_nhds.div hK hKs, ?_⟩
    have hI : Tendsto (fun t => δ * Kstar
        + γ * (Kstar - cycleK δ γ Kstar K0 t))
        atTop (𝓝 (δ * Kstar + γ * (Kstar - Kstar))) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.sub hK |>.const_mul γ)
    simpa [cycleI] using hI

/-- **Monotone approach versus damped oscillation.** With a non-negative
multiplier below one, capacity starting above the rest point falls towards
it and never crosses below. With a negative multiplier the gap changes
sign every date: scarcity and glut alternate even while the cycle damps. -/
theorem regime_signs {δ γ Kstar K0 : ℝ} (hd : K0 ≠ Kstar) :
    (0 ≤ 1 - δ - γ → 1 - δ - γ < 1 → Kstar ≤ K0 → ∀ t,
      Kstar ≤ cycleK δ γ Kstar K0 t
        ∧ cycleK δ γ Kstar K0 (t + 1) ≤ cycleK δ γ Kstar K0 t)
    ∧ (1 - δ - γ < 0 → ∀ t,
      (cycleK δ γ Kstar K0 (t + 1) - Kstar)
        * (cycleK δ γ Kstar K0 t - Kstar) < 0) := by
  constructor
  · intro hr0 hr1 hK0 t
    have hgap : 0 ≤ cycleK δ γ Kstar K0 t - Kstar := by
      rw [gap_multiplier]
      exact mul_nonneg (pow_nonneg hr0 t) (by linarith)
    refine ⟨by linarith, ?_⟩
    have hstep : cycleK δ γ Kstar K0 (t + 1) - Kstar
        = (1 - δ - γ) * (cycleK δ γ Kstar K0 t - Kstar) := by
      rw [gap_multiplier, gap_multiplier, pow_succ]
      ring
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (1 - δ - γ)) hgap]
  · intro hr t
    have hstep : cycleK δ γ Kstar K0 (t + 1) - Kstar
        = (1 - δ - γ) * (cycleK δ γ Kstar K0 t - Kstar) := by
      rw [gap_multiplier, gap_multiplier, pow_succ]
      ring
    have hne : cycleK δ γ Kstar K0 t - Kstar ≠ 0 := by
      rw [gap_multiplier]
      exact mul_ne_zero (pow_ne_zero t (by linarith))
        (sub_ne_zero.mpr hd)
    rw [hstep]
    have hsq : (0:ℝ) < (cycleK δ γ Kstar K0 t - Kstar) ^ 2 :=
      sq_pos_of_ne_zero hne
    have hneg := mul_neg_of_neg_of_pos hr hsq
    convert hneg using 1
    ring

/-- **NEGATIVE: at the boundary the cycle never dies.** With
`γ = 2 - δ` capacity is an exact two-cycle around the rest point, price
alternates with period two, and the Stage 1150 replacement shortfall
alternates sign and never vanishes (for `K0 ≠ Kstar`). Myopic response to
scarcity, at exactly the gain that undoes depreciation twice over,
reproduces the disequilibrium it is responding to. -/
theorem persistent_cycle {δ Kstar K0 M : ℝ} (hd : K0 ≠ Kstar) (t : ℕ) :
    cycleK δ (2 - δ) Kstar K0 t
        = Kstar + (-1) ^ t * (K0 - Kstar)
      ∧ cycleK δ (2 - δ) Kstar K0 (t + 2)
        = cycleK δ (2 - δ) Kstar K0 t
      ∧ M / cycleK δ (2 - δ) Kstar K0 (t + 2)
        = M / cycleK δ (2 - δ) Kstar K0 t
      ∧ ComputeReplacementPolicy.shortfall
          (cycleK δ (2 - δ) Kstar K0) (cycleI δ (2 - δ) Kstar K0)
          (fun _ => δ) (fun _ => 0) (fun _ => 0) t
        = 2 * ((-1) ^ t * (K0 - Kstar))
      ∧ ComputeReplacementPolicy.shortfall
          (cycleK δ (2 - δ) Kstar K0) (cycleI δ (2 - δ) Kstar K0)
          (fun _ => δ) (fun _ => 0) (fun _ => 0) t ≠ 0 := by
  have hform : ∀ s, cycleK δ (2 - δ) Kstar K0 s
      = Kstar + (-1) ^ s * (K0 - Kstar) := by
    intro s
    have h := gap_multiplier δ (2 - δ) Kstar K0 s
    have hr : (1 : ℝ) - δ - (2 - δ) = -1 := by ring
    rw [hr] at h
    linarith
  have hshort : ComputeReplacementPolicy.shortfall
        (cycleK δ (2 - δ) Kstar K0) (cycleI δ (2 - δ) Kstar K0)
        (fun _ => δ) (fun _ => 0) (fun _ => 0) t
      = 2 * ((-1) ^ t * (K0 - Kstar)) := by
    unfold ComputeReplacementPolicy.shortfall
      ComputeReplacementPolicy.required cycleI
    linear_combination 2 * hform t
  refine ⟨hform t, ?_, ?_, hshort, ?_⟩
  · rw [hform (t + 2), hform t, pow_add]
    ring_nf
  · rw [hform (t + 2), hform t, pow_add]
    norm_num
  · rw [hshort]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero t (by norm_num)) (sub_ne_zero.mpr hd))

/-- **NEGATIVE: beyond the boundary, alternation explodes.** With
`γ > 2 - δ` and any initial gap, the capacity gap is unbounded in
magnitude: each scarcity induces additions that arrive as a larger glut,
which induces a larger scarcity. The linear rule exits its validity
region in finite time; what happens then is the floored rule, not
convergence. -/
theorem explosive_alternation {δ γ Kstar K0 : ℝ}
    (hγ : 2 - δ < γ) (hd : K0 ≠ Kstar) (B : ℝ) :
    ∃ t, B < |cycleK δ γ Kstar K0 t - Kstar| := by
  have hr : (1 : ℝ) < |1 - δ - γ| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hd' : 0 < |K0 - Kstar| := abs_pos.mpr (sub_ne_zero.mpr hd)
  obtain ⟨t, ht⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop
    (B / |K0 - Kstar|)).exists
  refine ⟨t, ?_⟩
  rw [gap_multiplier, abs_mul, abs_pow]
  have := (div_lt_iff₀ hd').mp ht
  linarith [this]

/-- **The floor truncates the cycle, concretely.** At `δ = 1/2`,
`γ = 3` — well beyond the boundary `2 - δ = 3/2`, where the linear rule
explodes by `explosive_alternation` — the floored rule has an exact
two-cycle between `140 / 9` and `70 / 9` around `Kstar = 10`, with the
non-negativity floor binding at the glut date: desired additions there are
negative and actual additions are zero. Bounded, periodic, and not
convergent; no general classification of floored dynamics is claimed. -/
theorem floor_truncates_cycle :
    flooredK (1 / 2) 3 10 (140 / 9) 1 = 70 / 9
      ∧ flooredK (1 / 2) 3 10 (140 / 9) 2 = 140 / 9
      ∧ (∀ t, flooredK (1 / 2) 3 10 (140 / 9) (t + 2)
          = flooredK (1 / 2) 3 10 (140 / 9) t)
      ∧ flooredK (1 / 2) 3 10 (140 / 9) 1
          ≠ flooredK (1 / 2) 3 10 (140 / 9) 0
      ∧ max 0 ((1 / 2) * 10 + 3 * (10 - 140 / 9)) = 0 := by
  have ha : flooredStep (1 / 2) 3 10 (140 / 9) = 70 / 9 := by
    norm_num [flooredStep]
  have hb : flooredStep (1 / 2) 3 10 (70 / 9) = 140 / 9 := by
    norm_num [flooredStep]
  have h1 : flooredK (1 / 2) 3 10 (140 / 9) 1 = 70 / 9 := by
    unfold flooredK
    rw [Function.iterate_one]
    exact ha
  have h2 : flooredK (1 / 2) 3 10 (140 / 9) 2 = 140 / 9 := by
    show flooredStep (1 / 2) 3 10 (flooredStep (1 / 2) 3 10 (140 / 9))
      = 140 / 9
    rw [ha]
    exact hb
  refine ⟨h1, h2, ?_, ?_, by norm_num⟩
  · intro t
    unfold flooredK
    rw [Function.iterate_add_apply]
    exact congrArg (fun y => (flooredStep (1 / 2) 3 10)^[t] y) h2
  · rw [h1]
    unfold flooredK
    simp only [Function.iterate_zero, id_eq]
    norm_num

/-- **Damped rules stabilise.** Replacement-exact additions at the rest
point (`γ = 0`) converge for `0 < δ < 2`. The state-contingent
partial-adjustment rule has gap multiplier `1 - θ` — depreciation cancels
because replacement is bought at the current stock — and converges exactly
for `0 < θ < 2`, with exact gap formula; at `θ = 0` capacity is constant,
the state-contingent replacement-exact case of Stage 1147
`replacement_iff`. A low gain is not timidity; it is the stability
condition. -/
theorem damped_rule_stabilises {δ θ Kstar K0 : ℝ} :
    (0 < δ → δ < 2 →
      Tendsto (fun t => cycleK δ 0 Kstar K0 t) atTop (𝓝 Kstar))
    ∧ (∀ t, adjustK θ Kstar K0 t - Kstar
        = (1 - θ) ^ t * (K0 - Kstar))
    ∧ (0 < θ → θ < 2 →
      Tendsto (fun t => adjustK θ Kstar K0 t) atTop (𝓝 Kstar))
    ∧ (∀ t, adjustK 0 Kstar K0 t = K0) := by
  have hadj : ∀ (θ : ℝ) (t : ℕ), adjustK θ Kstar K0 t - Kstar
      = (1 - θ) ^ t * (K0 - Kstar) := by
    intro θ t
    induction t with
    | zero => simp [adjustK]
    | succ n ih =>
      rw [adjustK, pow_succ]
      linear_combination (1 - θ) * ih
  refine ⟨?_, hadj θ, ?_, ?_⟩
  · intro hδ0 hδ2
    apply converges_of_abs_lt_one
    rw [abs_lt]
    constructor <;> linarith
  · intro hθ0 hθ2
    have hgap : Tendsto (fun t => adjustK θ Kstar K0 t - Kstar)
        atTop (𝓝 0) := by
      simp only [hadj]
      have habs : |(1 : ℝ) - θ| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const
        (K0 - Kstar)
      simpa using hlim
    have hK : Tendsto (fun t => Kstar + (adjustK θ Kstar K0 t - Kstar))
        atTop (𝓝 (Kstar + 0)) := tendsto_const_nhds.add hgap
    have hfun : (fun t => Kstar + (adjustK θ Kstar K0 t - Kstar))
        = fun t => adjustK θ Kstar K0 t := by
      funext t
      ring
    rw [hfun] at hK
    simpa using hK
  · intro t
    have h := hadj 0 t
    simp at h
    linarith

/-- **Cycles are not neutral for buyers.** Along a two-cycle with
amplitude `d`, average capacity is exactly `Kstar`, but average
full-regime price strictly exceeds `M / Kstar`: the scarcity date's price
rise outweighs the glut date's fall. Cumulative replacement shortfall
over the two dates is zero while each date's shortfall is not — the
accounts balance over the cycle and bind at every date inside it. Exact
two-point identities only; no welfare theorem (Stage 1166). -/
theorem cycle_welfare_accounts {δ M Kstar d : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hdK : d < Kstar) :
    ((Kstar + d) + (Kstar - d)) / 2 = Kstar
      ∧ M / Kstar < (M / (Kstar + d) + M / (Kstar - d)) / 2
      ∧ ComputeReplacementPolicy.shortfall
            (cycleK δ (2 - δ) Kstar (Kstar + d))
            (cycleI δ (2 - δ) Kstar (Kstar + d))
            (fun _ => δ) (fun _ => 0) (fun _ => 0) 0
          + ComputeReplacementPolicy.shortfall
            (cycleK δ (2 - δ) Kstar (Kstar + d))
            (cycleI δ (2 - δ) Kstar (Kstar + d))
            (fun _ => δ) (fun _ => 0) (fun _ => 0) 1 = 0
      ∧ ComputeReplacementPolicy.shortfall
            (cycleK δ (2 - δ) Kstar (Kstar + d))
            (cycleI δ (2 - δ) Kstar (Kstar + d))
            (fun _ => δ) (fun _ => 0) (fun _ => 0) 0 ≠ 0 := by
  have hK : 0 < Kstar := by linarith
  have hdiff : (M / (Kstar + d) + M / (Kstar - d)) / 2 - M / Kstar
      = M * d ^ 2 / (Kstar * (Kstar ^ 2 - d ^ 2)) := by
    have h1 : Kstar + d ≠ 0 := by positivity
    have h2 : Kstar - d ≠ 0 := by linarith
    have h3 : Kstar ≠ 0 := ne_of_gt hK
    have h4 : Kstar ^ 2 - d ^ 2 ≠ 0 := by
      have hpos2 : (0 : ℝ) < Kstar ^ 2 - d ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hdK)
          (show (0 : ℝ) < Kstar + d by linarith)]
      exact ne_of_gt hpos2
    have h5 : Kstar * (Kstar ^ 2 - d ^ 2) ≠ 0 := mul_ne_zero h3 h4
    field_simp
    ring
  have hpos : 0 < M * d ^ 2 / (Kstar * (Kstar ^ 2 - d ^ 2)) :=
    div_pos (mul_pos hM (pow_pos hd 2))
      (mul_pos hK (by nlinarith))
  have hcyc := persistent_cycle (δ := δ) (Kstar := Kstar)
    (K0 := Kstar + d) (M := M) (by simp [hd.ne'])
  have hs0 := (hcyc 0).2.2.2.1
  have hs1 := (hcyc 1).2.2.2.1
  refine ⟨by ring, by linarith, ?_, (hcyc 0).2.2.2.2⟩
  rw [hs0, hs1]
  simp

end ComputeCapacityCycles

#print axioms ComputeCapacityCycles.gap_multiplier
#print axioms ComputeCapacityCycles.converges_of_abs_lt_one
#print axioms ComputeCapacityCycles.stability_boundary
#print axioms ComputeCapacityCycles.regime_signs
#print axioms ComputeCapacityCycles.persistent_cycle
#print axioms ComputeCapacityCycles.explosive_alternation
#print axioms ComputeCapacityCycles.floor_truncates_cycle
#print axioms ComputeCapacityCycles.damped_rule_stabilises
#print axioms ComputeCapacityCycles.cycle_welfare_accounts
