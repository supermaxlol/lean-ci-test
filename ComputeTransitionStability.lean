/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryProductiveComputePath
import ComputeCapacityCycles
import TransitionDividendLabour
import UnequalPatienceComputeGE
import HouseholdPortfolioComputeEquilibrium

/-!
Status: PARTIAL. Goods convergence uses full depreciation and fixed labour. Goods output has no productive compute. Coupled partial depreciation convergence is OPEN.
# Compute transition stability (Stage 1185)

Stages 1177–1182 gave the dated household margins (partial-depreciation
saving, CRRA demand, dividend labour, worker saving, unequal patience,
portfolio allocation) and Stage 1175 a stationary state with two inherited
converging legs. This stage assembles the transition those margins generate
and asks the dynamic question: is the path well defined, is every date's
choice the optimal one given that date's prices and budgets (dynamic
consistency), and do aggregates converge: and where convergence fails,
is that failure visible in the dated accounts or only in the parameters?

The aggregate path is the pair of inherited legs: goods capital under
Stage 1131's saving law `Kp`, compute capital under Stage 1147's
stock-flow transition `Kc`, with the Stage 1181 ownership-share path and
Stage 1179's dated labour aggregate alongside. Stage 1184's stationary
tuple (partial depreciation on both stocks, CRRA, chosen labour, unequal
patience, portfolio, borrowing constraints jointly) has integrated but not imported here; binding is OPEN when
this stage is written, so convergence is stated to the limits the integrated
legs actually have: Stage 1131's `Ks`, Stage 1147's investment-over-outflow
compute stock, Stage 1181's concentration boundary: and binding those
limits to the Stage 1184 tuple is deferred, not asserted. Likewise the
no-borrowing KKT conditions of Stage 1183 are not available, so
`dynamic_consistency` states the Euler, portfolio and funding margins that
are integrated and flags the borrowing wedge as the missing conjunct.

**Supplied:** initial stocks `K0`, `Kc0`, initial shares `x0`, parameters,
the outflow-rate paths, dated wage and non-labour-income paths, and the
dated funding splits. **Derived:** the unique aggregate path, its dated
optimality margins, its limits and rates, and the stability region.

* `transition_unique`: any goods and compute paths satisfying the two
  recursions from the same initial stocks coincide with `Kp` and `Kc` at
  every date. The transition is a function of the initial state, not a
  selection among paths.
* `transition_well_defined`: the path exists with all its dated accounts:
  goods and compute recursions, compute stock-flow identity (Stage 1147
  `stock_flow`), shares on the simplex every date (Stage 1181
  `share_dynamics`), labour aggregate the mass-weighted sum of chosen
  hours in `[0, ∑ μ]` (Stage 1179 `hours_path`).
* `dynamic_consistency`: at every date, consumption growth satisfies the
  partial-depreciation Euler equation (Stage 1177 `euler_partial`), an
  interior portfolio split is optimal exactly at return equalisation
  (Stage 1182 `portfolio_optimal`), and the funding identity holds with no
  external term (Stage 1173 `Funding`). No date uses a supplied
  allocation; the borrowing-constraint wedge (Stage 1183) is the one
  margin integrated but not imported here; binding is OPEN and is not claimed.
* `goods_log_gap`: the goods leg contracts in logs at exact rate `α`,
  `log (Kp t) - log Ks = α ^ t * (log K0 - log Ks)` (Stage 1131
  `log_step`), so the rate is proved, not asserted. The compute leg's
  behavioural gap multiplier is `1 - δc - γ` (Stage 1162
  `gap_multiplier`); the joint rate is the slower of the two legs.
* `convergence`: goods capital tends to `Ks` and compute capital to
  investment over outflow (Stage 1175 `legs_converge`), and under a unique
  most patient type ownership concentrates on it (Stage 1181
  `patient_concentration`): the distribution limit is a boundary, as
  Stage 1181's no-interior-stationary result requires. Labour and prices
  are bounded along the path (`transition_well_defined`); their limits
  bind to the Stage 1184 tuple when it lands.
* `stability_region`: for the behavioural compute leg, capacity, price
  and additions converge if and only if `|1 - δc - γ| < 1`, i.e.
  `0 < δc + γ < 2` (Stage 1162 `stability_boundary`, cited not
  re-proved), while the goods leg converges for every `α ∈ (0, 1)`.
  Stability is a region in parameter space, with the boundary exact.
* `stationary_path_included`: starting goods capital at `Ks` keeps it
  there (Stage 1131 `Kp_const`), and compute capital started at a stock
  whose outflow is exactly replaced every date stays there (Stage 1147
  `replacement_iff`). The constant path is the transition from that
  initial condition, as consistency requires.
* `clearing_not_stability` (NEGATIVE): at the boundary gain `γ = 2 - δc`
  the compute path satisfies its dated stock-flow recursion at every date
 : every date's accounts clear: yet it is an exact two-cycle and does
  not converge to the rest point from any other initial stock (Stage 1162
  `persistent_cycle`). Dated clearing plus dated funding does not imply
  convergence; stability is a parameter-region theorem, not an accounting
  identity.

**Built on.** Stage 1131 (`Ks`, `converges`, `log_step`, `Kp_const`),
Stage 1147 (`Kc`, `stock_flow`, `kc_converges`, `replacement_iff`),
Stage 1175 (`legs_converge`), Stage 1162 (`stability_boundary`,
`persistent_cycle`, `gap_multiplier`), Stage 1177 (`euler_partial`),
Stage 1179 (`hours_path`), Stage 1181 (`share_dynamics`,
`patient_concentration`), Stage 1182 (`portfolio_optimal`), Stage 1173
(`Funding`).

**Status: PARTIAL.** The transition, its uniqueness, dated margins, leg
convergence with exact rates and the stability boundary are proved for
the integrated legs. Binding is OPEN and therefore not claimed: convergence to
Stage 1184's joint stationary tuple (the limits here are the legs' own),
the Stage 1183 no-borrowing KKT wedge inside `dynamic_consistency`,
convergence of the coupled partial-depreciation system as opposed to the
inherited legs, labour and price limits, and stochastic stability
(Stage 1187 onward).

**Not claimed.** Any number about a real economy.
-/

namespace ComputeTransitionStability

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {A α β K0 : ℝ}

/-- **The transition is unique.** Any goods path obeying Stage 1131's
saving law and any compute path obeying Stage 1147's stock-flow recursion,
from the same initial stocks, are `Kp` and `Kc` at every date. -/
theorem transition_unique (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0)
    {K' Kc' : ℕ → ℝ} (hK0 : K' 0 = K0) (hKc0 : Kc' 0 = Kc0)
    (hKstep : ∀ t, K' (t + 1)
      = α * β * FactorPrices.output A α (K' t) 1)
    (hKcstep : ∀ t, Kc' (t + 1)
      = (1 - ComputeCapitalTransition.δc δw δr δo t) * Kc' t
        + ComputeCapitalTransition.inv A α β K0 θ lam q h t) :
    ∀ t, K' t = JointHouseholdSaving.Kp A α β K0 t
      ∧ Kc' t = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
  intro t
  induction t with
  | zero => exact ⟨hK0, hKc0⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [hKstep n, ih.1]
      rfl
    · rw [hKcstep n, ih.2]
      rw [ComputeCapitalTransition.Kc]

/-- **The transition is well defined, with its dated accounts.** The
aggregate path exists: both recursions hold, the compute stock-flow
identity holds at every date, ownership shares stay on the simplex, and
aggregate labour is the mass-weighted sum of chosen hours, between zero
and total mass. -/
theorem transition_well_defined [Nonempty ι] (θ lam q Kc0 : ℝ)
    (δw δr δo : ℕ → ℝ) (h : JointHouseholdSaving.Households ι K0)
    {μ φ : ι → ℝ} {w : ℕ → ℝ} {m : ℕ → ι → ℝ}
    {γg lamI : ℝ} {βs x0 : ι → ℝ}
    (hw : ∀ t, 0 < w t) (hm : ∀ t i, 0 ≤ m t i) (hφ : ∀ i, 0 < φ i)
    (hμ : ∀ i, 0 ≤ μ i)
    (hγg : 0 ≤ γg) (hlamI0 : 0 ≤ lamI) (hlamI1 : lamI ≤ 1)
    (hβs : ∀ i, 0 < βs i) (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, JointHouseholdSaving.Kp A α β K0 (t + 1)
        = α * β * FactorPrices.output A α
            (JointHouseholdSaving.Kp A α β K0 t) 1)
      ∧ (∀ t, ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h (t + 1)
          = ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t
            - (δw t * ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t
              + δr t * ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t
              + δo t * ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t)
            + ComputeCapitalTransition.inv A α β K0 θ lam q h t)
      ∧ (∀ t, VotedOwnership.Simplex
          (UnequalPatienceComputeGE.sharePath γg lamI βs x0 t))
      ∧ (∀ t, TransitionDividendLabour.labourAgg μ w m φ t
            = ∑ i, μ i * TransitionDividendLabour.hours w m φ i t
          ∧ 0 ≤ TransitionDividendLabour.labourAgg μ w m φ t
          ∧ TransitionDividendLabour.labourAgg μ w m φ t ≤ ∑ i, μ i) := by
  refine ⟨fun _ => rfl, fun t => ?_, ?_, fun t => ?_⟩
  · exact ComputeCapitalTransition.stock_flow (ι := ι) (A := A) (α := α)
      (β := β) (K0 := K0) θ lam q Kc0 δw δr δo h t
  · exact (UnequalPatienceComputeGE.share_dynamics (γ := γg) (lam := lamI)
      (β := βs) (x0 := x0) hγg hlamI0 hlamI1 hβs hx0).1
  · obtain ⟨-, -, hagg, hnn, hle⟩ := TransitionDividendLabour.hours_path
      (μ := μ) (φ := φ) (w := w) (m := m) hw hm hφ hμ t
    exact ⟨hagg, hnn, hle⟩

/-- **Dynamic consistency of the integrated margins.** At every date,
consumption growth satisfies the Stage 1177 Euler equation, an interior
portfolio split is optimal exactly at return equalisation (Stage 1182),
and investment is funded from saving plus retained cash with no external
term (Stage 1173). The Stage 1183 borrowing wedge is integrated but not imported here; binding is OPEN and
is not part of this statement. -/
theorem dynamic_consistency (γ δ a0 : ℝ) (L C : ℕ → ℝ)
    (δc p q : ℝ) {savings retained : ℕ → ℝ}
    {invGoods invComputeCash : ℕ → ℝ}
    (hfund : ∀ t, FirmComputeInvestmentFunding.Funding
      (savings t) (retained t) (invGoods t) (invComputeCash t))
    (hF : ∀ t, 0 < savings t + retained t) (t : ℕ) :
    PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0 L C (t + 1)
        = β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ β δ a0 L C t)
            (L t) (C t)
          * PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0 L C t
      ∧ ((∃ x, 0 < x ∧ x < savings t + retained t
            ∧ ∀ y, 0 ≤ y → y ≤ savings t + retained t →
              HouseholdPortfolioComputeEquilibrium.portfolioValue
                  (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                    (PartialDepreciationHouseholdSaving.policyWealth
                      A α γ β δ a0 L C t) (L t) (C t))
                  (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
                  (savings t + retained t) y
                ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
                    (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                      (PartialDepreciationHouseholdSaving.policyWealth
                        A α γ β δ a0 L C t) (L t) (C t))
                    (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
                    (savings t + retained t) x)
          ↔ PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                (PartialDepreciationHouseholdSaving.policyWealth
                  A α γ β δ a0 L C t) (L t) (C t)
              = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
      ∧ invGoods t + invComputeCash t = savings t + retained t := by
  refine ⟨PartialDepreciationHouseholdSaving.euler_partial A α γ β δ a0 L C t,
    ?_, (hfund t).identity⟩
  exact HouseholdPortfolioComputeEquilibrium.portfolio_optimal A α γ δ
    (PartialDepreciationHouseholdSaving.policyWealth A α γ β δ a0 L C t)
    (L t) (C t) δc p q (savings t + retained t) (hF t)

/-- **The goods leg contracts in logs at exact rate `α`.** Stage 1131's
log-linear step iterated: the log gap to `Ks` is multiplied by `α` each
date, so convergence speed is a proved rate, not an assertion. -/
theorem goods_log_gap (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    Real.log (JointHouseholdSaving.Kp A α β K0 t)
        - Real.log (EndogenousStationaryGE.Ks A α β)
      = α ^ t * (Real.log K0 - Real.log (EndogenousStationaryGE.Ks A α β)) := by
  have hKs := EndogenousStationaryGE.Ks_pos (A := A) (α := α) (β := β) hA hα hβ
  have hfix := (EndogenousStationaryGE.stationary_iff (A := A) (α := α)
    (β := β) hA hα hα1 hβ hKs).2 rfl
  have hls := EndogenousStationaryGE.log_step (A := A) (α := α) (β := β)
    hA hα hβ hKs
  rw [hfix] at hls
  induction t with
  | zero => simp [JointHouseholdSaving.Kp]
  | succ n ih =>
    rw [show JointHouseholdSaving.Kp A α β K0 (n + 1)
        = α * β * FactorPrices.output A α
            (JointHouseholdSaving.Kp A α β K0 n) 1 from rfl,
      EndogenousStationaryGE.log_step (A := A) (α := α) (β := β) hA hα hβ
        (JointHouseholdSaving.Kp_pos (A := A) (α := α) (β := β) (K0 := K0)
          hA hα hβ hK0 n),
      pow_succ]
    linear_combination α * ih - hls

/-- **Convergence of the integrated legs.** Goods capital tends to Stage
1131's `Ks`, compute capital to investment over outflow (Stage 1175
`legs_converge`), and with a unique most patient type ownership
concentrates on it (Stage 1181): a boundary limit, as Stage 1181's
no-interior-stationary result requires. Binding these limits to Stage
1184's joint tuple is deferred until that stage lands. -/
theorem convergence [Nonempty ι] (θ lam ph Kc0 δstar : ℝ)
    (δw δr δo : ℕ → ℝ) (h : JointHouseholdSaving.Households ι K0)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (hph : ph ≠ 0)
    (hδlim : Tendsto (ComputeCapitalTransition.δc δw δr δo) atTop (𝓝 δstar))
    (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, ComputeCapitalTransition.δc δw δr δo t ≤ 1)
    {γg : ℝ} {βs x0 : ι → ℝ} {i : ι}
    (hγg : 0 ≤ γg) (hβs : ∀ j, 0 < βs j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → βs j < βs i) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β))
      ∧ Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam ph Kc0 δw δr δo h)
          atTop (𝓝 (lam * (θ * (1 - α * β)
            * (A * EndogenousStationaryGE.Ks A α β ^ α)) / ph / δstar))
      ∧ Tendsto (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t i)
          atTop (𝓝 1)
      ∧ ∀ j, j ≠ i → Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t j)
          atTop (𝓝 0) := by
  obtain ⟨hK, hKc⟩ := StationaryProductiveComputePath.legs_converge
    A α β K0 θ lam ph Kc0 δstar δw δr δo h hA hα hα1 hβ hK0 hph
    hδlim hδ0 hδ1 hδle
  obtain ⟨-, hvanish, hconc⟩ := UnequalPatienceComputeGE.patient_concentration
    (γ := γg) (β := βs) (x0 := x0) (i := i) hγg hβs hx0 hi0 hmax
  exact ⟨hK, hKc, hconc, hvanish⟩

/-- **The stability region, with exact boundary.** The goods leg converges
for every `α ∈ (0, 1)`; the behavioural compute leg's capacity, price and
additions converge if and only if `|1 - δc - γ| < 1` (Stage 1162
`stability_boundary`). Outside the region, cycles or explosion are
possible: cited, not re-proved. -/
theorem stability_region (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hK0 : 0 < K0)
    {δc γ Kcstar Kc0 M : ℝ} (hd : Kc0 ≠ Kcstar) (hKs : Kcstar ≠ 0) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β))
      ∧ ((Tendsto (fun t => ComputeCapacityCycles.cycleK δc γ Kcstar Kc0 t)
            atTop (𝓝 Kcstar)
          ∧ Tendsto (fun t => M / ComputeCapacityCycles.cycleK δc γ Kcstar Kc0 t)
              atTop (𝓝 (M / Kcstar))
          ∧ Tendsto (fun t => ComputeCapacityCycles.cycleI δc γ Kcstar Kc0 t)
              atTop (𝓝 (δc * Kcstar)))
        ↔ |1 - δc - γ| < 1) :=
  ⟨EndogenousStationaryGE.converges (A := A) (α := α) (β := β) (K0 := K0)
      hA hα hα1 hβ hK0,
    ComputeCapacityCycles.stability_boundary (δ := δc) (γ := γ)
      (Kstar := Kcstar) (K0 := Kc0) (M := M) hd hKs⟩

/-- **The stationary path is included.** Goods capital started at `Ks`
stays there; compute capital started at a stock replaced exactly every
date stays there. The constant path is the transition from that initial
condition. -/
theorem stationary_path_included (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households ι K0)
    (hrep : ∀ t, ComputeCapitalTransition.inv A α β K0 θ lam q h t
      = ComputeCapitalTransition.δc δw δr δo t * Kc0) :
    (∀ t, JointHouseholdSaving.Kp A α β (EndogenousStationaryGE.Ks A α β) t
        = EndogenousStationaryGE.Ks A α β)
      ∧ ∀ t, ComputeCapitalTransition.Kc A α β K0 θ lam q Kc0 δw δr δo h t
          = Kc0 := by
  refine ⟨EndogenousStationaryGE.Kp_const (A := A) (α := α) (β := β)
    hA hα hα1 hβ, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ n ih =>
    have hiff := (ComputeCapitalTransition.replacement_iff (ι := ι)
      (A := A) (α := α) (β := β) (K0 := K0) θ lam q Kc0 δw δr δo h n).2
    rw [ih] at hiff
    exact hiff (hrep n)

/-- **Clearing is not stability (NEGATIVE).** At the boundary gain
`γ = 2 - δc` the compute path satisfies its dated stock-flow recursion at
every date: each date's accounts clear: yet from any initial stock
other than the rest point it is an exact two-cycle and does not converge.
Stability is a parameter-region theorem, not an accounting identity. -/
theorem clearing_not_stability {δc Kcstar Kc0 M : ℝ} (hd : Kc0 ≠ Kcstar) :
    (∀ t, ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 (t + 1)
        = (1 - δc) * ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 t
          + ComputeCapacityCycles.cycleI δc (2 - δc) Kcstar Kc0 t)
      ∧ ¬ Tendsto (fun t => ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 t)
          atTop (𝓝 Kcstar) := by
  refine ⟨fun t => rfl, fun hlim => ?_⟩
  have hd' : 0 < |Kc0 - Kcstar| := abs_pos.mpr (sub_ne_zero.mpr hd)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hd'
  have hlt := hN (2 * N) (by omega)
  have hform := (ComputeCapacityCycles.persistent_cycle (δ := δc)
    (Kstar := Kcstar) (K0 := Kc0) (M := M) hd (2 * N)).1
  rw [show ((-1 : ℝ) ^ (2 * N)) = 1 by
    rw [pow_mul]; norm_num] at hform
  rw [dist_eq_norm, Real.norm_eq_abs, hform] at hlt
  have hdiff : Kcstar + 1 * (Kc0 - Kcstar) - Kcstar = Kc0 - Kcstar := by ring
  rw [hdiff] at hlt
  exact lt_irrefl _ hlt

end ComputeTransitionStability

#print axioms ComputeTransitionStability.transition_unique
#print axioms ComputeTransitionStability.transition_well_defined
#print axioms ComputeTransitionStability.dynamic_consistency
#print axioms ComputeTransitionStability.goods_log_gap
#print axioms ComputeTransitionStability.convergence
#print axioms ComputeTransitionStability.stability_region
#print axioms ComputeTransitionStability.stationary_path_included
#print axioms ComputeTransitionStability.clearing_not_stability
