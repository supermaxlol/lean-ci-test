/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CorrelatedComputeShockLaw
import CorrelatedPool
import CorrelatedFailure
import StochasticComputeDispatch
import ComputeReserveOptimization

/-!
# Common-mode compute failures (Stage 1202)

Diversification arguments in this programme have so far been made one
instrument at a time: dispatch redundancy across operators (Stage 1191),
pooling across members (the `CorrelatedPool` variance arithmetic), reserves
against a loss law (Stage 1199). Each argument quietly assumes the failures
being diversified are not the same failure. This stage makes the shared
component explicit. A common impairment factor `g s` — one hardware flaw, one
attester bug, one upstream provider, one correlated demand-technology state
in the sense of Stage 1189 — scales every operator's capacity by the same
`(1 - g s)`, so aggregate capacity is headline capacity times `(1 - g s)` and
no rearrangement of operators, pool shares or dispatch priorities touches
that factor. Correlation `ρ`, the joint law and the common factor itself are
supplied assumptions about the world, listed as such; nothing here derives
correlation from primitives (that is attestation territory, Stage 1221).

**Supplied:** operator capacities `cap`, the common factor `g`, demand `M`,
the law `μ`, correlation `ρ` and variance `σ2` where stated, pool payout and
premium-income forms where stated. **Derived:** aggregate capacity and
shortfall monotonicity in the common component, the redundancy floor, joint
pool/dispatch failure, the aggregate pricing discount, attester-error
covariance sign, and the reserve understatement from an independence
assumption.

* `common_mode_shortfall`: aggregate capacity under common impairment is
  `(∑ j, cap j) * (1 - g s)` exactly, so shortfall mass (Stage 1191
  `shortfallMass`) is monotone in the common component pointwise; and at
  equal marginals, shifting law mass onto the adverse diagonal weakly raises
  expected shortfall (Stage 1189 `adverse_correlation`, all parameters by
  name). Mean capacity is not the statistic that matters; where the
  impairment sits relative to demand is.
* `redundancy_bounded_by_correlation`: per-member loss variance share is
  `ρ * σ2 + (1 - ρ) * σ2 / n` (`CorrelatedPool.share_eq` rearranged), never
  below the common floor `ρ * σ2` (`CorrelatedPool.floor`), with the whole
  gain from adding operators bounded by `(1 - ρ) * σ2` — the gain vanishes
  as `ρ → 1`, it does not merely shrink. State-contingent dispatch still
  weakly beats any fixed dispatch in mean cost (Stage 1191
  `flexibility_value`); no result in the base links that dispatch gap to
  `ρ`, so the two legs are stated side by side, not fused.
* `pool_and_dispatch_fail_together`: with constant demand, the state of
  maximal common impairment is simultaneously the state of maximal dispatch
  shortfall, maximal pool payout (payout supplied as the shortfall itself)
  and minimal premium income (supplied as a constant minus the shortfall);
  that state carries positive shortfall mass when it has positive law mass,
  payout covaries non-negatively with shortfall, and premium income covaries
  with shortfall at exactly minus the shortfall variance. Diversifying
  across instruments that share the common factor is illusory, with the
  covariance signed. Stage 1198's voluntary pool is not yet in `formal/`, so
  the payout and premium forms are supplied here rather than cited.
* `failure_pricing`: claims on operator revenue under common-mode failure
  price with the aggregate discount (`CorrelatedFailure.aggregate_discount`):
  together they sell strictly below total expected payoff, prices sum to
  `W - m` (`sum_price`), and each price is expected payoff plus `W` times
  covariance with inverse consumption (`price_cov`). The discount is the
  common component being priced, not the idiosyncratic one.
* `attester_common_mode` (bridge to Wave 8): if recognition error is
  proportional to the common factor, `a * g s`, and shortfall is positive in
  every state (so shortfall is affine in `g`), then recognition error and
  shortfall covary at exactly `a * (∑ j, cap j) * cov μ g g ≥ 0`: receipts
  are wrong in the same states where capacity is impaired. The full ESC
  treatment is Stage 1221 and is not claimed here.
* `more_operators_not_more_safety` (NEGATIVE): at `ρ = 1` the variance
  share is `σ2` for every operator count (`CorrelatedPool.perfect`), headline
  capacity overstates state capacity by exactly `(∑ j, cap j) * g s`, and
  aggregate capacity variance under a common state-contingent capacity `X`
  is `(card J) ^ 2` times the single-operator variance — the variance leg of
  Stage 1189 `common_shock_no_diversification`, proved directly here since
  that theorem bundles pricing hypotheses this stage does not need. More
  operators sharing one failure mode is more copies of the same risk.
* `independence_assumption_understates_reserve` (NEGATIVE): reserve cost
  under the adversely correlated law is at least reserve cost under the
  independent law at the same marginals, at every reserve level (Stage 1199
  `correlation_raises_cost_not_reserve`); and the gap is strict in the Stage
  1189 example, where expected shortfall doubles from `1 / 4` to `1 / 2` and
  solvent mass falls from `3 / 4` to `1 / 2` at identical marginals and
  means. A reserve sized under independence is sized for a world that does
  not contain the common mode.
* `degenerate_recovers`: zero common factor recovers headline capacity
  exactly, covariance against a constant is zero (Stage 1189
  `degenerate_recovers`), and `ρ = 0` recovers the independent pooling share
  `σ2 / n` (`CorrelatedPool.independent`). The deterministic and independent
  stages are contained, not approximated.

**Built on.** Stage 1189 `CorrelatedComputeShockLaw` (`cov`,
`adverse_correlation`, `correlation_not_hedge_by_default`,
`degenerate_recovers`), `CorrelatedPool` (`share_eq`, `floor`, `perfect`,
`independent`), `CorrelatedFailure` (`D`, `phi`, `price`, `sum_price`,
`price_cov`, `aggregate_discount`), Stage 1191 `StochasticComputeDispatch`
(`dispatchS`, `capTot`, `meanS`, `shortfallMass`, `flexibility_value`),
Stage 1199 `ComputeReserveOptimization` (`reserveCost`,
`correlation_raises_cost_not_reserve`). Stage 1198's pool and Stage 1201's
incidence accounting are not in `formal/` at drafting time and are not
cited; pool payout/premium forms are supplied explicitly instead.

**Status: PARTIAL.** Characterisations given a supplied common factor, joint
law and correlation. Deriving correlation from attestation or hardware
primitives, endogenous operator entry in response to common-mode pricing,
and the joint optimisation of redundancy with reserve and pool design are
named open (Stages 1204–1206 take up the system-level forms).

**Not claimed.** Any estimate of `ρ` or `g` for a real fleet; that
proportional impairment is the only common-mode form (it is the supplied
form whose aggregate is exact); that redundancy is worthless — the bound
says its value is capped by `(1 - ρ) * σ2`, which is large when `ρ` is
small.
-/

namespace CommonModeComputeFailures

open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq J]

/-- Operator `j`'s capacity in state `s` under common impairment `g s`:
every operator is scaled by the same factor `1 - g s`. -/
def capCommon (cap : J → ℝ) (g : S → ℝ) (j : J) (s : S) : ℝ :=
  cap j * (1 - g s)

/-- Aggregate capacity under common impairment. -/
def aggCommon (cap : J → ℝ) (g : S → ℝ) (s : S) : ℝ :=
  ∑ j, capCommon cap g j s

/-- Statewise unserved demand under common impairment, in the Stage 1191
`shortfallMass` integrand form. -/
def shortCommon (cap : J → ℝ) (g M : S → ℝ) (s : S) : ℝ :=
  max (M s - aggCommon cap g s) 0

/-- Variance is non-negative: `cov μ f f ≥ 0` under a law `μ` (Stage 1189
`cov`). -/
private theorem cov_self_nonneg {μ f : S → ℝ} (hμ : MarkovStationary.Law μ) :
    0 ≤ CorrelatedComputeShockLaw.cov μ f f := by
  set E : ℝ := ∑ s, μ s * f s with hE
  have hexp : (∑ s, μ s * (f s - E) ^ 2)
      = (∑ s, μ s * f s * f s) - E ^ 2 := by
    have hterm : ∀ s : S, μ s * (f s - E) ^ 2
        = μ s * f s * f s - (2 * E) * (μ s * f s) + E ^ 2 * μ s :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => hterm s, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, hμ.2, ← hE]
    ring
  have hnonneg : 0 ≤ ∑ s, μ s * (f s - E) ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (sq_nonneg _)
  unfold CorrelatedComputeShockLaw.cov
  rw [← hE]
  linarith

/-- Covariance of two affine functions of one factor: only the product of
slopes times the factor variance survives. -/
private theorem cov_affine {μ f : S → ℝ} (hμ : MarkovStationary.Law μ)
    (a b c d : ℝ) :
    CorrelatedComputeShockLaw.cov μ (fun s => a * f s + b)
        (fun s => c * f s + d)
      = a * c * CorrelatedComputeShockLaw.cov μ f f := by
  have h1 : (∑ s, μ s * (a * f s + b) * (c * f s + d))
      = a * c * (∑ s, μ s * f s * f s) + (a * d + b * c) * (∑ s, μ s * f s)
        + b * d := by
    have hterm : ∀ s : S, μ s * (a * f s + b) * (c * f s + d)
        = (a * c) * (μ s * f s * f s) + (a * d + b * c) * (μ s * f s)
          + (b * d) * μ s :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => hterm s, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hμ.2, mul_one]
  have h2 : (∑ s, μ s * (a * f s + b)) = a * (∑ s, μ s * f s) + b := by
    have hterm : ∀ s : S, μ s * (a * f s + b) = a * (μ s * f s) + b * μ s :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => hterm s, sum_add_distrib, ← mul_sum,
      ← mul_sum, hμ.2, mul_one]
  have h3 : (∑ s, μ s * (c * f s + d)) = c * (∑ s, μ s * f s) + d := by
    have hterm : ∀ s : S, μ s * (c * f s + d) = c * (μ s * f s) + d * μ s :=
      fun s => by ring
    rw [sum_congr rfl fun s _ => hterm s, sum_add_distrib, ← mul_sum,
      ← mul_sum, hμ.2, mul_one]
  unfold CorrelatedComputeShockLaw.cov
  rw [h1, h2, h3]
  ring

omit [DecidableEq J] in
/-- **Aggregate capacity is headline capacity times `1 - g s`, and shortfall
mass is monotone in the common component (statewise, in expectation).**
Pointwise larger impairment weakly raises Stage 1191 `shortfallMass`; at
equal marginals the adverse diagonal shift of Stage 1189 weakly raises
expected shortfall. -/
theorem common_mode_shortfall {cap : J → ℝ} {g g' M μ : S → ℝ}
    (hcap : ∀ j, 0 ≤ cap j) (hμ : ∀ s, 0 ≤ μ s)
    (hgg : ∀ s, g s ≤ g' s) :
    (∀ s, aggCommon cap g s = (∑ j, cap j) * (1 - g s)) ∧
    StochasticComputeDispatch.shortfallMass μ (aggCommon cap g) M
      ≤ StochasticComputeDispatch.shortfallMass μ (aggCommon cap g') M ∧
    (∀ (μS μT f gg : Fin 2 → ℝ) (κ D : ℝ),
      MarkovStationary.Law μS → MarkovStationary.Law μT → 0 ≤ κ →
      f 0 ≤ f 1 → gg 0 ≤ gg 1 →
      (∑ x : Fin 2 × Fin 2, (μS x.1 * μT x.2) * max (f x.1 + gg x.2 - D) 0)
        ≤ ∑ x : Fin 2 × Fin 2,
            (μS x.1 * μT x.2 + if x.1 = x.2 then κ else -κ)
              * max (f x.1 + gg x.2 - D) 0) := by
  have hagg : ∀ (h : S → ℝ) (s : S),
      aggCommon cap h s = (∑ j, cap j) * (1 - h s) := by
    intro h s
    unfold aggCommon capCommon
    rw [← sum_mul]
  have hK : 0 ≤ ∑ j, cap j := sum_nonneg fun j _ => hcap j
  refine ⟨fun s => hagg g s, ?_,
    fun μS μT f gg κ D hμS hμT hκ hf hgg2 =>
      (CorrelatedComputeShockLaw.adverse_correlation
        (μS := μS) (μT := μT) (f := f) (g := gg) (κ := κ) (D := D)
        hμS hμT hκ hf hgg2).2.2⟩
  unfold StochasticComputeDispatch.shortfallMass
  refine sum_le_sum fun s _ => ?_
  have hle : aggCommon cap g' s ≤ aggCommon cap g s := by
    rw [hagg g' s, hagg g s]
    exact mul_le_mul_of_nonneg_left (by linarith [hgg s]) hK
  exact mul_le_mul_of_nonneg_left
    (max_le_max (by linarith) le_rfl) (hμ s)

omit [DecidableEq J] in
/-- **Redundancy is bounded by correlation (in expectation).** The variance
share splits as common floor plus idiosyncratic term `(1 - ρ) * σ2 / n`;
the total gain from operator count is at most `(1 - ρ) * σ2`. Dispatch
flexibility (Stage 1191) is stated alongside: mean cost under
state-contingent dispatch weakly beats any fixed dispatch. -/
theorem redundancy_bounded_by_correlation {n : ℕ} (hn : 0 < n)
    {σ2 ρ : ℝ} (hσ : 0 ≤ σ2) (hρ : ρ ≤ 1) :
    ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
    CorrelatedPool.share n σ2 ρ = ρ * σ2 + (1 - ρ) * σ2 / n ∧
    CorrelatedPool.share n σ2 ρ - ρ * σ2 ≤ (1 - ρ) * σ2 ∧
    (∀ (c capx : J → S → ℝ) (M : S → ℝ) (x y : J → S → ℝ)
      (lam μ : S → ℝ),
      StochasticComputeDispatch.dispatchS c capx M x lam →
      (∀ s j, 0 ≤ x j s ∧ x j s ≤ capx j s) →
      (∀ s j, 0 ≤ y j s ∧ y j s ≤ capx j s) →
      (∀ s, ∑ j, y j s = min (M s) (∑ j, capx j s)) →
      (∀ s, 0 ≤ μ s) →
      StochasticComputeDispatch.meanS μ
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => c j s) (fun j => x j s))
        ≤ StochasticComputeDispatch.meanS μ
          (fun s => CostBasedComputeDispatch.dispatchCost
            (fun j => c j s) (fun j => y j s))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hshare : CorrelatedPool.share n σ2 ρ
      = ρ * σ2 + (1 - ρ) * σ2 / n := by
    have hR : ρ * σ2 + (1 - ρ) * σ2 / n
        = (ρ * σ2 * n + (1 - ρ) * σ2) / n := by
      rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
    rw [CorrelatedPool.share_eq hn, hR,
      div_eq_div_iff hn'.ne' hn'.ne']
    ring
  have hfactor : 0 ≤ (1 - ρ) * σ2 :=
    mul_nonneg (by linarith) hσ
  refine ⟨CorrelatedPool.floor hn hσ hρ, hshare, ?_,
    fun c capx M x y lam μ hx hxb hyb hyD hμ =>
      (StochasticComputeDispatch.flexibility_value
        (J := J) (S := S) (ι := Fin 1) (c := c) (cap := capx) (M := M)
        (x := x) (y := y) (lam := lam) (μ := μ)
        hx hxb hyb hyD hμ).1⟩
  rw [hshare]
  have hdiv : (1 - ρ) * σ2 / n ≤ (1 - ρ) * σ2 := by
    rw [div_le_iff₀ hn']
    nlinarith [mul_nonneg hfactor (sub_nonneg.mpr hn1)]
  linarith

omit [DecidableEq J] in
/-- **Pool and dispatch fail together (statewise, in expectation).** At
constant demand, maximal common impairment is maximal shortfall and maximal
pool payout, minimal premium income, with positive shortfall mass when the
state has positive law mass; payout covaries non-negatively with shortfall
and premium income at exactly minus the shortfall variance. Payout and
premium forms are supplied (Stage 1198 not yet landed). -/
theorem pool_and_dispatch_fail_together {cap : J → ℝ} {g μ : S → ℝ}
    {M0 c : ℝ} {sstar : S}
    (hcap : ∀ j, 0 ≤ cap j) (hμ : MarkovStationary.Law μ)
    (hgmax : ∀ s, g s ≤ g sstar) (hμs : 0 < μ sstar)
    (hshort : 0 < shortCommon cap g (fun _ => M0) sstar) :
    (∀ s, shortCommon cap g (fun _ => M0) s
      ≤ shortCommon cap g (fun _ => M0) sstar) ∧
    (∀ s, c - shortCommon cap g (fun _ => M0) sstar
      ≤ c - shortCommon cap g (fun _ => M0) s) ∧
    0 < StochasticComputeDispatch.shortfallMass μ (aggCommon cap g)
      (fun _ => M0) ∧
    0 ≤ CorrelatedComputeShockLaw.cov μ (shortCommon cap g (fun _ => M0))
      (shortCommon cap g (fun _ => M0)) ∧
    CorrelatedComputeShockLaw.cov μ (shortCommon cap g (fun _ => M0))
        (fun s => c - shortCommon cap g (fun _ => M0) s)
      = - CorrelatedComputeShockLaw.cov μ (shortCommon cap g (fun _ => M0))
          (shortCommon cap g (fun _ => M0)) := by
  have hK : 0 ≤ ∑ j, cap j := sum_nonneg fun j _ => hcap j
  have hagg : ∀ s : S, aggCommon cap g s = (∑ j, cap j) * (1 - g s) := by
    intro s
    unfold aggCommon capCommon
    rw [← sum_mul]
  have hmono : ∀ s, shortCommon cap g (fun _ => M0) s
      ≤ shortCommon cap g (fun _ => M0) sstar := by
    intro s
    unfold shortCommon
    have hle : aggCommon cap g sstar ≤ aggCommon cap g s := by
      rw [hagg sstar, hagg s]
      exact mul_le_mul_of_nonneg_left (by linarith [hgmax s]) hK
    exact max_le_max (by linarith) le_rfl
  have hmass : 0 < StochasticComputeDispatch.shortfallMass μ
      (aggCommon cap g) (fun _ => M0) := by
    unfold StochasticComputeDispatch.shortfallMass
    have hshort' : 0 < max (M0 - aggCommon cap g sstar) 0 := hshort
    refine lt_of_lt_of_le (mul_pos hμs hshort') ?_
    exact single_le_sum
      (f := fun s => μ s * max (M0 - aggCommon cap g s) 0)
      (fun s _ => mul_nonneg (hμ.1 s)
        (le_max_right (M0 - aggCommon cap g s) 0)) (mem_univ sstar)
  have hcov : CorrelatedComputeShockLaw.cov μ
        (shortCommon cap g (fun _ => M0))
        (fun s => c - shortCommon cap g (fun _ => M0) s)
      = - CorrelatedComputeShockLaw.cov μ (shortCommon cap g (fun _ => M0))
          (shortCommon cap g (fun _ => M0)) := by
    have h := cov_affine (μ := μ) (f := shortCommon cap g (fun _ => M0))
      hμ 1 0 (-1) c
    have e1 : (fun s => (1 : ℝ) * shortCommon cap g (fun _ => M0) s + 0)
        = shortCommon cap g (fun _ => M0) :=
      funext fun s => by simp
    have e2 : (fun s => (-1 : ℝ) * shortCommon cap g (fun _ => M0) s + c)
        = (fun s => c - shortCommon cap g (fun _ => M0) s) :=
      funext fun s => by ring
    rw [e1, e2] at h
    rw [h]
    ring
  exact ⟨hmono, fun s => by linarith [hmono s], hmass,
    cov_self_nonneg hμ, hcov⟩

omit [DecidableEq J] in
/-- **Common-mode failure is priced as aggregate risk (in expectation).**
Operator revenue claims together sell strictly below total expected payoff
(`aggregate_discount`), prices sum to `W - m` (`sum_price`), and each price
carries its covariance term (`price_cov`). -/
theorem failure_pricing {p : S → ℝ} {W m : ℝ} {X : J → S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (hW : 0 < W)
    (hX : ∀ j s, 0 ≤ X j s) (hm : 0 < m)
    {s0 s1 : S} (h0p : 0 < p s0) (h0 : CorrelatedFailure.D X s0 = 0)
    (h1p : 0 < p s1) (h1 : 0 < CorrelatedFailure.D X s1)
    (hr : CorrelatedFailure.phi p W X m = 0) :
    (∑ j, CorrelatedFailure.price p W X m j)
      < ∑ s, p s * CorrelatedFailure.D X s ∧
    (∑ j, CorrelatedFailure.price p W X m j) = W - m ∧
    ∀ j, CorrelatedFailure.price p W X m j
      = (∑ s, p s * X j s)
        + W * ((∑ s, p s * (X j s / (m + CorrelatedFailure.D X s)))
          - (∑ s, p s * X j s)
            * ∑ s, p s / (m + CorrelatedFailure.D X s)) := by
  have hc : ∀ s, 0 < m + CorrelatedFailure.D X s :=
    fun s => by
      have := CorrelatedFailure.D_nonneg (X := X) hX s
      linarith
  exact ⟨CorrelatedFailure.aggregate_discount
      (p := p) (W := W) (X := X) (m := m)
      hp hp1 hW hX hm h0p h0 h1p h1 hr,
    CorrelatedFailure.sum_price
      (p := p) (W := W) (X := X) (m := m) hp1 hW hc hr,
    fun j => CorrelatedFailure.price_cov
      (p := p) (W := W) (X := X) (m := m) hp1 hW hr j⟩

omit [DecidableEq J] in
/-- **Attester common mode (in expectation, bridge to Wave 8).** Recognition
error proportional to the common factor covaries with shortfall at exactly
`a * (∑ j, cap j) * cov μ g g ≥ 0` when shortfall is positive in every
state: receipts are wrong where capacity is impaired. Full ESC treatment
deferred to Stage 1221. -/
theorem attester_common_mode {cap : J → ℝ} {g μ : S → ℝ} {M0 a : ℝ}
    (hcap : ∀ j, 0 ≤ cap j) (hμ : MarkovStationary.Law μ) (ha : 0 ≤ a)
    (hpos : ∀ s, 0 ≤ M0 - aggCommon cap g s) :
    CorrelatedComputeShockLaw.cov μ (fun s => a * g s)
        (shortCommon cap g (fun _ => M0))
      = a * (∑ j, cap j) * CorrelatedComputeShockLaw.cov μ g g ∧
    0 ≤ CorrelatedComputeShockLaw.cov μ (fun s => a * g s)
        (shortCommon cap g (fun _ => M0)) := by
  have hK : 0 ≤ ∑ j, cap j := sum_nonneg fun j _ => hcap j
  have hshortfun : shortCommon cap g (fun _ => M0)
      = fun s => (∑ j, cap j) * g s + (M0 - ∑ j, cap j) := by
    funext s
    show max (M0 - aggCommon cap g s) 0
      = (∑ j, cap j) * g s + (M0 - ∑ j, cap j)
    rw [max_eq_left (hpos s)]
    unfold aggCommon capCommon
    rw [← sum_mul]
    ring
  have hcov : CorrelatedComputeShockLaw.cov μ (fun s => a * g s)
        (shortCommon cap g (fun _ => M0))
      = a * (∑ j, cap j) * CorrelatedComputeShockLaw.cov μ g g := by
    have h := cov_affine (μ := μ) (f := g) hμ a 0 (∑ j, cap j)
      (M0 - ∑ j, cap j)
    simp only [add_zero] at h
    rw [hshortfun]
    exact h
  exact ⟨hcov, by
    rw [hcov]
    exact mul_nonneg (mul_nonneg ha hK) (cov_self_nonneg hμ)⟩

omit [DecidableEq J] in
/-- **More operators is not more safety (NEGATIVE).** At `ρ = 1` the
variance share is invariant to operator count, headline capacity overstates
state capacity by exactly the common component, and aggregate variance
under a common capacity state scales as `(card J) ^ 2`, not `1 / card J`. -/
theorem more_operators_not_more_safety {cap : J → ℝ} {g : S → ℝ} :
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ σ2 : ℝ,
      CorrelatedPool.share n σ2 1 = CorrelatedPool.share m σ2 1) ∧
    (∀ s, (∑ j, cap j) - aggCommon cap g s = (∑ j, cap j) * g s) ∧
    (∀ (μ X : S → ℝ), MarkovStationary.Law μ →
      CorrelatedComputeShockLaw.cov μ (fun s => ∑ _j : J, X s)
          (fun s => ∑ _j : J, X s)
        = (Fintype.card J : ℝ) ^ 2
          * CorrelatedComputeShockLaw.cov μ X X) := by
  refine ⟨fun n m hn hm σ2 => by
      rw [CorrelatedPool.perfect hn σ2, CorrelatedPool.perfect hm σ2],
    fun s => by
      unfold aggCommon capCommon
      rw [← sum_mul]
      ring,
    fun μ X hμ => ?_⟩
  have hfun : (fun s => ∑ _j : J, X s)
      = fun s => (Fintype.card J : ℝ) * X s := by
    funext s
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h := cov_affine (μ := μ) (f := X) hμ (Fintype.card J : ℝ) 0
    (Fintype.card J : ℝ) 0
  simp only [add_zero] at h
  rw [hfun, h]
  ring

/-- **Independence understates the reserve (NEGATIVE).** Reserve cost under
the adversely correlated law dominates reserve cost under independence at
the same marginals at every reserve level (Stage 1199), and the Stage 1189
example makes the gap strict: expected shortfall `1 / 4` against `1 / 2`,
solvent mass `3 / 4` against `1 / 2`, at identical marginals and means. -/
theorem independence_assumption_understates_reserve :
    (∀ (μS μT f gg : Fin 2 → ℝ) (ρm κh : ℝ),
      MarkovStationary.Law μS → MarkovStationary.Law μT → 0 ≤ ρm →
      f 0 ≤ f 1 → gg 0 ≤ gg 1 → ∀ R : ℝ,
      ComputeReserveOptimization.reserveCost
          (fun x : Fin 2 × Fin 2 => μS x.1 * μT x.2)
          (fun x => f x.1 + gg x.2) κh R
        ≤ ComputeReserveOptimization.reserveCost
          (fun x : Fin 2 × Fin 2 =>
            μS x.1 * μT x.2 + if x.1 = x.2 then ρm else -ρm)
          (fun x => f x.1 + gg x.2) κh R) ∧
    (let μind : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
     let μadv : Fin 2 × Fin 2 → ℝ := fun x => if x.1 = x.2 then 1 / 2 else 0
     let h : Fin 2 × Fin 2 → ℝ :=
       fun x => max ((x.1 : ℝ) + (x.2 : ℝ) - 1) 0
     (∑ x, μind x * h x) = 1 / 4 ∧ (∑ x, μadv x * h x) = 1 / 2 ∧
     (∑ x, μind x * (if h x = 0 then 1 else 0)) = 3 / 4 ∧
     (∑ x, μadv x * (if h x = 0 then 1 else 0)) = 1 / 2) := by
  have hex := CorrelatedComputeShockLaw.correlation_not_hedge_by_default
  exact ⟨fun μS μT f gg ρm κh hμS hμT hρm hf hgg R =>
      (ComputeReserveOptimization.correlation_raises_cost_not_reserve
        (μS := μS) (μT := μT) (f := f) (g := gg) (ρ := ρm) (κ := κh)
        hμS hμT hρm hf hgg).1 R,
    ⟨hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1, hex.2.2.2.2.2.2⟩⟩

omit [DecidableEq J] in
/-- **Degenerate recovery (regression).** Zero common factor is headline
capacity, covariance against a constant vanishes, and `ρ = 0` is the
independent pooling share. -/
theorem degenerate_recovers {cap : J → ℝ} :
    (∀ s : S, aggCommon cap (fun _ => (0 : ℝ)) s = ∑ j, cap j) ∧
    (∀ (μ : S → ℝ) (c : ℝ) (f : S → ℝ), MarkovStationary.Law μ →
      CorrelatedComputeShockLaw.cov μ (fun _ => c) f = 0) ∧
    (∀ {n : ℕ}, 0 < n → ∀ σ2 : ℝ,
      CorrelatedPool.share n σ2 0 = σ2 / n) := by
  refine ⟨fun s => by
      unfold aggCommon capCommon
      simp,
    fun μ c f hμ =>
      (CorrelatedComputeShockLaw.degenerate_recovers
        (μ := μ) hμ c f).1,
    fun hn σ2 => CorrelatedPool.independent hn σ2⟩

end CommonModeComputeFailures

#print axioms CommonModeComputeFailures.common_mode_shortfall
#print axioms CommonModeComputeFailures.redundancy_bounded_by_correlation
#print axioms CommonModeComputeFailures.pool_and_dispatch_fail_together
#print axioms CommonModeComputeFailures.failure_pricing
#print axioms CommonModeComputeFailures.attester_common_mode
#print axioms CommonModeComputeFailures.more_operators_not_more_safety
#print axioms CommonModeComputeFailures.independence_assumption_understates_reserve
#print axioms CommonModeComputeFailures.degenerate_recovers
