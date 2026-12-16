/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CorrelatedPool
import PoolingLimit
import RiskWelfare
import HonestPool
import StateContingentComputeClaims
import ComputeIncomeRiskSharing
import StochasticComputeSolvency

/-!
# Voluntary compute risk pool (Stage 1198)

Stage 1197 priced state-contingent claims; this stage forms the pool that
would sell them, and forms it *voluntarily*. Operators and households
contribute premiums, the pool pays state-contingent shortfalls, and
membership is not assumed: a member participates exactly when expected
utility inside the pool is at least the uninsured outside option of
Stage 1193. Three questions are answered exactly: how much risk pooling
removes as a function of correlation `ρ` and pool size `n`, when a member
rationally joins, and where voluntary pooling breaks (adverse selection,
common-mode failure, unverifiable reports).

Quantifier discipline (wave rule): funding and floor statements are
*statewise*; participation and pooling-gain statements are *in
expectation* under a supplied law `μ`; no almost-sure claim is made.
Correlation `ρ` is supplied, never assumed away: every pooling gain is
stated as a function of `ρ` with the `ρ = 1` floor explicit.

* `pooling_gain_correlation`: per-member loss-variance share is
  `ρσ² + (1-ρ)σ²/n` (`CorrelatedPool.share_eq`); independent losses give
  `σ²/n`, perfect correlation gives `σ²` at every pool size, the share is
  antitone in `n`, never below `ρσ²`, and tends to `ρσ²`
  (`PoolingLimit.pv_tendsto`).
* `participation_iff_premium_bound`: for a full-insurance payout lifting
  income to floor `F` in every state, participation is exactly the
  premium bound `E u(y) ≤ u(F - prem)`; at the actuarially fair premium
  (the Stage 1197 state-price value of the payout at `ψ = μ`) every
  concave-utility member participates (`RiskWelfare.pooling_gain`).
* `pool_funds_floor_iff`: the pool guarantees floor `F` to all members
  default-free iff premiums plus reserve cover the aggregate shortfall
  in *every* state (Stage 1194 `floor_capacity` at pool level); if one
  positive-mass state is underfunded, insolvent mass (Stage 1192
  `insolventMass`) is positive. Expected funding does not fund a
  statewise promise.
* `idiosyncratic_vs_aggregate`: purely idiosyncratic risk pools away
  entirely; the common component cannot be shared away inside the pool
  and must be reserved against (Stage 1199) or borne.
* `honesty_boundary`: with unverifiable loss reports, honest reporting
  is optimal iff the pooling gain from hiding is at most the expected
  fine (`HonestPool.honest_optimal_iff`, `HonestPool.cap`); at zero
  audit no positive pooling rate is truthful
  (`HonestPool.no_audit_no_pool`). Voluntary pooling needs an evidence
  leg; that leg is named here, not assumed.
* `pool_size_tradeoff`: the marginal variance reduction from one more
  member is `(1-ρ)σ²/(n(n+1))`, decreasing in `n`, while a supplied
  per-member coordination cost does not decrease; a net-benefit
  maximiser over any finite range of pool sizes exists.
* `voluntary_pool_excludes_worst_risks` (NEGATIVE): two risk types at a
  pooled break-even premium — the low-risk type violates participation
  and exits, leaving the remaining pool unfunded at the old premium.
  Full-participation pooling is not generally voluntary; risk-rated
  premiums restore participation at the cost of less redistribution.
* `pool_not_reserve` (NEGATIVE): with `ρ > 0` the per-member variance
  share stays above `ρσ² > 0` at every pool size, and a pool with no
  reserve facing a common bad state carries positive insolvent mass.
  Pooling and reserving are complements, not substitutes.

**Supplied:** the loss/income process, correlation `ρ`, the premium
rule, the audit parameters, the per-member coordination cost.
**Derived:** the variance share and its limit, the participation
criterion, the floor-funding criterion, the honesty cap, the
unravelling boundary.

**Built on.** `CorrelatedPool` (`share_eq`, `independent`, `perfect`,
`floor`, `share_antitone`), `PoolingLimit` (`pv`, `pv_tendsto`,
`reserve_floor`), `RiskWelfare` (`pooling_gain`,
`idiosyncratic_pooled`, `aggregate_risk_uninsurable`), `HonestPool`
(`honest_optimal_iff`, `cap`, `no_audit_no_pool`), Stage 1197
`StateContingentComputeClaims` (`priceOf`), Stage 1194
`ComputeIncomeRiskSharing` (`floor_capacity`), Stage 1192
`StochasticComputeSolvency` (`insolventMass`,
`expected_solvent_not_pathwise`).

**Status: PARTIAL.** Participation is derived against the uninsured
outside option and the selection boundary is a two-type example, not a
general screening equilibrium; correlation and the premium rule are
supplied, not formed in equilibrium (Stage 1200); the honesty leg
imports the reporting model as given and names the evidence requirement
without building it (Wave 8).

**Not claimed.** That a voluntary pool forms in equilibrium; that
adverse selection is solved; that pooling removes common-mode risk;
any almost-sure statement; any number about a real economy.
-/

namespace VoluntaryComputeRiskPool

open Finset Filter Topology
open scoped BigOperators

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- A risk pool: member premiums, state-contingent payouts, and a reserve.
The funding constraint is statewise — payouts in any state are covered by
premiums plus reserve in that state, not merely in expectation. -/
structure Pool (S ι : Type*) [Fintype S] [Fintype ι] where
  prem : ι → ℝ
  payout : ι → S → ℝ
  reserve : ℝ
  hfund : ∀ s, ∑ i, payout i s ≤ ∑ i, prem i + reserve

/-- Voluntary participation: expected utility inside the pool (income
minus premium plus payout, state by state) is at least the uninsured
outside option. Membership is derived from this constraint, not assumed. -/
def Participates (u : ℝ → ℝ) (μ y : S → ℝ) (prem : ℝ) (pay : S → ℝ) : Prop :=
  ∑ s, μ s * u (y s) ≤ ∑ s, μ s * u (y s - prem + pay s)

/-- **Pooling gain as a function of correlation (in expectation).**
Per-member loss-variance share is `ρσ² + (1-ρ)σ²/n`: the idiosyncratic
part diversifies at rate `1/n`, the common part `ρσ²` does not diversify
at all. Independent losses (`ρ = 0`) give `σ²/n`; perfect correlation
(`ρ = 1`) gives `σ²` at every pool size; the share is antitone in `n`,
bounded below by `ρσ²`, and tends to `ρσ²`. -/
theorem pooling_gain_correlation {n : ℕ} (hn : 0 < n) (σ2 ρ : ℝ)
    (hσ : 0 ≤ σ2) (hρ : ρ ≤ 1) :
    CorrelatedPool.share n σ2 ρ = ρ * σ2 + (1 - ρ) * σ2 / n ∧
    CorrelatedPool.share n σ2 0 = σ2 / n ∧
    CorrelatedPool.share n σ2 1 = σ2 ∧
    ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
    (∀ m : ℕ, n ≤ m → CorrelatedPool.share m σ2 ρ ≤ CorrelatedPool.share n σ2 ρ) ∧
    (∀ k : ℕ, 0 < k → PoolingLimit.pv ρ σ2 k = CorrelatedPool.share k σ2 ρ) ∧
    Tendsto (PoolingLimit.pv ρ σ2) atTop (𝓝 (ρ * σ2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hform : ∀ k : ℕ, 0 < k →
      CorrelatedPool.share k σ2 ρ = ρ * σ2 + (1 - ρ) * σ2 / k := by
    intro k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [CorrelatedPool.share_eq (n := k) hk σ2 ρ]
    field_simp
    ring
  refine ⟨hform n hn,
    CorrelatedPool.independent (n := n) hn σ2,
    CorrelatedPool.perfect (n := n) hn σ2,
    CorrelatedPool.floor (n := n) hn (σ2 := σ2) (ρ := ρ) hσ hρ,
    fun m hnm => CorrelatedPool.share_antitone (n := n) (m := m) hn hnm
      (σ2 := σ2) (ρ := ρ) hσ hρ,
    fun k hk => by unfold PoolingLimit.pv; rw [hform k hk],
    PoolingLimit.pv_tendsto ρ σ2⟩

/-- **Participation is a premium bound (in expectation).** For a
full-insurance payout lifting income to floor `F` in every state,
participation is exactly `E u(y) ≤ u(F - prem)`: the premium is bounded
by the certainty-equivalent value of the floor. At the actuarially fair
premium — the Stage 1197 state-price value of the payout at `ψ = μ` —
every concave-utility member participates, by Jensen
(`RiskWelfare.pooling_gain`). Insurance at a fair price is bought
voluntarily by the risk-averse; it is not free. -/
theorem participation_iff_premium_bound (u : ℝ → ℝ) (μ y pay : S → ℝ)
    (F prem : ℝ) (hfull : ∀ s, y s + pay s = F)
    (hμnn : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1) :
    (Participates u μ y prem pay ↔ ∑ s, μ s * u (y s) ≤ u (F - prem)) ∧
    (prem = ∑ s, μ s * pay s → ConcaveOn ℝ Set.univ u →
      Participates u μ y prem pay) ∧
    (prem = ∑ s, μ s * pay s →
      prem = StateContingentComputeClaims.priceOf μ pay) := by
  have hinside : ∑ s, μ s * u (y s - prem + pay s) = u (F - prem) := by
    have hcongr : ∀ s ∈ (Finset.univ : Finset S),
        μ s * u (y s - prem + pay s) = μ s * u (F - prem) := by
      intro s _
      have : y s - prem + pay s = F - prem := by linarith [hfull s]
      rw [this]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hμ1, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold Participates
    rw [hinside]
  · intro hprem hu
    have hF : F - prem = ∑ s, μ s * y s := by
      have hcongr : ∀ s ∈ (Finset.univ : Finset S),
          μ s * y s = μ s * F - μ s * pay s := by
        intro s _
        have : y s = F - pay s := by linarith [hfull s]
        rw [this]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hμ1, one_mul, ← hprem]
    unfold Participates
    rw [hinside, hF]
    exact RiskWelfare.pooling_gain (Ω := S) u hu μ y hμnn hμ1
  · intro hprem
    show prem = ∑ s, μ s * pay s
    exact hprem

/-- **The pool funds the floor iff it covers the worst state
(statewise).** With payouts equal to member shortfalls below floor `F`,
every member is lifted to at least `F` in every state, and statewise
funding holds exactly when premiums plus reserve cover the aggregate
shortfall in every state (Stage 1194 `floor_capacity` at pool level; a
`Pool` packages precisely the funded case). If one positive-mass state
is underfunded, insolvent mass is at least that state's mass: expected
funding leaves a statewise promise unfunded with positive mass
(Stage 1192). -/
theorem pool_funds_floor_iff (prem : ι → ℝ) (payout : ι → S → ℝ)
    (reserve F : ℝ) (y : ι → S → ℝ)
    (hpay : ∀ i s, payout i s = max (F - y i s) 0)
    (μ : S → ℝ) (hμnn : ∀ s, 0 ≤ μ s) (s₀ : S) (_hμ0 : 0 < μ s₀)
    (hshort : ∑ i, prem i + reserve < ∑ i, max (F - y i s₀) 0) :
    ((∀ s, ∑ i, payout i s ≤ ∑ i, prem i + reserve) ↔
      ∀ s, ∑ i, max (F - y i s) 0 ≤ ∑ i, prem i + reserve) ∧
    (∀ i s, F ≤ y i s + payout i s) ∧
    μ s₀ ≤ StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i + reserve) - ∑ i, max (F - y i s) 0) ∧
    (∀ P : Pool S ι, (∀ i s, P.payout i s = max (F - y i s) 0) →
      ∀ s, ∑ i, max (F - y i s) 0 ≤ ∑ i, P.prem i + P.reserve) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h s
    · have := h s
      rwa [Finset.sum_congr rfl (fun i _ => hpay i s)] at this
    · have := h s
      rwa [Finset.sum_congr rfl (fun i _ => hpay i s)]
  · intro i s
    rw [hpay i s]
    rcases le_total F (y i s) with h | h
    · rw [max_eq_right (by linarith : F - y i s ≤ 0), add_zero]; exact h
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ F - y i s)]; linarith
  · show μ s₀ ≤ ∑ s, if (∑ i, prem i + reserve) - ∑ i, max (F - y i s) 0 < 0
        then μ s else 0
    have hterm : (if (∑ i, prem i + reserve) - ∑ i, max (F - y i s₀) 0 < 0
        then μ s₀ else 0) = μ s₀ := by
      rw [ite_eq_left (by linarith)]
    rw [← hterm]
    apply Finset.single_le_sum _ (Finset.mem_univ s₀)
    intro s _
    split_ifs
    · exact hμnn s
    · exact le_refl 0
  · intro P hP s
    have := P.hfund s
    rwa [Finset.sum_congr rfl (fun i _ => hP i s)] at this

omit [Fintype S] in
/-- **Idiosyncratic risk pools away; aggregate risk does not
(statewise).** If aggregate income is the same in every state, the equal
split gives every member the same consumption in every state — purely
idiosyncratic shortfalls are fully insurable inside the pool. If
aggregate income differs between two states, *every* allocation
exhausting aggregate income leaves some member's consumption different
between them: the common component is uninsurable inside the pool and
must be reserved against (Stage 1199) or borne. -/
theorem idiosyncratic_vs_aggregate (c : S → ι → ℝ) (Y : S → ℝ)
    (hY : ∀ s, ∑ i, c s i = Y s) :
    ((∀ s t, Y s = Y t) → ∀ s t : S,
      Y s / Fintype.card ι = Y t / Fintype.card ι) ∧
    (∀ s t : S, Y s ≠ Y t → ∃ i, c s i ≠ c t i) := by
  refine ⟨fun hconst s t =>
    RiskWelfare.idiosyncratic_pooled (I := ι) (S := S) (Y := Y) hconst s t,
    fun s t hst =>
    RiskWelfare.aggregate_risk_uninsurable (I := ι) (S := S) (c := c)
      (Y := Y) hY (s := s) (t := t) hst⟩

/-- **The honesty boundary (in expectation).** With unverifiable loss
reports, honest reporting is optimal iff the gain from hiding — the
pooling rate times the share of one's own contribution one does not
recover — is at most the expected fine rate. The cap on the pooling
rate is exact, and at zero audit no positive pooling rate is truthful:
the voluntary pool unravels without an evidence leg. That leg (Stage
1197 claims recognised from verified events, Wave 8) is named here, not
assumed. -/
theorem honesty_boundary {a F x τ N : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) (hN : 1 < N) (hτ : 0 < τ)
    (hg : 0 ≤ HonestPool.gain τ N) :
    ((∀ d, 0 ≤ d → 0 < x + HonestPool.gain τ N * d - F * d →
        HonestPool.U a F (HonestPool.gain τ N) x d ≤
          HonestPool.U a F (HonestPool.gain τ N) x 0) ↔
      HonestPool.gain τ N ≤ a * F) ∧
    (HonestPool.gain τ N ≤ a * F ↔ τ ≤ a * F * N / (N - 1)) ∧
    ¬ HonestPool.gain τ N ≤ 0 * F := by
  exact ⟨HonestPool.honest_optimal_iff (a := a) (F := F)
      (g := HonestPool.gain τ N) (x := x) ha0 ha1 hx hg,
    HonestPool.cap (N := N) (a := a) (F := F) (τ := τ) hN,
    HonestPool.no_audit_no_pool (N := N) (F := F) (τ := τ) hN hτ⟩

/-- **Pool size trade-off (in expectation).** The marginal variance
reduction from the `(n+1)`-th member is `(1-ρ)σ²/(n(n+1))`, strictly
decreasing in `n` when `ρ < 1` and `σ² > 0`, while a supplied per-member
coordination cost `κ` is constant at the margin. Net benefit therefore
has a maximiser over any finite range of pool sizes; no closed form is
claimed, and the maximiser need not be interior. -/
theorem pool_size_tradeoff (σ2 ρ κ : ℝ) (hσ : 0 ≤ σ2) (hρ : ρ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, 0 < n →
      CorrelatedPool.share n σ2 ρ - CorrelatedPool.share (n + 1) σ2 ρ =
        (1 - ρ) * σ2 / ((n : ℝ) * ((n : ℝ) + 1))) ∧
    (∀ n : ℕ, 0 < n →
      CorrelatedPool.share (n + 1) σ2 ρ - CorrelatedPool.share (n + 2) σ2 ρ ≤
        CorrelatedPool.share n σ2 ρ - CorrelatedPool.share (n + 1) σ2 ρ) ∧
    ∃ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
      (σ2 - CorrelatedPool.share m σ2 ρ) - κ * m ≤
        (σ2 - CorrelatedPool.share n σ2 ρ) - κ * n := by
  have hmarg : ∀ n : ℕ, 0 < n →
      CorrelatedPool.share n σ2 ρ - CorrelatedPool.share (n + 1) σ2 ρ =
        (1 - ρ) * σ2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rw [CorrelatedPool.share_eq (n := n) hn σ2 ρ,
      CorrelatedPool.share_eq (n := n + 1) (Nat.succ_pos n) σ2 ρ]
    push_cast
    field_simp
    ring
  refine ⟨hmarg, ?_, ?_⟩
  · intro n hn
    rw [hmarg (n + 1) (Nat.succ_pos n), hmarg n hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnum : 0 ≤ (1 - ρ) * σ2 := mul_nonneg (by linarith) hσ
    apply div_le_div_of_nonneg_left hnum (by positivity)
    push_cast
    nlinarith
  · exact Finset.exists_max_image (Finset.Icc 1 N)
      (fun k => (σ2 - CorrelatedPool.share k σ2 ρ) - κ * k)
      ⟨1, by simp [hN]⟩

/-- **NEGATIVE: voluntary pooling excludes the worst risks — and then
the rest (in expectation).** Two types with expected payouts `a < b` at
the pooled break-even premium `(a+b)/2`: the low-risk type violates
participation and exits; the high-risk type participates; after the
exit the remaining pool is unfunded at any premium the low-risk type
would have accepted, since funding the high type alone needs premium
`b > (a+b)/2`. Risk-rated premiums (`a` for the low type, `b` for the
high) restore participation for both, at the cost of the redistribution
the pooled premium was performing. Full-participation pooling is not
generally voluntary. -/
theorem voluntary_pool_excludes_worst_risks (μ : S → ℝ)
    (_hμnn : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1) {a b : ℝ} (hab : a < b) :
    ¬ Participates id μ (fun _ => 0) ((a + b) / 2) (fun _ => a) ∧
    Participates id μ (fun _ => 0) ((a + b) / 2) (fun _ => b) ∧
    Participates id μ (fun _ => 0) a (fun _ => a) ∧
    Participates id μ (fun _ => 0) b (fun _ => b) ∧
    ∀ prem : ℝ, prem ≤ (a + b) / 2 → prem < b := by
  have hpart : ∀ prem v : ℝ,
      Participates id μ (fun _ => 0) prem (fun _ => v) ↔ prem ≤ v := by
    intro prem v
    show (∑ s, μ s * (0 : ℝ)) ≤ ∑ s, μ s * (0 - prem + v) ↔ prem ≤ v
    have h1 : ∑ s, μ s * (0 : ℝ) = 0 := by simp
    have h2 : ∑ s, μ s * (0 - prem + v) = v - prem := by
      rw [← Finset.sum_mul, hμ1, one_mul]; ring
    rw [h1, h2]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, fun prem hprem => by linarith⟩
  · rw [hpart]; linarith
  · rw [hpart]; linarith
  · rw [hpart]
  · rw [hpart]

/-- **NEGATIVE: a pool is not a reserve (statewise + in expectation).**
With `ρ > 0` and `σ² > 0`, per-member variance share stays above
`ρσ² > 0` at every pool size, and any Chebyshev-style guarantee at
level `α` forces reserve capital `k² ≥ ρσ²/α` regardless of `n`
(`PoolingLimit.reserve_floor`). Concretely, a pool with no reserve
facing a common bad state whose aggregate shortfall exceeds premiums
carries insolvent mass at least that state's mass. Pooling diversifies
the idiosyncratic component; the common component must be reserved
against (Stage 1199) or borne. The two instruments are complements,
not substitutes. -/
theorem pool_not_reserve {n : ℕ} (hn : 0 < n) {σ2 ρ : ℝ}
    (hσ : 0 < σ2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (prem : ι → ℝ) (y : ι → S → ℝ) (F : ℝ)
    (μ : S → ℝ) (hμnn : ∀ s, 0 ≤ μ s) (s₀ : S) (_hμ0 : 0 < μ s₀)
    (hshort : ∑ i, prem i < ∑ i, max (F - y i s₀) 0) :
    0 < ρ * σ2 ∧
    ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
    (∀ α k : ℝ, 0 < α → 0 < k →
      PoolingLimit.pv ρ σ2 n / k ^ 2 ≤ α → ρ * σ2 / α ≤ k ^ 2) ∧
    μ s₀ ≤ StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i) - ∑ i, max (F - y i s) 0) := by
  refine ⟨mul_pos hρ0 hσ,
    CorrelatedPool.floor (n := n) hn (σ2 := σ2) (ρ := ρ) hσ.le hρ1,
    fun α k hα hk hguar =>
      PoolingLimit.reserve_floor ρ σ2 α k hρ1 hσ.le hα hk n hguar, ?_⟩
  show μ s₀ ≤ ∑ s, if (∑ i, prem i) - ∑ i, max (F - y i s) 0 < 0
      then μ s else 0
  have hterm : (if (∑ i, prem i) - ∑ i, max (F - y i s₀) 0 < 0
      then μ s₀ else 0) = μ s₀ := by
    rw [ite_eq_left (by linarith)]
  rw [← hterm]
  apply Finset.single_le_sum _ (Finset.mem_univ s₀)
  intro s _
  split_ifs
  · exact hμnn s
  · exact le_refl 0

end VoluntaryComputeRiskPool

#print axioms VoluntaryComputeRiskPool.Pool
#print axioms VoluntaryComputeRiskPool.Participates
#print axioms VoluntaryComputeRiskPool.pooling_gain_correlation
#print axioms VoluntaryComputeRiskPool.participation_iff_premium_bound
#print axioms VoluntaryComputeRiskPool.pool_funds_floor_iff
#print axioms VoluntaryComputeRiskPool.idiosyncratic_vs_aggregate
#print axioms VoluntaryComputeRiskPool.honesty_boundary
#print axioms VoluntaryComputeRiskPool.pool_size_tradeoff
#print axioms VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
#print axioms VoluntaryComputeRiskPool.pool_not_reserve
