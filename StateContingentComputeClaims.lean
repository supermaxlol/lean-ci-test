/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IncompleteStatePrices
import IncompleteNegishi
import ComputeIncomeRiskSharing
import CorrelatedComputeShockLaw
import RiskSharingContracts
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# State-contingent compute claims (Stage 1197)

Stage 1194 characterised the transfers that would share compute-economy
income risk; this stage prices the instruments. Claims pay in specified
shock states — wage-floor insurance, demand-state revenue claims,
obsolescence-state replacement claims are all the same object, a payoff
vector `Claim S` — and three questions are answered exactly: what a claim
costs at an interior optimum (state prices from marginal utility), which
transfers trading can implement (the span of the traded payoffs), and
where the boundary lies (linear equity does not span wage insurance, and
with a proper span the price of untraded risk is not pinned by
no-arbitrage).

Quantifier discipline (wave rule): payoff, span and default statements
are *statewise*; price-versus-expected-payoff comparisons are *in
expectation* under a supplied law; no almost-sure claim is made. Stage
1195's stationary law has landed, but no leg here needs it: beliefs `π`
and the law `μ` enter as supplied objects, and a stationary law can
instantiate them later without restatement.

**Supplied:** the traded claim set `d` and its prices, the income/wage
process, beliefs and law, utilities. **Derived:** state prices and the
marginal-utility proportionality at claim level, the wage-insurance
premium and its positivity criterion, the span criterion, the
covariance sign of the price discount, the default-free criterion, and
the two NEGATIVE boundaries.

* `state_prices_compute` (statewise): at an interior optimum over claims
  (Stage 643 `Optimum`, payoff matrix `R s j = d j s`), positive state
  prices `ψ` exist representing every claim price,
  `q j = priceOf ψ (d j)`, every portfolio costs the state-price value
  of its payoff, and the marginal-utility value of each claim is
  proportional to its price with a positive factor `lam` (Stage 643
  `m_prop`, `mv_pos`). Pointwise `ψ s = π s * u' (c s) / lam` is the
  construction inside Stage 643's proof, not its stated conclusion, so
  proportionality is proved here at claim level, where it is exact.
* `wage_income_process` (statewise): the wage income to be insured is
  Stage 1193's wage bill, `(1 - α - γ)` of output on every history
  (`clearing_every_history`).
* `wage_insurance_priced` (statewise + price): the floor claim
  `wageClaim w F s = max (F - w s) 0` lifts wage income to exactly
  `max (w s) F`, so the floor `F` is met in every state; its premium
  `priceOf ψ (wageClaim w F)` is positive iff some positive-price state
  has `w s < F` — insurance is bought, not free. The necessity leg of
  Stage 1194 is retained: any transfer holding consumption constant
  across two states must move by minus the wage difference
  (`wage_risk_insurable_only_contingently`). The floor claim is
  one-sided, unlike Stage 1194's full transfer `F - w s`; it removes
  downside below `F`, not all wage variation.
* `span_characterisation` (statewise): a transfer is implementable by
  trading claims `d` iff it lies in `Span d`, which is
  `IncompleteNegishi.Mset d` reused, not redefined; spanned claims are
  priced by portfolio cost. Budget balance statewise (Stage 1194
  `Balanced`) is a separate condition from span membership, proved by
  counterexample in both directions: a balanced transfer outside the
  span of zero claims, and a spanned payoff that is not balanced.
  Both conditions are needed; neither implies the other.
* `complete_span_recovers_borch` (statewise + in expectation): if
  `Span d = univ` (Arrow–Debreu span), Stage 1194's Borch allocation
  satisfies its first-order condition (`borch_compute_income`), is
  implementable by trading, and is priced by portfolio cost; the log
  case recovers proportional-to-shares sharing (`log_benchmark`), the
  knife-edge, not the general optimum.
* `claim_covariance_discount` (in expectation): at state prices
  `ψ s = μ s * g s` with `E_μ[g] = 1` (`g` normalised marginal
  utility), a claim's price is its expected payoff plus
  `cov μ x g` (Stage 1189 `cov`): claims paying in high-income states,
  where `g` is low, are cheap relative to expected payoff, and claims
  paying in low-income states are dear. The full wage-insurance
  transfer covaries non-positively with the wage (Stage 1194), and in
  the two-state example with marginal utility high in the low-wage
  state the floor claim's price strictly exceeds its expected payoff:
  wage insurance is expensive exactly because it pays when marginal
  utility is high. Stage 1189's `price_cov_bridge` is this
  decomposition specialised to a single-asset CRRA price; the identity
  here is proved for a general claim directly from `cov`.
* `default_free_claims` (statewise): a claim is default-free against
  issuer income `Y` plus reserve `B` iff its payoff is covered
  statewise, `0 ≤ x s ≤ Y s + B s` (Stage 853 `IsDefaultFree`); a floor
  within worst-state resources is delivered exactly (Stage 1194
  `floor_capacity`); a safe payoff above resources in one state cannot
  be promised default-free by any claim (Stage 853
  `no_unbacked_safe_payoff_above_min`), and the reserve-backed floor
  falls strictly short there. Expected funding does not fund a
  statewise promise.
* `unspanned_wage_risk` (NEGATIVE, statewise + in expectation): with
  only linear equity claims `d j s = β j * Y s`, every spanned payoff
  takes the same value in two states with equal output, while the
  wage-floor claim does not when the wage straddles the floor there —
  so the floor claim is outside the span, and the signed residual of
  any spanned approximation is exactly the shortfall `F - w s₁ > 0`
  split between underpayment in the low-wage state and overpayment in
  the high-wage state. This is Stage 1194's
  `linear_equity_not_insurance` restated as a span failure; the
  obstruction is algebraic (equal output, different wage), stated
  without correlation language. Equity payouts covary with output at
  rate `β'` and amplify the consumption gap when wages and output rise
  together.
* `state_prices_not_unique_incomplete` (NEGATIVE): state prices are
  determined only on the span — adding any `η` pricing every traded
  claim at zero leaves all claim prices unchanged. Exhibited: two
  states, one safe claim, span proper, two strictly positive state
  price vectors both pricing the safe claim at `1` and pricing the
  untraded low-state claim at `1 / 2` versus `1 / 4`. No-arbitrage
  does not pin the price of untraded risk; equilibrium formation of
  claim prices is Stage 1200.

**Built on.** Stage 643 (`Optimum`, `state_prices`, `m_prop`, `mv_pos`;
payoff convention `R s j`, bridged to claims by `R s j = d j s`),
`IncompleteNegishi` (`Mset`, `mem_Mset`, `pay`, `qp`, `cost_qp`; payoff
convention `θ j * d j s`), Stage 1194 (`Income`, `Transfer`, `Balanced`,
`wage_risk_insurable_only_contingently`, `floor_capacity`,
`borch_compute_income`, `log_benchmark`, `linear_equity_not_insurance`),
Stage 1189 (`cov`), Stage 853 (`IsDefaultFree`,
`no_unbacked_safe_payoff_above_min`, `reserve_backed_floor_zero_default`
via Stage 1194), Stage 1193 (`StochGE`, `clearing_every_history`).

**Status: PARTIAL.** Prices at a given interior optimum and a given
claim set: which claims trade, and equilibrium formation of their
prices, are Stages 1198 and 1200. Beliefs and the law are supplied;
the stationary law of Stage 1195 is not joined here. The Borch leg
assumes the optimal contract, as in Stage 1194.

**Not claimed.** That dividends or linear equity insure wages (the
opposite is proved); that state prices are unique under incomplete
markets (the opposite is proved); that aggregate risk can be priced or
diversified away inside the economy; any almost-sure statement; any
number about a real economy.
-/

namespace StateContingentComputeClaims

open Finset
open scoped BigOperators

variable {S J ι : Type*} [Fintype S] [Fintype J] [Fintype ι]

/-- A state-contingent claim: payoff by shock state. Wage-floor
insurance, demand-state revenue claims and obsolescence-state
replacement claims are all this object with different payoff rules. -/
def Claim (S : Type*) := S → ℝ

/-- Price of a claim at state prices `ψ`: the state-price value of its
payoff vector. -/
def priceOf (ψ : S → ℝ) (x : Claim S) : ℝ := ∑ s, ψ s * x s

/-- The span of traded claim payoffs: payoffs implementable by trading.
Reuses `IncompleteNegishi.Mset`; not redefined. -/
def Span (d : J → Claim S) : Set (Claim S) :=
  IncompleteNegishi.Mset d

/-- The wage-floor claim: pays the shortfall of the wage below floor
`F`, state by state. One-sided insurance. -/
def wageClaim (w : S → ℝ) (F : ℝ) : Claim S := fun s => max (F - w s) 0

/-- **State prices at an interior optimum over claims (statewise).**
Positive state prices represent every claim price, every portfolio
costs the state-price value of its payoff, and the marginal-utility
value of each claim is proportional to its price with positive factor
`lam` (Stage 643 `state_prices`, `m_prop`, `mv_pos`, with payoff matrix
`R s j = d j s`). -/
theorem state_prices_compute [DecidableEq J] [Nonempty S]
    (d : J → Claim S) (q : J → ℝ) (π : S → ℝ) (u u' : ℝ → ℝ)
    (w : ℝ) (Adm : Set (J → ℝ)) (v : J → ℝ)
    (hu : ∀ c, 0 < c → HasDerivAt u (u' c) c)
    (hu' : ∀ c, 0 < c → 0 < u' c) (hπ : ∀ s, 0 < π s) (hw : 0 < w)
    (ho : IncompleteStatePrices.Optimum π u (fun s j => d j s) q w Adm v) :
    ∃ ψ : S → ℝ, (∀ s, 0 < ψ s) ∧ (∀ j, q j = priceOf ψ (d j)) ∧
      (∀ θ : J → ℝ, ∑ j, q j * θ j
        = priceOf ψ (fun s => IncompleteNegishi.pay d θ s)) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ j,
        IncompleteStatePrices.m π u' (fun s j => d j s) v j = lam * q j := by
  obtain ⟨ψ, hψ, hprice⟩ := IncompleteStatePrices.state_prices (Sx := S) (J := J)
    (π := π) (u := u) (u' := u') (R := fun s j => d j s) (q := q) (w := w)
    (Adm := Adm) (v := v) hu hu' hπ hw ho
  have hq : q = IncompleteNegishi.qp ψ d :=
    funext fun j => hprice j
  have hcost : ∀ θ : J → ℝ, ∑ j, q j * θ j
      = priceOf ψ (fun s => IncompleteNegishi.pay d θ s) := by
    intro θ
    have h := IncompleteNegishi.cost_qp (S := S) (J := J) ψ d θ
    rw [← hq] at h
    exact h
  have hq0 : ∃ j₀, q j₀ ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hb := ho.budget
    simp [hc] at hb
    linarith [hb, hw]
  obtain ⟨j₀, hj₀⟩ := hq0
  set lam := IncompleteStatePrices.m π u' (fun s j => d j s) v j₀ / q j₀ with hlam
  have hmv := IncompleteStatePrices.mv_pos (Sx := S) (J := J) (π := π) (u := u)
    (u' := u') (R := fun s j => d j s) (q := q) (w := w) (Adm := Adm) (v := v)
    hu' hπ ho
  have hmq : ∑ j, IncompleteStatePrices.m π u' (fun s j => d j s) v j * v j
      = lam * w := by
    rw [← ho.budget, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := IncompleteStatePrices.m_prop (Sx := S) (J := J) (π := π) (u := u)
      (u' := u') (R := fun s j => d j s) (q := q) (w := w) (Adm := Adm) (v := v)
      hu ho hj₀ j
    rw [← hlam] at hj
    rw [hj]; ring
  have hl : 0 < lam := by
    rw [hmq] at hmv
    exact pos_of_mul_pos_left hmv hw.le
  refine ⟨ψ, hψ, fun j => hprice j, hcost, lam, hl, fun j => ?_⟩
  have hj := IncompleteStatePrices.m_prop (Sx := S) (J := J) (π := π) (u := u)
    (u' := u') (R := fun s j => d j s) (q := q) (w := w) (Adm := Adm) (v := v)
    hu ho hj₀ j
  rw [← hlam] at hj
  exact hj

/-- **The wage income process (statewise).** The wage bill to be insured
is Stage 1193's: share `1 - α - γ` of output at every date of every
history (`clearing_every_history`). -/
theorem wage_income_process
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) (h : ℕ → S) (t : ℕ) :
    ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
        (E.K h t) (E.L h t) (E.C h t) * E.L h t
      = (1 - E.α - E.γ)
        * StochasticWorkerOwnerGEPartialDepreciation.outPath E h t :=
  ((StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
    (S := S) (ι := ι) E (θ := θ) (p := p) hθ0 hθ1 hp hK hL hC).1 h t).2.1

/-- **Wage insurance, priced (statewise + price).** The floor claim
lifts wage income to exactly `max (w s) F`; its premium is positive iff
some positive-price state has wage below the floor. Contingency is
necessary: any transfer holding consumption constant across two states
moves by minus the wage difference (Stage 1194). -/
theorem wage_insurance_priced (ψ w : S → ℝ) (hψ : ∀ s, 0 ≤ ψ s) (F : ℝ)
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ) :
    (∀ s, w s + wageClaim w F s = max (w s) F) ∧
    (∀ s, F ≤ w s + wageClaim w F s) ∧
    (0 < priceOf ψ (wageClaim w F) ↔ ∃ s, 0 < ψ s ∧ w s < F) ∧
    priceOf ψ (wageClaim w F) = ∑ s, ψ s * max (F - w s) 0 ∧
    (∀ τ : S → ℝ, ∀ s₁ s₂ : S, w s₁ + τ s₁ = w s₂ + τ s₂ →
      τ s₁ - τ s₂ = w s₂ - w s₁) := by
  have hfloor : ∀ s, w s + wageClaim w F s = max (w s) F := by
    intro s
    show w s + max (F - w s) 0 = max (w s) F
    rcases le_total F (w s) with h | h
    · rw [max_eq_right (by linarith : F - w s ≤ 0), max_eq_left h, add_zero]
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ F - w s), max_eq_right h]
      ring
  have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ ψ s * max (F - w s) 0 :=
    fun s _ => mul_nonneg (hψ s) (le_max_right _ _)
  have hprice : priceOf ψ (wageClaim w F)
      = ∑ s, ψ s * max (F - w s) 0 := rfl
  have hpos : 0 < priceOf ψ (wageClaim w F)
      ↔ ∃ s, 0 < ψ s ∧ w s < F := by
    rw [hprice, Finset.sum_pos_iff_of_nonneg hnn]
    constructor
    · rintro ⟨s, -, hs⟩
      have hmax : 0 ≤ max (F - w s) 0 := le_max_right _ _
      refine ⟨s, pos_of_mul_pos_left hs hmax, ?_⟩
      have h2 : 0 < max (F - w s) 0 := pos_of_mul_pos_right hs (hψ s)
      rcases lt_max_iff.1 h2 with h | h
      · linarith
      · exact absurd h (lt_irrefl 0)
    · rintro ⟨s, hψs, hws⟩
      exact ⟨s, Finset.mem_univ s,
        mul_pos hψs (lt_max_iff.2 (Or.inl (by linarith)))⟩
  have hnec := (ComputeIncomeRiskSharing.wage_risk_insurable_only_contingently
    (S := S) μ w hμ F).2.2.2.1
  exact ⟨hfloor, fun s => by rw [hfloor s]; exact le_max_right _ _,
    hpos, hprice, hnec⟩

/-- **Span characterisation (statewise).** A transfer is implementable
by trading claims `d` iff it is in `Span d` (`IncompleteNegishi.Mset`
reused); spanned claims are priced by portfolio cost. Statewise budget
balance (Stage 1194 `Balanced`) is separate from span membership, by
counterexample in both directions. -/
theorem span_characterisation (d : J → Claim S) (τ : Claim S) :
    (τ ∈ Span d ↔ ∃ θ : J → ℝ, ∀ s, τ s = IncompleteNegishi.pay d θ s) ∧
    (∀ θ : J → ℝ, (fun s => IncompleteNegishi.pay d θ s) ∈ Span d) ∧
    (∀ (ψ : S → ℝ) (θ : J → ℝ),
      priceOf ψ (fun s => IncompleteNegishi.pay d θ s)
        = ∑ j, priceOf ψ (d j) * θ j) ∧
    (ComputeIncomeRiskSharing.Balanced
        (fun i _ => if i = (0 : Fin 2) then (1 : ℝ) else -1 :
          ComputeIncomeRiskSharing.Transfer (Fin 1) (Fin 2)) ∧
      (fun _ => (1 : ℝ) : Claim (Fin 1)) ∉
        Span (fun _ _ => (0 : ℝ) : Fin 1 → Claim (Fin 1))) ∧
    ((fun _ => (1 : ℝ) : Claim (Fin 1)) ∈
        Span (fun _ _ => (1 : ℝ) : Fin 1 → Claim (Fin 1)) ∧
      ¬ ComputeIncomeRiskSharing.Balanced
        (fun _ _ => (1 : ℝ) :
          ComputeIncomeRiskSharing.Transfer (Fin 1) (Fin 1))) := by
  refine ⟨⟨fun h => ?_, fun ⟨θ, hθ⟩ => ?_⟩, fun θ => ?_, fun ψ θ => ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold Span IncompleteNegishi.Mset at h
    obtain ⟨θ, hθ⟩ := h
    exact ⟨θ, fun s => (congrFun hθ s).symm⟩
  · have heq : τ = fun s => IncompleteNegishi.pay d θ s := funext hθ
    rw [heq]
    exact IncompleteNegishi.mem_Mset (S := S) (J := J) d θ
  · exact IncompleteNegishi.mem_Mset (S := S) (J := J) d θ
  · exact (IncompleteNegishi.cost_qp (S := S) (J := J) ψ d θ).symm
  · show ∀ s, ∑ i, (if i = (0 : Fin 2) then (1 : ℝ) else -1) = 0
    intro _s
    simp [Fin.sum_univ_two, show ¬ ((1 : Fin 2) = 0) from by decide]
  · intro h
    unfold Span IncompleteNegishi.Mset at h
    obtain ⟨θ, hθ⟩ := h
    have h0 := congrFun hθ 0
    simp [IncompleteNegishi.pay] at h0
  · have hmem := IncompleteNegishi.mem_Mset (S := Fin 1) (J := Fin 1)
      (fun _ _ => (1 : ℝ)) (fun _ => 1)
    have heq : (fun _ => (1 : ℝ) : Claim (Fin 1))
        = fun s => IncompleteNegishi.pay
            (fun _ _ => (1 : ℝ) : Fin 1 → Claim (Fin 1)) (fun _ => 1) s := by
      funext s
      simp [IncompleteNegishi.pay, Fin.sum_univ_one]
    rw [heq]
    exact hmem
  · intro h
    have h0 := h 0
    simp [Fin.sum_univ_one] at h0

/-- **Complete span recovers Borch (statewise + in expectation).** With
Arrow–Debreu span, Stage 1194's Borch allocation satisfies its
first-order condition, is implementable by trading and priced by
portfolio cost; log households recover proportional sharing. -/
theorem complete_span_recovers_borch [DecidableEq S] (d : J → Claim S)
    (hspan : Span d = Set.univ) (ψ : S → ℝ)
    (π Y φ : S → ℝ) (uI mI uO mO : ℝ → ℝ) (wI wO lw : ℝ)
    (hopt : ∀ φ' : S → ℝ, RiskSharingContracts.IsDefaultFree Finset.univ Y φ' →
      RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ' r)
          + lw * RiskSharingContracts.EU Finset.univ π uO
              (fun r => wO + Y r - φ' r)
        ≤ RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ r)
          + lw * RiskSharingContracts.EU Finset.univ π uO
              (fun r => wO + Y r - φ r))
    (hφ : RiskSharingContracts.IsDefaultFree Finset.univ Y φ)
    {s : S} (hπs : 0 < π s) (hlo : 0 < φ s) (hhi : φ s < Y s)
    (huI : HasDerivAt uI (mI (wI + φ s)) (wI + φ s))
    (huO : HasDerivAt uO (mO (wO + Y s - φ s)) (wO + Y s - φ s))
    {θs : ι → ℝ} {πl Yl : S → ℝ} {c : S → ι → ℝ}
    (hθ0 : ∀ i, 0 < θs i) (hθ : ∑ i, θs i = 1) (hπl : ∀ s, 0 ≤ πl s)
    (hY0 : ∀ s, 0 < Yl s) (hc : ∀ s i, 0 < c s i)
    (hY : ∀ s, ∑ i, c s i = Yl s)
    {σ θt e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθt0 : 0 < θt)
    (hθt1 : θt < 1) (he : 0 < e) :
    mI (wI + φ s) = lw * mO (wO + Y s - φ s) ∧
    φ ∈ Span d ∧
    (∃ θ : J → ℝ, (∀ s, φ s = IncompleteNegishi.pay d θ s) ∧
      priceOf ψ φ = ∑ j, priceOf ψ (d j) * θ j) ∧
    (∑ s, πl s * ∑ i, θs i * Real.log (c s i)
      ≤ ∑ s, πl s * ∑ i, θs i * Real.log (θs i * Yl s)) := by
  have hmem : φ ∈ Span d := by
    rw [hspan]
    exact Set.mem_univ φ
  obtain ⟨θ, hθpay⟩ := (span_characterisation d φ).1.1 hmem
  refine ⟨ComputeIncomeRiskSharing.borch_compute_income (S := S) π Y φ
      uI mI uO mO wI wO lw hopt hφ (s := s) hπs hlo hhi huI huO,
    hmem, ⟨θ, hθpay, ?_⟩,
    (ComputeIncomeRiskSharing.log_benchmark (S := S) (ι := ι) (θ := θs)
      (π := πl) (Y := Yl) (c := c) hθ0 hθ hπl hY0 hc hY (σ := σ)
      (θt := θt) (e := e) hσ hσ1 hθt0 hθt1 he).1⟩
  have heq : φ = fun s => IncompleteNegishi.pay d θ s := funext hθpay
  rw [heq]
  exact (span_characterisation d φ).2.2.1 ψ θ

/-- **Covariance discount (in expectation).** At state prices
`ψ s = μ s * g s` with `E_μ[g] = 1`, price is expected payoff plus
`cov μ x g` (Stage 1189): claims paying in high-income states are
cheap, claims paying in low-income states dear. The wage-insurance
transfer covaries non-positively with the wage (Stage 1194), and in
the two-state example its price strictly exceeds expected payoff. -/
theorem claim_covariance_discount (μ g : S → ℝ)
    (hμ : MarkovStationary.Law μ) (hg : ∑ s, μ s * g s = 1) (x : Claim S) :
    priceOf (fun s => μ s * g s) x
        = (∑ s, μ s * x s) + CorrelatedComputeShockLaw.cov μ x g ∧
    (CorrelatedComputeShockLaw.cov μ x g ≤ 0 →
      priceOf (fun s => μ s * g s) x ≤ ∑ s, μ s * x s) ∧
    (0 ≤ CorrelatedComputeShockLaw.cov μ x g →
      ∑ s, μ s * x s ≤ priceOf (fun s => μ s * g s) x) ∧
    (∀ w : S → ℝ, ∀ F : ℝ,
      CorrelatedComputeShockLaw.cov μ w (fun s => F - w s) ≤ 0) ∧
    (∀ (w : Fin 2 → ℝ) (g₂ : Fin 2 → ℝ) (F : ℝ),
      w 0 < F → F ≤ w 1 → g₂ 1 < g₂ 0 → (g₂ 0 + g₂ 1) / 2 = 1 →
      (∑ s, (1 / 2 : ℝ) * wageClaim w F s)
        < priceOf (fun s => (1 / 2 : ℝ) * g₂ s) (wageClaim w F)) := by
  have hid : priceOf (fun s => μ s * g s) x
      = (∑ s, μ s * x s) + CorrelatedComputeShockLaw.cov μ x g := by
    show (∑ s, μ s * g s * x s)
      = (∑ s, μ s * x s) + CorrelatedComputeShockLaw.cov μ x g
    unfold CorrelatedComputeShockLaw.cov
    rw [hg]
    have hterm : ∀ s ∈ (Finset.univ : Finset S),
        μ s * g s * x s = μ s * x s * g s := fun s _ => by ring
    rw [Finset.sum_congr rfl hterm]
    ring
  refine ⟨hid, fun hle => by rw [hid]; linarith [hle],
    fun hge => by rw [hid]; linarith [hge],
    fun w F => (ComputeIncomeRiskSharing.wage_risk_insurable_only_contingently
      (S := S) μ w hμ F).2.2.1, ?_⟩
  intro w g₂ F hw0 hw1 hg₂ hgmean
  have hc0 : wageClaim w F 0 = F - w 0 := max_eq_left (by linarith [hw0])
  have hc1 : wageClaim w F 1 = 0 := max_eq_right (by linarith [hw1])
  have hg0 : 1 < g₂ 0 := by linarith [hg₂, hgmean]
  show (∑ s, (1 / 2 : ℝ) * wageClaim w F s)
    < ∑ s, ((1 / 2 : ℝ) * g₂ s) * wageClaim w F s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hc0, hc1]
  nlinarith [hg0, mul_pos (show (0 : ℝ) < g₂ 0 - 1 by linarith [hg0])
    (sub_pos.2 hw0)]

/-- **Default-free claims (statewise).** Default-free against income
plus reserve iff covered statewise (Stage 853 `IsDefaultFree`); a floor
within worst-state resources is delivered exactly (Stage 1194
`floor_capacity`); a safe payoff above resources in one state is
unbacked (Stage 853 `no_unbacked_safe_payoff_above_min`). -/
theorem default_free_claims (Y B : S → ℝ) (hY : ∀ s, 0 ≤ Y s)
    (hB : ∀ s, 0 ≤ B s) (x : Claim S) (F : ℝ) (hF0 : 0 ≤ F) :
    (RiskSharingContracts.IsDefaultFree Finset.univ (fun s => Y s + B s) x ↔
      ∀ s, 0 ≤ x s ∧ x s ≤ Y s + B s) ∧
    ((∀ s, F ≤ Y s + B s) → (∀ s, min F (Y s + B s) = F) ∧
      RiskSharingContracts.IsDefaultFree Finset.univ (fun s => Y s + B s)
        (fun s => min F (Y s + B s))) ∧
    (∀ s₀ : S, Y s₀ + B s₀ < F →
      ¬ ∀ φ : Claim S,
        RiskSharingContracts.IsDefaultFree Finset.univ (fun s => Y s + B s) φ →
        ∀ s, F ≤ φ s) ∧
    (∀ s₀ : S, Y s₀ + B s₀ < F →
      min F (Y s₀ + B s₀) = Y s₀ + B s₀
        ∧ 0 < F - min F (Y s₀ + B s₀)) := by
  have hfloor := ComputeIncomeRiskSharing.floor_capacity (S := S) Y B hY hB
    (F := F) hF0
  refine ⟨⟨fun h s => h s (Finset.mem_univ s), fun h s _ => h s⟩,
    fun hcov => ⟨(hfloor.1 hcov).1, fun s _ => (hfloor.1 hcov).2 s⟩,
    fun s₀ hlt φ hφ hge =>
      (RiskSharingContracts.no_unbacked_safe_payoff_above_min (D := S)
        (s := Finset.univ) (X := fun s => Y s + B s) (F := F) (d₀ := s₀)
        (Finset.mem_univ s₀) hlt).1 φ hφ (fun d _ => hge d),
    fun s₀ hlt => hfloor.2.1 s₀ hlt⟩

/-- **Unspanned wage risk (NEGATIVE, statewise + in expectation).**
Linear equity claims span only payoffs proportional to output: equal
output in two states forces equal spanned payoff there, while the
wage-floor claim differs when the wage straddles the floor. The floor
claim is outside the span, with signed residual exactly the shortfall.
Stage 1194's `linear_equity_not_insurance` as a span failure. -/
theorem unspanned_wage_risk (β : J → ℝ) (Y w : S → ℝ) (F : ℝ)
    {s₁ s₂ : S} (hY : Y s₁ = Y s₂) (hw₁ : w s₁ < F) (hw₂ : F ≤ w s₂)
    (μ : S → ℝ) :
    wageClaim w F ∉ Span (fun j s => β j * Y s) ∧
    (∀ x ∈ Span (fun j s => β j * Y s), x s₁ = x s₂ ∧
      (wageClaim w F s₁ - x s₁) + (x s₂ - wageClaim w F s₂) = F - w s₁ ∧
      0 < F - w s₁) ∧
    (∀ β' : ℝ, CorrelatedComputeShockLaw.cov μ w (fun s => β' * Y s)
        = β' * CorrelatedComputeShockLaw.cov μ w Y ∧
      ∀ s₁ s₂ : S, 0 < β' → Y s₁ < Y s₂ →
        w s₂ - w s₁ < (w s₂ + β' * Y s₂) - (w s₁ + β' * Y s₁)) := by
  have hc₁ : wageClaim w F s₁ = F - w s₁ := max_eq_left (by linarith [hw₁])
  have hc₂ : wageClaim w F s₂ = 0 := max_eq_right (by linarith [hw₂])
  have hspan : ∀ x ∈ Span (fun j s => β j * Y s), x s₁ = x s₂ ∧
      (wageClaim w F s₁ - x s₁) + (x s₂ - wageClaim w F s₂) = F - w s₁ ∧
      0 < F - w s₁ := by
    intro x hx
    obtain ⟨θ, hθ⟩ := (span_characterisation (fun j s => β j * Y s) x).1.1 hx
    have hpay : ∀ s, x s = (∑ j, θ j * β j) * Y s := by
      intro s
      rw [hθ s]
      show (∑ j, θ j * (β j * Y s)) = (∑ j, θ j * β j) * Y s
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have heq : x s₁ = x s₂ := by rw [hpay s₁, hpay s₂, hY]
    exact ⟨heq, by rw [hc₁, hc₂]; linarith [heq], by linarith [hw₁]⟩
  refine ⟨fun h => ?_, hspan, fun β' => ⟨?_, ?_⟩⟩
  · have h := (hspan _ h).1
    rw [hc₁, hc₂] at h
    linarith [h, hw₁]
  · exact (ComputeIncomeRiskSharing.linear_equity_not_insurance (S := S)
      μ w Y β').1
  · exact (ComputeIncomeRiskSharing.linear_equity_not_insurance (S := S)
      μ w Y β').2.2

/-- **State prices not unique under incomplete markets (NEGATIVE).**
Adding any `η` pricing every traded claim at zero leaves claim prices
unchanged. Exhibited: one safe claim on two states, proper span, two
strictly positive state price vectors pricing the safe claim at `1`
and the untraded low-state claim at `1 / 2` versus `1 / 4`. -/
theorem state_prices_not_unique_incomplete :
    (∀ (d : J → Claim S) (ψ η : S → ℝ),
      (∀ j, priceOf η (d j) = 0) →
      ∀ j, priceOf (fun s => ψ s + η s) (d j) = priceOf ψ (d j)) ∧
    (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0) ∉
      Span (fun _ _ => (1 : ℝ) : Fin 1 → Claim (Fin 2)) ∧
    (∀ s, 0 < (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun _ => (1 : ℝ) : Claim (Fin 2)) = 1 ∧
    priceOf (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun _ => (1 : ℝ) : Claim (Fin 2)) = 1 ∧
    priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 : Claim (Fin 2))
      = 1 / 2 ∧
    priceOf (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 : Claim (Fin 2))
      = 1 / 4 := by
  have hne : ¬ ((1 : Fin 2) = 0) := by decide
  refine ⟨fun d ψ η hη j => ?_, ?_,
    fun _s => by show (0 : ℝ) < 1 / 2; norm_num,
    fun s => by
      show 0 < (if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
      split_ifs <;> norm_num,
    ?_, ?_, ?_, ?_⟩
  · show (∑ s, (ψ s + η s) * d j s) = ∑ s, ψ s * d j s
    have h : (∑ s, (ψ s + η s) * d j s)
        = (∑ s, ψ s * d j s) + ∑ s, η s * d j s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h]
    have hη' : ∑ s, η s * d j s = 0 := hη j
    rw [hη', add_zero]
  · intro h
    obtain ⟨θ, hθ⟩ := (span_characterisation
      (fun _ _ => (1 : ℝ) : Fin 1 → Claim (Fin 2))
      (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)).1.1 h
    have h0' : (1 : ℝ) = θ 0 := by
      simpa [IncompleteNegishi.pay, Fin.sum_univ_one] using hθ 0
    have h1' : (0 : ℝ) = θ 0 := by
      simpa [IncompleteNegishi.pay, Fin.sum_univ_one, hne] using hθ 1
    linarith [h0', h1']
  · show (∑ s : Fin 2, (1 / 2 : ℝ) * 1) = 1
    rw [Fin.sum_univ_two]
    norm_num
  · show (∑ s : Fin 2,
        (if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) * 1) = 1
    rw [Fin.sum_univ_two]
    simp only [hne, eq_self_iff_true, if_true, if_false]
    norm_num
  · show (∑ s : Fin 2, (1 / 2 : ℝ)
        * (if s = (0 : Fin 2) then (1 : ℝ) else 0)) = 1 / 2
    rw [Fin.sum_univ_two]
    simp only [hne, eq_self_iff_true, if_true, if_false]
    norm_num
  · show (∑ s : Fin 2,
        (if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
          * (if s = (0 : Fin 2) then (1 : ℝ) else 0)) = 1 / 4
    rw [Fin.sum_univ_two]
    simp only [hne, eq_self_iff_true, if_true, if_false]
    norm_num

end StateContingentComputeClaims

#print axioms StateContingentComputeClaims.state_prices_compute
#print axioms StateContingentComputeClaims.wage_income_process
#print axioms StateContingentComputeClaims.wage_insurance_priced
#print axioms StateContingentComputeClaims.span_characterisation
#print axioms StateContingentComputeClaims.complete_span_recovers_borch
#print axioms StateContingentComputeClaims.claim_covariance_discount
#print axioms StateContingentComputeClaims.default_free_claims
#print axioms StateContingentComputeClaims.unspanned_wage_risk
#print axioms StateContingentComputeClaims.state_prices_not_unique_incomplete
