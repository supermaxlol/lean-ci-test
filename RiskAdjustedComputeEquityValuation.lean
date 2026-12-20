/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentComputeClaims
import ForwardValuation
import OperatorValueBounds
import StochasticComputeCapitalPolicy
import ComputeClaims
import CorrelatedComputeShockLaw
import MarkovStationary
import ComputeTechnologyMarkovShocks
import HouseholdPortfolioComputeEquilibrium
import ComputeEquityIssueClearing

open scoped BoundedContinuousFunction

/-!
Status: PARTIAL. The full-sale issue in `equity_value_clears_issue` uses the derived equity value as the Stage 1208 pre-issue value. Partial-sale and cash-short clearing at that value are not joined here.
# Risk-adjusted compute equity valuation (Stage 1210)

Through Stage 1203 compute equity has a cash flow (Stage 1126), state
prices (Stage 1197), vintage value bounds (Stage 1165) and a forward
valuation operator, but the enterprise join was missing: what is the
ownership claim on a compute enterprise worth, risk-adjusted, and how
does that market value relate to book value, to the issue price of new
claims, and to the naive practice of discounting expected cash flow?
This stage makes the join. Equity value is the state-price value of the
Stage 1126 owner cash-flow claim; over many dates it is the unique
bounded fixed point of the Stage `ForwardValuation` recursion; the
covariance of cash flow with normalised marginal utility signs the gap
between market value and expected cash flow, so the risk premium is
derived, not supplied; book (replacement-cost) value overstates market
value after an obsolescence wave by exactly the wave loss; and issuing
new claims above market value transfers wealth from subscribers to
existing owners by a signed amount, which anchors the fair issue price
that Stage 1208 will clear at.

Quantifier discipline (wave rule): valuation identities are statewise
sums over shock states; price-versus-expectation comparisons are in
expectation under a supplied law `μ`; no almost-sure claim is made.
Interest-free discipline: no debt instrument and no interest payment
appears; the safe discount factor `β` is a state-price normalisation,
not a loan rate.

**Supplied:** the cash-flow process (state-contingent compute price
`p`, hardware price `q`, outflow rate `δh`, running cost `c`, stock
`B`), state prices `ψ` or the law `μ` with normalised marginal utility
`g`, the discount contraction `β < 1`, vintage stocks and running
costs. **Derived:** equity value, its fixed-point form, the covariance
discount and its sign, the book–market gap, the fair issue anchor and
the signed off-price transfer, the return decomposition, and the two
NEGATIVE boundaries.

* `value_state_price` (statewise): equity value is the state-price sum
  of Stage 1126 `cashFlow` across demand states; split by ownership
  shares summing to one it is exhausted exactly (Stage 1126
  `claims_conserve`), so valuation respects the register; and a demand
  shortfall `D' s ≤ B` reduces value by exactly the state-price value
  of the unserved demand `p s * (B - D' s)` (Stage 1126
  `claim_bears_demand` summed at state prices). Owners bear demand
  risk in value, not only in cash flow.
* `value_fixed_point`: multi-date value is the unique bounded fixed
  point of the valuation recursion and equals the discounted sum
  (`ForwardValuation.value_fixed`, `value_unique`, `value_eq`); the
  stationary regression recovers the capitalised cash flow
  `cf / (1 - β)` as the discounted sum of a constant stream, the
  one-date form of Stage 1182/1186 return equalisation; at `β = 1`
  no bounded value exists (`beta_one_no_bounded`), so the contraction
  hypothesis is load-bearing.
* `covariance_discount_signed` (in expectation): at state prices
  `ψ s = μ s * g s` with `E_μ[g] = 1`, equity value is expected owner
  cash flow plus `cov μ (ownerClaim) g` (Stage 1197
  `claim_covariance_discount`, Stage 1189 `cov`); the covariance of
  the owner claim is exactly `B * cov μ p g`, stock times the
  price–marginal-utility covariance, because the reserve and running
  cost legs are state-independent. Cash flow paying in high-income
  states, where `g` is low, is discounted below its expectation;
  cash flow paying in low-income states commands a premium. The
  discount is signed by a derived covariance, not a supplied risk
  premium.
* `book_vs_market`: market value lies between the extremal vintage
  unit values times total stock (Stage 1165 `value_bounds`); after a
  wave resetting the compute price from `p` to `p'`, pre-wave value
  exceeds post-wave value by exactly total stock times the
  capitalised price gap, split by shares with nobody outside the
  owners absorbing it (Stage 1165 `book_value_overstates_after_wave`),
  strictly when stock is positive and the price falls
  (`wave_loss_pos`); cheaper vintages are worth more per unit by the
  capitalised cost gap (`cheaper_vintage_worth_more`). Book value
  `q * Kc` is a replacement-cost mark; after a wave it is a stale
  mark, and the staleness is measured.
* `issue_price_anchor`: issuing `n` new claims at price `π` against
  pre-issue market value `V` over `N` claims gives subscribers a
  signed gain `n * (V - N * π) / (N + n)`, exactly zero at the fair
  price `π = V / N`, strictly negative when `π > V / N`, with
  existing owners gaining the opposite amount. This derives the
  pre-issue value leg `V0` that Stage 1208 takes as supplied:
  issuing at a stale book mark above market value is a transfer
  mechanism from subscribers to existing owners, signed and sized.
* `equity_value_clears_issue` (composition): the derived equity
  value is the pre-issue value in a Stage 1208 full-sale issue.
  With enough subscriber cash, Stage 1208 clearing gives issue
  price equal to equity value and zero subscriber gain. The anchor
  transfer at that price is also zero. Proceeds are issue size
  times equity value.
* `return_decomposition`: value is additive over cash-flow components
  at state prices, so expected owner return decomposes into cash
  yield plus continuation value; the cash-yield leg is Stage 1126
  `owner_return`, `p / q - δh`, above the hurdle `ρ` exactly when
  `q * (δh + ρ) < p`. Statewise return equalisation fails under
  risk (Stage 1190 `no_statewise_return_equalisation`): no single
  allocation is optimal in both a state where goods dominate and a
  state where compute dominates. Equalisation holds only in the
  state-price-weighted form proved here: the correct Euler form at
  market value.
* `expected_discounting_overstates` (NEGATIVE, in expectation):
  discounting expected cash flow at the safe factor `β` overstates
  equity value whenever cash flow covaries negatively with marginal
  utility: positively with income: by exactly `-β * cov μ cf g`.
  Naive discounted-cash-flow valuation is biased, and the direction
  and size of the bias are proved, not asserted.
* `value_not_liquidity` (NEGATIVE): strictly positive state-price
  value coexists with zero subscriber cash funding nothing —
  valuation, funding and liquidity are three objects (Stages 1211
  and 1213 take up the other two). And under an incomplete span the
  value of untraded cash-flow components is not a point: two
  strictly positive state-price vectors price the safe claim alike
  and an untraded claim at `1 / 2` versus `1 / 4` (Stage 1197
  `state_prices_not_unique_incomplete`), so untraded-component value
  is interval-valued and is stated here as the exhibited bounds.

**Built on.** Stage 1126 (`cashFlow`, `cash_flow`, `owner_return`,
`claims_conserve`, `claim_bears_demand`); Stage 1197 (`priceOf`,
`claim_covariance_discount`, `state_prices_not_unique_incomplete`);
Stage 1189 (`cov`); `ForwardValuation` (`value`, `value_fixed`,
`value_unique`, `value_eq`, `dsum`, `exists_unique_bounded`,
`beta_one_no_bounded`); Stage 1165 (`Val`, `totalStock`,
`value_bounds`, `book_value_overstates_after_wave`, `wave_loss_pos`,
`cheaper_vintage_worth_more`); Stage 1190 (`grossReturnC`,
`no_statewise_return_equalisation`); Stage 1188 (`TechShock`); Stage
1208 (`EquityIssue`, `issuePrice`, `proceeds`,
`issue_clears_at_pstar`).

**Status: PARTIAL.** Value given state prices and a supplied
cash-flow process: price formation is Stages 1208/1213, liquidity is
Stage 1211, span endogeneity is Waves 8/10. The Stage 1208 join is
the full-sale cash-sufficient case. Partial-sale and cash-short
clearing at the derived value are not joined here. Stage 1189's
`price_cov_bridge` is the covariance decomposition specialised to a
single-asset CRRA price on a product state space; the general-claim
identity of Stage 1197 is used instead.

**Not claimed.** That market value equals book value after an
obsolescence wave (the opposite is proved); that discounting expected
cash flow at a safe rate values equity (the opposite is proved);
that positive value implies funding or liquidity (the opposite is
proved); that state prices or untraded-component values are unique
under incomplete markets (the opposite is proved); any almost-sure
statement; any number about a real enterprise.
-/

namespace RiskAdjustedComputeEquityValuation

open scoped BigOperators
open Finset

variable {S H ι : Type*} [Fintype S] [Fintype H] [Fintype ι] [Nonempty ι]

/-- Equity value of a cash-flow claim at state prices `ψ`: Stage 1197
`priceOf` applied to the enterprise cash-flow claim. -/
def equityValue (ψ cf : S → ℝ) : ℝ :=
  StateContingentComputeClaims.priceOf ψ cf

/-- Book value at replacement cost: hardware price `q` times compute
stock `Kc`. A mark, not a market value. -/
def bookValue (q Kc : ℝ) : ℝ := q * Kc

/-- The owner cash-flow claim: Stage 1126 `cashFlow` at the
state-contingent compute price `p s`, hardware price `q`, outflow rate
`δh`, running cost `c` and stock `B`. -/
def ownerClaim (p : S → ℝ) (q δh c B : ℝ) : S → ℝ :=
  fun s => ComputeClaims.cashFlow (p s) q δh c B

/-- **Equity value is the state-price value of owner cash flow
(statewise).** Value is the state-price sum of Stage 1126 `cashFlow`;
split by ownership shares summing to one it is exhausted exactly
(`claims_conserve`); a demand shortfall `D' s ≤ B` reduces value by
exactly the state-price value of unserved demand
(`claim_bears_demand` at state prices). -/
theorem value_state_price (ψ p : S → ℝ) (q δh c B : ℝ)
    (α : H → ℝ) (hα : ∑ i, α i = 1) (D' : S → ℝ)
    (hD : ∀ s, D' s ≤ B) :
    equityValue ψ (ownerClaim p q δh c B)
        = ∑ s, ψ s * ComputeClaims.cashFlow (p s) q δh c B ∧
      (∑ i, α i * equityValue ψ (ownerClaim p q δh c B))
        = equityValue ψ (ownerClaim p q δh c B) ∧
      equityValue ψ (fun s => p s * min B (D' s) - q * δh * B - c)
        = equityValue ψ (ownerClaim p q δh c B)
          - equityValue ψ (fun s => p s * (B - D' s)) := by
  refine ⟨rfl, ComputeClaims.claims_conserve α hα _, ?_⟩
  show (∑ s, ψ s * (p s * min B (D' s) - q * δh * B - c))
      = (∑ s, ψ s * ComputeClaims.cashFlow (p s) q δh c B)
        - ∑ s, ψ s * (p s * (B - D' s))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := ComputeClaims.claim_bears_demand (a := 1) (p := p s)
    (q := q) (δh := δh) (c := c) (B := B) (D' := D' s) (hD s)
  simp only [one_mul] at h
  rw [h]
  ring

/-- **Multi-date value is the unique bounded fixed point.** Under the
discount contraction `0 ≤ β < 1`, value solves the valuation
recursion, every bounded solution equals it, and it is the discounted
sum (`ForwardValuation.value_fixed`, `value_unique`, `value_eq`). The
stationary regression: a constant cash flow `cf` has discounted sum
`cf / (1 - β)`. At `β = 1` no bounded value exists
(`beta_one_no_bounded`). -/
theorem value_fixed_point {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (d : ℕ →ᵇ ℝ) (cf : ℝ) :
    ForwardValuation.T β d (ForwardValuation.value hβ0 hβ1 d)
        = ForwardValuation.value hβ0 hβ1 d ∧
      (∀ v : ℕ →ᵇ ℝ, ForwardValuation.T β d v = v →
        v = ForwardValuation.value hβ0 hβ1 d) ∧
      (∀ t, ForwardValuation.value hβ0 hβ1 d t
        = ForwardValuation.dsum β d t) ∧
      ForwardValuation.dsum β (fun _ => cf) 0 = cf / (1 - β) ∧
      ¬ ∃ v : ℕ → ℝ, ∃ B : ℝ, (∀ t, |v t| ≤ B) ∧
        ForwardValuation.Solves 1 (fun _ => 1) v := by
  refine ⟨ForwardValuation.value_fixed (β := β) hβ0 hβ1 d,
    fun v hv => ForwardValuation.value_unique (β := β) hβ0 hβ1 d hv,
    fun t => ForwardValuation.value_eq (β := β) hβ0 hβ1 d t, ?_,
    ForwardValuation.beta_one_no_bounded⟩
  have hβ' : (1 : ℝ) - β ≠ 0 := ne_of_gt (by linarith [hβ1])
  have hunique := (ForwardValuation.exists_unique_bounded (β := β)
    (D := |cf|) (d := fun _ => cf) hβ0 hβ1
    (fun _ => le_refl |cf|)).2
  have hsolves : ForwardValuation.Solves β (fun _ => cf)
      (fun _ => cf / (1 - β)) := by
    intro t
    show cf / (1 - β) = cf + β * (cf / (1 - β))
    field_simp
    ring
  have heq := hunique (fun _ => cf / (1 - β)) |cf / (1 - β)|
    (fun _ => le_refl _) hsolves
  have h0 := congrFun heq 0
  exact h0.symm

/-- **Covariance discount, signed (in expectation).** At state prices
`ψ s = μ s * g s` with `E_μ[g] = 1`, equity value is expected owner
cash flow plus `cov μ (ownerClaim p q δh c B) g` (Stage 1197
`claim_covariance_discount`), and that covariance is exactly
`B * cov μ p g`: only the price leg covaries, the reserve and running
cost legs are state-independent. Nonpositive covariance prices equity
at or below expected cash flow, nonnegative at or above; with
nonnegative stock, a compute price covarying nonpositively with
marginal utility: paying in high-income states: is discounted. -/
theorem covariance_discount_signed (μ g p : S → ℝ) (q δh c B : ℝ)
    (hμ : MarkovStationary.Law μ) (hg : ∑ s, μ s * g s = 1) :
    equityValue (fun s => μ s * g s) (ownerClaim p q δh c B)
        = (∑ s, μ s * ownerClaim p q δh c B s)
          + CorrelatedComputeShockLaw.cov μ (ownerClaim p q δh c B) g ∧
      CorrelatedComputeShockLaw.cov μ (ownerClaim p q δh c B) g
        = B * CorrelatedComputeShockLaw.cov μ p g ∧
      (CorrelatedComputeShockLaw.cov μ (ownerClaim p q δh c B) g ≤ 0 →
        equityValue (fun s => μ s * g s) (ownerClaim p q δh c B)
          ≤ ∑ s, μ s * ownerClaim p q δh c B s) ∧
      (0 ≤ CorrelatedComputeShockLaw.cov μ (ownerClaim p q δh c B) g →
        (∑ s, μ s * ownerClaim p q δh c B s)
          ≤ equityValue (fun s => μ s * g s) (ownerClaim p q δh c B)) ∧
      (0 ≤ B → CorrelatedComputeShockLaw.cov μ p g ≤ 0 →
        equityValue (fun s => μ s * g s) (ownerClaim p q δh c B)
          ≤ ∑ s, μ s * ownerClaim p q δh c B s) := by
  have hclaim := StateContingentComputeClaims.claim_covariance_discount
    (S := S) μ g hμ hg (ownerClaim p q δh c B)
  have hcov : CorrelatedComputeShockLaw.cov μ (ownerClaim p q δh c B) g
      = B * CorrelatedComputeShockLaw.cov μ p g := by
    have hterm : ∀ s : S, ownerClaim p q δh c B s
        = B * p s - (q * δh * B + c) := by
      intro s
      show ComputeClaims.cashFlow (p s) q δh c B
        = B * p s - (q * δh * B + c)
      rw [ComputeClaims.cash_flow]
      ring
    have hsum : ∑ s, μ s * ownerClaim p q δh c B s
        = B * (∑ s, μ s * p s) - (q * δh * B + c) := by
      have h1 : (∑ s, μ s * ownerClaim p q δh c B s)
          = ∑ s, (B * (μ s * p s) - μ s * (q * δh * B + c)) :=
        Finset.sum_congr rfl fun s _ => by rw [hterm s]; ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hμ.2, one_mul]
    have hsumg : ∑ s, μ s * ownerClaim p q δh c B s * g s
        = B * (∑ s, μ s * p s * g s) - (q * δh * B + c) := by
      have h1 : (∑ s, μ s * ownerClaim p q δh c B s * g s)
          = ∑ s, (B * (μ s * p s * g s)
            - (μ s * g s) * (q * δh * B + c)) :=
        Finset.sum_congr rfl fun s _ => by rw [hterm s]; ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hg, one_mul]
    unfold CorrelatedComputeShockLaw.cov
    rw [hsumg, hsum, hg]
    ring
  refine ⟨hclaim.1, hcov, hclaim.2.1, hclaim.2.2.1, fun hB hle => ?_⟩
  refine hclaim.2.1 ?_
  rw [hcov]
  exact mul_nonpos_of_nonneg_of_nonpos hB hle

/-- **Book versus market across vintages.** Market value lies between
the extremal vintage unit values times total stock (Stage 1165
`value_bounds`); a wave resetting price `p` to `p'` opens a
book–market gap of exactly total stock times the capitalised price
gap, borne by owners in share proportion
(`book_value_overstates_after_wave`), strictly positive when stock is
positive and price falls (`wave_loss_pos`); cheaper vintages are
worth more by the capitalised cost gap
(`cheaper_vintage_worth_more`); book value is the replacement-cost
mark `q * totalStock`. -/
theorem book_vs_market (KcV : ι → ℕ → ℝ) (u : ι → ℝ)
    (δ ρ p p' q : ℝ) (t : ℕ) (hK : ∀ v, 0 ≤ KcV v t)
    (hr : 0 < δ + ρ) (α : H → ℝ) (hα : ∑ i, α i = 1)
    {v w : ι} (hvw : u v ≤ u w) :
    (Finset.univ.inf' Finset.univ_nonempty
        (fun x => HardwareObsolescenceShocks.V (u x) δ ρ p)) *
        OperatorValueBounds.totalStock KcV t
      ≤ OperatorValueBounds.Val KcV u δ ρ t p ∧
      OperatorValueBounds.Val KcV u δ ρ t p
        ≤ (Finset.univ.sup' Finset.univ_nonempty
            (fun x => HardwareObsolescenceShocks.V (u x) δ ρ p)) *
          OperatorValueBounds.totalStock KcV t ∧
    (OperatorValueBounds.Val KcV u δ ρ t p
        - OperatorValueBounds.Val KcV u δ ρ t p'
      = OperatorValueBounds.totalStock KcV t * ((p - p') / (δ + ρ)) ∧
      (∑ i, α i * (OperatorValueBounds.Val KcV u δ ρ t p
          - OperatorValueBounds.Val KcV u δ ρ t p'))
        = OperatorValueBounds.Val KcV u δ ρ t p
          - OperatorValueBounds.Val KcV u δ ρ t p') ∧
    (0 < OperatorValueBounds.totalStock KcV t → p' < p →
      0 < OperatorValueBounds.Val KcV u δ ρ t p
        - OperatorValueBounds.Val KcV u δ ρ t p') ∧
    (HardwareObsolescenceShocks.V (u w) δ ρ p
        ≤ HardwareObsolescenceShocks.V (u v) δ ρ p ∧
      HardwareObsolescenceShocks.V (u v) δ ρ p
          - HardwareObsolescenceShocks.V (u w) δ ρ p
        = (u w - u v) / (δ + ρ)) ∧
    bookValue q (OperatorValueBounds.totalStock KcV t)
      = q * OperatorValueBounds.totalStock KcV t := by
  have hbounds := OperatorValueBounds.value_bounds (ι := ι)
    (KcV := KcV) (u := u) (δ := δ) (ρ := ρ) (p := p) (t := t) hK
  have hwave := OperatorValueBounds.book_value_overstates_after_wave
    (ι := ι) (H := H) (KcV := KcV) (u := u) (δ := δ) (ρ := ρ)
    (p := p) (t := t) (p' := p') α hα
  have hpos : 0 < OperatorValueBounds.totalStock KcV t → p' < p →
      0 < OperatorValueBounds.Val KcV u δ ρ t p
        - OperatorValueBounds.Val KcV u δ ρ t p' :=
    fun htotal hp => (OperatorValueBounds.wave_loss_pos (ι := ι)
      (KcV := KcV) (u := u) (δ := δ) (ρ := ρ) (p := p) (t := t)
      (p' := p') hr htotal hp).1
  have hcheap := OperatorValueBounds.cheaper_vintage_worth_more
    (ι := ι) (u := u) (δ := δ) (ρ := ρ) (p := p) (v := v) (w := w)
    hr hvw
  exact ⟨hbounds.1, hbounds.2, hwave, hpos, hcheap, rfl⟩

/-- **Fair issue price anchor.** Issuing `n` new claims at price `π`
against pre-issue market value `V` over `N` existing claims gives
subscribers signed gain `n * (V - N * π) / (N + n)`: zero at the fair
price `π = V / N`, strictly negative above it: issuing at a stale
book mark above market value transfers wealth to existing owners, who
gain exactly the opposite amount. This derives the pre-issue value
leg Stage 1208 takes as supplied. -/
theorem issue_price_anchor (V N n π : ℝ) (hN : 0 < N) (hn : 0 < n) :
    n * ((V + n * π) / (N + n)) - n * π = n * (V - N * π) / (N + n) ∧
      (π = V / N → n * ((V + n * π) / (N + n)) - n * π = 0) ∧
      (V / N < π → n * ((V + n * π) / (N + n)) - n * π < 0) ∧
      N * ((V + n * π) / (N + n) - V / N)
        = -(n * ((V + n * π) / (N + n)) - n * π) := by
  have hNn : (N + n) ≠ 0 := ne_of_gt (by linarith [hN, hn])
  have hN' : N ≠ 0 := ne_of_gt hN
  have hid : n * ((V + n * π) / (N + n)) - n * π
      = n * (V - N * π) / (N + n) := by
    field_simp
    ring
  refine ⟨hid, fun hπ => ?_, fun hπ => ?_, ?_⟩
  · have hNπ : N * π = V := by
      rw [hπ]
      field_simp
    rw [hid, show V - N * π = 0 by linarith [hNπ]]
    simp
  · have hNV : 0 < N * π - V := by
      have h := (div_lt_iff₀ hN).1 hπ
      linarith [h]
    rw [hid, div_lt_iff₀ (show (0 : ℝ) < N + n by linarith [hN, hn])]
    nlinarith [mul_pos hn hNV]
  · field_simp
    ring

/-- **Return decomposition at market value.** Value is additive over
cash-flow components at state prices: cash yield plus continuation
value: and the cash-yield leg is Stage 1126 `owner_return`,
`p / q - δh`, above hurdle `ρ` exactly when `q * (δh + ρ) < p`.
Statewise return equalisation fails under risk (Stage 1190
`no_statewise_return_equalisation`): no allocation is optimal in both
a goods-dominant and a compute-dominant state. Equalisation holds in
the state-price-weighted form, not state by state. -/
theorem return_decomposition (ψ cf cf' : S → ℝ) (p q δh ρ B : ℝ)
    (hq : 0 < q) (hB : 0 < B) :
    equityValue ψ (fun s => cf s + cf' s)
        = equityValue ψ cf + equityValue ψ cf' ∧
      (ComputeClaims.cashFlow p q δh 0 B / (q * B) = p / q - δh ∧
        (ρ < ComputeClaims.cashFlow p q δh 0 B / (q * B)
          ↔ q * (δh + ρ) < p)) ∧
      ∀ (tech : ComputeTechnologyMarkovShocks.TechShock S)
        (p' q' Rg F : ℝ) (s₁ s₂ : S), 0 < F →
        StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₁ < Rg →
        Rg < StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₂ →
        ¬ ∃ x, 0 ≤ x ∧ x ≤ F ∧
          (∀ y, 0 ≤ y → y ≤ F →
            HouseholdPortfolioComputeEquilibrium.portfolioValue Rg
                (StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₁)
                F y
              ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg
                (StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₁)
                F x) ∧
          (∀ y, 0 ≤ y → y ≤ F →
            HouseholdPortfolioComputeEquilibrium.portfolioValue Rg
                (StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₂)
                F y
              ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg
                (StochasticComputeCapitalPolicy.grossReturnC p' q' tech s₂)
                F x) := by
  have hadd : equityValue ψ (fun s => cf s + cf' s)
      = equityValue ψ cf + equityValue ψ cf' := by
    show (∑ s, ψ s * (cf s + cf' s))
        = (∑ s, ψ s * cf s) + ∑ s, ψ s * cf' s
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  exact ⟨hadd,
    ComputeClaims.owner_return (p := p) (q := q) (δh := δh) (ρ := ρ)
      (B := B) hq hB,
    fun tech p' q' Rg F s₁ s₂ hF h1 h2 =>
      StochasticComputeCapitalPolicy.no_statewise_return_equalisation
        (S := S) tech p' q' Rg F s₁ s₂ hF h1 h2⟩

/-- **NEGATIVE: discounting expected cash flow overstates value (in
expectation).** At safe discount factor `β > 0` and state prices
`β * μ s * g s`, equity value is `β * (E_μ[cf] + cov μ cf g)`, so
naive safe-rate discounting of expected cash flow overstates value by
exactly `-β * cov μ cf g` whenever cash flow covaries negatively with
marginal utility: positively with income. The bias is signed and
sized. -/
theorem expected_discounting_overstates (μ g cf : S → ℝ) (β : ℝ)
    (hβ : 0 < β) (hμ : MarkovStationary.Law μ)
    (hg : ∑ s, μ s * g s = 1) :
    equityValue (fun s => β * (μ s * g s)) cf
        = β * ((∑ s, μ s * cf s)
          + CorrelatedComputeShockLaw.cov μ cf g) ∧
      (CorrelatedComputeShockLaw.cov μ cf g < 0 →
        equityValue (fun s => β * (μ s * g s)) cf
          < β * (∑ s, μ s * cf s) ∧
        β * (∑ s, μ s * cf s)
            - equityValue (fun s => β * (μ s * g s)) cf
          = -β * CorrelatedComputeShockLaw.cov μ cf g) := by
  have hclaim := (StateContingentComputeClaims.claim_covariance_discount
    (S := S) μ g hμ hg cf).1
  have hscale : equityValue (fun s => β * (μ s * g s)) cf
      = β * equityValue (fun s => μ s * g s) cf := by
    show (∑ s, β * (μ s * g s) * cf s)
        = β * ∑ s, (μ s * g s) * cf s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hid : equityValue (fun s => β * (μ s * g s)) cf
      = β * ((∑ s, μ s * cf s)
        + CorrelatedComputeShockLaw.cov μ cf g) := by
    rw [hscale]
    exact congrArg (fun x => β * x) hclaim
  refine ⟨hid, fun hcov => ⟨?_, ?_⟩⟩
  · rw [hid]
    nlinarith [mul_pos hβ (show (0 : ℝ)
      < -CorrelatedComputeShockLaw.cov μ cf g by linarith [hcov])]
  · rw [hid]
    ring

/-- **NEGATIVE: value is not liquidity, and untraded value is not a
point.** Strictly positive state-price value coexists with zero
subscriber cash, which funds no positive spend: valuation, funding
and liquidity are three objects. Under an incomplete span, two
strictly positive state-price vectors price the safe claim alike at
`1` and an untraded claim at `1 / 2` versus `1 / 4` (Stage 1197
`state_prices_not_unique_incomplete`), so untraded-component value is
interval-valued, stated as exhibited bounds. -/
theorem value_not_liquidity (ψ cf : S → ℝ) (hψ : ∀ s, 0 < ψ s)
    (hcf : ∀ s, 0 ≤ cf s) (s₀ : S) (hs₀ : 0 < cf s₀) :
    0 < equityValue ψ cf ∧
      (∀ spend : ℝ, spend ≤ (0 : ℝ) → ¬ 0 < spend) ∧
      equityValue (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
          (fun _ => (1 : ℝ) : Fin 2 → ℝ) = 1 ∧
      equityValue (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ)
            else 3 / 4)
          (fun _ => (1 : ℝ) : Fin 2 → ℝ) = 1 ∧
      equityValue (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 2 ∧
      equityValue (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ)
            else 3 / 4)
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0) = 1 / 4 := by
  have hpos : 0 < equityValue ψ cf := by
    show 0 < ∑ s, ψ s * cf s
    exact Finset.sum_pos'
      (fun s _ => mul_nonneg (hψ s).le (hcf s))
      ⟨s₀, Finset.mem_univ s₀, mul_pos (hψ s₀) hs₀⟩
  have hinc := StateContingentComputeClaims.state_prices_not_unique_incomplete
    (S := Fin 2) (J := Fin 1)
  exact ⟨hpos, fun spend hspend hpos' => by linarith [hspend, hpos'],
    hinc.2.2.2.2.1, hinc.2.2.2.2.2.1, hinc.2.2.2.2.2.2.1,
    hinc.2.2.2.2.2.2.2⟩

/-- **Derived equity value clears a full-sale issue (composition).**
The pre-issue value is `equityValue ψ cf`. It is positive by
`value_not_liquidity`. The issue is full sale. Subscriber cash covers
issue size times equity value. Stage 1208 `issue_clears_at_pstar`
then gives issue price equal to equity value and zero subscriber
gain. `issue_price_anchor` gives zero anchor transfer at that price.
Proceeds are issue size times equity value. -/
theorem equity_value_clears_issue (ψ cf : S → ℝ)
    (hψ : ∀ s, 0 < ψ s) (hcf : ∀ s, 0 ≤ cf s) (s₀ : S)
    (hs₀ : 0 < cf s₀) (gi cash : ℝ) (hgi : 0 < gi)
    (hcash : gi * equityValue ψ cf ≤ cash) :
    ∃ e : ComputeEquityIssueClearing.EquityIssue,
      e.V0 = equityValue ψ cf ∧ e.gi = gi ∧ e.lam = 1 ∧
      e.cash = cash ∧ 0 < equityValue ψ cf ∧
      ComputeEquityIssueClearing.issuePrice e = equityValue ψ cf ∧
      StrategicIssuance.buyerGain e.V0 e.gi e.lam
          (ComputeEquityIssueClearing.issuePrice e) = 0 ∧
      gi * ((equityValue ψ cf
            + gi * ComputeEquityIssueClearing.issuePrice e) / (1 + gi))
        - gi * ComputeEquityIssueClearing.issuePrice e = 0 ∧
      ComputeEquityIssueClearing.proceeds e
        = gi * equityValue ψ cf := by
  obtain ⟨hpos, -⟩ := value_not_liquidity ψ cf hψ hcf s₀ hs₀
  set e : ComputeEquityIssueClearing.EquityIssue :=
    ⟨equityValue ψ cf, gi, 1, cash⟩
  have hcash' : e.lam * e.gi
        * NoArbitrageIssue.pstar e.V0 e.gi e.lam ≤ e.cash := by
    show 1 * gi * NoArbitrageIssue.pstar (equityValue ψ cf) gi 1 ≤ cash
    rw [NoArbitrageIssue.pstar_one]
    linarith
  have hclear := ComputeEquityIssueClearing.issue_clears_at_pstar e hgi
    one_pos le_rfl hcash'
  have hprice : ComputeEquityIssueClearing.issuePrice e
      = equityValue ψ cf := (hclear.2.2.2 rfl).1
  have hanchor := (issue_price_anchor (equityValue ψ cf) 1 gi
    (ComputeEquityIssueClearing.issuePrice e) one_pos hgi).2.1
    (by rw [div_one]; exact hprice)
  have hproceeds : ComputeEquityIssueClearing.proceeds e
      = gi * equityValue ψ cf := by
    unfold ComputeEquityIssueClearing.proceeds
    rw [hprice]
    show equityValue ψ cf * (1 * gi) = gi * equityValue ψ cf
    ring
  exact ⟨e, rfl, rfl, rfl, rfl, hpos, hprice, hclear.2.2.1, hanchor,
    hproceeds⟩

end RiskAdjustedComputeEquityValuation

#print axioms RiskAdjustedComputeEquityValuation.equityValue
#print axioms RiskAdjustedComputeEquityValuation.bookValue
#print axioms RiskAdjustedComputeEquityValuation.ownerClaim
#print axioms RiskAdjustedComputeEquityValuation.value_state_price
#print axioms RiskAdjustedComputeEquityValuation.value_fixed_point
#print axioms RiskAdjustedComputeEquityValuation.covariance_discount_signed
#print axioms RiskAdjustedComputeEquityValuation.book_vs_market
#print axioms RiskAdjustedComputeEquityValuation.issue_price_anchor
#print axioms RiskAdjustedComputeEquityValuation.return_decomposition
#print axioms RiskAdjustedComputeEquityValuation.expected_discounting_overstates
#print axioms RiskAdjustedComputeEquityValuation.value_not_liquidity
#print axioms RiskAdjustedComputeEquityValuation.equity_value_clears_issue
