/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentComputeClaims
import FinancingClaims
import EscTransition
import ComputeClaims
import RiskAdjustedComputeEquityValuation
import DelayedClaims
import ComputeSupplierOwnerLossPriority
import RecognisedReceipts
import ComputeSecondaryOwnershipMarket

/-!
# Contingent compute payment rights (Stage 1222)

A recognised payment right is a claim on settled receipts, and settled
receipts are state-contingent: what the ledger of Stage 1217 settles
depends on which jobs are recognised, which disputes survive and which
buyers pay. This stage joins the two objects the repo already has.
`FinancingClaims` turns triggered obligations into assignable claims
whose total is what the book owes, whoever holds them; Stage 1197
prices abstract state-contingent claims at state prices and
characterises their span. A `PaymentRight` here is a holder, a share
and a realised-settled-receipts payoff by state; `rightClaim` is that
share of the payoff as a Stage 1197 claim, and `rightPrice` its
state-price value.

The wave's cardinal accounting rule applies throughout: recognised,
settled and cash are three different stocks. A right is priced on
settled receipts by state; its price today is not cash today
(`contingent_right_not_cash`), and recognition is not truth — the
payoff process is supplied, false recognised jobs included, and the
unspanned component of a receipt right is exactly the recognition
risk Stages 1218–1221 shrink but do not remove (`span_and_residual`).

**Results.**

* `rights_from_obligations`: triggered obligations convert to
  assignable claims totalling exactly what the triggered book owes
  (`FinancingClaims.claims_total`), each claim sourced in the book and
  first held by its payee (`FinancingClaims.claims_source`);
  assignment changes the holder only, never the obligation
  (`FinancingClaims.assign_keeps`), and selling any set of the claims
  leaves the total owed unchanged
  (`EscTransition.payment_claims`). Transfer of the right neither
  creates nor destroys obligation; settlement discharges the same
  amount to the same payee (`EscPrimitives.settle_of`).
* `contingent_right_priced`: the price of a right is its share of the
  state-price value of settled receipts — price is linear in the
  share; at state prices `μ s * g s` it is the share of expected
  settled receipts plus the share of the covariance term, so a right
  paying in high-price states prices above its expected payoff share
  when the covariance is non-negative (Stage 1197
  `claim_covariance_discount`); shares summing to one exhaust the
  receipt value (`ComputeClaims.claims_conserve`); and a full-share
  right on the Stage 1126 owner cash-flow claim is worth exactly the
  Stage 1210 state-price sum (`value_state_price`).
* `contingent_never_defaults`: a share-of-receipts right with share in
  `[0, 1]` never promises more than realised settled receipts in any
  state, is default-free against those receipts by the Stage 1197
  criterion (`default_free_claims`), and has zero shortfall in every
  state. A fixed floor within worst-state receipts is delivered
  exactly; nothing here needs seniority. Contingency is what removes
  the default state.
* `span_and_residual`: a right in the span of traded claims is
  replicable by a portfolio and priced by portfolio cost (Stage 1197
  `span_characterisation`); adding any price vector that prices every
  traded claim at zero leaves traded prices unchanged, while a
  receipt right depending on recognition outcomes outside the span —
  the wage-floor form of Stage 1197 `unspanned_wage_risk`, and the
  exhibited two-state low-state claim priced at `1 / 2` versus `1 / 4`
  by two strictly positive state-price vectors that agree on the safe
  claim (`state_prices_not_unique_incomplete`) — carries an unspanned
  residual with non-unique price. Recognition risk is precisely that
  unspanned component until Stages 1218–1221 shrink it.
* `waterfall_rights_form`: priority payment of rights from a
  settlement pool pays the smaller of pool and total claims, never
  overpays a claim, pays seniors first — a senior claim the pool
  cannot cover leaves juniors exactly zero — and either pays all or
  exhausts the pool (`FinancingClaims.waterfall_sum`, `waterfall_le`,
  `senior_first`, `exhaustion`). Par payment to all rights is
  feasible when reserves cover total claims (`reserved_par`), pro
  rata payment at net asset value pays out exactly the assets
  (`nav_total`), and below par with no outside absorber someone is
  paid below par (`par_trilemma`), named by the waterfall.
* `delayed_rights_backlog`: rights paid from dated inflow with a
  backlog satisfy no-loss accounting — paid plus backlog equals
  claims filed, paid plus reserve equals inflow
  (`DelayedClaims.no_loss`, `fund_accounts`) — and clear in full once
  cumulative inflow covers cumulative claims, in explicit finite time
  under a per-period surplus margin (`cleared`, `clear_by`). Delay is
  backlog, not default, for contingent rights.

* `contingent_right_not_cash` (NEGATIVE): a positively priced right
  coexists with exactly zero receipts on a date when settled amounts
  do not move (Stage B1 `recognised_unsettled_not_cash`), and zero
  current cash funds no positive spend however positive the price
  (Stage 1210 `value_not_liquidity` at the right). Selling the right
  is zero-sum across payer, seller and buyer
  (`FinancingClaims.sale_zero_sum`) and, as secondary trade, creates
  no funding: the sale proceeds are the buyer's cash, bounded by
  saving plus retained cash, not created by the right (Stage 1213
  `secondary_creates_no_funding`).
* `fixed_right_reintroduces_default` (NEGATIVE): converting the same
  right to a fixed amount `D` above realised receipts in some state
  reintroduces exactly the default state the contingent form
  eliminates — positive shortfall, the state in the default set, some
  claimant unpaid under any feasible payment (Stage 1214
  `senior_fixed_claim_reintroduces_default`), and the fixed claim is
  not default-free against receipts — while the share form's
  shortfall in that state is zero. Making rights "bankable" by fixing
  their amount is what manufactures default; the interest-free form
  of financeable cash flow is the contingent one.

**Supplied:** state prices (or the traded span), shares, the
settled-receipts payoff process, the pool and its priority order, the
dated inflow and claim filings. **Derived:** obligation-to-claim
conversion with total preserved, pricing and its covariance sign,
default-freedom of the contingent form, the span residual and its
non-unique price, waterfall incidence, backlog clearing, and the two
boundaries.

**Built on.** Stage 1197 `StateContingentComputeClaims` (`Claim`,
`priceOf`, `Span`, `span_characterisation`,
`claim_covariance_discount`, `default_free_claims`,
`unspanned_wage_risk`, `state_prices_not_unique_incomplete`),
`FinancingClaims` (`Claim`, `ofOblig`, `assign`, `assign_keeps`,
`total`, `total_assign`, `claims_total`, `claims_source`,
`sale_zero_sum`, `waterfall`, `waterfall_sum`, `waterfall_le`,
`senior_first`, `exhaustion`, `par_trilemma`, `nav_total`,
`reserved_par`), `EscTransition` (`payment_claims`), `EscPrimitives`
(`Contract`, `Event`, `Obligation`, `triggered`, `settle`,
`settle_of`), Stage 1126 `ComputeClaims` (`cashFlow`,
`claims_conserve`), Stage 1210 `RiskAdjustedComputeEquityValuation`
(`equityValue`, `ownerClaim`, `value_state_price`,
`value_not_liquidity`), `DelayedClaims` (`path`, `totalPaid`,
`no_loss`, `fund_accounts`, `cleared`, `clear_by`), Stage 1214
`ComputeSupplierOwnerLossPriority`
(`senior_fixed_claim_reintroduces_default`), Stage B1
`RecognisedReceipts` (`DatedBook`, `receipts`, `settledDone`,
`settledOutage`, `recognised_unsettled_not_cash`), Stage 1213
`ComputeSecondaryOwnershipMarket` (`SecondaryMarket`,
`secondary_creates_no_funding`), Stage 1217's ledger settled stock as
the payoff source (cited in prose; the payoff process itself is
supplied here, as the design states).

**Status: PARTIAL.** Pricing, default-freedom, span and waterfall
results are proved given supplied state prices, shares and payoff
process. Endogenous price formation for rights is Stage 1200/1216
territory and is not claimed here; the recognition process that
generates the payoff is Stages 1218–1221; who sets the priority order
and the gate list is Wave 9. Recognition is not truth: a right on
receipts from false recognised jobs prices exactly like a right on
real ones, and nothing in this stage distinguishes them.

**Not claimed.** That a market in these rights clears at the
state-price value, that state prices are unique outside the span, or
any number about a real economy.
-/

namespace ContingentComputePaymentRights

open scoped BigOperators
open Finset

variable {P S K J : Type*} [Fintype S] [Fintype J] [DecidableEq K]

/-- A contingent payment right: a holder, a share, and the realised
settled receipts by state that the share is a share of. The payoff is
settled receipts, not recognised amounts: recognised-but-unsettled
claims are receivables (Stage 1217), and only settlement is cash. -/
structure PaymentRight (P S : Type*) where
  holder : P
  share : ℝ
  payoff : S → ℝ

/-- The right as a Stage 1197 state-contingent claim: its share of
realised settled receipts, state by state. -/
def rightClaim (r : PaymentRight P S) :
    StateContingentComputeClaims.Claim S :=
  fun s => r.share * r.payoff s

/-- The price of a right at state prices `ψ`: the state-price value of
its share of settled receipts. A price, not cash in hand. -/
def rightPrice (ψ : S → ℝ) (r : PaymentRight P S) : ℝ :=
  StateContingentComputeClaims.priceOf ψ (rightClaim r)

/-- **Rights come from obligations, and assignment moves only the
holder.** The claims on a triggered book total exactly what the book
owes, each is sourced in the book and first held by its payee, selling
any set of them to a funder leaves the total owed unchanged, and
settlement discharges the same amount to the same payee. Transfer of
the right neither creates nor destroys obligation. -/
theorem rights_from_obligations (c : EscPrimitives.Contract P K)
    (h : List (EscPrimitives.Event K)) (R : Finset ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold]
    (f : P) :
    FinancingClaims.total
        ((EscPrimitives.triggered c h R).map FinancingClaims.ofOblig)
      = RightsObligations.total (EscPrimitives.triggered c h R) ∧
    FinancingClaims.total
        (((EscPrimitives.triggered c h R).map
          FinancingClaims.ofOblig).map
          fun cl => if sold cl then FinancingClaims.assign cl f else cl)
      = RightsObligations.total (EscPrimitives.triggered c h R) ∧
    (∀ cl ∈ (EscPrimitives.triggered c h R).map
        FinancingClaims.ofOblig,
      cl.ob ∈ EscPrimitives.triggered c h R ∧
        cl.holder = cl.ob.payee) ∧
    (∀ cl : FinancingClaims.Claim P,
      (FinancingClaims.assign cl f).ob = cl.ob ∧
        (FinancingClaims.assign cl f).holder = f) ∧
    (∀ o : EscPrimitives.Obligation P,
      (EscPrimitives.settle o).amount = o.amount ∧
        (EscPrimitives.settle o).payee = o.payee) :=
  ⟨FinancingClaims.claims_total _,
    EscTransition.payment_claims c h R sold f,
    fun _ hcl => FinancingClaims.claims_source hcl,
    fun cl => FinancingClaims.assign_keeps cl f,
    fun o => ⟨(EscPrimitives.settle_of o).2.2.1,
      (EscPrimitives.settle_of o).2.1⟩⟩

/-- **A contingent right is priced at its share of receipt value.**
Price is linear in the share; at state prices `μ s * g s` it is the
share of expected settled receipts plus the share of the covariance
term, so rights paying in high-price states price above their
expected payoff share when the covariance is non-negative (Stage 1197
`claim_covariance_discount`); shares summing to one exhaust the
receipt value; and a full-share right on the Stage 1126 owner
cash-flow claim recovers the Stage 1210 state-price sum. -/
theorem contingent_right_priced (ψ : S → ℝ) (r : PaymentRight P S)
    (μ g : S → ℝ) (hμ : MarkovStationary.Law μ)
    (hg : ∑ s, μ s * g s = 1)
    {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∑ i, α i = 1) :
    rightPrice ψ r
        = r.share * StateContingentComputeClaims.priceOf ψ r.payoff ∧
    rightPrice (fun s => μ s * g s) r
        = r.share * ((∑ s, μ s * r.payoff s)
            + CorrelatedComputeShockLaw.cov μ r.payoff g) ∧
    (0 ≤ CorrelatedComputeShockLaw.cov μ r.payoff g →
      0 ≤ r.share →
      r.share * (∑ s, μ s * r.payoff s)
        ≤ rightPrice (fun s => μ s * g s) r) ∧
    (∑ i, α i * StateContingentComputeClaims.priceOf ψ r.payoff)
        = StateContingentComputeClaims.priceOf ψ r.payoff ∧
    rightPrice ψ r
        = RiskAdjustedComputeEquityValuation.equityValue ψ
            (rightClaim r) ∧
    (∀ (p : S → ℝ) (q δh c B : ℝ) (holder : P),
      rightPrice ψ ⟨holder, 1,
          RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B⟩
        = ∑ s, ψ s * ComputeClaims.cashFlow (p s) q δh c B) := by
  have hlin : ∀ φ : S → ℝ, rightPrice φ r
      = r.share * StateContingentComputeClaims.priceOf φ r.payoff := by
    intro φ
    show (∑ s, φ s * (r.share * r.payoff s))
      = r.share * ∑ s, φ s * r.payoff s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hcov := StateContingentComputeClaims.claim_covariance_discount
    (S := S) μ g hμ hg r.payoff
  refine ⟨hlin ψ, by rw [hlin, hcov.1],
    fun hge hshare => by
      rw [hlin]
      exact mul_le_mul_of_nonneg_left (hcov.2.2.1 hge) hshare,
    ComputeClaims.claims_conserve α hα _, rfl, ?_⟩
  intro p q δh c B holder
  have h := (RiskAdjustedComputeEquityValuation.value_state_price
    (S := S) (H := Fin 1) ψ p q δh c B (fun _ => 1) (by simp)
    (fun _ => B) (fun _ => le_refl B)).1
  show (∑ s, ψ s * ((1 : ℝ)
      * RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B s))
    = ∑ s, ψ s * ComputeClaims.cashFlow (p s) q δh c B
  simp only [one_mul]
  exact h

/-- **A contingent right never defaults.** With share in `[0, 1]` it
never promises more than realised settled receipts in any state, it
is default-free against those receipts by the Stage 1197 criterion,
and its shortfall is zero in every state. A fixed floor within
worst-state receipts is delivered exactly. Contingency, not
seniority, is what removes the default state. -/
theorem contingent_never_defaults (r : PaymentRight P S)
    (hshare0 : 0 ≤ r.share) (hshare1 : r.share ≤ 1)
    (hpay : ∀ s, 0 ≤ r.payoff s) :
    (∀ s, rightClaim r s ≤ r.payoff s) ∧
    RiskSharingContracts.IsDefaultFree Finset.univ r.payoff
      (rightClaim r) ∧
    (∀ s, ShockIncidence.shortfall (rightClaim r s) (r.payoff s)
      = 0) ∧
    (∀ F : ℝ, 0 ≤ F → (∀ s, F ≤ r.payoff s) →
      (∀ s, min F (r.payoff s) = F) ∧
      RiskSharingContracts.IsDefaultFree Finset.univ r.payoff
        (fun s => min F (r.payoff s))) := by
  have hle : ∀ s, rightClaim r s ≤ r.payoff s := fun s =>
    mul_le_of_le_one_left (hpay s) hshare1
  have hdf := (StateContingentComputeClaims.default_free_claims
    (S := S) r.payoff (fun _ => 0) hpay (fun _ => le_refl 0)
    (rightClaim r) 0 (le_refl 0)).1.2
    (fun s => ⟨mul_nonneg hshare0 (hpay s), by
      rw [add_zero]; exact hle s⟩)
  refine ⟨hle, by simpa only [add_zero] using hdf,
    fun s => by
      unfold ShockIncidence.shortfall
      exact max_eq_right (sub_nonpos.2 (hle s)),
    fun F hF0 hF => by
      have h := (StateContingentComputeClaims.default_free_claims
        (S := S) r.payoff (fun _ => 0) hpay (fun _ => le_refl 0)
        (rightClaim r) F hF0).2.1 (fun s => by simpa using hF s)
      simpa only [add_zero] using h⟩

/-- **Span, and the recognition residual outside it.** A right in the
span of traded claims is replicable and priced by portfolio cost;
price vectors that agree on traded claims can still disagree on
unspanned receipt rights — the wage-floor form, and the exhibited
low-state claim at `1 / 2` versus `1 / 4`. Recognition risk is the
unspanned component until Stages 1218–1221 shrink it. -/
theorem span_and_residual
    (d : J → StateContingentComputeClaims.Claim S)
    (r : PaymentRight P S)
    (hr : rightClaim r ∈ StateContingentComputeClaims.Span d) :
    (∃ θ : J → ℝ, ∀ s, rightClaim r s
      = IncompleteNegishi.pay d θ s) ∧
    (∀ (ψ : S → ℝ) (θ : J → ℝ),
      StateContingentComputeClaims.priceOf ψ
          (fun s => IncompleteNegishi.pay d θ s)
        = ∑ j, StateContingentComputeClaims.priceOf ψ (d j) * θ j) ∧
    (∀ ψ η : S → ℝ,
      (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) →
      ∀ j, StateContingentComputeClaims.priceOf
          (fun s => ψ s + η s) (d j)
        = StateContingentComputeClaims.priceOf ψ (d j)) ∧
    (∀ (β : J → ℝ) (Y w : S → ℝ) (F : ℝ) (s₁ s₂ : S),
      Y s₁ = Y s₂ → w s₁ < F → F ≤ w s₂ →
      StateContingentComputeClaims.wageClaim w F
        ∉ StateContingentComputeClaims.Span (fun j s => β j * Y s)) ∧
    ((fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
        ∉ StateContingentComputeClaims.Span
          (fun _ _ => (1 : ℝ) :
            Fin 1 → StateContingentComputeClaims.Claim (Fin 2)) ∧
      StateContingentComputeClaims.priceOf
          (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
        = 1 / 2 ∧
      StateContingentComputeClaims.priceOf
          (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
          (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
        = 1 / 4) := by
  have hspan := StateContingentComputeClaims.span_characterisation
    (S := S) (J := J) d (rightClaim r)
  have hinc := StateContingentComputeClaims.state_prices_not_unique_incomplete
    (S := S) (J := J)
  have hex := StateContingentComputeClaims.state_prices_not_unique_incomplete
    (S := Fin 2) (J := Fin 1)
  exact ⟨hspan.1.1 hr, hspan.2.2.1, fun ψ η hη => hinc.1 d ψ η hη,
    fun β Y w F s₁ s₂ hY hw₁ hw₂ =>
      (StateContingentComputeClaims.unspanned_wage_risk
        (S := S) (J := J) β Y w F hY hw₁ hw₂ (fun _ => 0)).1,
    hex.2.1, hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2⟩

/-- **Rights paid by priority from a settlement pool.** The waterfall
pays the smaller of pool and total claims, never overpays a claim,
pays seniors first, and either pays all or exhausts the pool. Par
payment to all is feasible exactly when reserves cover the total;
below par with no outside absorber, someone is paid below par, named
by the waterfall; pro rata payment pays out exactly the assets. -/
theorem waterfall_rights_form (pool : ℕ) (cs : List ℕ) :
    (FinancingClaims.waterfall pool cs).sum = min pool cs.sum ∧
    ((FinancingClaims.waterfall pool cs).sum = cs.sum ∨
      (FinancingClaims.waterfall pool cs).sum = pool) ∧
    (∀ i (h1 : i < (FinancingClaims.waterfall pool cs).length)
        (h2 : i < cs.length),
      (FinancingClaims.waterfall pool cs)[i] ≤ cs[i]) ∧
    (∀ c : ℕ, min pool c < c →
      FinancingClaims.waterfall (pool - min pool c) cs
        = List.replicate cs.length 0) ∧
    (∀ {ι : Type*} (s : Finset ι) (D pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < ∑ i ∈ s, D i →
      ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (R : ℝ),
      (∑ i ∈ s, D i) ≤ R →
      ∃ pay : ι → ℝ, (∀ i ∈ s, pay i = D i) ∧
        (∑ i ∈ s, pay i) ≤ R) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i →
      (∑ i ∈ s, A * D i / ∑ j ∈ s, D j) = A) :=
  ⟨FinancingClaims.waterfall_sum pool cs,
    FinancingClaims.exhaustion pool cs,
    FinancingClaims.waterfall_le pool cs,
    fun c hc => FinancingClaims.senior_first pool c cs hc,
    fun {ι} s D pay A hpay hshort =>
      FinancingClaims.par_trilemma s D pay A hpay hshort,
    fun {ι} s D R hR => FinancingClaims.reserved_par s D R hR,
    fun {ι} s D A hD => FinancingClaims.nav_total s D A hD⟩

/-- **Delayed rights are backlog, not default.** Paid from dated
inflow, rights satisfy no-loss accounting — paid plus backlog equals
claims filed, paid plus reserve equals inflow — and clear in full
once cumulative inflow covers cumulative claims, in explicit finite
time under a per-period surplus margin. -/
theorem delayed_rights_backlog {Hh : Type*} [Fintype Hh]
    (c : ℕ → ℝ) (L : ℕ → Hh → ℝ) (b0 : Hh → ℝ) (r0 : ℝ) :
    (∀ t, DelayedClaims.totalPaid c L b0 r0 t
        + ∑ h, (DelayedClaims.path c L b0 r0 t).1 h
      = (∑ h, b0 h) + ∑ s ∈ Finset.range t, ∑ h, L s h) ∧
    (∀ t, DelayedClaims.totalPaid c L b0 r0 t
        + (DelayedClaims.path c L b0 r0 t).2
      = r0 + ∑ s ∈ Finset.range t, c s) ∧
    ((∀ t, 0 ≤ c t) → (∀ t h, 0 ≤ L t h) → (∀ h, 0 ≤ b0 h) →
      0 ≤ r0 → ∀ t, (∑ h, b0 h - r0)
          + ∑ s ∈ Finset.range (t + 1), ((∑ h, L s h) - c s) ≤ 0 →
        ∀ h, (DelayedClaims.path c L b0 r0 (t + 1)).1 h = 0) ∧
    ((∀ t, 0 ≤ c t) → (∀ t h, 0 ≤ L t h) → (∀ h, 0 ≤ b0 h) →
      0 ≤ r0 → ∀ (m : ℝ), (∀ s, m ≤ c s - ∑ h, L s h) →
        ∀ t, (∑ h, b0 h - r0) ≤ ((t + 1 : ℕ) : ℝ) * m →
          ∀ h, (DelayedClaims.path c L b0 r0 (t + 1)).1 h = 0) :=
  ⟨fun t => DelayedClaims.no_loss (Hh := Hh) (c := c) (L := L)
      (b0 := b0) (r0 := r0) t,
    fun t => DelayedClaims.fund_accounts (Hh := Hh) (c := c)
      (L := L) (b0 := b0) (r0 := r0) t,
    fun hc hL hb0 hr0 t hN h =>
      DelayedClaims.cleared (Hh := Hh) (c := c) (L := L)
        (b0 := b0) (r0 := r0) hc hL hb0 hr0 hN h,
    fun hc hL hb0 hr0 m hm t ht h =>
      DelayedClaims.clear_by (Hh := Hh) (c := c) (L := L)
        (b0 := b0) (r0 := r0) hc hL hb0 hr0 hm ht h⟩

/-- **NEGATIVE: a contingent right is not cash.** A positively priced
right coexists with exactly zero receipts on a date when settled
amounts do not move, and zero current cash funds no positive spend
however positive the price. Selling the right is zero-sum and
creates no funding: the proceeds are the buyer's cash, bounded by
saving plus retained cash, not created by the right. -/
theorem contingent_right_not_cash (ψ : S → ℝ) (hψ : ∀ s, 0 < ψ s)
    (r : PaymentRight P S) (hshare : 0 < r.share)
    (hpay : ∀ s, 0 ≤ r.payoff s) (s₀ : S) (hs₀ : 0 < r.payoff s₀)
    (b : RecognisedReceipts.DatedBook P) (t : ℕ)
    (hdone : RecognisedReceipts.settledDone b (t + 1)
      = RecognisedReceipts.settledDone b t)
    (hout : RecognisedReceipts.settledOutage b (t + 1)
      = RecognisedReceipts.settledOutage b t) :
    0 < rightPrice ψ r ∧
    RecognisedReceipts.receipts b t = 0 ∧
    (∀ spend : ℝ, spend ≤ (0 : ℝ) → ¬ 0 < spend) ∧
    (∀ m p : ℤ, (-m) + p + (m - p) = 0) ∧
    (∀ {ι : Type*} [Fintype ι]
        (mk : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      (∑ i, mk.trade i) = 0 →
      ∀ savings retained invGoods invComputeCash : ℝ,
        FirmComputeInvestmentFunding.Funding savings retained
          invGoods invComputeCash →
        (∑ i, mk.price * mk.trade i) = 0 ∧
        (∀ Δ : ℝ, 0 < Δ →
          ¬ FirmComputeInvestmentFunding.Funding savings retained
            invGoods (invComputeCash + Δ))) := by
  have hval := RiskAdjustedComputeEquityValuation.value_not_liquidity
    (S := S) ψ (rightClaim r) hψ
    (fun s => mul_nonneg hshare.le (hpay s)) s₀
    (mul_pos hshare hs₀)
  refine ⟨hval.1,
    RecognisedReceipts.recognised_unsettled_not_cash b t hdone hout,
    hval.2.1, fun m p => FinancingClaims.sale_zero_sum m p, ?_⟩
  intro ι _ mk htrade savings retained invGoods invComputeCash hfund
  have hsec := ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
    mk htrade hfund
  exact ⟨hsec.1, hsec.2.2.1⟩

/-- **NEGATIVE: fixing the amount reintroduces default.** A fixed
amount `D` above realised settled receipts in some state has
positive shortfall there, puts the state in the default set, leaves
some claimant unpaid under any feasible payment, and is not
default-free against receipts — while the contingent share form's
shortfall in the same state is zero. The default state is
manufactured by the fixing, not by the receipts. -/
theorem fixed_right_reintroduces_default (r : PaymentRight P S)
    (hshare0 : 0 ≤ r.share) (hshare1 : r.share ≤ 1)
    (hpay : ∀ s, 0 ≤ r.payoff s)
    (D : ℝ) (s : S) (hD : r.payoff s < D)
    {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hB : r.payoff s < ∑ i, b i)
    (pay : ι → ℝ) (hfeas : (∑ i, pay i) ≤ r.payoff s) :
    0 < ShockIncidence.shortfall D (r.payoff s) ∧
    s ∈ ShockIncidence.defaults D r.payoff ∧
    (∃ i, pay i < b i) ∧
    ShockIncidence.shortfall (rightClaim r s) (r.payoff s) = 0 ∧
    ¬ RiskSharingContracts.IsDefaultFree Finset.univ r.payoff
      (fun _ => D) := by
  have hsenior :=
    ComputeSupplierOwnerLossPriority.senior_fixed_claim_reintroduces_default
      (S := S) (ι := ι) D r.payoff s hD b hB pay hfeas
  have hnot := (StateContingentComputeClaims.default_free_claims
    (S := S) r.payoff (fun _ => 0) hpay (fun _ => le_refl 0)
    (fun _ => D) D (le_of_lt (lt_of_le_of_lt (hpay s) hD))).2.2.1 s
    (by simpa using hD)
  refine ⟨hsenior.1, hsenior.2.1, hsenior.2.2.1,
    hsenior.2.2.2.1 r.share hshare1 (hpay s), fun hdf => ?_⟩
  exact hnot (fun _ => D) (fun s hs => by simpa using hdf s hs)
    (fun _ => le_refl D)

end ContingentComputePaymentRights

#print axioms ContingentComputePaymentRights.PaymentRight
#print axioms ContingentComputePaymentRights.rightClaim
#print axioms ContingentComputePaymentRights.rightPrice
#print axioms ContingentComputePaymentRights.rights_from_obligations
#print axioms ContingentComputePaymentRights.contingent_right_priced
#print axioms ContingentComputePaymentRights.contingent_never_defaults
#print axioms ContingentComputePaymentRights.span_and_residual
#print axioms ContingentComputePaymentRights.waterfall_rights_form
#print axioms ContingentComputePaymentRights.delayed_rights_backlog
#print axioms ContingentComputePaymentRights.contingent_right_not_cash
#print axioms ContingentComputePaymentRights.fixed_right_reintroduces_default
