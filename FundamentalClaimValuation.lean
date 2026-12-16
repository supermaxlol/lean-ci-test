/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TransversalityNoBubble
import RiskAdjustedComputeEquityValuation

open scoped BoundedContinuousFunction

/-!
# Fundamental claim valuation (Stage 1329)

Milestone 3, target 1329. Stage 1272 proved that the ownership
claim price equals its fundamental value under a *named* pricing
regime: the per-date equation `FiatNoBubble.Prices` for a type's
discount factor was a hypothesis, and non-negative distributions
were a second hypothesis. This stage derives the pricing regime
per date in the canonical (Stage 1271 infinite) economy, removes
the distribution hypothesis, and states the exact bubble
boundary.

**Route.** In the canonical economy the claim price is the
constant issuance price `par.ph` and type `i`'s discount factor
is `(par.βi i)^t` (Stage 1272 `claimPrice`, `sdfOf`). The
per-date pricing equation therefore collapses to one scalar
condition on the next date's distribution:
`(eq.sel (t + 1)).D = par.ph * (1 - par.βi i) / par.βi i`.
That condition is necessary and sufficient for pricing at every
date (`pricing_iff_required`), so the named regime of Stage
1272 is exactly a constant distribution at the required level
from date one on — no more, no less. Non-negativity of the
distribution is not a hypothesis here: it is the `hD` field of
the Stage 1255 derived regime, which the canonical equilibrium
carries at every date (`dividend_nonneg_of_regime`).
Transversality is Stage 1272's derived result, from bounded
holdings on the invariant domain. Pricing plus derived
transversality gives price equals discounted-dividend sum at
every date, with zero bubble term, and the Stage 1210
risk-adjusted valuation regression identifies the same number
as the discounted sum of the constant required stream.

**Supplied vs derived.** Supplied: the Stage 1271 infinite
equilibrium and parameter validity, and — packaged in
`PricedClaim` — the per-date distribution condition above,
which is the exact content of the pricing regime, not a
consequence of equilibrium alone (see the NEGATIVE). Derived:
the pricing equation from that condition and conversely,
distribution non-negativity, transversality, the fundamental
identity at every date, positivity of the required
distribution, uniqueness of the patience that can price the
claim, and the Stage 1210 discounted-sum value.

**Results.**

* `requiredDividend`: the distribution level the constant
  claim price `par.ph` requires at type `i`'s patience.
* `dividend_nonneg_of_regime`: distributions are non-negative
  at every date of the canonical equilibrium, from the Stage
  1255 regime field `hD`; Stage 1272's `hdiv` hypothesis is
  discharged, not assumed.
* `pricing_iff_required`: the Stage 1272 pricing regime for
  type `i` holds if and only if every date from one on
  distributes exactly `requiredDividend par i`. The regime is
  derived per date, in both directions.
* `requiredDividend_pos`: the required distribution is
  strictly positive at valid parameters.
* `pricing_unique_patience`: if types `i` and `j` both price
  the claim, their patience is equal. At one constant claim
  price, at most one patience level prices the claim; unequal
  patience is a pricing boundary, not a technicality.
* `PricedClaim`: the supplied package — canonical equilibrium,
  pricing type, per-date distribution condition — each field
  on its own line with its own type.
* `fundamental_claim_valuation` (headline): pricing,
  transversality for the claim and for every type's holding,
  price equals the discounted dividend sum at every date
  (bubble term zero), the distribution constant at the
  strictly positive required level, the Stage 1210 discounted
  sum of the required stream equal to `par.ph`, and no type of
  different patience pricing the same claim.
* `bubble_boundary`: the abstract boundary in finite form.
  Under pricing, price minus the first `n` discounted
  dividends is exactly the discounted terminal price; that
  terminal term is the whole bubble. With transversality it
  vanishes and price is the fundamental sum (Stage 1037
  `fundamental`); a zero-dividend claim with transversality
  is worth zero at every date (`no_bubble`).
* `bubble_boundary_negative` (NEGATIVE): without
  transversality or pricing the bubble is real. Stage 1272's
  positive zero-dividend Euler path, meeting pricing at every
  date and violating transversality, is retained verbatim; a
  positive constant price with zero dividend does not meet
  pricing at all (Stage 1037 `constant_not_priced`); and at
  the Stage 1256 stationary witness numbers the required
  distribution is `1` while the stationary selection
  distributes `1 / 2`, so the date-zero pricing equation
  fails there — equilibrium and regime alone do not supply
  the pricing condition.
* `distinct_patience_not_both_priced` (NEGATIVE): types of
  distinct patience cannot both price the claim, the
  contrapositive boundary of `pricing_unique_patience`.
* `fundamental_witness`: non-vacuity. The Stage 1271 witness
  equilibrium carries derived transversality and non-negative
  distributions; numerically, patience `1 / 2`, claim price
  `1` and constant distribution `1` meet pricing and
  transversality, price is the discounted dividend sum at
  every date, the Stage 1210 discounted sum is `1`, and the
  required distribution at the stationary witness parameters
  is `1`, matching the numeric instance. The witness does not
  assert that the canonical equilibrium's own distribution
  equals the required level; that equality is the supplied
  `PricedClaim` condition, and the NEGATIVE shows it is not
  automatic.

**Built on.** Stage 1272 (`sdfOf`, `claimPrice`, `dividendOf`,
`tvc_derived`, `claim_price_fundamental`, `bubble_without_tvc`),
Stage 1271 (infinite equilibrium, witness), Stage 1255
(derived regime, `hD`), Stage 1210
(`value_fixed_point`, the discounted-sum regression), Stage
1037 `FiatNoBubble` (`Prices`, `TVC`, `fundamental`,
`unroll`, `no_bubble`, `constant_not_priced`), Stage 1256
(stationary witness parameters and selection).

**Status: PARTIAL.** The pricing regime is derived per date
as an exact distribution condition, but that condition is
supplied, not derived from household or firm choices: nothing
in the base forces the canonical distribution to the required
constant level, and the stationary witness numbers show it
need not hold. The discount factor is Stage 1272's
stationary-consumption form and the claim price is the
constant issuance price; general consumption-path
discounting, endogenous claim-price formation away from
`par.ph`, and the join of the Stage 1210 state-price
covariance leg to the canonical distribution (no
identification of `sel.D` with the Stage 1126 owner claim is
proved in the base) remain open. Draft, not yet compiled; CI
is the first compiler. Manifest, lakefile and axiom-log
entries follow CI confirmation.

**Not claimed.** That the canonical equilibrium's
distribution equals the required level; that aggregate
fundamental equality at one date implies per-date pricing;
price discovery; welfare optimality; any number about a real
economy.
-/

noncomputable section

namespace FundamentalClaimValuation

open Filter Topology
open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The distribution level the constant claim price `par.ph`
requires at type `i`'s patience: the per-date pricing equation
`par.ph = par.βi i * (par.ph + D)` solved for `D`. -/
def requiredDividend (par : ComputeEquilibriumParams I κ J)
    (i : I) : ℝ :=
  par.ph * (1 - par.βi i) / par.βi i

#print axioms FundamentalClaimValuation.requiredDividend

omit [DecidableEq J] [Nonempty I] in
/-- **Distributions are non-negative, derived.** The Stage
1255 derived regime, carried by the canonical equilibrium at
every date, has `0 ≤ sel.D` as its `hD` field. Stage 1272's
`hdiv` hypothesis is therefore a theorem here. -/
theorem dividend_nonneg_of_regime
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (t : ℕ) :
    0 ≤ TransversalityNoBubble.dividendOf par menu b eq t :=
  (eq.regime t).hD

#print axioms
  FundamentalClaimValuation.dividend_nonneg_of_regime

omit [DecidableEq J] [Nonempty I] in
/-- **The pricing regime, derived per date.** For type `i` in
the canonical economy, the Stage 1272 pricing equation holds
at every date if and only if the distribution at every date
from one on is exactly `requiredDividend par i`. The named
regime is a constant-distribution condition; nothing weaker
prices the constant claim at this patience, and nothing
stronger is needed. -/
theorem pricing_iff_required
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) :
    FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq)
        (TransversalityNoBubble.dividendOf par menu b eq) ↔
      ∀ t : ℕ, (eq.sel (t + 1)).D = requiredDividend par i := by
  have hβ : 0 < par.βi i := V.hβi i
  constructor
  · intro hprice t
    have h : par.βi i ^ t * par.ph
        = par.βi i ^ (t + 1) * (par.ph + (eq.sel (t + 1)).D) :=
      hprice t
    rw [pow_succ] at h
    have hcancel : par.ph
        = par.βi i * (par.ph + (eq.sel (t + 1)).D) := by
      apply mul_left_cancel₀ (pow_ne_zero t hβ.ne')
      calc par.βi i ^ t * par.ph
          = par.βi i ^ t * par.βi i
              * (par.ph + (eq.sel (t + 1)).D) := h
        _ = par.βi i ^ t
              * (par.βi i * (par.ph + (eq.sel (t + 1)).D)) := by
            ring
    unfold requiredDividend
    rw [eq_div_iff hβ.ne']
    ring_nf at hcancel ⊢
    linarith [hcancel]
  · intro hreq t
    show par.βi i ^ t * par.ph
      = par.βi i ^ (t + 1) * (par.ph + (eq.sel (t + 1)).D)
    rw [hreq t, pow_succ]
    unfold requiredDividend
    field_simp [hβ.ne']
    ring

#print axioms FundamentalClaimValuation.pricing_iff_required

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **The required distribution is strictly positive** at
valid parameters: positive claim price, patience in `(0, 1)`.
A priced claim in the canonical economy pays a positive
constant distribution; the zero-dividend case is the bubble
boundary, not the priced case. -/
theorem requiredDividend_pos
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (i : I) :
    0 < requiredDividend par i :=
  div_pos (mul_pos V.hph (by linarith [V.hβi1 i])) (V.hβi i)

#print axioms FundamentalClaimValuation.requiredDividend_pos

omit [DecidableEq J] [Nonempty I] in
/-- **At most one patience prices the claim.** If types `i`
and `j` both meet the pricing equation for the same canonical
claim, their patience is equal: both require the same
distribution, and the required level is injective in patience
at positive claim price. -/
theorem pricing_unique_patience
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) (j : I)
    (hi : FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par i)
      (TransversalityNoBubble.claimPrice par menu b eq)
      (TransversalityNoBubble.dividendOf par menu b eq))
    (hj : FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par j)
      (TransversalityNoBubble.claimPrice par menu b eq)
      (TransversalityNoBubble.dividendOf par menu b eq)) :
    par.βi i = par.βi j := by
  have hreqi : (eq.sel (0 + 1)).D = requiredDividend par i :=
    (pricing_iff_required par V menu b eq i).1 hi 0
  have hreqj : (eq.sel (0 + 1)).D = requiredDividend par j :=
    (pricing_iff_required par V menu b eq j).1 hj 0
  have hreq : requiredDividend par i = requiredDividend par j :=
    hreqi.symm.trans hreqj
  unfold requiredDividend at hreq
  rw [mul_div_assoc, mul_div_assoc] at hreq
  have hdiv : (1 - par.βi i) / par.βi i
      = (1 - par.βi j) / par.βi j :=
    mul_left_cancel₀ V.hph.ne' hreq
  field_simp [(V.hβi i).ne', (V.hβi j).ne'] at hdiv
  linarith [hdiv]

#print axioms
  FundamentalClaimValuation.pricing_unique_patience

/-- The supplied package for fundamental valuation: a
canonical equilibrium, the pricing type, and the per-date
distribution condition that `pricing_iff_required` shows is
exactly the pricing regime. Each field carries its own type
on its own line. The distribution condition is supplied, not
derived from the equilibrium; see the NEGATIVE. -/
structure PricedClaim (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) where
  eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
    par menu b
  i : I
  dividend_eq : ∀ t : ℕ,
    (eq.sel (t + 1)).D = requiredDividend par i

#print axioms FundamentalClaimValuation.PricedClaim

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: fundamental claim valuation.** For a priced
claim in the canonical economy: the pricing equation holds
for the pricing type; transversality holds for the claim and
for every type's holding, derived from bounded positions
(Stage 1272); the discounted claim price is the sum of
discounted distributions at every date, bubble term zero;
the distribution is the strictly positive required constant;
the Stage 1210 discounted sum of the required stream is the
claim price `par.ph`; and no type of different patience
prices the same claim. -/
theorem fundamental_claim_valuation
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (F : PricedClaim (P := P) par menu b) :
    FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par F.i)
        (TransversalityNoBubble.claimPrice par menu b F.eq)
        (TransversalityNoBubble.dividendOf par menu b F.eq) ∧
      FiatNoBubble.TVC (TransversalityNoBubble.sdfOf par F.i)
        (TransversalityNoBubble.claimPrice par menu b F.eq) ∧
      (∀ j : I,
        TransversalityNoBubble.HouseholdTVC par menu b F.eq j) ∧
      (∀ t : ℕ, HasSum
        (fun k : ℕ => TransversalityNoBubble.sdfOf par F.i
            (t + k + 1)
          * TransversalityNoBubble.dividendOf par menu b F.eq
            (t + k + 1))
        (TransversalityNoBubble.sdfOf par F.i t
          * TransversalityNoBubble.claimPrice par menu b F.eq t)) ∧
      (∀ t : ℕ, (F.eq.sel (t + 1)).D
        = requiredDividend par F.i) ∧
      0 < requiredDividend par F.i ∧
      ForwardValuation.dsum (par.βi F.i)
          (fun _ : ℕ => par.βi F.i * requiredDividend par F.i) 0
        = par.ph ∧
      ∀ j : I, FiatNoBubble.Prices
          (TransversalityNoBubble.sdfOf par j)
          (TransversalityNoBubble.claimPrice par menu b F.eq)
          (TransversalityNoBubble.dividendOf par menu b F.eq) →
        par.βi F.i = par.βi j := by
  have hprice : FiatNoBubble.Prices
      (TransversalityNoBubble.sdfOf par F.i)
      (TransversalityNoBubble.claimPrice par menu b F.eq)
      (TransversalityNoBubble.dividendOf par menu b F.eq) :=
    (pricing_iff_required par V menu b F.eq F.i).2 F.dividend_eq
  have htvc := TransversalityNoBubble.tvc_derived
    (par := par) (V := V) (menu := menu) (b := b) (eq := F.eq)
  have hdiv : ∀ t : ℕ, 0
      ≤ TransversalityNoBubble.dividendOf par menu b F.eq t :=
    fun t => dividend_nonneg_of_regime par menu b F.eq t
  have hdsum : ForwardValuation.dsum (par.βi F.i)
        (fun _ : ℕ => par.βi F.i * requiredDividend par F.i) 0
      = par.ph := by
    have h1210 := (RiskAdjustedComputeEquityValuation.value_fixed_point
      (β := par.βi F.i) (V.hβi F.i).le (V.hβi1 F.i)
      (0 : ℕ →ᵇ ℝ)
      (par.βi F.i * requiredDividend par F.i)).2.2.2.1
    rw [h1210]
    unfold requiredDividend
    rw [div_eq_iff (sub_pos.mpr (V.hβi1 F.i)).ne']
    field_simp [(V.hβi F.i).ne']
  refine ⟨hprice, htvc.2 F.i, htvc.1,
    fun t => TransversalityNoBubble.claim_price_fundamental
      (par := par) (V := V) (menu := menu) (b := b) (eq := F.eq)
      (i := F.i) hprice hdiv t,
    F.dividend_eq, requiredDividend_pos par V F.i, hdsum,
    fun j hj => pricing_unique_patience par V menu b F.eq F.i j
      hprice hj⟩

#print axioms
  FundamentalClaimValuation.fundamental_claim_valuation

/-- **The bubble boundary, in finite form.** Under pricing at
discount `β`, the discounted price is the first `n` discounted
dividends plus the discounted terminal price, at every date
and horizon: the terminal term is the whole bubble, nothing
else is hidden. With transversality and non-negative
dividends the terminal term vanishes and price is the
fundamental sum; a zero-dividend claim with transversality
is worth zero at every date. -/
theorem bubble_boundary {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1)
    (p : ℕ → ℝ) (d : ℕ → ℝ) (hd : ∀ t : ℕ, 0 ≤ d t)
    (hprice : FiatNoBubble.Prices (fun t : ℕ => β ^ t) p d) :
    (∀ t n : ℕ, β ^ t * p t
        = (∑ k ∈ Finset.range n, β ^ (t + k + 1) * d (t + k + 1))
          + β ^ (t + n) * p (t + n)) ∧
      (FiatNoBubble.TVC (fun t : ℕ => β ^ t) p →
        ∀ t : ℕ, HasSum
          (fun k : ℕ => β ^ (t + k + 1) * d (t + k + 1))
          (β ^ t * p t)) ∧
      ((∀ t : ℕ, d t = 0) →
        FiatNoBubble.TVC (fun t : ℕ => β ^ t) p →
        ∀ t : ℕ, p t = 0) := by
  refine ⟨fun t n => FiatNoBubble.unroll hprice t n,
    fun hT t => FiatNoBubble.fundamental
      (fun s : ℕ => pow_pos hβ0 s) hd hprice hT t,
    fun hd0 hT t => ?_⟩
  have hdEq : d = fun _ : ℕ => 0 := funext hd0
  subst hdEq
  exact FiatNoBubble.no_bubble (fun s : ℕ => pow_pos hβ0 s)
    hprice hT t

#print axioms FundamentalClaimValuation.bubble_boundary

/-- **NEGATIVE: without transversality or pricing, the
bubble is real.** A positive zero-dividend price path meets
pricing at every date and violates transversality (Stage
1272, retained verbatim); a positive constant price with zero
dividend does not meet pricing at all (Stage 1037); and at
the Stage 1256 stationary witness numbers the required
distribution is `1`, the stationary selection distributes
`1 / 2`, and the date-zero pricing equation fails — the
pricing condition is not supplied by equilibrium alone. -/
theorem bubble_boundary_negative :
    (∀ β p0 : ℝ, 0 < β → β < 1 → 0 < p0 →
      FiatNoBubble.Prices (fun t : ℕ => β ^ t)
          (fun t : ℕ => p0 * β⁻¹ ^ t) (fun _ : ℕ => 0) ∧
        ¬ FiatNoBubble.TVC (fun t : ℕ => β ^ t)
          (fun t : ℕ => p0 * β⁻¹ ^ t) ∧
        (∀ d v : ℕ → ℝ, ForwardValuation.Solves β d v →
          ForwardValuation.Solves β d
            (fun t : ℕ => v t + p0 * β⁻¹ ^ t)) ∧
        (∀ p : ℕ → ℝ, FiatNoBubble.Prices (fun t : ℕ => β ^ t) p
            (fun _ : ℕ => 0) →
          FiatNoBubble.TVC (fun t : ℕ => β ^ t) p →
          ∀ t : ℕ, p t = 0)) ∧
      ¬ FiatNoBubble.Prices (fun t : ℕ => (1 / 2 : ℝ) ^ t)
          (fun _ : ℕ => 1) (fun _ : ℕ => 0) ∧
      requiredDividend
          EndogenousFiniteHorizonExistence.stationaryParams 0
        = 1 ∧
      EndogenousFiniteHorizonExistence.stationarySelection.D
        = 1 / 2 ∧
      (1 : ℝ) ≠ (1 / 2) * (1 + 1 / 2) := by
  refine ⟨fun β p0 hβ0 hβ1 hp0 =>
      TransversalityNoBubble.bubble_without_tvc
        (β := β) (p0 := p0) hβ0 hβ1 hp0,
    FiatNoBubble.constant_not_priced (β := (1 / 2 : ℝ))
      (c := (1 : ℝ)) (by norm_num) (by norm_num),
    by unfold requiredDividend
       norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    rfl, by norm_num⟩

#print axioms
  FundamentalClaimValuation.bubble_boundary_negative

omit [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: distinct patience cannot both price.** The
contrapositive boundary of `pricing_unique_patience`: at one
constant claim price, a claim priced by type `i` is not
priced by any type of different patience. -/
theorem distinct_patience_not_both_priced
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I) (j : I) (hne : par.βi i ≠ par.βi j) :
    ¬ (FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq)
        (TransversalityNoBubble.dividendOf par menu b eq) ∧
      FiatNoBubble.Prices (TransversalityNoBubble.sdfOf par j)
        (TransversalityNoBubble.claimPrice par menu b eq)
        (TransversalityNoBubble.dividendOf par menu b eq)) :=
  fun h => hne (pricing_unique_patience par V menu b eq i j
    h.1 h.2)

#print axioms
  FundamentalClaimValuation.distinct_patience_not_both_priced

/-- **Non-vacuity witness.** The Stage 1271 witness
equilibrium carries derived transversality and non-negative
distributions. Numerically, patience `1 / 2`, claim price `1`
and constant distribution `1` meet pricing and
transversality, price is the discounted dividend sum at
every date, the Stage 1210 discounted sum of the required
stream is `1`, and the required distribution at the
stationary witness parameters is `1`. Not asserted: that the
canonical equilibrium's own distribution equals the required
level — that is the supplied `PricedClaim` condition. -/
theorem fundamental_witness :
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium
        (P := Unit) par menu b),
      (∀ i : Fin 1,
        TransversalityNoBubble.HouseholdTVC par menu b eq i) ∧
      (∀ i : Fin 1, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq)) ∧
      ∀ t : ℕ, 0
        ≤ TransversalityNoBubble.dividendOf par menu b eq t) ∧
    FiatNoBubble.Prices (fun t : ℕ => (1 / 2 : ℝ) ^ t)
        (fun _ : ℕ => 1) (fun _ : ℕ => 1) ∧
    FiatNoBubble.TVC (fun t : ℕ => (1 / 2 : ℝ) ^ t)
        (fun _ : ℕ => 1) ∧
    (∀ t : ℕ, HasSum
        (fun k : ℕ => (1 / 2 : ℝ) ^ (t + k + 1) * 1)
        ((1 / 2 : ℝ) ^ t * 1)) ∧
    ForwardValuation.dsum (1 / 2 : ℝ)
        (fun _ : ℕ => (1 / 2 : ℝ) * 1) 0 = 1 ∧
    requiredDividend
        EndogenousFiniteHorizonExistence.stationaryParams 0 = 1 := by
  obtain ⟨par, V, menu, b, -, -, -, -, -, -, -,
    ⟨inf, -, -⟩, -, -⟩ :=
    FiniteToInfinite.finite_to_infinite_witness
  have hprice : FiatNoBubble.Prices
      (fun t : ℕ => (1 / 2 : ℝ) ^ t)
      (fun _ : ℕ => 1) (fun _ : ℕ => 1) := by
    intro t
    show (1 / 2 : ℝ) ^ t * 1 = (1 / 2 : ℝ) ^ (t + 1) * (1 + 1)
    rw [pow_succ]
    ring
  have htvc : FiatNoBubble.TVC (fun t : ℕ => (1 / 2 : ℝ) ^ t)
      (fun _ : ℕ => 1) := by
    unfold FiatNoBubble.TVC
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have hdsum : ForwardValuation.dsum (1 / 2 : ℝ)
        (fun _ : ℕ => (1 / 2 : ℝ) * 1) 0 = 1 := by
    have h1210 := (RiskAdjustedComputeEquityValuation.value_fixed_point
      (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (0 : ℕ →ᵇ ℝ) ((1 / 2 : ℝ) * 1)).2.2.2.1
    rw [h1210]
    norm_num
  refine ⟨⟨par, V, menu, b, inf,
      (TransversalityNoBubble.tvc_derived par V menu b inf).1,
      (TransversalityNoBubble.tvc_derived par V menu b inf).2,
      fun t => dividend_nonneg_of_regime par menu b inf t⟩,
    hprice, htvc,
    fun t => FiatNoBubble.fundamental
      (fun s : ℕ => pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) s)
      (fun _ : ℕ => by norm_num) hprice htvc t,
    hdsum,
    by unfold requiredDividend
       norm_num [EndogenousFiniteHorizonExistence.stationaryParams]⟩

#print axioms FundamentalClaimValuation.fundamental_witness

end FundamentalClaimValuation

end
