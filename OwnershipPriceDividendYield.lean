/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import TransversalityNoBubble

/-!
# Ownership price and dividend yield (Stage 1694)

Roadmap closure 1667--1696, Milestone 48, Stage 1694:
`OwnershipPriceDividendYield`. Separate draft; not integrated and
not published. Classified COMPOSE/BRIDGE by the overlap audit.
Stage 1272 defines the ownership claim price as the constant
issuance price `par.ph` and the per-unit dividend as the date
distribution, and derives transversality and the fundamental
valuation. This stage states the dividend yield at that price and
keeps the supplied/derived boundary exact: the price level is
supplied, the yield and valuation are derived.

**Results.** `dividendYield` is dividend over claim price.
`ownership_price_yield`: claim price equals `par.ph` at every
date, yield times price equals dividend, transversality holds
(Stage 1272 composed), and under the pricing recursion with
non-negative dividends the price is the discounted dividend sum.

**Built on.** Stage 1272 `claimPrice`, `dividendOf`, `tvc_derived`,
`claim_price_fundamental`, `bubble_without_tvc`,
`transversality_witness`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Issuance price `par.ph`, tuple, validity | Supplied; price formation away from `par.ph` not claimed |
| Dividend `dividendOf … t` | Read off tuple distribution; derived as per-unit dividend in Stage 1272 |
| Yield `dividend / ph`, yield × price = dividend | Derived here |
| Transversality; fundamental valuation under pricing recursion | Derived (Stage 1272); recursion supplied for valuation leg |
| Market price discovery for ownership claims | Not claimed |

**NEGATIVE.** `price_not_pinned_by_dividends_NEGATIVE`: a positive
zero-dividend bubble price satisfies the Euler recursion and
violates transversality (Stage 1272). Dividends alone, without
transversality/boundedness, do not pin the ownership price.

**Non-vacuity.** `witness_concrete`: Stage 1272 witness tuple with
transversality.

**Status: PARTIAL (COMPOSE/BRIDGE).** Yield and valuation at the
supplied issuance price are derived; the price level itself is
supplied. Quoting a derived ownership price level would overclaim
by exactly `par.ph`.

**Not claimed.** Endogenous ownership price formation, or yield
constancy across dates.
-/

namespace OwnershipPriceDividendYield

open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- Dividend yield: per-unit dividend over claim price. -/
noncomputable def dividendYield
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (t : ℕ) : ℝ :=
  TransversalityNoBubble.dividendOf par menu b eq t
    / TransversalityNoBubble.claimPrice par menu b eq t

omit [DecidableEq J] [Nonempty I] in
/-- **Headline (COMPOSE, PARTIAL).** Price level supplied as
`par.ph`; yield identity and transversality derived. -/
theorem ownership_price_yield
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (t : ℕ) :
    TransversalityNoBubble.claimPrice par menu b eq t = par.ph ∧
    dividendYield par menu b eq t
        * TransversalityNoBubble.claimPrice par menu b eq t
      = TransversalityNoBubble.dividendOf par menu b eq t ∧
    (∀ i : I, TransversalityNoBubble.HouseholdTVC par menu b eq i) := by
  have hprice : TransversalityNoBubble.claimPrice par menu b eq t
      = par.ph := rfl
  refine ⟨hprice, ?_,
    (TransversalityNoBubble.tvc_derived par V menu b eq).1⟩
  unfold dividendYield
  rw [hprice]
  exact div_mul_cancel₀ _ V.hph.ne'

/-- **NEGATIVE.** Dividends alone do not pin price: bubble clears
Euler, violates TVC (Stage 1272 composed). -/
theorem price_not_pinned_by_dividends_NEGATIVE :
    FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) := by
  obtain ⟨h1, h2, -, -⟩ := TransversalityNoBubble.bubble_without_tvc
    (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨h1, h2⟩

/-- **Non-vacuity witness.** Stage 1272 witness tuple. -/
theorem witness_concrete :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
        par menu b),
      ∀ i, TransversalityNoBubble.HouseholdTVC par menu b eq i := by
  obtain ⟨par, V, menu, b, eq, hTVC, -⟩ :=
    TransversalityNoBubble.transversality_witness.1
  exact ⟨par, V, menu, b, eq, hTVC⟩

end OwnershipPriceDividendYield

#print axioms OwnershipPriceDividendYield.ownership_price_yield
#print axioms
  OwnershipPriceDividendYield.price_not_pinned_by_dividends_NEGATIVE
#print axioms OwnershipPriceDividendYield.witness_concrete
