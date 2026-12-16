/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import TransversalityNoBubble

/-!
# Transversality derived (Stage 1684)

Roadmap closure 1667--1696, Milestone 47, Stage 1684:
`TransversalityDerived`. Separate draft; not integrated and not
published. Classified COMPOSE/BRIDGE by the overlap audit: draft
Stage 1633 was dropped as a duplicate of the landed transversality
results, and Stage 1634 left transversality supplied. This stage
composes the landed derivation -- Stage 1272
`TransversalityNoBubble.tvc_derived` -- into the closure sequence
and states exactly which transversality is derived (bounded
holdings on the infinite tuple) and which is not (the Ramsey
`β ^ T * d T * k (T + 1) → 0` of Stage 1119 for a general path).

**Results.** `transversality_derived_on_tuple`: on every infinite
endogenous equilibrium tuple, every type's household
transversality and the claim transversality hold, derived from
domain-bounded holdings -- not supplied. `claim_price_fundamental`
is composed alongside: under the pricing recursion and
non-negative dividends the claim price is the discounted dividend
sum.

**Built on.** Stage 1272 `tvc_derived`, `claim_price_fundamental`,
`bubble_without_tvc`, `transversality_witness`, all composed in
proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menu, bounds, infinite tuple `eq` | Supplied |
| Household TVC and claim TVC on the tuple | Derived (Stage 1272) |
| Pricing recursion, non-negative dividends for the fundamental leg | Supplied hypotheses of that leg |
| Ramsey-path TVC `β ^ T * d T * k (T + 1) → 0` in Stage 1119 | Not derived here; remains supplied in Stage 1685 unless the path is the tuple's |
| Identification of tuple TVC with Ramsey TVC | Not claimed |

**NEGATIVE.** `bubble_without_tvc_NEGATIVE`: without bounded
positions a positive zero-dividend bubble price meets the Euler
recursion at every date and violates transversality (Stage 1272).
Transversality is derived from boundedness, not from the Euler
equation alone.

**Non-vacuity.** `witness_concrete`: Stage 1272
`transversality_witness` inhabits the tuple hypotheses.

**Status: PROVED (COMPOSE/BRIDGE).** Transversality on the joint
tuple is derived, closing that leg of the Stage 1656 residual for
tuple paths. The Ramsey-path form in Stage 1119 is a different
statement and stays supplied in Stage 1685; conflating them would
overclaim.

**Not claimed.** Transversality for arbitrary paths, or that the
Stage 1119 hypothesis is discharged in general.
-/

namespace TransversalityDerived

open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

omit [DecidableEq J] [Nonempty I] in
/-- **Headline (COMPOSE).** Household and claim transversality on
the infinite tuple, derived from bounded holdings (Stage 1272
`tvc_derived` in proof). -/
theorem transversality_derived_on_tuple
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) :
    (∀ i : I, TransversalityNoBubble.HouseholdTVC par menu b eq i) ∧
    ∀ i : I, FiatNoBubble.TVC (TransversalityNoBubble.sdfOf par i)
      (TransversalityNoBubble.claimPrice par menu b eq) :=
  TransversalityNoBubble.tvc_derived par V menu b eq

omit [DecidableEq J] [Nonempty I] in
/-- **Fundamental leg, composed.** Under the pricing recursion and
non-negative dividends, discounted dividends sum to the claim
value (Stage 1272 `claim_price_fundamental` in proof). -/
theorem claim_price_fundamental_composed
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) (i : I)
    (hprice : FiatNoBubble.Prices
      (TransversalityNoBubble.sdfOf par i)
      (TransversalityNoBubble.claimPrice par menu b eq)
      (TransversalityNoBubble.dividendOf par menu b eq))
    (hdiv : ∀ t, 0 ≤ TransversalityNoBubble.dividendOf par menu b eq t)
    (t : ℕ) :
    HasSum (fun k => TransversalityNoBubble.sdfOf par i (t + k + 1) *
        TransversalityNoBubble.dividendOf par menu b eq (t + k + 1))
      (TransversalityNoBubble.sdfOf par i t *
        TransversalityNoBubble.claimPrice par menu b eq t) :=
  TransversalityNoBubble.claim_price_fundamental par V menu b eq i
    hprice hdiv t

/-- **NEGATIVE.** Without bounded positions the bubble clears:
Euler recursion at every date, transversality violated (Stage
1272 `bubble_without_tvc` in proof). -/
theorem bubble_without_tvc_NEGATIVE :
    FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => (1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ t) := by
  obtain ⟨h1, h2, -, -⟩ := TransversalityNoBubble.bubble_without_tvc
    (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num) one_pos
  exact ⟨h1, h2⟩

/-- **Non-vacuity witness.** Stage 1272 `transversality_witness`:
the tuple hypotheses are inhabited and TVC holds there. -/
theorem witness_concrete :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
        par menu b),
      (∀ i, TransversalityNoBubble.HouseholdTVC par menu b eq i) ∧
      ∀ i, FiatNoBubble.TVC (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq) :=
  TransversalityNoBubble.transversality_witness.1

end TransversalityDerived

#print axioms TransversalityDerived.transversality_derived_on_tuple
#print axioms
  TransversalityDerived.claim_price_fundamental_composed
#print axioms TransversalityDerived.bubble_without_tvc_NEGATIVE
#print axioms TransversalityDerived.witness_concrete
