/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CRRAMultiplicity

/-!
# Multiplicity boundary 1283 (Stage 1691)

Roadmap closure 1667--1696, Milestone 48, Stage 1691:
`MultiplicityBoundary1283`. Separate draft; not integrated and not
published. Classified BRIDGE by the overlap audit: draft Stage
1652 already downgraded the Stage 1283 exhibit inside the joint
sequence. This stage states the price-side boundary exactly: the
scalar exhibit has two zeros, neither is an equilibrium (goods
excess is positive at each), selection is not canonical, and the
curvature threshold separates the exhibit class from the
log-share class. Equilibrium multiplicity remains open.

**Results.** `multiplicity_boundary`: two distinct positive zeros
of `exhibitExcess` with distinct state prices; at each zero goods
excess equals half the price and is positive; no unique zero
exists; at `σ = 1` the compute share is price-invariant while for
`σ > 1` it strictly rises in price (Stage 1283 composed).

**Built on.** Stage 1283 `CRRAMultiplicity.multiplicity_exhibit`,
`walras_gap`, `selection_not_canonical`, `sigma_threshold`,
`multiplicity_witness`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Exhibit economy of Stage 1283 | Supplied (published exhibit) |
| Two zeros, distinct state prices, positive goods excess at zeros | Derived |
| Non-canonical selection among zeros | Derived |
| Equilibrium multiplicity in any economy | Not claimed; open |
| Uniqueness of Stage 1320 clearing price | Separate theorem (1687); not contradicted, different object |

**NEGATIVE.** `zeros_not_equilibria_NEGATIVE`: each zero leaves
goods excess `p / 2 > 0`, so quoting the exhibit as equilibrium
multiplicity is false. Multiplicity of zeros is not multiplicity
of equilibria.

**Non-vacuity.** `witness_concrete`: Stage 1283
`multiplicity_witness`, valid witness economy and both zeros in
the truncated state-price domain.

**Status: PROVED (BRIDGE), boundary exact.** Price multiplicity is
exhibited only as scalar zeros with a Walras gap; the joint
clearing price of Stage 1687 is unique. The two statements are
compatible because they are about different objects, and this
stage keeps them apart.

**Not claimed.** Equilibrium multiplicity, selection, or welfare
ranking across zeros.
-/

namespace MultiplicityBoundary1283

open CRRAMultiplicity

/-- **Headline (BRIDGE).** Two zeros, positive goods excess at
each, no canonical selection, curvature threshold. -/
theorem multiplicity_boundary :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0 ∧
      statePrices p₁ ≠ statePrices p₂ ∧
      goodsExcess p₁ = p₁ / 2 ∧ 0 < goodsExcess p₁ ∧
      goodsExcess p₂ = p₂ / 2 ∧ 0 < goodsExcess p₂ ∧
      ¬ ∃! p : ℝ, 0 < p ∧ exhibitExcess p = 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, hsp, -, -, -, -⟩ :=
    multiplicity_exhibit
  obtain ⟨hg₁, hg₁pos⟩ := walras_gap hp₁ h₁
  obtain ⟨hg₂, hg₂pos⟩ := walras_gap hp₂ h₂
  exact ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, hsp, hg₁, hg₁pos, hg₂,
    hg₂pos, selection_not_canonical⟩

/-- **Curvature threshold** (Stage 1283 `sigma_threshold`
composed): share price-invariant at `σ = 1`, strictly rising for
`σ > 1`. -/
theorem curvature_threshold :
    (∀ σ θ p₁ p₂ : ℝ, 0 < σ → 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂
        → p₁ < p₂ → 1 < σ
        → CRRAComputeHouseholds.share σ θ p₁
          < CRRAComputeHouseholds.share σ θ p₂) ∧
      (∀ θ p₁ p₂ : ℝ, 0 < θ → θ < 1 → 0 < p₁ → 0 < p₂ → p₁ < p₂
          → CRRAComputeHouseholds.share 1 θ p₁
            = CRRAComputeHouseholds.share 1 θ p₂) :=
  ⟨sigma_threshold.1, sigma_threshold.2.1⟩

/-- **NEGATIVE.** Zeros are not equilibria: goods excess at a zero
is `p / 2 > 0`. -/
theorem zeros_not_equilibria_NEGATIVE {p : ℝ} (hp : 0 < p)
    (h : exhibitExcess p = 0) :
    goodsExcess p ≠ 0 :=
  ne_of_gt (walras_gap hp h).2

/-- **Non-vacuity witness.** Stage 1283 `multiplicity_witness`. -/
theorem witness_concrete :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -, -⟩ :=
    multiplicity_witness.2
  exact ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂⟩

end MultiplicityBoundary1283

#print axioms MultiplicityBoundary1283.multiplicity_boundary
#print axioms MultiplicityBoundary1283.curvature_threshold
#print axioms
  MultiplicityBoundary1283.zeros_not_equilibria_NEGATIVE
#print axioms MultiplicityBoundary1283.witness_concrete
