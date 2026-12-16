/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import ComparativeFinancialArchitecture

/-!
# Mixed ownership regime (Stage 1450)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1450: `MixedOwnershipRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Private, cooperative or mutual, and public productive ownership
coexist. A household claim is the sum of its three components, and
the sector shares of surplus sum to one in the matched layer. The
economic content is diversification with limits: a shock that
destroys one sector's component costs a household exactly that
component and no more, so the loss is bounded by the sector's share
of its claim -- but a common shock to all three sectors is not
diversified at all, and a mixed regime whose components are each
below the floor can still clear it only by their sum. Both sides are
proved, so mixture is neither assumed protective nor assumed fragile.

**Results.**

* `claim_decomposition`: the household claim is exactly the sum of private, cooperative and public components.
* `sector_total`: sector shares summing to one distribute exactly the surplus.
* `single_sector_shock_bound`: losing the private component costs exactly that component, and the remaining claim is the other two components.
* `floor_by_sum`: the floor can clear by the sum while every single component is below it, in the stated form.
* `common_shock_not_diversified_NEGATIVE (NEGATIVE)`: a common proportional shock scales the whole claim; at stated numbers the claim falls below the floor although three sectors are present.
* `mixed_ownership_regime (headline)`: decomposition, sector total and shock bound joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the three sector components of a household claim, sector shares of surplus, the surplus and the stated floor. No legal form, governance rule or entry condition for any sector is supplied.
**Derived:** the mixed claim and its decomposition, the sector total, the single-sector shock loss, the floor-by-sum form, the common-shock scaling, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; neighbouring draft stages 1447--1449 and 1451 are prose-cited only, not imported.

**Status: PARTIAL.** The three-component stated-numbers layer is complete as stated. Not yet joined: interaction between sectors through prices and investment, conversion of claims between sectors, governance differences between private, cooperative and public holders, and general-equilibrium closure.

**Not claimed.** No claim that mixture is optimal, stable or politically durable, that sector shocks are independent in any real economy, or any number about a real cooperative, mutual or public body.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`ComparativeFinancialArchitecture.mixed_architecture_construction`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace MixedOwnershipRegime

noncomputable section

/-- Household claim from private, cooperative and public components. -/
def mixedClaim (p q u : ℝ) : ℝ := p + q + u

theorem claim_decomposition (p q u : ℝ) :
    mixedClaim p q u = p + q + u := rfl

theorem sector_total (sp sq su Y : ℝ) (hs : sp + sq + su = 1) :
    sp * Y + sq * Y + su * Y = Y := by
  have h : (sp + sq + su) * Y = Y := by rw [hs, one_mul]
  linarith [h]

theorem single_sector_shock_bound (p q u : ℝ) :
    mixedClaim p q u - mixedClaim 0 q u = p ∧
    mixedClaim 0 q u = q + u := by
  unfold mixedClaim
  constructor <;> ring

theorem floor_by_sum {p q u f : ℝ} (hp : p < f) (hq : q < f)
    (hu : u < f) (hsum : f ≤ p + q + u) :
    p < f ∧ q < f ∧ u < f ∧ f ≤ mixedClaim p q u := by
  exact ⟨hp, hq, hu, hsum⟩

/-- NEGATIVE: three sectors do not diversify a common shock. -/
theorem common_shock_not_diversified_NEGATIVE :
    mixedClaim 10 10 10 = 30 ∧ mixedClaim 5 5 5 = 15 ∧
    mixedClaim 5 5 5 < 20 ∧ (20 : ℝ) ≤ mixedClaim 10 10 10 := by
  unfold mixedClaim
  norm_num

theorem common_shock_scales_claim (p q u t : ℝ) :
    mixedClaim (t * p) (t * q) (t * u) = t * mixedClaim p q u := by
  unfold mixedClaim
  ring

theorem mixed_ownership_regime (p q u sp sq su Y : ℝ)
    (hs : sp + sq + su = 1) :
    mixedClaim p q u = p + q + u ∧
    sp * Y + sq * Y + su * Y = Y ∧
    mixedClaim p q u - mixedClaim 0 q u = p := by
  exact ⟨rfl, sector_total sp sq su Y hs,
    (single_sector_shock_bound p q u).1⟩

theorem witness_concrete :
    mixedClaim 12 9 9 = 30 ∧ mixedClaim 0 9 9 = 18 ∧
    (20 : ℝ) ≤ mixedClaim 12 9 9 := by
  unfold mixedClaim
  norm_num

#print axioms MixedOwnershipRegime.mixedClaim
#print axioms MixedOwnershipRegime.claim_decomposition
#print axioms MixedOwnershipRegime.sector_total
#print axioms MixedOwnershipRegime.single_sector_shock_bound
#print axioms MixedOwnershipRegime.floor_by_sum
#print axioms MixedOwnershipRegime.common_shock_not_diversified_NEGATIVE
#print axioms MixedOwnershipRegime.common_shock_scales_claim
#print axioms MixedOwnershipRegime.mixed_ownership_regime
#print axioms MixedOwnershipRegime.witness_concrete


end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ComparativeFinancialArchitecture.mixed_architecture_construction`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀
  (s : ComparativeFinancialArchitecture.ArchitectureSystem),
  ComparativeFinancialArchitecture.weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput =
      s.mixedWeight * s.ownershipOutput + (1 - s.mixedWeight) * s.debtOutput ∧
    (∀ (ownershipValue debtValue : ℝ),
        ComparativeFinancialArchitecture.weightedMixOf 0 ownershipValue debtValue = debtValue) ∧
      (∀ (ownershipValue debtValue : ℝ),
          ComparativeFinancialArchitecture.weightedMixOf 1 ownershipValue debtValue = ownershipValue) ∧
        (0 ≤ s.mixedWeight →
            s.mixedWeight ≤ 1 →
              s.debtOutput ≤ s.ownershipOutput →
                s.debtOutput ≤
                    ComparativeFinancialArchitecture.weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput ∧
                  ComparativeFinancialArchitecture.weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput ≤
                    s.ownershipOutput) ∧
          ComparativeFinancialArchitecture.weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput - s.debtOutput =
              s.mixedWeight * ComparativeFinancialArchitecture.outputGap s ∧
            s.ownershipOutput -
                ComparativeFinancialArchitecture.weightedMixOf s.mixedWeight s.ownershipOutput s.debtOutput =
              (1 - s.mixedWeight) * ComparativeFinancialArchitecture.outputGap s :=
  @ComparativeFinancialArchitecture.mixed_architecture_construction
#print axioms MixedOwnershipRegime.headline_bridge

end MixedOwnershipRegime
