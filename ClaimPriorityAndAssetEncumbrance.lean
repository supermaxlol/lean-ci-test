/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import PriorityWaterfall

/-!
# Claim priority and asset encumbrance (Stage 1554)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1554: `ClaimPriorityAndAssetEncumbrance`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Formalise priority, security interests, competing rights and claims against productive assets.

Overlap: landed `CreditorPriority` and `PriorityWaterfall` already formalise priority waterfalls; this file is a bridge/interface layer stating senior/junior encumbrance accounting and joining it to the landed waterfall total.

**Results.**

* `seniorPaid`
* `residualAfterSenior`
* `juniorPaid`
* `junior_le_residual`
* `residual_nonneg`
* `junior_wiped_out_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** senior and junior claims, asset resources, and the claim list and capacity in the cited leg.
**Derived:** senior payment, residual after senior claims, junior payment bound, and the NEGATIVE.

**Built on.** `PriorityWaterfall`: `PriorityWaterfall.total_priority`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that priority order is fair, that encumbered assets can be seized without cost, or that junior claims are worthless. Witness numbers are stated numbers, not measurements.
-/

namespace ClaimPriorityAndAssetEncumbrance

noncomputable section

def seniorPaid (senior resources : ℝ) : ℝ := min senior resources

def residualAfterSenior (senior resources : ℝ) : ℝ :=
  max (resources - senior) 0

def juniorPaid (senior junior resources : ℝ) : ℝ :=
  min junior (residualAfterSenior senior resources)

theorem junior_le_residual (senior junior resources : ℝ) :
    juniorPaid senior junior resources ≤
      residualAfterSenior senior resources := by
  unfold juniorPaid
  exact min_le_right junior (residualAfterSenior senior resources)

theorem residual_nonneg (senior resources : ℝ) :
    0 ≤ residualAfterSenior senior resources := by
  unfold residualAfterSenior
  exact le_max_right (resources - senior) 0

/-- NEGATIVE: when resources fall short of the senior claim, the junior
claim receives nothing despite being a valid stated claim. -/
theorem junior_wiped_out_NEGATIVE :
    seniorPaid 100 80 = 80 ∧ juniorPaid 100 50 80 = 0 ∧
    residualAfterSenior 100 80 = 0 := by
  unfold juniorPaid residualAfterSenior seniorPaid; norm_num

/-- Cited landed leg: priority payments over a claim list total the
smaller of capacity and total claims
(`PriorityWaterfall.total_priority`), cited whole. -/
theorem cited_leg (claims : List ℝ) (capacity : ℝ)
    (hr : 0 ≤ capacity) (hP : ∀ P ∈ claims, 0 ≤ P) :
    (PriorityWaterfall.pay claims capacity).sum =
      min capacity claims.sum :=
  PriorityWaterfall.total_priority claims capacity hr hP

theorem headline (senior junior resources capacity : ℝ)
    (claims : List ℝ) (hr : 0 ≤ capacity)
    (hP : ∀ P ∈ claims, 0 ≤ P) :
    juniorPaid senior junior resources ≤
      residualAfterSenior senior resources ∧
    (PriorityWaterfall.pay claims capacity).sum =
      min capacity claims.sum :=
  ⟨junior_le_residual senior junior resources,
   cited_leg claims capacity hr hP⟩

theorem witness_concrete :
    seniorPaid 60 100 = 60 ∧ residualAfterSenior 60 100 = 40 ∧
    juniorPaid 60 50 100 = 40 := by
  unfold juniorPaid residualAfterSenior seniorPaid; norm_num

#print axioms ClaimPriorityAndAssetEncumbrance.seniorPaid
#print axioms ClaimPriorityAndAssetEncumbrance.residualAfterSenior
#print axioms ClaimPriorityAndAssetEncumbrance.juniorPaid
#print axioms ClaimPriorityAndAssetEncumbrance.junior_le_residual
#print axioms ClaimPriorityAndAssetEncumbrance.residual_nonneg
#print axioms ClaimPriorityAndAssetEncumbrance.junior_wiped_out_NEGATIVE
#print axioms ClaimPriorityAndAssetEncumbrance.cited_leg
#print axioms ClaimPriorityAndAssetEncumbrance.headline
#print axioms ClaimPriorityAndAssetEncumbrance.witness_concrete

end

end ClaimPriorityAndAssetEncumbrance
