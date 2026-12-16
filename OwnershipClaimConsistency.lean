/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CreditorPriority

/-!
# Ownership claim consistency (Stage 1545)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1545: `OwnershipClaimConsistency`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Prove that total rights, income entitlements and liabilities do not create conflicting or over-issued claims.

Overlap: landed `CreditorPriority`, `PriorityWaterfall`, `ExactClaims` and `OwnershipCertificates` already treat claim priority and consistency; this file is a bridge/interface layer stating the two-claim excess test and joining it to landed absolute priority.

**Results.**

* `excessClaims`
* `consistent_iff`
* `excess_mono_asset`
* `overissued_claims_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** two claim amounts, the underlying asset value, and the priority quantities in the cited leg.
**Derived:** the excess of claims over assets, the consistency threshold, and the NEGATIVE.

**Built on.** `CreditorPriority`: `CreditorPriority.absolute_priority`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that consistent claims are legally valid, that asset value is observable, or that priority order is just. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipClaimConsistency

noncomputable section

def excessClaims (claim₁ claim₂ asset : ℝ) : ℝ := claim₁ + claim₂ - asset

theorem consistent_iff (claim₁ claim₂ asset : ℝ) :
    excessClaims claim₁ claim₂ asset ≤ 0 ↔ claim₁ + claim₂ ≤ asset := by
  unfold excessClaims
  constructor <;> intro h <;> linarith

theorem excess_mono_asset (claim₁ claim₂ a₁ a₂ : ℝ) (h : a₁ ≤ a₂) :
    excessClaims claim₁ claim₂ a₂ ≤ excessClaims claim₁ claim₂ a₁ := by
  unfold excessClaims; linarith

/-- NEGATIVE: two claims of 60 against an asset of 100 over-issue by 20;
each claim alone looks payable, jointly they are not. -/
theorem overissued_claims_NEGATIVE :
    excessClaims 60 60 100 = 20 ∧ 0 < excessClaims 60 60 100 ∧
    (60 : ℝ) ≤ 100 := by
  unfold excessClaims; norm_num

/-- Cited landed leg: if the junior class receives anything, the senior
claim is paid in full (`CreditorPriority.absolute_priority`). -/
theorem cited_leg {r Ps Pj : ℝ}
    (h : 0 < min Pj (max (r - Ps) 0)) : min Ps r = Ps :=
  CreditorPriority.absolute_priority h

theorem headline {r Ps Pj : ℝ} (h : 0 < min Pj (max (r - Ps) 0))
    (claim₁ claim₂ asset : ℝ) :
    (excessClaims claim₁ claim₂ asset ≤ 0 ↔ claim₁ + claim₂ ≤ asset) ∧
    min Ps r = Ps :=
  ⟨consistent_iff claim₁ claim₂ asset, cited_leg h⟩

theorem witness_concrete :
    excessClaims 40 50 100 = -10 ∧ excessClaims 40 50 100 ≤ 0 := by
  unfold excessClaims; norm_num

#print axioms OwnershipClaimConsistency.excessClaims
#print axioms OwnershipClaimConsistency.consistent_iff
#print axioms OwnershipClaimConsistency.excess_mono_asset
#print axioms OwnershipClaimConsistency.overissued_claims_NEGATIVE
#print axioms OwnershipClaimConsistency.cited_leg
#print axioms OwnershipClaimConsistency.headline
#print axioms OwnershipClaimConsistency.witness_concrete

end

end OwnershipClaimConsistency
