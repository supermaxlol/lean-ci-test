/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Machine asset ownership and claims (Stage 1453)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 28 (1452--1456), ESC infrastructure for autonomous production, Stage 1453: `MachineAssetOwnershipAndClaims`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

A machine asset produces output `Y`; ownership shares in the asset
determine claims on that output, and a senior lien or encumbrance
`L` is paid before residual owners. When shares sum to one, claims
distribute exactly the residual after the lien; when the lien
exceeds output the residual is negative and no non-negative residual
distribution can pay it, and when stated shares sum above one the
claims exceed the output they claim against. Linking machines,
output and rights is therefore an accounting discipline with exact
failure modes, not a registry entry that creates value by being
recorded.

**Results.**

* `claims_total`: shares summing to one claim exactly the residual `Y - L` in the stated two-holder form.
* `residual_after_lien`: residual is output minus lien, positive exactly when the lien fits inside output.
* `seniority_order`: paying the lien first leaves owners the residual, and lien plus residual is exactly output.
* `claims_exceed_output_NEGATIVE (NEGATIVE)`: shares `3/5` and `3/5` claim `120` against output `100`; a lien of `120` leaves residual `-20`.
* `machine_asset_ownership_and_claims (headline)`: claims total, residual sign and seniority joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** asset output, ownership shares, and the senior lien. No registry, title law, depreciation path or machine identity system is supplied; which physical asset produced the output is a recognition question for Stage 1452.
**Derived:** holder claims, their total at shares summing to one, the residual after senior claims and its sign condition, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250), whose capital-income-share identity is the landed ancestor, and `AutomationOwnership` (Stage 251); neighbouring draft stages 1452 and 1454--1456 are prose-cited only.

**Status: PARTIAL.** The two-holder stated-numbers layer is complete as stated. Not yet joined: many-holder share registers, transfer and inheritance of machine shares, depreciation and replacement of the asset itself, competing liens with stated priority, and legal enforceability of the claim.

**Not claimed.** No claim that recording a share creates or protects value, that any real registry prevents double-claiming, or any number about a real machine, asset or lien.
-/

namespace MachineAssetOwnershipAndClaims

noncomputable section

/-- Residual output after a senior lien. -/
def residual (Y L : ℝ) : ℝ := Y - L

/-- One holder claim: share of the residual. -/
def holderClaim (s Y L : ℝ) : ℝ := s * residual Y L

theorem claims_total (s Y L : ℝ) :
    holderClaim s Y L + holderClaim (1 - s) Y L = residual Y L := by
  unfold holderClaim residual; ring

theorem residual_after_lien (Y L : ℝ) :
    residual Y L = Y - L ∧ (0 < residual Y L ↔ L < Y) := by
  unfold residual
  constructor
  · rfl
  · constructor <;> intro h <;> linarith

theorem seniority_order (Y L : ℝ) :
    L + residual Y L = Y := by
  unfold residual; ring

/-- NEGATIVE: over-issued shares and over-large liens both break
the claim accounting. -/
theorem claims_exceed_output_NEGATIVE :
    holderClaim (3 / 5) 100 0 + holderClaim (3 / 5) 100 0 = 120 ∧
    (100 : ℝ) < 120 ∧ residual 100 120 = -20 ∧ residual 100 120 < 0 := by
  unfold holderClaim residual
  norm_num

theorem machine_asset_ownership_and_claims (s Y L : ℝ) :
    holderClaim s Y L + holderClaim (1 - s) Y L = residual Y L ∧
    L + residual Y L = Y ∧
    (0 < residual Y L ↔ L < Y) := by
  exact ⟨claims_total s Y L, seniority_order Y L,
    (residual_after_lien Y L).2⟩

theorem witness_concrete :
    holderClaim (3 / 5) 110 10 = 60 ∧ holderClaim (2 / 5) 110 10 = 40 ∧
    residual 110 10 = 100 := by
  unfold holderClaim residual
  norm_num

#print axioms MachineAssetOwnershipAndClaims.residual
#print axioms MachineAssetOwnershipAndClaims.holderClaim
#print axioms MachineAssetOwnershipAndClaims.claims_total
#print axioms MachineAssetOwnershipAndClaims.residual_after_lien
#print axioms MachineAssetOwnershipAndClaims.seniority_order
#print axioms MachineAssetOwnershipAndClaims.claims_exceed_output_NEGATIVE
#print axioms MachineAssetOwnershipAndClaims.machine_asset_ownership_and_claims
#print axioms MachineAssetOwnershipAndClaims.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms MachineAssetOwnershipAndClaims.cited_distribution_leg

end

end MachineAssetOwnershipAndClaims
