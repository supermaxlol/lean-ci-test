/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnershipShareMap
import VotedOwnership

/-!
# General ownership rights (Stage 1744)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** Ownership rights in the base are general over the
issuance rule: for any constitution with voted mixing weight
`lamUsed con x`, any issuance rate `γi ≥ 0` and any current shares
on the simplex, the successor shares are on the simplex with the
derived equal-part floor, strictly positive for every holder iff
issuance is positive and the rule is not pure pro-rata
(`general_ownership_rights_PARTIAL`, base
`OwnershipShareMap.successor_simplex_floor`). The underlying
one-parameter family is general in `lam ∈ [0, 1]`: simplex
preservation and strict positivity at `lam < 1`
(`VotedOwnership.issue_simplex`, `equal_part_positive`).

**Kill criterion applied.** The constitution, its bounds, the
issuance rate and current shares are supplied; deriving the
constitution/rule from ballot equilibrium at derived shares, or
ownership rights beyond share claims (control, transfer,
enforcement rights as separate objects), would need new supplied
fields. Per the kill criterion this stage stops at PARTIAL: rights
here are share/floor/positivity rights, not a general rights bundle.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, constitution + bounds, issuance `γi`, current shares `x` | Supplied |
| Successor shares on simplex; derived floor; positivity iff `γi > 0 ∧ lamUsed < 1` | Derived (`successor_simplex_floor`) |
| Rule/constitution derived; control/transfer/enforcement rights; price of rights | Not claimed; PARTIAL residual |

**NEGATIVE.** `pro_rata_no_rights_NEGATIVE`: at `lam = 1` issuance
freezes shares exactly (`VotedOwnership.issue_one`), so an assetless
holder stays assetless — ownership rights do not broaden under
pure pro-rata issuance, however large `γi`.

**Non-vacuity.** `witness_concrete`: base share-map witness —
successor shares `(3 / 8, 5 / 8)` from `(1 / 2, 1 / 2)` at
`γi = 1 / 4`, on the simplex.

**Status: PARTIAL (BRIDGE). Rule-general share rights at supplied
constitution/issuance; derived constitution and non-share rights
remain open.**
-/

namespace GeneralOwnershipRights

/-- **Headline (BRIDGE, PARTIAL).** Successor ownership shares:
simplex, derived floor, positivity exactly when issuance is
positive and the voted rule is not pure pro-rata (base
`successor_simplex_floor`). -/
theorem general_ownership_rights_PARTIAL {I κ J : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [DecidableEq J] [Nonempty I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ con.lo) (hlo1 : con.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor par con γi x) ∧
      (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed con x) * γi
            / (Fintype.card I : ℝ) / (1 + γi)
          ≤ OwnershipShareMap.shareSuccessor par con γi x i) ∧
      (0 < γi → GovernanceFeedbackAndAmendment.lamUsed con x < 1 →
        ∀ i, 0 < OwnershipShareMap.shareSuccessor par con γi x i) := by
  obtain ⟨h1, h2, -, h4⟩ :=
    OwnershipShareMap.successor_simplex_floor par V con hlo0 hlo1 γi
      hγi x hx
  exact ⟨h1, h2, h4⟩

/-- **Rule family leg.** For every mixing weight `lam ∈ [0, 1]`
issuance preserves the simplex, and at `lam < 1` with positive
issuance every holder's share is strictly positive
(`VotedOwnership.issue_simplex`, `equal_part_positive`). -/
theorem general_issuance_rule_PARTIAL {I : Type*} [Fintype I]
    [Nonempty I] (γ lam : ℝ) (s : I → ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hs : VotedOwnership.Simplex s) :
    VotedOwnership.Simplex (VotedOwnership.issue γ lam s) ∧
      ∀ i, 0 < VotedOwnership.issue γ lam s i :=
  ⟨VotedOwnership.issue_simplex γ lam s hγ.le hl0 hl1.le hs,
    fun i => VotedOwnership.equal_part_positive γ lam s hγ hl0 hl1
      hs.1 i⟩

/-- **NEGATIVE.** Pure pro-rata issuance freezes shares: an assetless
holder remains assetless at any issuance rate
(`VotedOwnership.issue_one`). -/
theorem pro_rata_no_rights_NEGATIVE {I : Type*} [Fintype I]
    (γ : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (i : I) (hi : s i = 0) :
    VotedOwnership.issue γ 1 s i = 0 := by
  rw [VotedOwnership.issue_one γ s hγ]; exact hi

/-- **Non-vacuity witness.** Successor shares `(3 / 8, 5 / 8)` from
`(1 / 2, 1 / 2)` (base `share_map_witness`). -/
theorem witness_concrete :
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4) ![1 / 2, 1 / 2]
      = ![3 / 8, 5 / 8] ∧
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  ⟨OwnershipShareMap.share_map_witness.2.2.2.2.2.2.2.1,
    OwnershipShareMap.share_map_witness.2.2.1⟩

end GeneralOwnershipRights

#print axioms GeneralOwnershipRights.general_ownership_rights_PARTIAL
#print axioms GeneralOwnershipRights.general_issuance_rule_PARTIAL
#print axioms GeneralOwnershipRights.pro_rata_no_rights_NEGATIVE
#print axioms GeneralOwnershipRights.witness_concrete
