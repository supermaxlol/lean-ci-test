/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution
import OwnershipShareMap

/-!
# Post-wage restated in derived coordinates (Stage 1724)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
income, wealth or share object and imports no separate draft.

**Headline.** `post_wage_derived_coordinates_PARTIAL` restates
Stage 1662 `post_wage_regime_restriction` with the ownership
distribution substituted by the derived successor shares
`θ = OwnershipShareMap.shareSuccessor par con γi x` and the
ownership floor substituted by the derived equal-part floor
`(1 - lamUsed con x) * γi / card I / (1 + γi)` (Stage 1257
`successor_simplex_floor`): at labour share `0`, income is the
derived share of revenue, total income is revenue, the derived
floor is an income floor, and at zero labour income wealth and
consumption demand are the derived share of profit and of
aggregate demand. Simplex and floor for `θ` are derived, not
supplied hypotheses; the substitution is definitional in the
statement and no second tuple is conjoined.

**Kill criterion applied.** Revenue `R`, profit `π`, prices,
wage shares, and the restriction `lam = 0` itself remain
supplied: deriving automation (`lam = 0`) from firm choice,
revenue/prices at a joint fixed point, or transfers replacing
wages would need new supplied fields. Per the kill criterion
the stage stops at PARTIAL and does not conjoin the Stage 1656
tuple or a post-wage existence leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `par`, validity, constitution bounds, issuance `γi`, current shares `x` on the simplex | Supplied |
| Wage shares `wsh` summing to `1`, revenue `R ≥ 0`, profit `π`, weights `α`, prices `p`, labour incomes `L h = 0` | Supplied; `lam = 0` imposed, not derived |
| Ownership distribution `θ = shareSuccessor par con γi x`, on the simplex | Derived (Stage 1257) |
| Ownership floor `(1 - lamUsed con x) * γi / card I / (1 + γi) ≤ θ i` | Derived (`successor_simplex_floor`) |
| Income `= θ h * R`, total `= R`, derived-floor income bound, wealth `= θ h * π`, demand share | Derived in-proof (Stages 251/250, the Stage 1662 legs, at derived `θ`) |
| Derivation of `lam = 0`, `R`, `π`, prices; joint fixed point; transfers | Not claimed; PARTIAL residual |

**NEGATIVE.** Assetless post-wage household receives zero income
at any positive revenue (Stage 251 `assetless_income`,
Stage 1662 NEGATIVE): derived coordinates
create no claim without an ownership share.

**Non-vacuity.** Successor shares `(3/8, 5/8)` (Stage 1257
witness, via Stage 1668 values recomputed from base) at revenue
`8` give post-wage incomes `3` and `5`, totalling `8`.

**Status: PARTIAL (BRIDGE restatement). Post-wage restriction
at derived ownership shares and derived floor; automation,
revenue and prices still supplied, by the kill criterion.**
-/

namespace PostWageDerivedCoordinates

/-- **Headline (BRIDGE, PARTIAL).** Stage 1662 post-wage
restriction at derived successor ownership shares with the
derived equal-part floor as income floor. -/
theorem post_wage_derived_coordinates_PARTIAL
    {I κ J S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Fintype S]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ con.lo) (hlo1 : con.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x wsh L : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (R π : ℝ) (α p : S → ℝ)
    (hwsum : ∑ h, wsh h = 1) (hR : 0 ≤ R)
    (hw0 : ∀ h, 0 ≤ wsh h) (hL : ∀ h, L h = 0) :
    (∀ h, AutomationOwnership.income wsh
        (OwnershipShareMap.shareSuccessor par con γi x) R 0 h
      = OwnershipShareMap.shareSuccessor par con γi x h * R) ∧
    (∑ h, AutomationOwnership.income wsh
        (OwnershipShareMap.shareSuccessor par con γi x) R 0 h
      = R) ∧
    (∀ h, ((1 - GovernanceFeedbackAndAmendment.lamUsed con x)
          * γi / (Fintype.card I : ℝ) / (1 + γi)) * R
        ≤ AutomationOwnership.income wsh
            (OwnershipShareMap.shareSuccessor par con γi x)
            R 0 h) ∧
    (∀ h, OwnershipDistribution.wealth L
        (OwnershipShareMap.shareSuccessor par con γi x) π h
      = OwnershipShareMap.shareSuccessor par con γi x h * π) ∧
    (∀ h s, OwnershipDistribution.cdDemand α p
        (OwnershipDistribution.wealth L
          (OwnershipShareMap.shareSuccessor par con γi x) π h) s
      = OwnershipShareMap.shareSuccessor par con γi x h
        * OwnershipDistribution.cdDemand α p π s) := by
  obtain ⟨hsimplex, hfloor, -, -⟩ :=
    OwnershipShareMap.successor_simplex_floor par V con hlo0 hlo1
      γi hγi x hx
  set θ := OwnershipShareMap.shareSuccessor par con γi x with hθ
  set m := (1 - GovernanceFeedbackAndAmendment.lamUsed con x) * γi
    / (Fintype.card I : ℝ) / (1 + γi) with hm
  refine ⟨by intro h; simp [AutomationOwnership.income],
    AutomationOwnership.income_total wsh θ R 0 hwsum hsimplex.2,
    by
      intro h
      have h1 := AutomationOwnership.income_floor wsh θ R 0 m h
        le_rfl zero_le_one (hw0 h) hR (hfloor h)
      simpa using h1,
    by intro h; simp [OwnershipDistribution.wealth, hL h],
    by
      intro h s
      have hwealth : OwnershipDistribution.wealth L θ π h
          = θ h * π := by
        simp [OwnershipDistribution.wealth, hL h]
      rw [hwealth]
      exact OwnershipDistribution.pure_capital_consumption
        α p (θ h) π s⟩

/-- **NEGATIVE.** An assetless household receives zero post-wage
income at any positive revenue (Stage 251 `assetless_income` at `lam = 0`). -/
theorem assetless_post_wage_zero_income_NEGATIVE
    {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R : ℝ) (h : H) (hR : 0 < R) (h0 : θ h = 0) :
    AutomationOwnership.income wsh θ R 0 h = 0 ∧
    AutomationOwnership.income wsh θ R 0 h < R := by
  have heq : AutomationOwnership.income wsh θ R 0 h = 0 := by
    rw [AutomationOwnership.assetless_income wsh θ R 0 h h0]
    ring
  exact ⟨heq, by rw [heq]; exact hR⟩

/-- **Non-vacuity witness.** Shares `(3/8, 5/8)` at revenue `8`:
post-wage incomes `3` and `5`, totalling `8`. -/
theorem witness_concrete :
    AutomationOwnership.income ![1 / 2, 1 / 2] ![3 / 8, 5 / 8]
        8 0 0 = 3 ∧
    AutomationOwnership.income ![1 / 2, 1 / 2] ![3 / 8, 5 / 8]
        8 0 1 = 5 ∧
    ∑ h, AutomationOwnership.income ![1 / 2, 1 / 2]
        ![3 / 8, 5 / 8] 8 0 h = 8 := by
  refine ⟨by norm_num [AutomationOwnership.income],
    by norm_num [AutomationOwnership.income], ?_⟩
  norm_num [AutomationOwnership.income, Fin.sum_univ_two]

end PostWageDerivedCoordinates

#print axioms
  PostWageDerivedCoordinates.post_wage_derived_coordinates_PARTIAL
#print axioms
  PostWageDerivedCoordinates.assetless_post_wage_zero_income_NEGATIVE
#print axioms PostWageDerivedCoordinates.witness_concrete
