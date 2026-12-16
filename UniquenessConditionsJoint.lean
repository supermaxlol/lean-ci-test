/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointUnique
import IntegratedStability

/-!
# Uniqueness conditions, joint (Stage 1717)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no separate draft.

**Kill criterion applied.** Uniqueness of the full Stage 1656 joint
tuple would require a new supplied identification field joining this
stationary chosen-labour economy to that tuple. Per the kill
criterion that field is not introduced and no unidentified tuples are
conjoined: the headline is uniqueness of two candidate pairs inside
one economy at one parameter set, and the label is PARTIAL.

**Headline.** `joint_uniqueness_conditions_PARTIAL`: at fixed
parameters, any two positive capital intensities with labour totals
each satisfying the patient holder's Euler condition and the labour
fixed point coincide, by Stage 977 `JointUnique.unique` applied to
each candidate. The conditions are sufficient exactly as in the
base; no necessity is claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `α, A, β, δ, φ, Lw` and both candidate pairs `(k, L)`, `(k', L')` with Euler and labour fixed-point equations | Supplied (Stage 977 hypotheses) |
| `k = k'` and `L = L'`, each pinned to the unique stationary pair | Derived in-proof from `JointUnique.unique` |
| Identification with the Stage 1656 compute tuple / Stage 1024 economy; uniqueness of the full joint tuple; necessity of the conditions | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** At full sale (`lam = 1`) with equal saving fractions
every simplex split is stationary (Stage 1016
`IntegratedStability.lambda_one_continuum`), so distinct splits are
distinct stationary distributions: uniqueness fails outside the
`lam < 1` / distinct-fraction regime.

**Non-vacuity.** At `α = β = δ = 1 / 2`, `A = 1` the pinned stock
`kstar_d` is positive and satisfies the Euler condition
(`DepreciationGolden.kstar_d_pos`, `golden_rule_d`).

**Status: PARTIAL (COMPOSE). Two-candidate uniqueness inside one
economy proved; full joint-tuple uniqueness not claimed.**
-/

namespace UniquenessConditionsJoint

/-- **Headline (COMPOSE, PARTIAL).** Two candidate stationary pairs
at the same parameters, each satisfying the Euler condition and the
labour fixed point, are equal. -/
theorem joint_uniqueness_conditions_PARTIAL
    (α A β δ φ Lw k L k' L' : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hφ : 0 < φ) (hk : 0 < k) (hk' : 0 < k')
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hR' : β * DepreciationGolden.rgross α A δ k' = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (hL' : L' = Lw + LabourChoice.lstar (WageGrant.wage α A k')
      ((DepreciationGolden.rgross α A δ k' - 1) * k' * L') φ) :
    k = k' ∧ L = L' := by
  obtain ⟨hk_eq, hL_eq⟩ := JointUnique.unique α A β δ φ Lw k L
    hα hα1 hA hβ hβ1 hδ0 hφ hk hR hL
  obtain ⟨hk'_eq, hL'_eq⟩ := JointUnique.unique α A β δ φ Lw k' L'
    hα hα1 hA hβ hβ1 hδ0 hφ hk' hR' hL'
  exact ⟨hk_eq.trans hk'_eq.symm, hL_eq.trans hL'_eq.symm⟩

/-- **NEGATIVE.** Full sale with equal saving fractions: two distinct
simplex splits are both stationary, so uniqueness fails there. -/
theorem equal_fractions_full_sale_not_unique_NEGATIVE {I : Type*}
    [Fintype I] (γ' c : ℝ) (hγ' : 0 ≤ γ') (hc : 0 < c)
    (y z : I → ℝ) (hy : VotedOwnership.Simplex y)
    (hz : VotedOwnership.Simplex z) (hyz : y ≠ z) :
    ConstrainedShares.stepK γ' 1 (fun _ => c) y = y ∧
    ConstrainedShares.stepK γ' 1 (fun _ => c) z = z ∧ y ≠ z :=
  ⟨IntegratedStability.lambda_one_continuum γ' c hγ' hc y hy,
    IntegratedStability.lambda_one_continuum γ' c hγ' hc z hz, hyz⟩

/-- **Non-vacuity witness.** The pinned stock at concrete parameters
is positive and Euler-satisfying, so the candidate class is
inhabited. -/
theorem witness_concrete :
    ∃ k : ℝ, 0 < k ∧
      (1 / 2 : ℝ) * DepreciationGolden.rgross (1 / 2) 1 (1 / 2) k
        = 1 :=
  ⟨DepreciationGolden.kstar_d (1 / 2) 1 (1 / 2) (1 / 2),
    DepreciationGolden.kstar_d_pos _ _ _ _ (by norm_num) one_pos
      (by norm_num) (by norm_num) (by norm_num),
    DepreciationGolden.golden_rule_d _ _ _ _ (by norm_num)
      (by norm_num) one_pos (by norm_num) (by norm_num)
      (by norm_num)⟩

end UniquenessConditionsJoint

#print axioms
  UniquenessConditionsJoint.joint_uniqueness_conditions_PARTIAL
#print axioms
  UniquenessConditionsJoint.equal_fractions_full_sale_not_unique_NEGATIVE
#print axioms UniquenessConditionsJoint.witness_concrete
