/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HeterogeneousIssuance

/-!
# Heterogeneous agents, joint (Stage 1718)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no separate draft.

**Kill criterion applied.** Deriving the saving profile `s` from
patience/utility, or prices and dividends from clearing against
household demand, inside this tuple would require new supplied
fields joining models the base does not identify. Per the kill
criterion those fields are not introduced and no unidentified tuples
are conjoined (in particular the firm-technology and welfare legs of
draft Stage 1661 are not re-conjoined here): every headline leg
lives on the one heterogeneous tuple `(s, x, A, D, g, σ, c)`, and
the label is PARTIAL.

**Headline.** `heterogeneous_agents_joint_PARTIAL`: at one
heterogeneous tuple the wealth-weighted aggregate `B s x` lies
between the type bounds, the units market clears at
`Q = B s x * D / (1 - B s x)` and that clearing value is the unique
one, post-trade owner shares form a distribution, and the access
institution floors every household's next share. Composes Stage 356
`HeterogeneousIssuance.B_ge`, `B_le`, `clearing_exists`,
`clearing_unique`, `post_sum`, `post_nonneg`, `floor_every_step`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Saving rates `s`, wealth shares `x`, bounds `lo, hi`, dividends `D`, issuance `g, σ, c`, access set `A` | Supplied; `s` is not derived from patience/utility here |
| `B s x ∈ [lo, hi]`; clearing at the Stage 356 value and its uniqueness; post-trade shares a distribution; next-share floor | Derived in-proof from the named Stage 356 theorems |
| One common fixed point deriving `s, x, p, w, D` jointly; identification with the Stage 1656 tuple | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** A household saving at a rate different from the
aggregate does not consume in proportion to its wealth share
(Stage 356 `consumption_share_iff`): the representative-household
link fails exactly where heterogeneity bites.

**Non-vacuity.** Two households saving `1 / 2` and `1 / 4` at equal
wealth shares give `B = 3 / 8` and unique clearing value `3` at
dividends `5`.

**Status: PARTIAL (COMPOSE). Heterogeneous clearing, uniqueness,
distribution and floor at one tuple proved; derivation of `s` and
joint fixed point not claimed.**
-/

namespace HeterogeneousAgentsJoint

/-- **Headline (COMPOSE, PARTIAL).** Aggregate bounds, clearing and
its uniqueness, post-trade distribution and access floor, all at
the same heterogeneous tuple. -/
theorem heterogeneous_agents_joint_PARTIAL
    {H : Type*} [Fintype H] [DecidableEq H]
    (s x : H → ℝ) (lo hi D g σ c : ℝ) (A : Finset H)
    (hlo : ∀ h, lo ≤ s h) (hhi : ∀ h, s h ≤ hi) (hhi1 : hi < 1)
    (hs0 : ∀ h, 0 ≤ s h) (hx0 : ∀ h, 0 ≤ x h)
    (hxsum : ∑ h, x h = 1) (hBne : HeterogeneousIssuance.B s x ≠ 0)
    (hg : 0 < g) (hσ : σ ≤ 1) :
    (lo ≤ HeterogeneousIssuance.B s x ∧
      HeterogeneousIssuance.B s x ≤ hi) ∧
    HeterogeneousIssuance.B s x *
        (HeterogeneousIssuance.B s x * D /
          (1 - HeterogeneousIssuance.B s x) + D) =
      HeterogeneousIssuance.B s x * D /
        (1 - HeterogeneousIssuance.B s x) ∧
    (∀ Q : ℝ, HeterogeneousIssuance.B s x * (Q + D) = Q →
      Q = HeterogeneousIssuance.B s x * D /
        (1 - HeterogeneousIssuance.B s x)) ∧
    (∑ h, HeterogeneousIssuance.post s x h = 1) ∧
    (∀ h, 0 ≤ HeterogeneousIssuance.post s x h) ∧
    (∀ h, g * σ * c / (1 + g) ≤
      HeterogeneousIssuance.step g σ c A s x h) := by
  have hBle : HeterogeneousIssuance.B s x ≤ hi :=
    HeterogeneousIssuance.B_le s x hi hhi hx0 hxsum
  have hB1 : HeterogeneousIssuance.B s x < 1 :=
    lt_of_le_of_lt hBle hhi1
  exact ⟨⟨HeterogeneousIssuance.B_ge s x lo hlo hx0 hxsum, hBle⟩,
    HeterogeneousIssuance.clearing_exists
      (HeterogeneousIssuance.B s x) D hB1,
    fun Q hQ => HeterogeneousIssuance.clearing_unique
      (HeterogeneousIssuance.B s x) Q D hB1 hQ,
    HeterogeneousIssuance.post_sum s x hBne,
    HeterogeneousIssuance.post_nonneg s x hs0 hx0,
    HeterogeneousIssuance.floor_every_step g σ c A s x hg hσ hs0 hx0⟩

/-- **NEGATIVE.** Off-aggregate saving breaks the
consumption-share/wealth-share equality. -/
theorem consumption_share_not_wealth_share_NEGATIVE
    {H : Type*} [Fintype H] [DecidableEq H]
    (s x : H → ℝ) (k : H) (hxk : x k ≠ 0)
    (hB : 1 - HeterogeneousIssuance.B s x ≠ 0)
    (hne : s k ≠ HeterogeneousIssuance.B s x) :
    (1 - s k) * x k / (1 - HeterogeneousIssuance.B s x) ≠ x k := by
  intro heq
  exact hne
    ((HeterogeneousIssuance.consumption_share_iff s x k hxk hB).mp heq)

/-- **Non-vacuity witness.** Distinct type rates, aggregate `3 / 8`,
unique clearing value `3` at dividends `5`. -/
theorem witness_concrete :
    ∃ (s x : Fin 2 → ℝ),
      s 0 ≠ s 1 ∧ HeterogeneousIssuance.B s x = 3 / 8 ∧
      ∀ Q : ℝ, HeterogeneousIssuance.B s x * (Q + 5) = Q → Q = 3 := by
  have hB : HeterogeneousIssuance.B ![1 / 2, 1 / 4] ![1 / 2, 1 / 2] =
      3 / 8 := by
    norm_num [HeterogeneousIssuance.B, Fin.sum_univ_two]
  refine ⟨![1 / 2, 1 / 4], ![1 / 2, 1 / 2], by norm_num, hB, ?_⟩
  intro Q hQ
  have h := HeterogeneousIssuance.clearing_unique
    (HeterogeneousIssuance.B ![1 / 2, 1 / 4] ![1 / 2, 1 / 2]) Q 5
    (by rw [hB]; norm_num) hQ
  rw [hB] at h
  rw [h]; norm_num

end HeterogeneousAgentsJoint

#print axioms
  HeterogeneousAgentsJoint.heterogeneous_agents_joint_PARTIAL
#print axioms
  HeterogeneousAgentsJoint.consumption_share_not_wealth_share_NEGATIVE
#print axioms HeterogeneousAgentsJoint.witness_concrete
