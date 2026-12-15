/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstrainedShares
import VotedOwnership
import GrantSaving
import PatienceConverge
import OwnerWeights
import UnequalPatienceComputeVoting
import ManySaverBoundary
import ManySaverInvariant
import OwnershipShareMap
import FixedPointTheorems.brouwer

/-!
# Issuance floor fixed point (Stage 1285)

The roadmap sentence for this stage was: interior stationary shares
exist iff the issuance floor binds all types. That sentence is false
as literally stated, and this stage proves the corrected version.
Equal patience gives interior stationary shares with no floor at all,
so "only if" fails. And the floor never literally binds at an
interior stationary point: every share is strictly above the floor,
because the saving term is positive; equality holds only for a type
with `β i * x i = 0`. "Floor binds" is therefore retired in favour of
"the grant leg is active: `γ > 0 ∧ lam < 1`".

For a constant rule `(γ, lam)` the existence, uniqueness,
convergence and interiority theory was already complete (Stages 885,
967–992, 1181, 1259); this stage assembles the exact iff and does
not re-prove any of it. The genuinely open piece, named open in
Stage 1228's header, is the endogenous-rule fixed point
`x = stepK γ (votedRule lo x x) β x`: the stationary split must vote
for the rule that sustains it. That characterisation, its failure
with two holders, the failure of the Kakutani route for the exact
ballot, and a smoothed-vote Brouwer existence are the new content.

**Supplied:** the patience profile `β`, constant issue size `γ`, the
ballot low rule `lo`, vote weights (shares, or capped weights in the
joined form), and for the smoothed leg a supplied continuous rule
map `lamOf` with values in `[lo, 1]` — smoothing is a design choice,
labelled as such. **Derived:** everything below.

* `interior_stationary_iff_constant_rule` (headline correction):
  an interior stationary split exists iff patience is equal or the
  grant leg is active. Scope: the issuance instrument only. A levy
  `τ > 0` is a second route to interiority even at `lam = 1`
  (Stage 1261 `LeviesAndInheritance.levy_interior_limit`), cited as
  a boundary, so the iff is not "floor or nothing" across
  instruments.
* `unique_stationary_iff`: with at least two holders, the stationary
  split on the simplex is unique iff the grant leg is active.
* `floor_never_binds_interior` (NEGATIVE): at an interior stationary
  split every share is strictly above the equal-part floor;
  `floor_eq_iff` gives equality exactly when `β i * x i = 0`.
* `governance_fixed_point_iff` (headline): with unequal patience,
  `γ > 0`, `0 ≤ lo < 1`, and `ss` the unique grant split at
  `lam = lo`, an interior endogenous-rule steady state exists iff
  `above ss ss < below ss ss` — the grant split itself votes for the
  grant rule — and then it is `ss`, uniquely.
  `capped_governance_fixed_point` is the joined Stage 1257 form
  under a non-binding vote cap.
* `pure_fixed_point_may_not_exist` (NEGATIVE): the Fin 2 witness
  `β = ![1/2, 5/6]`, `γ = 1/3`, `lo = 0` has grant split
  `![1/4, 3/4]`, which votes pro rata, so no interior governance
  steady state exists despite the active grant leg. With two
  holders and share weights the grant rule can never win strictly;
  an interior governance steady state needs at least three holders
  or non-share weights.
* `mixed_correspondence_not_closed_graph` (NEGATIVE): the natural
  mixed ballot correspondence has no closed graph, so Kakutani does
  not apply to the exact vote. The discontinuity is the
  equal-share membership filter, not the ballot.
* `smoothed_vote_fixed_point`: a supplied continuous rule map into
  `[lo, 1]` has a stationary split by Brouwer on the simplex
  (Stage 1277 toolkit). Interiority only under the named extra
  hypothesis that the rule at the fixed point is below one; exact
  vote consistency in any smoothing limit is not claimed, and the
  NEGATIVE above is why.
* `governance_witness_fin3`: the Fin 3 witness
  `β = ![5/6, 1/2, 1/2]`, `γ = 36/19`, `lo = 0`,
  `ss = ![2/5, 3/10, 3/10]` satisfies every hypothesis of the
  headline and is a genuine interior governance fixed point.
  `equal_patience_counterexample` is the explicit failure of the
  roadmap's "only if".

**Built on.** Stage 882 (`VotedOwnership.issue`, `below`, `above`,
`votedRule`, `equal_part_floor`, `equal_part_positive`), Stage 885
(`GrantSaving.stationary_exists`), Stage 909
(`ConstrainedShares.stepK`), Stages 967–992
(`ManySaverBoundary.issue_id`/`not_unique`,
`ManySaverInvariant.exists_unique_fixed`,
`PatienceConverge.joint_converges`), Stage 1122
(`OwnerWeights.interior_stationary_iff`), Stage 1228
(`UnequalPatienceComputeVoting.no_interior_governance_steady_state`),
Stage 1257 (`OwnershipShareMap.shareSuccessor`,
`lamUsed_agreement`), Stage 1277
(`brouwer_fixed_point`,
Stage 1277 interface form; the toolkit module itself cannot be
imported here because its `SetValuedGND` lineage duplicates the
copy already carried by the Stage 1257 chain).

**Status: PARTIAL.** Constant `(γ, lam)` throughout: the joined
economy's issuance rate is state-dependent (Stage 1257 `gammaIOf`)
and date-varying grant-regime convergence remains open
(Stages 1259, 1263), so nothing here is silently transferred to
that regime. The smoothed rule is supplied, not derived from
ballots; the exact ballot may have no pure fixed point and its
mixed correspondence has no closed graph.

**Not claimed.** A designed minimum-share floor with projection
(no such object exists in the base; that would be a different
stage), strategic voting, vote consistency of smoothing limits,
or any number about a real economy.
-/

open Finset Filter Topology

namespace IssuanceFloorFixedPoint

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The equal-part floor at constant rule `(γ, lam)`. -/
noncomputable def floorOf (γ lam : ℝ) : ℝ :=
  (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)

#print axioms IssuanceFloorFixedPoint.floorOf

/-- **Headline correction: interior stationary shares at a constant
rule exist iff patience is equal or the grant leg is active.**
The roadmap's "iff the floor binds" is false in both directions as
stated: equal patience needs no floor, and the floor never binds
at an interior point (`floor_never_binds_interior`). Issuance
instrument only; a positive levy is a second route (Stage 1261). -/
theorem interior_stationary_iff_constant_rule
    (γ lam : ℝ) (β : I → ℝ)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hβ : ∀ i, 0 < β i) :
    (∃ x : I → ℝ, VotedOwnership.Simplex x ∧ (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK γ lam β x = x) ↔
      (∀ i j, β i = β j) ∨ (0 < γ ∧ lam < 1) := by
  constructor
  · rintro ⟨x, hx, hxpos, hfix⟩
    by_cases hgrant : 0 < γ ∧ lam < 1
    · exact Or.inr hgrant
    · left
      have hcase : γ = 0 ∨ lam = 1 := by
        by_contra h
        push Not at h
        exact hgrant ⟨lt_of_le_of_ne hγ (Ne.symm h.1),
          lt_of_le_of_ne hl1 h.2⟩
      have hsave : ConstrainedShares.saveStep β x = x := by
        have h := hfix
        unfold ConstrainedShares.stepK at h
        rw [ManySaverBoundary.issue_id γ lam _ (by linarith) hcase]
          at h
        exact h
      have hstep1 : ConstrainedShares.stepK γ 1 β x = x := by
        unfold ConstrainedShares.stepK
        rw [OwnerWeights.issue_one γ (by linarith), hsave]
      exact (OwnerWeights.interior_stationary_iff (β := β) (x := x)
        hβ hxpos hx.2 hγ).1 hstep1
  · rintro (heq | ⟨hγpos, hlam⟩)
    · -- Equal patience: the uniform split is interior stationary.
      obtain ⟨i0⟩ := ‹Nonempty I›
      have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
        VotedOwnership.card_pos_real
      refine ⟨fun _ => 1 / (Fintype.card I : ℝ),
        ⟨fun _ => div_nonneg zero_le_one hn.le, ?_⟩,
        fun _ => div_pos one_pos hn, ?_⟩
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      · funext i
        have hsum : ∑ j, β j * (1 / (Fintype.card I : ℝ)) = β i := by
          have h1 : ∑ j : I, (1 / (Fintype.card I : ℝ)) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
          have h2 : ∑ j, β j * (1 / (Fintype.card I : ℝ))
              = ∑ j, β i * (1 / (Fintype.card I : ℝ)) :=
            Finset.sum_congr rfl fun j _ => by rw [heq j i]
          rw [h2, ← Finset.mul_sum, h1, mul_one]
        unfold ConstrainedShares.stepK ConstrainedShares.saveStep
          VotedOwnership.issue
        rw [hsum]
        have hβi : β i ≠ 0 := (hβ i).ne'
        have hγ1 : (1 : ℝ) + γ ≠ 0 := by linarith
        field_simp [hβi, hn.ne', hγ1] <;> ring
    · obtain ⟨ss, ⟨hss, hfix, -⟩, -⟩ :=
        PatienceConverge.joint_converges γ lam β hγpos hl0 hlam hβ
      refine ⟨ss, hss, fun i => ?_, hfix⟩
      have hpos : 0 < ConstrainedShares.stepK γ lam β ss i := by
        unfold ConstrainedShares.stepK
        exact VotedOwnership.equal_part_positive γ lam _
          hγpos hl0 hlam
          (ConstrainedShares.saveStep_nonneg β ss
            (fun j => (hβ j).le) hss.1) i
      rwa [hfix] at hpos

#print axioms IssuanceFloorFixedPoint.interior_stationary_iff_constant_rule

/-- **Uniqueness companion.** With at least two holders, the
stationary split on the simplex is unique iff the grant leg is
active. Without it, vertices are stationary and non-unique
(Stage 967); with it, Stage 992 gives the unique split. -/
theorem unique_stationary_iff [DecidableEq I]
    (γ lam : ℝ) (β : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ i, 0 < β i)
    (k l : I) (hkl : k ≠ l) :
    (∃! x : I → ℝ, VotedOwnership.Simplex x ∧
        ConstrainedShares.stepK γ lam β x = x) ↔
      0 < γ ∧ lam < 1 := by
  constructor
  · intro huniq
    by_contra hgrant
    have hcase : γ = 0 ∨ lam = 1 := by
      by_contra h
      push Not at h
      exact hgrant ⟨lt_of_le_of_ne hγ (Ne.symm h.1),
        lt_of_le_of_ne hl1 h.2⟩
    obtain ⟨s, s', hs, hs', hfs, hfs', hne⟩ :=
      ManySaverBoundary.not_unique γ lam β hβ (by linarith)
        hcase k l hkl
    obtain ⟨x, -, hxuniq⟩ := huniq
    exact hne ((hxuniq s ⟨hs, hfs⟩).trans (hxuniq s' ⟨hs', hfs'⟩).symm)
  · rintro ⟨hγpos, hlam⟩
    exact ManySaverInvariant.exists_unique_fixed γ lam β
      hγpos hl0 hlam hβ

#print axioms IssuanceFloorFixedPoint.unique_stationary_iff

/-- **NEGATIVE: the floor never binds at an interior stationary
split.** Every share is strictly above the equal-part floor,
because the saving term `(1 + lam * γ) * saveStep β x i` is
strictly positive. Literal binding is not the mechanism; the
active grant leg is. -/
theorem floor_never_binds_interior
    (γ lam : ℝ) (β x : I → ℝ)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hβ : ∀ i, 0 < β i) (hx : VotedOwnership.Simplex x)
    (hxpos : ∀ i, 0 < x i)
    (hfix : ConstrainedShares.stepK γ lam β x = x) (i : I) :
    floorOf (I := I) γ lam < x i := by
  have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have hB : 0 < ∑ j, β j * x j :=
    GrantSaving.weight_pos β x hβ hx
  have hsave : 0 < ConstrainedShares.saveStep β x i := by
    unfold ConstrainedShares.saveStep
    exact div_pos (mul_pos (hβ i) (hxpos i)) hB
  have hi := congrFun hfix i
  unfold ConstrainedShares.stepK VotedOwnership.issue at hi
  unfold floorOf
  rw [← hi]
  rw [div_lt_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + γ)]
  have hterm : 0 < (1 + lam * γ) *
      ConstrainedShares.saveStep β x i :=
    mul_pos (by nlinarith) hsave
  linarith

#print axioms IssuanceFloorFixedPoint.floor_never_binds_interior

/-- **Equality at the floor exactly when the saving term
vanishes.** At a stationary split, `x i` equals the floor iff
`β i * x i = 0` — a zero-saving or zero-share type, as in
Stage 1260's exact-floor leg. Interior types never bind. -/
theorem floor_eq_iff
    (γ lam : ℝ) (β x : I → ℝ)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hx : VotedOwnership.Simplex x)
    (hB : 0 < ∑ j, β j * x j)
    (hfix : ConstrainedShares.stepK γ lam β x = x) (i : I) :
    x i = floorOf (I := I) γ lam ↔ β i * x i = 0 := by
  have hi := congrFun hfix i
  unfold ConstrainedShares.stepK ConstrainedShares.saveStep
    VotedOwnership.issue at hi
  unfold floorOf
  rw [← hi]
  constructor
  · intro h
    rw [hi]
    have h1 : (1 + lam * γ) * (β i * x i / ∑ j, β j * x j) = 0 := by
      have h2 := (div_eq_div_iff
        (by linarith : (1 : ℝ) + γ ≠ 0)
        (by linarith : (1 : ℝ) + γ ≠ 0)).1 h
      have h3 := mul_right_cancel₀
        (by linarith : (1 : ℝ) + γ ≠ 0) h2
      linarith
    rcases mul_eq_zero.1 h1 with h3 | h3
    · nlinarith
    · exact (div_eq_zero_iff.1 h3).resolve_right hB.ne'
  · intro h
    rw [hi] at h
    dsimp only
    rw [h]
    simp

#print axioms IssuanceFloorFixedPoint.floor_eq_iff

/-- **Headline: the endogenous-rule fixed point.** With unequal
patience, `γ > 0`, `0 ≤ lo < 1`, and `ss` a stationary split at
the constant grant rule `lam = lo` which is the unique such split
on the simplex (Stage 992 supplies it), an interior steady state
of the retaken vote exists iff the grant split itself votes for
the grant rule, `above ss ss < below ss ss`; and any such steady
state is `ss`. The stationary split must vote for the rule that
sustains it — this is the fixed point Stage 1228 left open. -/
theorem governance_fixed_point_iff
    (γ lo : ℝ) (β ss : I → ℝ)
    (hγ : 0 < γ) (hlo0 : 0 ≤ lo) (hlo1 : lo < 1)
    (hβ : ∀ i, 0 < β i)
    (huneq : ∃ i j, β i ≠ β j)
    (hss : VotedOwnership.Simplex ss)
    (hfix : ConstrainedShares.stepK γ lo β ss = ss)
    (huniq : ∀ x : I → ℝ, VotedOwnership.Simplex x →
      ConstrainedShares.stepK γ lo β x = x → x = ss) :
    ((∃ x : I → ℝ, VotedOwnership.Simplex x ∧ (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK γ
          (VotedOwnership.votedRule lo x x) β x = x) ↔
      VotedOwnership.above ss ss < VotedOwnership.below ss ss) ∧
    ∀ x : I → ℝ, VotedOwnership.Simplex x → (∀ i, 0 < x i) →
      ConstrainedShares.stepK γ
        (VotedOwnership.votedRule lo x x) β x = x → x = ss := by
  have hsspos : ∀ i, 0 < ss i := by
    intro i
    have hpos : 0 < ConstrainedShares.stepK γ lo β ss i := by
      unfold ConstrainedShares.stepK
      exact VotedOwnership.equal_part_positive γ lo _
        hγ hlo0 hlo1
        (ConstrainedShares.saveStep_nonneg β ss
          (fun j => (hβ j).le) hss.1) i
    rwa [hfix] at hpos
  have key : ∀ x : I → ℝ, VotedOwnership.Simplex x →
      (∀ i, 0 < x i) →
      ConstrainedShares.stepK γ
        (VotedOwnership.votedRule lo x x) β x = x → x = ss := by
    intro x hx hxpos hgov
    have hforce :=
      (UnequalPatienceComputeVoting.no_interior_governance_steady_state
        (⟨γ, lo, β, x⟩ :
          UnequalPatienceComputeVoting.PatienceVote I)
        hγ.le hlo0 hlo1.le hβ hx huneq).1 x
        (VotedOwnership.votedRule lo x x) hx hxpos hgov rfl
    have hrule : VotedOwnership.votedRule lo x x = lo := hforce.1
    rw [hrule] at hgov
    exact huniq x hx hgov
  refine ⟨⟨fun ⟨x, hx, hxpos, hgov⟩ => ?_, fun hvote => ?_⟩, key⟩
  · have hxs : x = ss := key x hx hxpos hgov
    have hforce :=
      (UnequalPatienceComputeVoting.no_interior_governance_steady_state
        (⟨γ, lo, β, x⟩ :
          UnequalPatienceComputeVoting.PatienceVote I)
        hγ.le hlo0 hlo1.le hβ hx huneq).1 x
        (VotedOwnership.votedRule lo x x) hx hxpos hgov rfl
    have hrule : VotedOwnership.votedRule lo x x = lo := hforce.1
    by_contra hnot
    have hone : VotedOwnership.votedRule lo x x = 1 := by
      unfold VotedOwnership.votedRule
      rw [if_neg (by rw [hxs]; exact hnot)]
    rw [hone] at hrule
    linarith
  · refine ⟨ss, hss, hsspos, ?_⟩
    have hrule : VotedOwnership.votedRule lo ss ss = lo := by
      unfold VotedOwnership.votedRule
      rw [if_pos hvote]
    rw [hrule]
    exact hfix

#print axioms IssuanceFloorFixedPoint.governance_fixed_point_iff

/-- **Joined capped form.** Under a non-binding vote cap
(`1 ≤ voteCap`, Stage 1257 `lamUsed_agreement`) and matching low
rule and weights, the Stage 1257 share successor at an interior
split is the endogenous-rule step of the headline, so the
characterisation applies to the joined economy's successor at
constant issuance rate. A binding cap changes the rule
(Stage 1257 `vote_cap_changes_rule`) and is not covered. -/
theorem capped_governance_fixed_point
    {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq I]
    [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ : ℝ) (x : I → ℝ)
    (hlo : c.lo = par.lo) (hcap : 1 ≤ c.voteCap)
    (hx : VotedOwnership.Simplex x) :
    OwnershipShareMap.shareSuccessor par c γ x =
      ConstrainedShares.stepK γ
        (VotedOwnership.votedRule par.lo x x)
        (OwnershipShareMap.weightsOf par) x := by
  unfold OwnershipShareMap.shareSuccessor
  rw [OwnershipShareMap.lamUsed_agreement par c hlo hcap x hx]

#print axioms IssuanceFloorFixedPoint.capped_governance_fixed_point

/-- The mixed ballot correspondence: the grant rule where weight
below the equal share wins, pro rata where weight above wins, and
the whole interval at a tie. This is the correspondence Kakutani
would be applied to. -/
def mixedBallot (lo : ℝ) (x : I → ℝ) : Set ℝ :=
  if VotedOwnership.above x x < VotedOwnership.below x x then {lo}
  else if VotedOwnership.below x x < VotedOwnership.above x x
    then {1}
  else Set.Icc lo 1

#print axioms IssuanceFloorFixedPoint.mixedBallot

/-- **NEGATIVE: the mixed ballot correspondence has no closed
graph**, so `kakutani_fixed_point` does not apply to the exact
vote. At `x = ![1/3, 2/5, 4/15]` weight above the equal share
wins and the value is `{1}`; arbitrarily close splits
`![1/3 - ε, 2/5, 4/15 + ε]` have weight below winning and value
`{lo}`, with `lo < 1` outside the limit value. The discontinuity
is the equal-share membership filter: the holder at exactly
`1/3` switches sides under any perturbation. -/
theorem mixed_correspondence_not_closed_graph
    (lo : ℝ) (hlo : lo < 1) :
    ¬ closedGraph (mixedBallot (I := Fin 3) lo) := by
  intro hcg
  set x : Fin 3 → ℝ := ![1 / 3, 2 / 5, 4 / 15] with hx
  set u : ℕ → Fin 3 → ℝ := fun n =>
    ![1 / 3 - 1 / (n + 20 : ℝ), 2 / 5, 4 / 15 + 1 / (n + 20 : ℝ)]
    with hu
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 20))
      atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 19)
    refine h.congr fun n => ?_
    show (1 : ℝ) / (((n + 19 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 20)
    push_cast
    congr 1
    ring
  have hlim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [hu, hx, Matrix.cons_val_zero]
      simpa using tendsto_const_nhds.sub h0
    · simp only [hu, hx, Matrix.cons_val_one, Matrix.head_cons]
      exact tendsto_const_nhds
    · simp only [hu, hx, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      simpa using tendsto_const_nhds.add h0
  have hweights : ∀ n,
      VotedOwnership.above (u n) (u n) = 2 / 5 ∧
      VotedOwnership.below (u n) (u n) = 3 / 5 := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 20 : ℝ) := by positivity
    have hε' : (1 : ℝ) / (n + 20 : ℝ) ≤ 1 / 20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have hnn := Nat.cast_nonneg (α := ℝ) n
      push_cast
      linarith
    have hε'' : ((n : ℝ) + 20)⁻¹ ≤ 1 / 20 := by
      simpa [one_div] using hε'
    have hεpos : (0 : ℝ) < ((n : ℝ) + 20)⁻¹ := by
      simpa [one_div] using hε
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    have hbelow_filter :
        Finset.univ.filter
            (fun h => u n h < 1 / (Fintype.card (Fin 3) : ℝ))
          = {0, 2} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] <;>
        norm_num [hu, hcard] <;> linarith
    have habove_filter :
        Finset.univ.filter
            (fun h => 1 / (Fintype.card (Fin 3) : ℝ) < u n h)
          = {1} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hu, hcard] <;> linarith
    constructor
    · unfold VotedOwnership.above
      rw [habove_filter]
      norm_num [hu]
    · unfold VotedOwnership.below
      rw [hbelow_filter]
      norm_num [hu, Finset.sum_insert, Finset.sum_singleton]
  have hmem : ∀ n, lo ∈ mixedBallot (I := Fin 3) lo (u n) := by
    intro n
    obtain ⟨ha, hb⟩ := hweights n
    unfold mixedBallot
    rw [if_pos (by rw [ha, hb]; norm_num)]
    exact Set.mem_singleton lo
  have hlimit_mem : (x, lo) ∈
      {z : (Fin 3 → ℝ) × ℝ | z.2 ∈ mixedBallot (I := Fin 3) lo z.1} :=
    hcg.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
      (Filter.Eventually.of_forall fun n => hmem n)
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hbelow_x : VotedOwnership.below x x = 4 / 15 := by
    have hf : Finset.univ.filter
          (fun h => x h < 1 / (Fintype.card (Fin 3) : ℝ)) = {2} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hx, hcard]
    unfold VotedOwnership.below
    rw [hf]
    norm_num [hx]
  have habove_x : VotedOwnership.above x x = 2 / 5 := by
    have hf : Finset.univ.filter
          (fun h => 1 / (Fintype.card (Fin 3) : ℝ) < x h) = {1} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hx, hcard]
    unfold VotedOwnership.above
    rw [hf]
    norm_num [hx]
  have hval : mixedBallot (I := Fin 3) lo x = {1} := by
    unfold mixedBallot
    rw [if_neg (by rw [habove_x, hbelow_x]; norm_num),
      if_pos (by rw [habove_x, hbelow_x]; norm_num)]
  simp only [Set.mem_setOf_eq] at hlimit_mem
  rw [hval] at hlimit_mem
  simp only [Set.mem_singleton_iff] at hlimit_mem
  linarith

#print axioms IssuanceFloorFixedPoint.mixed_correspondence_not_closed_graph

/-- **Smoothed vote: Brouwer existence.** A supplied continuous
rule map `lamOf` with values in `[lo, 1]` (`0 ≤ lo`) has a
stationary split on the simplex. Smoothing is a supplied design
choice; interiority holds only under the named extra hypothesis
that the rule at the fixed point is below one (with `γ > 0`),
and exact vote consistency in any smoothing limit is not claimed
— `mixed_correspondence_not_closed_graph` is why. -/
theorem smoothed_vote_fixed_point
    (γ lo : ℝ) (β : I → ℝ) (lamOf : (I → ℝ) → ℝ)
    (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hβ : ∀ i, 0 < β i)
    (hcont : Continuous lamOf)
    (hrange : ∀ x, lo ≤ lamOf x ∧ lamOf x ≤ 1) :
    ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
      ConstrainedShares.stepK γ (lamOf x) β x = x ∧
      (0 < γ → lamOf x < 1 → ∀ i, 0 < x i) := by
  set S : Set (I → ℝ) := {s | VotedOwnership.Simplex s} with hSdef
  have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have hclosed : IsClosed S := by
    have e : S = (⋂ i, {s : I → ℝ | 0 ≤ s i}) ∩
        {s | ∑ i, s i = 1} := by
      ext s
      simp [S, VotedOwnership.Simplex]
    rw [e]
    exact (isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq
        (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const)
  have hsub : S ⊆ Set.Icc (0 : I → ℝ) 1 := by
    intro s hs
    refine ⟨fun i => hs.1 i, fun i => ?_⟩
    have h := Finset.single_le_sum (f := s)
      (fun j _ => hs.1 j) (Finset.mem_univ i)
    rwa [hs.2] at h
  have hcomp : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    constructor
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i))
        (mul_nonneg hb (hy.1 i))
    · have h : ∑ i, (a • x + b • y) i = a + b := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hx.2, hy.2]
        linarith
      rw [h, hab]
  have hne : S.Nonempty := by
    refine ⟨fun _ => 1 / (Fintype.card I : ℝ),
      fun _ => div_nonneg zero_le_one hn.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hBc : Continuous (fun s : I → ℝ => ∑ j, β j * s j) :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hFc : ContinuousOn
      (fun s => ConstrainedShares.stepK γ (lamOf s) β s) S := by
    refine continuousOn_pi.2 fun i => ?_
    have hsave : ContinuousOn
        (fun s : I → ℝ => β i * s i / ∑ j, β j * s j) S :=
      (continuousOn_const.mul (continuous_apply i).continuousOn).div
        hBc.continuousOn
        fun s hs => (GrantSaving.weight_pos β s hβ hs).ne'
    have hstep : ContinuousOn
        (fun s : I → ℝ => ((1 + lamOf s * γ)
            * (β i * s i / ∑ j, β j * s j)
          + (1 - lamOf s) * γ / (Fintype.card I : ℝ))
          / (1 + γ)) S :=
      (((continuousOn_const.add
          (hcont.continuousOn.mul continuousOn_const)).mul
        hsave).add
        (((continuousOn_const.sub hcont.continuousOn).mul
          continuousOn_const).div_const _)).div_const _
    exact hstep.congr fun s _ => rfl
  have hmaps : ∀ s ∈ S,
      ConstrainedShares.stepK γ (lamOf s) β s ∈ S :=
    fun s hs => ManySaverInvariant.step_simplex γ (lamOf s) β s
      hγ (le_trans hlo0 (hrange s).1) (hrange s).2 hβ hs
  let f : C(S, S) := ⟨fun p =>
      ⟨ConstrainedShares.stepK γ (lamOf p.1) β p.1,
        hmaps p.1 p.2⟩,
    hFc.domRestrict.subtype_mk _⟩
  obtain ⟨p, hp⟩ :=
    brouwer_fixed_point S hconv hcomp hne f
  have hfix : ConstrainedShares.stepK γ (lamOf p.1) β p.1 = p.1 :=
    congrArg Subtype.val hp
  refine ⟨p.1, p.2, hfix, fun hγpos hlam i => ?_⟩
  have hpos : 0 <
      ConstrainedShares.stepK γ (lamOf p.1) β p.1 i := by
    unfold ConstrainedShares.stepK
    exact VotedOwnership.equal_part_positive γ (lamOf p.1) _
      hγpos (le_trans hlo0 (hrange p.1).1) hlam
      (ConstrainedShares.saveStep_nonneg β p.1
        (fun j => (hβ j).le) p.2.1) i
  rwa [hfix] at hpos

#print axioms IssuanceFloorFixedPoint.smoothed_vote_fixed_point

/-- **Non-vacuity witness, Fin 3: a genuine interior governance
fixed point.** `β = ![5/6, 1/2, 1/2]`, `γ = 36/19`, `lo = 0`,
grant split `ss = ![2/5, 3/10, 3/10]`: every hypothesis of
`governance_fixed_point_iff` holds, the split votes for the grant
rule (`above = 2/5 < 3/5 = below`), the floor `12/55` is strictly
below every share, and `ss` is stationary under its own voted
rule. Unequal patience, patient type above the equal share. -/
theorem governance_witness_fin3 :
    VotedOwnership.Simplex ![2 / 5, 3 / 10, 3 / 10] ∧
    (∀ i, 0 < (![2 / 5, 3 / 10, 3 / 10] : Fin 3 → ℝ) i) ∧
    ConstrainedShares.stepK (36 / 19) 0 ![5 / 6, 1 / 2, 1 / 2]
        ![2 / 5, 3 / 10, 3 / 10] = ![2 / 5, 3 / 10, 3 / 10] ∧
    VotedOwnership.above ![2 / 5, 3 / 10, 3 / 10]
        ![2 / 5, 3 / 10, 3 / 10] = 2 / 5 ∧
    VotedOwnership.below ![2 / 5, 3 / 10, 3 / 10]
        ![2 / 5, 3 / 10, 3 / 10] = 3 / 5 ∧
    floorOf (I := Fin 3) (36 / 19) 0 = 12 / 55 ∧
    ConstrainedShares.stepK (36 / 19)
        (VotedOwnership.votedRule 0 ![2 / 5, 3 / 10, 3 / 10]
          ![2 / 5, 3 / 10, 3 / 10])
        ![5 / 6, 1 / 2, 1 / 2] ![2 / 5, 3 / 10, 3 / 10]
      = ![2 / 5, 3 / 10, 3 / 10] := by
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have habove : VotedOwnership.above ![2 / 5, 3 / 10, 3 / 10]
      ![2 / 5, 3 / 10, 3 / 10] = 2 / 5 := by
    have hf : Finset.univ.filter
          (fun h => 1 / (Fintype.card (Fin 3) : ℝ) <
            (![2 / 5, 3 / 10, 3 / 10] : Fin 3 → ℝ) h) = {0} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hcard]
    unfold VotedOwnership.above
    rw [hf]
    norm_num
  have hbelow : VotedOwnership.below ![2 / 5, 3 / 10, 3 / 10]
      ![2 / 5, 3 / 10, 3 / 10] = 3 / 5 := by
    have hf : Finset.univ.filter
          (fun h => (![2 / 5, 3 / 10, 3 / 10] : Fin 3 → ℝ) h <
            1 / (Fintype.card (Fin 3) : ℝ)) = {1, 2} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] <;>
        norm_num [hcard]
    unfold VotedOwnership.below
    rw [hf]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hfix : ConstrainedShares.stepK (36 / 19) 0
        ![5 / 6, 1 / 2, 1 / 2] ![2 / 5, 3 / 10, 3 / 10]
      = ![2 / 5, 3 / 10, 3 / 10] := by
    funext i
    fin_cases i <;>
      norm_num [ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue,
        Fin.sum_univ_three, hcard]
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_three]⟩,
    fun i => by fin_cases i <;> norm_num,
    hfix, habove, hbelow, by
      unfold floorOf
      norm_num [hcard], ?_⟩
  have hrule : VotedOwnership.votedRule 0
      ![2 / 5, 3 / 10, 3 / 10] ![2 / 5, 3 / 10, 3 / 10] = 0 := by
    unfold VotedOwnership.votedRule
    rw [if_pos (by rw [habove, hbelow]; norm_num)]
  rw [hrule]
  exact hfix

#print axioms IssuanceFloorFixedPoint.governance_witness_fin3

/-- **NEGATIVE: pure fixed point may not exist (Fin 2 witness).**
`β = ![1/2, 5/6]`, `γ = 1/3`, `lo = 0`: the unique grant split
`![1/4, 3/4]` votes pro rata (`above = 3/4 > 1/4 = below`), so by
`governance_fixed_point_iff` there is no interior governance
steady state, although the grant leg is active and the floor
`1/8` is strictly below every grant share. With two holders and
share weights the grant rule can never win strictly; Stage 1228's
three-holder hypothesis is necessary in this form. -/
theorem pure_fixed_point_may_not_exist :
    ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] ∧
    VotedOwnership.above ![1 / 4, 3 / 4] ![1 / 4, 3 / 4] = 3 / 4 ∧
    VotedOwnership.below ![1 / 4, 3 / 4] ![1 / 4, 3 / 4] = 1 / 4 ∧
    floorOf (I := Fin 2) (1 / 3) 0 = 1 / 8 ∧
    ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
      (∀ i, 0 < x i) ∧
      ConstrainedShares.stepK (1 / 3)
        (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6] x = x := by
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have habove : VotedOwnership.above ![1 / 4, 3 / 4]
      ![1 / 4, 3 / 4] = 3 / 4 := by
    have hf : Finset.univ.filter
          (fun h => 1 / (Fintype.card (Fin 2) : ℝ) <
            (![1 / 4, 3 / 4] : Fin 2 → ℝ) h) = {1} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hcard]
    unfold VotedOwnership.above
    rw [hf]
    norm_num
  have hbelow : VotedOwnership.below ![1 / 4, 3 / 4]
      ![1 / 4, 3 / 4] = 1 / 4 := by
    have hf : Finset.univ.filter
          (fun h => (![1 / 4, 3 / 4] : Fin 2 → ℝ) h <
            1 / (Fintype.card (Fin 2) : ℝ)) = {0} := by
      ext i
      fin_cases i <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] <;>
        norm_num [hcard]
    unfold VotedOwnership.below
    rw [hf]
    norm_num
  have hfix : ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] := by
    funext i
    fin_cases i <;>
      norm_num [ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue,
        Fin.sum_univ_two, hcard]
  have hss : VotedOwnership.Simplex
      (![1 / 4, 3 / 4] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_two]⟩
  have huniq : ∀ x : Fin 2 → ℝ, VotedOwnership.Simplex x →
      ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6] x = x →
      x = ![1 / 4, 3 / 4] := by
    intro x hx hfx
    obtain ⟨ss, ⟨-, -⟩, hu⟩ :=
      ManySaverInvariant.exists_unique_fixed (1 / 3) 0
        ![1 / 2, 5 / 6] (by norm_num) (by norm_num) (by norm_num)
        (fun i => by fin_cases i <;> norm_num)
    exact (hu x ⟨hx, hfx⟩).trans (hu _ ⟨hss, hfix⟩).symm
  refine ⟨hfix, habove, hbelow, by
      unfold floorOf
      norm_num [hcard], ?_⟩
  intro hex
  have hiff := (governance_fixed_point_iff (1 / 3) 0
    ![1 / 2, 5 / 6] ![1 / 4, 3 / 4] (by norm_num) (by norm_num)
    (by norm_num) (fun i => by fin_cases i <;> norm_num)
    ⟨0, 1, by norm_num⟩ hss hfix huniq).1
  have hvote := hiff.1 hex
  rw [habove, hbelow] at hvote
  norm_num at hvote

#print axioms IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist

/-- **Equal-patience counterexample to the roadmap's "only if".**
`β = ![2/3, 2/3]`, `lam = 1`, floor zero, yet
`x = ![3/4, 1/4]` is interior stationary at every `γ ≥ 0`. -/
theorem equal_patience_counterexample (γ : ℝ) (hγ : 0 ≤ γ) :
    VotedOwnership.Simplex (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∧
    (∀ i, 0 < (![3 / 4, 1 / 4] : Fin 2 → ℝ) i) ∧
    ConstrainedShares.stepK γ 1 ![2 / 3, 2 / 3]
        ![3 / 4, 1 / 4] = ![3 / 4, 1 / 4] ∧
    floorOf (I := Fin 2) γ 1 = 0 := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_two]⟩,
    fun i => by fin_cases i <;> norm_num, ?_, by
      unfold floorOf
      norm_num⟩
  funext i
  fin_cases i <;>
    norm_num [ConstrainedShares.stepK, ConstrainedShares.saveStep,
      VotedOwnership.issue, Fin.sum_univ_two]
    <;> field_simp <;> ring

#print axioms IssuanceFloorFixedPoint.equal_patience_counterexample

/-- **Regressions.** Constant smoothed rule recovers the unique
grant split; `lo = 1` (full pro rata ballot) has no interior
stationary split under unequal patience; equal patience recovers
the frozen/indeterminate regime of Stage 1258 in iff form. -/
theorem floor_fixed_point_regressions
    (γ lo : ℝ) (β : I → ℝ)
    (hγ : 0 < γ) (hlo0 : 0 ≤ lo) (hlo1 : lo < 1)
    (hβ : ∀ i, 0 < β i) :
    (∃ x : I → ℝ, VotedOwnership.Simplex x ∧
        ConstrainedShares.stepK γ lo β x = x) ∧
    ((∃ i j, β i ≠ β j) →
      ¬ ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
        (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK γ 1 β x = x) ∧
    ((∀ i j, β i = β j) →
      ∃ x : I → ℝ, VotedOwnership.Simplex x ∧ (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK γ 1 β x = x) := by
  obtain ⟨x, hx, hfix, -⟩ :=
    smoothed_vote_fixed_point γ lo β (fun _ => lo) hγ.le hlo0 hβ
      continuous_const (fun _ => ⟨le_refl lo, hlo1.le⟩)
  refine ⟨⟨x, hx, hfix⟩, fun huneq ⟨y, hy, hypos, hfy⟩ => ?_,
    fun heq => ?_⟩
  · obtain ⟨i, j, hij⟩ := huneq
    exact hij ((OwnerWeights.interior_stationary_iff (β := β)
      (x := y) hβ hypos hy.2 hγ.le).1 hfy i j)
  · exact (interior_stationary_iff_constant_rule γ 1 β hγ.le
      zero_le_one (le_refl 1) hβ).2 (Or.inl heq)

#print axioms IssuanceFloorFixedPoint.floor_fixed_point_regressions

end IssuanceFloorFixedPoint
