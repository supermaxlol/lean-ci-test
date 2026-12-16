/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotedOwnership
import ConstrainedShares
import ShareWeightedVoting
import GovernedEconomy
import UnequalPatienceComputeGE
import ComputeGovernance
import ComputeEquityIssueClearing
import ComputeSecondaryOwnershipMarket
import EndogenousComputeSubscriptions
import NoArbitrageIssue
import StrategicIssuance
import FirmComputeInvestmentFunding

/-!
# Repeated compute issuance voting (Stage 1227)

Stages 1127 and 1145 chose the issuance rule once, at date 0, and
equal patience froze it: the share-weighted vote never moved again
(Stage 1127 `governed_vote_constant`, Stage 1181
`vote_weights_follow`). The open question those stages named is the
vote retaken every date, with saving between votes moving the shares
that carry the next vote. This stage closes that question in its
cleanest form. A ballot `{lo, 1}` is put to the owners at every date
with supplied vote weights `wt` of the current shares; the winning
rule `lamAt v t` feeds that date's issuance, after that date's saving
step at supplied weights `saveW t`. The joint path `(votePath v t,
lamAt v t)` is the object characterised here, and it is the spine
Stages 1228–1231 consume.

Three paths must not be confused. Stage 891's `votedPath` is
issuance only: no saving step, so the share-weighted vote is frozen
(`vote_constant_share_weighted`, `share_rule_frozen`). Stage 1181's
`sharePath` has saving but a constant rule `lam`. Here both move:
saving at date-varying weights, then issuance at the rule the owners
have just voted for. Saving weights are supplied in this stage;
unequal patience with an endogenous direction for the vote is Stage
1228.

**Supplied:** the ballot `{lo, 1}`, the vote-weight function `wt`,
the saving weights `saveW t`, the issue size `γ`, and the initial
shares `x0`. The ballot itself — which rules are on the menu, and in
what order they are put — is supplied; menu choice is Stage 1230.
**Derived:** the path and its simplex property, the one-step vote
characterisation, the frozen regressions, flip dynamics, and the
settlement and priced legs at a date-varying rule.

* `vote_path_simplex`: with an always-positive saver, shares stay on
  the simplex and that saver's share stays positive at every date;
  the voted rule is always on the ballot, `lamAt v t ∈ {lo, 1}`; the
  equal-grant floor holds at the date-varying rule, and a grant date
  (`γ > 0`, `lamAt v t < 1`) makes every share positive next date.
* `retaken_vote_step`: one step is saving then issuance at the voted
  rule, and the low rule wins exactly when weight below the equal
  share beats weight above it (`low_beats_iff`/`high_beats_iff` at
  each date). The rule is a function of the current share
  distribution only: no memory, no agenda state. That restriction is
  supplied, and named here.
* `frozen_regressions`: (a) equal saving weights with share weights
  recover the issuance-only path: `votePath` is `votedPath` and the
  retaken vote is constant, Stage 891's frozen vote; (b) the same
  path is Stage 1181's `sharePath` at the date-0 voted rule, and the
  vote along it is constant by `vote_weights_follow` — the equal
  patience regression, whose equilibrium form is Stage 1127
  `governed_vote_constant`; (c) a degenerate ballot `lo = 1` recovers
  `sharePath` at rule 1 exactly.
* `flip_dynamics`: the Stage 1127/1181 three-owner counterexample as
  a path. At `γ = 1`, `lo = 0`, saving weights `![1, 1, 3]` and
  shares `![3/10, 3/10, 2/5]` the vote is the grant rule at date 0
  and pro rata from date 1 on: the flip is absorbing under that
  continuation, because the large holder's share never falls back
  below one half. The one-step flip is now a path statement.
* `settlement_date_varying`: at each date the issue `γ` splits into
  sold units `lamAt v t * γ` and granted units
  `(1 - lamAt v t) * γ`; existing holders lose exactly the grant's
  value, `V0 t - pstar = (1 - lamAt v t) * γ * pstar` (Stage 1145
  `grant_vote_transfers`, date-indexed), strictly positive exactly on
  grant dates and zero on pro-rata dates. Cumulative holder loss
  over a horizon is the sum of the dated grant values, and cumulative
  share change telescopes to closing minus opening shares. There is
  no joint telescope between the two: the saving step moves shares
  without any grant, so the two identities are stated separately.
* `priced_repeated_issue`: joining Stage 1208 per date, sufficient
  subscriber cash clears each date's issue at the no-arbitrage price
  with zero subscriber gain, whatever rule was voted; off that price
  the signed transfer of `off_price_transfer_signed` occurs at that
  date and gains sum to zero. Rule choice and price fairness are
  independent margins: winning the vote does not offset an off-price
  issue, and a fair price does not choose the rule.
* `retaken_vote_not_stable` (NEGATIVE): no date-0 vote binds later
  dates once saving weights move. An exhibited path flips every
  date forever — grant rule, pro rata, grant rule, pro rata — under
  alternating supplied saving weights, although every date's vote is
  sincere and share-weighted. "The owners chose the rule" is false
  as a path statement; they choose it again each date, and the
  shares their last choice produced may choose differently.
* `vote_not_funding` (NEGATIVE): a pro-rata vote at every date with
  zero saving and zero retained cash subscribes zero, clears no
  positive issue, and funds zero investment (Stages 1207, 1213,
  date-indexed). Winning the vote creates no cash; only primary
  subscription out of saving does.

**Built on.** Stage 891 (`Simplex`, `issue`, `below`, `above`,
`votedRule`, `votedPath`, `issue_simplex`, `equal_part_floor`,
`equal_part_positive`, `low_beats_iff`, `high_beats_iff`,
`vote_constant_share_weighted`), `ConstrainedShares` (`saveStep`,
`pathK`, `saveStep_simplex`, `saveStep_nonneg`), `ShareWeightedVoting`
(`step_frozen`, `share_rule_frozen`), Stage 1127
(`equal_weights_keep`, `saving_flips_vote`; `governed_vote_constant`
and `governed_settlement` are equilibrium statements and are cited
in prose, their share-path content being the regressions and
settlement legs here), Stage 1181 (`sharePath`, `vote_weights_follow`,
`vote_can_flip`), Stage 1145 (`grant_vote_transfers`), Stage 1208
(`EquityIssue`, `issuePrice`, `proceeds`, `issue_clears_at_pstar`,
`off_price_transfer_signed`), Stage 1207 (`SubscriptionMarket`,
`subscribed`, `Clears`), Stage 1213 (`price_signal_not_capacity`).

**Status: PARTIAL.** The joint vote–share path is characterised for
a binary ballot with supplied vote weights, saving weights and menu.
Unequal patience as the direction of the retaken vote is Stage 1228;
coalitions at the weights the dynamics produce are Stage 1229; who
sets the ballot is Stage 1230. Prices and enterprise values on the
settlement and priced legs are supplied paths, not derived inside a
general equilibrium; that assembly is Wave 10.

**Not claimed.** Any real voting rule, platform, or number about a
real economy.
-/

namespace RepeatedComputeIssuanceVoting

open Finset

variable {I : Type*} [Fintype I]

/-- A repeated issuance vote: issue size `γ`, ballot low rule `lo`
(the high rule is 1, full pro rata), supplied saving weights
`saveW t` at each date, supplied vote weights `wt` as a function of
current shares, and initial shares `x0`. -/
structure RepeatedVote (I : Type*) where
  γ : ℝ
  lo : ℝ
  saveW : ℕ → I → ℝ
  wt : (I → ℝ) → I → ℝ
  x0 : I → ℝ

/-- Shares along the retaken vote: at each date the owners vote on
current shares, saving moves the shares, and issuance at the voted
rule follows. Distinct from Stage 891 `votedPath` (no saving step)
and Stage 1181 `sharePath` (constant rule). -/
noncomputable def votePath (v : RepeatedVote I) : ℕ → I → ℝ
  | 0 => v.x0
  | t + 1 => VotedOwnership.issue v.γ
      (VotedOwnership.votedRule v.lo (v.wt (votePath v t)) (votePath v t))
      (ConstrainedShares.saveStep (v.saveW t) (votePath v t))

/-- The rule voted at date `t`, on the shares of date `t`. -/
noncomputable def lamAt (v : RepeatedVote I) (t : ℕ) : ℝ :=
  VotedOwnership.votedRule v.lo (v.wt (votePath v t)) (votePath v t)

/-- **The retaken-vote path stays on the simplex.** With an
always-positive saver, shares are a distribution at every date and
that saver's share stays positive; the voted rule is always on the
ballot; the equal-grant floor holds at the date-varying rule, and a
grant date makes every share positive at the next date. -/
theorem vote_path_simplex [Nonempty I] (v : RepeatedVote I) (i0 : I)
    (hγ : 0 ≤ v.γ) (hlo0 : 0 ≤ v.lo) (hlo1 : v.lo ≤ 1)
    (hκ : ∀ t i, 0 ≤ v.saveW t i) (hsave : ∀ t, 0 < v.saveW t i0)
    (hx0 : VotedOwnership.Simplex v.x0) (hi0 : 0 < v.x0 i0) :
    ∀ t, VotedOwnership.Simplex (votePath v t) ∧ 0 < votePath v t i0 ∧
      (lamAt v t = v.lo ∨ lamAt v t = 1) ∧
      (∀ i, (1 - lamAt v t) * v.γ / (Fintype.card I : ℝ) / (1 + v.γ)
        ≤ votePath v (t + 1) i) ∧
      (0 < v.γ → lamAt v t < 1 → ∀ i, 0 < votePath v (t + 1) i) := by
  have hlam : ∀ t, lamAt v t = v.lo ∨ lamAt v t = 1 := by
    intro t
    unfold lamAt VotedOwnership.votedRule
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlam0 : ∀ t, 0 ≤ lamAt v t := by
    intro t
    rcases hlam t with h | h <;> rw [h] <;> linarith
  have hlam1 : ∀ t, lamAt v t ≤ 1 := by
    intro t
    rcases hlam t with h | h <;> rw [h]
    linarith
  have key : ∀ t, VotedOwnership.Simplex (votePath v t)
      ∧ 0 < votePath v t i0 := by
    intro t
    induction t with
    | zero => exact ⟨hx0, hi0⟩
    | succ t ih =>
      obtain ⟨hs, hp⟩ := ih
      have hpos : 0 < ∑ j, v.saveW t j * votePath v t j :=
        lt_of_lt_of_le (mul_pos (hsave t) hp)
          (Finset.single_le_sum
            (fun j _ => mul_nonneg (hκ t j) (hs.1 j)) (Finset.mem_univ i0))
      have hsave_simplex : VotedOwnership.Simplex
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t)) :=
        ConstrainedShares.saveStep_simplex _ _ (hκ t) hs.1 hpos
      refine ⟨?_, ?_⟩
      · show VotedOwnership.Simplex (VotedOwnership.issue v.γ (lamAt v t)
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t)))
        exact VotedOwnership.issue_simplex v.γ (lamAt v t) _ hγ (hlam0 t)
          (hlam1 t) hsave_simplex
      · have hx : 0 < ConstrainedShares.saveStep (v.saveW t)
            (votePath v t) i0 :=
          div_pos (mul_pos (hsave t) hp) hpos
        have hn := VotedOwnership.card_pos_real (I := I)
        have hf : 0 ≤ (1 - lamAt v t) * v.γ / (Fintype.card I : ℝ) :=
          div_nonneg (mul_nonneg (by linarith [hlam1 t]) hγ) hn.le
        have h1 : 0 < 1 + lamAt v t * v.γ := by
          nlinarith [mul_nonneg (hlam0 t) hγ]
        show 0 < VotedOwnership.issue v.γ (lamAt v t)
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t)) i0
        unfold VotedOwnership.issue
        exact div_pos (add_pos_of_pos_of_nonneg (mul_pos h1 hx) hf)
          (by linarith)
  intro t
  obtain ⟨hs, hp⟩ := key t
  refine ⟨hs, hp, hlam t, fun i => ?_, fun hγpos hlt i => ?_⟩
  · show (1 - lamAt v t) * v.γ / (Fintype.card I : ℝ) / (1 + v.γ)
      ≤ VotedOwnership.issue v.γ (lamAt v t)
        (ConstrainedShares.saveStep (v.saveW t) (votePath v t)) i
    exact VotedOwnership.equal_part_floor v.γ (lamAt v t) _ hγ (hlam0 t)
      (ConstrainedShares.saveStep_nonneg _ _ (hκ t) hs.1) i
  · show 0 < VotedOwnership.issue v.γ (lamAt v t)
      (ConstrainedShares.saveStep (v.saveW t) (votePath v t)) i
    exact VotedOwnership.equal_part_positive v.γ (lamAt v t) _ hγpos
      (hlam0 t) hlt
      (ConstrainedShares.saveStep_nonneg _ _ (hκ t) hs.1) i

/-- **One retaken vote, characterised.** The step is saving then
issuance at the voted rule; the low rule wins exactly when weight
below the equal share beats weight above it, in both the weight form
and the pairwise-support form of Stage 891. The rule depends on the
current share distribution only. -/
theorem retaken_vote_step [Nonempty I] (v : RepeatedVote I) (t : ℕ) :
    votePath v (t + 1) = VotedOwnership.issue v.γ (lamAt v t)
        (ConstrainedShares.saveStep (v.saveW t) (votePath v t)) ∧
      (VotedOwnership.above (v.wt (votePath v t)) (votePath v t)
          < VotedOwnership.below (v.wt (votePath v t)) (votePath v t)
        → lamAt v t = v.lo) ∧
      (¬ VotedOwnership.above (v.wt (votePath v t)) (votePath v t)
          < VotedOwnership.below (v.wt (votePath v t)) (votePath v t)
        → lamAt v t = 1) ∧
      (v.lo ≠ 1 → (lamAt v t = v.lo ↔
        VotedOwnership.above (v.wt (votePath v t)) (votePath v t)
          < VotedOwnership.below (v.wt (votePath v t)) (votePath v t))) ∧
      (0 < v.γ → v.lo < 1 →
        (VotedOwnership.support v.γ (v.wt (votePath v t)) (votePath v t)
            1 v.lo
          < VotedOwnership.support v.γ (v.wt (votePath v t)) (votePath v t)
            v.lo 1
          ↔ lamAt v t = v.lo) ∧
        (VotedOwnership.support v.γ (v.wt (votePath v t)) (votePath v t)
            v.lo 1
          < VotedOwnership.support v.γ (v.wt (votePath v t)) (votePath v t)
            1 v.lo
          ↔ VotedOwnership.below (v.wt (votePath v t)) (votePath v t)
            < VotedOwnership.above (v.wt (votePath v t)) (votePath v t))) := by
  have hlow : VotedOwnership.above (v.wt (votePath v t)) (votePath v t)
        < VotedOwnership.below (v.wt (votePath v t)) (votePath v t)
      → lamAt v t = v.lo := by
    intro h
    unfold lamAt VotedOwnership.votedRule
    rw [ite_eq_left h]
  have hhigh : ¬ VotedOwnership.above (v.wt (votePath v t)) (votePath v t)
        < VotedOwnership.below (v.wt (votePath v t)) (votePath v t)
      → lamAt v t = 1 := by
    intro h
    unfold lamAt VotedOwnership.votedRule
    rw [ite_eq_right h]
  refine ⟨rfl, hlow, hhigh, fun hlo => ⟨fun h => ?_, hlow⟩,
    fun hγ hlo => ⟨?_, ?_⟩⟩
  · by_contra hcon
    exact hlo (h.symm.trans (hhigh hcon))
  · rw [VotedOwnership.low_beats_iff v.γ v.lo 1 _ _ hγ hlo]
    exact ⟨hlow, fun h => by
      by_contra hcon
      rw [hhigh hcon] at h
      exact hlo.ne h.symm⟩
  · exact VotedOwnership.high_beats_iff v.γ v.lo 1 _ _ hγ hlo

/-- **Frozen regressions.** Equal saving weights and share weights
recover the issuance-only voted path and the constant vote (Stage
891), the same path is Stage 1181's constant-rule share path at the
date-0 voted rule with the vote constant along it by
`vote_weights_follow`, and a degenerate ballot recovers the share
path at rule 1. Equal patience is exactly what freezes the retaken
vote. -/
theorem frozen_regressions [Nonempty I] (v : RepeatedVote I) {c : ℝ}
    (hc : 0 < c) (hwt : v.wt = id)
    (hκ : ∀ t, v.saveW t = fun _ => c)
    (hγ : 0 ≤ v.γ) (hlo0 : 0 ≤ v.lo) (hlo1 : v.lo ≤ 1)
    (hx0 : VotedOwnership.Simplex v.x0) :
    ((∀ t, votePath v t
        = VotedOwnership.votedPath v.γ v.lo id v.x0 t) ∧
      ∀ t, lamAt v t = VotedOwnership.votedRule v.lo v.x0 v.x0) ∧
    ((∀ t, votePath v t = UnequalPatienceComputeGE.sharePath v.γ
        (VotedOwnership.votedRule v.lo v.x0 v.x0) (fun _ => c) v.x0 t) ∧
      ∀ t, VotedOwnership.votedRule v.lo
          (UnequalPatienceComputeGE.sharePath v.γ
            (VotedOwnership.votedRule v.lo v.x0 v.x0) (fun _ => c) v.x0 t)
          (UnequalPatienceComputeGE.sharePath v.γ
            (VotedOwnership.votedRule v.lo v.x0 v.x0) (fun _ => c) v.x0 t)
        = VotedOwnership.votedRule v.lo v.x0 v.x0) ∧
    (v.lo = 1 → ∀ (β : I → ℝ), (∀ t, v.saveW t = β) →
      ∀ t, lamAt v t = 1 ∧ votePath v t
        = UnequalPatienceComputeGE.sharePath v.γ 1 β v.x0 t) := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < v.x0 i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, v.x0 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hx0.1 i)
    rw [hx0.2] at hsum
    norm_num at hsum
  have hsimplex : ∀ t, VotedOwnership.Simplex (votePath v t) := fun t =>
    (vote_path_simplex v i0 hγ hlo0 hlo1
      (fun t i => by rw [hκ t]; exact hc.le)
      (fun t => by rw [hκ t]; exact hc) hx0 hi0 t).1
  have hpath : ∀ t, votePath v t
      = VotedOwnership.votedPath v.γ v.lo id v.x0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show VotedOwnership.issue v.γ
          (VotedOwnership.votedRule v.lo (v.wt (votePath v t))
            (votePath v t))
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t))
        = VotedOwnership.issue v.γ
          (VotedOwnership.votedRule v.lo
            (id (VotedOwnership.votedPath v.γ v.lo id v.x0 t))
            (VotedOwnership.votedPath v.γ v.lo id v.x0 t))
          (VotedOwnership.votedPath v.γ v.lo id v.x0 t)
      rw [hwt, hκ t,
        GovernedEconomy.equal_weights_keep (c := c) (x := votePath v t)
          hc.ne' (hsimplex t), ih]
  have hlam : ∀ t, lamAt v t = VotedOwnership.votedRule v.lo v.x0 v.x0 := by
    intro t
    have h1 : lamAt v t = VotedOwnership.votedRule v.lo
        (VotedOwnership.votedPath v.γ v.lo id v.x0 t)
        (VotedOwnership.votedPath v.γ v.lo id v.x0 t) := by
      unfold lamAt
      rw [hwt, hpath t]
      rfl
    rw [h1]
    exact ShareWeightedVoting.share_rule_frozen v.γ v.lo v.x0 hγ
      hlo0 hlo1 t
  refine ⟨⟨hpath, hlam⟩, ⟨fun t => ?_, fun t => ?_⟩, fun hlo β hβ t => ⟨?_, ?_⟩⟩
  · induction t with
    | zero => rfl
    | succ t ih =>
      show VotedOwnership.issue v.γ (lamAt v t)
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t))
        = UnequalPatienceComputeGE.sharePath v.γ
          (VotedOwnership.votedRule v.lo v.x0 v.x0) (fun _ => c) v.x0 (t + 1)
      rw [hlam t, hκ t, ih]
      rfl
  · exact UnequalPatienceComputeGE.vote_weights_follow (γ := v.γ)
      (lam := VotedOwnership.votedRule v.lo v.x0 v.x0) (lo := v.lo)
      (c := c) (β := fun _ => c) (x0 := v.x0) hγ hlo0 hlo1 hc
      (fun i => rfl) hx0 rfl t
  · unfold lamAt VotedOwnership.votedRule
    rw [hlo]
    split_ifs <;> rfl
  · induction t with
    | zero => rfl
    | succ t ih =>
      have hlamt : lamAt v t = 1 := by
        unfold lamAt VotedOwnership.votedRule
        rw [hlo]
        split_ifs <;> rfl
      show VotedOwnership.issue v.γ (lamAt v t)
          (ConstrainedShares.saveStep (v.saveW t) (votePath v t))
        = UnequalPatienceComputeGE.sharePath v.γ 1 β v.x0 (t + 1)
      rw [hlamt, hβ t, ih]
      rfl

/-- **The flip is a path, and it is absorbing.** The Stage 1127/1181
three-owner example with the vote retaken: grant rule at date 0, pro
rata at date 1, and pro rata at every later date under the same
saving weights, because the large holder's share stays at or above
one half. -/
theorem flip_dynamics :
    ∃ v : RepeatedVote (Fin 3), v.γ = 1 ∧ v.lo = 0 ∧ v.wt = id ∧
      v.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      (∀ t, v.saveW t = ![1, 1, 3]) ∧
      lamAt v 0 = 0 ∧ lamAt v 1 = 1 ∧ ∀ t, 1 ≤ t → lamAt v t = 1 := by
  obtain ⟨h1, hs, -, -⟩ :=
    GovernedEconomy.saving_flips_vote (lo := (0 : ℝ)) (by norm_num)
  refine ⟨⟨1, 0, fun _ => ![1, 1, 3], id, ![3 / 10, 3 / 10, 2 / 5]⟩,
    rfl, rfl, rfl, rfl, fun t => rfl, h1, ?_, ?_⟩
  · have hx1 : votePath ⟨1, 0, fun _ => ![1, 1, 3], id,
        ![3 / 10, 3 / 10, 2 / 5]⟩ 1 = ![1 / 4, 1 / 4, 1 / 2] := by
      show VotedOwnership.issue 1
          (VotedOwnership.votedRule 0
            (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5])
          (ConstrainedShares.saveStep ![1, 1, 3] ![3 / 10, 3 / 10, 2 / 5])
        = ![1 / 4, 1 / 4, 1 / 2]
      rw [show VotedOwnership.votedRule 0
          (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5] = 0 from h1,
        hs]
      funext i
      fin_cases i <;> simp [VotedOwnership.issue] <;> norm_num
    show lamAt ⟨1, 0, fun _ => ![1, 1, 3], id, ![3 / 10, 3 / 10, 2 / 5]⟩ 1
      = 1
    unfold lamAt
    rw [hx1]
    simp [VotedOwnership.votedRule, VotedOwnership.above,
      VotedOwnership.below, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  · -- Absorbing: from date 1 the large holder keeps at least half.
    set v : RepeatedVote (Fin 3) :=
      ⟨1, 0, fun _ => ![1, 1, 3], id, ![3 / 10, 3 / 10, 2 / 5]⟩ with hv
    have hx1 : votePath v 1 = ![1 / 4, 1 / 4, 1 / 2] := by
      show VotedOwnership.issue 1
          (VotedOwnership.votedRule 0
            (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5])
          (ConstrainedShares.saveStep ![1, 1, 3] ![3 / 10, 3 / 10, 2 / 5])
        = ![1 / 4, 1 / 4, 1 / 2]
      rw [show VotedOwnership.votedRule 0
          (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5] = 0 from h1,
        hs]
      funext i
      fin_cases i <;> simp [VotedOwnership.issue] <;> norm_num
    have hsimplex : ∀ t, VotedOwnership.Simplex (votePath v t) := by
      intro t
      refine (vote_path_simplex v 2 (by norm_num [hv]) (by norm_num [hv])
        (by norm_num [hv]) (fun t i => ?_) (fun t => ?_) ?_ ?_ t).1
      · fin_cases i <;> norm_num [hv]
      · norm_num [hv]
      · constructor
        · intro i
          fin_cases i <;> norm_num [hv]
        · norm_num [hv, Fin.sum_univ_three]
      · norm_num [hv]
    have hbelow_above : ∀ s : Fin 3 → ℝ, s 0 < 1 / 3 → s 1 < 1 / 3 →
        1 / 3 < s 2 → VotedOwnership.below s s = s 0 + s 1
          ∧ VotedOwnership.above s s = s 2 := by
      intro s hs0 hs1 hs2
      have hc : (1 : ℝ) / (Fintype.card (Fin 3) : ℝ) = 1 / 3 := by
        norm_num
      constructor
      · unfold VotedOwnership.below
        rw [Finset.sum_filter, Fin.sum_univ_three, hc, ite_eq_left hs0,
          ite_eq_left hs1, ite_eq_right (not_lt.mpr hs2.le), add_zero]
      · unfold VotedOwnership.above
        rw [Finset.sum_filter, Fin.sum_univ_three, hc,
          ite_eq_right (not_lt.mpr hs0.le), ite_eq_right (not_lt.mpr hs1.le),
          ite_eq_left hs2, zero_add, zero_add]
    have key : ∀ t, 1 ≤ t → lamAt v t = 1 ∧ 1 / 2 ≤ votePath v t 2
        ∧ votePath v t 0 ≤ 1 / 4 ∧ votePath v t 1 ≤ 1 / 4 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        refine ⟨?_,
          by rw [hx1]
             simp only [Matrix.cons_val_two, Matrix.tail_cons,
               Matrix.head_cons]
             norm_num,
          by rw [hx1]
             simp only [Matrix.cons_val_zero]
             norm_num,
          by rw [hx1]
             simp only [Matrix.cons_val_one]
             norm_num⟩
        unfold lamAt
        rw [hx1]
        show VotedOwnership.votedRule 0 ![1 / 4, 1 / 4, 1 / 2]
            ![1 / 4, 1 / 4, 1 / 2] = 1
        simp [VotedOwnership.votedRule, VotedOwnership.above,
          VotedOwnership.below, Finset.sum_filter, Fin.sum_univ_three]
        norm_num
      | succ t ht ih =>
        obtain ⟨hlamt, ha, h0, h1'⟩ := ih
        have hsum : votePath v t 0 + votePath v t 1 + votePath v t 2 = 1 := by
          have h := (hsimplex t).2
          rwa [Fin.sum_univ_three] at h
        have hstep : votePath v (t + 1)
            = ConstrainedShares.saveStep ![1, 1, 3] (votePath v t) := by
          show VotedOwnership.issue v.γ (lamAt v t)
              (ConstrainedShares.saveStep (v.saveW t) (votePath v t))
            = ConstrainedShares.saveStep ![1, 1, 3] (votePath v t)
          rw [hlamt]
          have hγ : v.γ = 1 := rfl
          rw [hγ, VotedOwnership.issue_one (1 : ℝ) _ (by norm_num)]
        have hden : (∑ j, (![1, 1, 3] : Fin 3 → ℝ) j * votePath v t j)
            = 1 + 2 * votePath v t 2 := by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
          linarith
        have hD : (0 : ℝ) < 1 + 2 * votePath v t 2 := by linarith
        have hcoord : ∀ i, votePath v (t + 1) i
            = (![1, 1, 3] : Fin 3 → ℝ) i * votePath v t i
              / (1 + 2 * votePath v t 2) := by
          intro i
          rw [hstep]
          show (![1, 1, 3] : Fin 3 → ℝ) i * votePath v t i
              / (∑ j, (![1, 1, 3] : Fin 3 → ℝ) j * votePath v t j)
            = (![1, 1, 3] : Fin 3 → ℝ) i * votePath v t i
              / (1 + 2 * votePath v t 2)
          rw [hden]
        have ha' : 1 / 2 ≤ votePath v (t + 1) 2 := by
          rw [hcoord 2]
          simp only [Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          rw [le_div_iff₀ hD]
          linarith
        have h0' : votePath v (t + 1) 0 ≤ 1 / 4 := by
          rw [hcoord 0]
          simp only [Matrix.cons_val_zero, one_mul]
          rw [div_le_iff₀ hD]
          linarith [(hsimplex t).1 0]
        have h1'' : votePath v (t + 1) 1 ≤ 1 / 4 := by
          rw [hcoord 1]
          simp only [Matrix.cons_val_one,
            Matrix.cons_val_zero, one_mul]
          rw [div_le_iff₀ hD]
          linarith [h1', ha]
        have hlam' : lamAt v (t + 1) = 1 := by
          have hsum' : votePath v (t + 1) 0 + votePath v (t + 1) 1
              + votePath v (t + 1) 2 = 1 := by
            have h := (hsimplex (t + 1)).2
            rwa [Fin.sum_univ_three] at h
          obtain ⟨hbelow, habove⟩ := hbelow_above (votePath v (t + 1))
            (by linarith) (by linarith) (by linarith)
          unfold lamAt
          show VotedOwnership.votedRule v.lo (id (votePath v (t + 1)))
              (votePath v (t + 1)) = 1
          unfold VotedOwnership.votedRule
          rw [ite_eq_right]
          simp only [id_eq, hbelow, habove]
          linarith
        exact ⟨hlam', ha', h0', h1''⟩
    intro t ht
    exact (key t ht).1

/-- **Settlement at a date-varying rule.** Each date's issue splits
into sold and granted units at the voted rule; existing holders lose
exactly the grant's value (Stage 1145, date-indexed), strictly on
grant dates and not at all on pro-rata dates; cumulative holder loss
is the sum of dated grant values, and cumulative share change
telescopes. The two sums are not identified: saving moves shares
without a grant. -/
theorem settlement_date_varying [Nonempty I] (v : RepeatedVote I)
    (V0 : ℕ → ℝ) (hV : ∀ t, 0 < V0 t) (hγ : 0 < v.γ)
    (_hlo0 : 0 ≤ v.lo) (hlo1 : v.lo ≤ 1) :
    (∀ t, lamAt v t * v.γ + (1 - lamAt v t) * v.γ = v.γ ∧
      V0 t - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)
        = (1 - lamAt v t) * v.γ
          * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) ∧
      (lamAt v t < 1 → 0 < V0 t
        - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)) ∧
      (lamAt v t = 1 → V0 t
        - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) = 0)) ∧
    (∀ T, ∑ t ∈ Finset.range T,
        (V0 t - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t))
      = ∑ t ∈ Finset.range T, (1 - lamAt v t) * v.γ
          * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)) ∧
    (∀ (T : ℕ) (i : I), ∑ t ∈ Finset.range T,
        (votePath v (t + 1) i - votePath v t i)
      = votePath v T i - votePath v 0 i) := by
  have hlam : ∀ t, lamAt v t = v.lo ∨ lamAt v t = 1 := by
    intro t
    unfold lamAt VotedOwnership.votedRule
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlam1 : ∀ t, lamAt v t ≤ 1 := by
    intro t
    rcases hlam t with h | h <;> rw [h]
    linarith
  have hdate : ∀ t, lamAt v t * v.γ + (1 - lamAt v t) * v.γ = v.γ ∧
      V0 t - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)
        = (1 - lamAt v t) * v.γ
          * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) ∧
      (lamAt v t < 1 → 0 < V0 t
        - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)) ∧
      (lamAt v t = 1 → V0 t
        - NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) = 0) := by
    intro t
    refine ⟨by ring,
      NoArbitrageIssue.dilution_equals_grant (V0 t) v.γ (lamAt v t)
        hγ.le (hlam1 t), fun hlt => ?_, fun h1 => ?_⟩
    · exact (ComputeGovernance.grant_vote_transfers (V0 := V0 t)
        (γ := v.γ) (lam := lamAt v t) (hV t) hγ hlt).1
    · rw [h1, NoArbitrageIssue.pstar_one, sub_self]
  refine ⟨hdate, fun T => Finset.sum_congr rfl fun t _ => (hdate t).2.1,
    fun T i => Finset.sum_range_sub (fun t => votePath v t i) T⟩

/-- **Priced issues under a retaken vote.** Sufficient subscriber
cash clears each date's issue at the no-arbitrage price with zero
subscriber gain and proceeds the sold fraction at that price,
whatever rule was voted; off that price the signed transfer occurs
and gains sum to zero at that date. The vote does not offset an
off-price issue. -/
theorem priced_repeated_issue (v : RepeatedVote I) (V0 cash : ℕ → ℝ)
    (hγ : 0 < v.γ) (hlo : 0 < v.lo) (hlo1 : v.lo ≤ 1)
    (hcash : ∀ t, lamAt v t * v.γ
      * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) ≤ cash t) :
    (∀ t, ComputeEquityIssueClearing.issuePrice
          ⟨V0 t, v.γ, lamAt v t, cash t⟩
        = NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) ∧
      StrategicIssuance.buyerGain (V0 t) v.γ (lamAt v t)
          (ComputeEquityIssueClearing.issuePrice
            ⟨V0 t, v.γ, lamAt v t, cash t⟩) = 0 ∧
      ComputeEquityIssueClearing.proceeds ⟨V0 t, v.γ, lamAt v t, cash t⟩
        = lamAt v t * v.γ
          * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)) ∧
    ∀ t p, (p < NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t) →
        0 < StrategicIssuance.buyerGain (V0 t) v.γ (lamAt v t) p) ∧
      StrategicIssuance.buyerGain (V0 t) v.γ (lamAt v t) p
        + StrategicIssuance.holderGain (V0 t) v.γ (lamAt v t) p
        + StrategicIssuance.grantValue (V0 t) v.γ (lamAt v t) p = 0 := by
  have hlam : ∀ t, lamAt v t = v.lo ∨ lamAt v t = 1 := by
    intro t
    unfold lamAt VotedOwnership.votedRule
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlampos : ∀ t, 0 < lamAt v t := by
    intro t
    rcases hlam t with h | h <;> rw [h] <;> linarith
  have hlam1 : ∀ t, lamAt v t ≤ 1 := by
    intro t
    rcases hlam t with h | h <;> rw [h]
    linarith
  constructor
  · intro t
    obtain ⟨hprice, -, hgain, -⟩ :=
      ComputeEquityIssueClearing.issue_clears_at_pstar
        ⟨V0 t, v.γ, lamAt v t, cash t⟩ hγ (hlampos t) (hlam1 t) (hcash t)
    refine ⟨hprice, hgain, ?_⟩
    show ComputeEquityIssueClearing.issuePrice
          ⟨V0 t, v.γ, lamAt v t, cash t⟩ * (lamAt v t * v.γ)
        = lamAt v t * v.γ
          * NoArbitrageIssue.pstar (V0 t) v.γ (lamAt v t)
    rw [hprice]
    ring
  · intro t p
    obtain ⟨hbelow, -, hsum, -⟩ :=
      ComputeEquityIssueClearing.off_price_transfer_signed
        ⟨V0 t, v.γ, lamAt v t, cash t⟩ p hγ (hlampos t) (hlam1 t)
    exact ⟨hbelow, hsum⟩

/-- **NEGATIVE: the retaken vote is not stable.** With alternating
supplied saving weights the share-weighted vote flips every date
forever, although every date's vote is sincere. No date-0 vote binds
later dates once saving moves the shares. -/
theorem retaken_vote_not_stable :
    ∃ v : RepeatedVote (Fin 3), v.γ = 1 ∧ v.lo = 0 ∧ v.wt = id ∧
      v.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      (∀ t, v.saveW t = if Even t then ![1, 1, 3] else ![6 / 5, 6 / 5, 4 / 5]) ∧
      lamAt v 0 = 0 ∧ lamAt v 1 = 1 ∧ lamAt v 2 = 0 ∧
      (∀ k, lamAt v (2 * k) = 0) ∧ ∀ k, lamAt v (2 * k + 1) = 1 := by
  obtain ⟨h1, hs, -, -⟩ :=
    GovernedEconomy.saving_flips_vote (lo := (0 : ℝ)) (by norm_num)
  set v : RepeatedVote (Fin 3) := ⟨1, 0,
    fun t => if Even t then ![1, 1, 3] else ![6 / 5, 6 / 5, 4 / 5], id,
    ![3 / 10, 3 / 10, 2 / 5]⟩ with hv
  have hx1 : votePath v 1 = ![1 / 4, 1 / 4, 1 / 2] := by
    show VotedOwnership.issue 1
        (VotedOwnership.votedRule 0
          (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5])
        (ConstrainedShares.saveStep ![1, 1, 3] ![3 / 10, 3 / 10, 2 / 5])
      = ![1 / 4, 1 / 4, 1 / 2]
    rw [show VotedOwnership.votedRule 0
        (id ![3 / 10, 3 / 10, 2 / 5]) ![3 / 10, 3 / 10, 2 / 5] = 0 from h1,
      hs]
    funext i
    fin_cases i <;> simp [VotedOwnership.issue] <;> norm_num
  have hvote0 : ∀ s : Fin 3 → ℝ, s = ![3 / 10, 3 / 10, 2 / 5] →
      VotedOwnership.votedRule 0 s s = 0 := by
    intro s hs'
    rw [hs']
    exact h1
  have hvote1 : ∀ s : Fin 3 → ℝ, s = ![1 / 4, 1 / 4, 1 / 2] →
      VotedOwnership.votedRule 0 s s = 1 := by
    intro s hs'
    rw [hs']
    simp [VotedOwnership.votedRule, VotedOwnership.above,
      VotedOwnership.below, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  have hlam_of : ∀ t, lamAt v t
      = VotedOwnership.votedRule 0 (votePath v t) (votePath v t) := by
    intro t
    rfl
  have hcycle : ∀ k, votePath v (2 * k) = ![3 / 10, 3 / 10, 2 / 5]
      ∧ votePath v (2 * k + 1) = ![1 / 4, 1 / 4, 1 / 2] := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hx1⟩
    | succ k ih =>
      obtain ⟨heven, hodd⟩ := ih
      have hnext_even : votePath v (2 * (k + 1))
          = ![3 / 10, 3 / 10, 2 / 5] := by
        have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hsucc]
        show VotedOwnership.issue v.γ (lamAt v (2 * k + 1))
            (ConstrainedShares.saveStep (v.saveW (2 * k + 1))
              (votePath v (2 * k + 1)))
          = ![3 / 10, 3 / 10, 2 / 5]
        have hlam : lamAt v (2 * k + 1) = 1 := by
          rw [hlam_of, hodd]
          exact hvote1 _ rfl
        have hsave : v.saveW (2 * k + 1) = ![6 / 5, 6 / 5, 4 / 5] := by
          show (if Even (2 * k + 1) then (![1, 1, 3] : Fin 3 → ℝ)
            else ![6 / 5, 6 / 5, 4 / 5]) = ![6 / 5, 6 / 5, 4 / 5]
          rw [ite_eq_right]
          exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        have hγ : v.γ = 1 := rfl
        rw [hlam, hsave, hodd, hγ,
          VotedOwnership.issue_one (1 : ℝ) _ (by norm_num)]
        funext i
        fin_cases i <;>
          simp [ConstrainedShares.saveStep, Fin.sum_univ_three] <;> norm_num
      refine ⟨hnext_even, ?_⟩
      have hsucc : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := rfl
      rw [hsucc]
      show VotedOwnership.issue v.γ (lamAt v (2 * (k + 1)))
          (ConstrainedShares.saveStep (v.saveW (2 * (k + 1)))
            (votePath v (2 * (k + 1))))
        = ![1 / 4, 1 / 4, 1 / 2]
      have hlam : lamAt v (2 * (k + 1)) = 0 := by
        rw [hlam_of, hnext_even]
        exact hvote0 _ rfl
      have hsave : v.saveW (2 * (k + 1)) = ![1, 1, 3] := by
        show (if Even (2 * (k + 1)) then (![1, 1, 3] : Fin 3 → ℝ)
          else ![6 / 5, 6 / 5, 4 / 5]) = ![1, 1, 3]
        rw [ite_eq_left ⟨k + 1, by ring⟩]
      have hγ : v.γ = 1 := rfl
      rw [hlam, hsave, hnext_even, hγ]
      funext i
      fin_cases i <;>
        simp [VotedOwnership.issue, ConstrainedShares.saveStep,
          Fin.sum_univ_three] <;> norm_num
  refine ⟨v, rfl, rfl, rfl, rfl, fun t => rfl, ?_, ?_, ?_,
    fun k => ?_, fun k => ?_⟩
  · rw [hlam_of, (hcycle 0).1]
    exact hvote0 _ rfl
  · rw [hlam_of, (hcycle 0).2]
    exact hvote1 _ rfl
  · have h := (hcycle 1).1
    norm_num at h
    rw [hlam_of, h]
    exact hvote0 _ rfl
  · rw [hlam_of, (hcycle k).1]
    exact hvote0 _ rfl
  · rw [hlam_of, (hcycle k).2]
    exact hvote1 _ rfl

/-- **NEGATIVE: the vote is not funding.** A pro-rata vote at every
date with zero saving and zero retained cash subscribes zero, clears
no positive issue, and funds zero investment. Winning the vote
creates no cash. -/
theorem vote_not_funding (v : RepeatedVote I) (hlo : v.lo = 1) :
    (∀ t, lamAt v t = 1) ∧
    (∀ m : EndogenousComputeSubscriptions.SubscriptionMarket I,
      (∀ i, m.saving i = 0) → m.retained = 0 →
      EndogenousComputeSubscriptions.subscribed m = 0 ∧
        (0 < m.sought → ¬ EndogenousComputeSubscriptions.Clears m)) ∧
    (∀ g c : ℝ, FirmComputeInvestmentFunding.Funding 0 0 g c →
      0 ≤ g → 0 ≤ c → g = 0 ∧ c = 0) := by
  refine ⟨fun t => ?_, fun m hsav hret => ⟨?_, ?_⟩, fun g c hfund hg hc => ?_⟩
  · unfold lamAt VotedOwnership.votedRule
    rw [hlo]
    split_ifs <;> rfl
  · unfold EndogenousComputeSubscriptions.subscribed
    simp [hsav, hret]
  · intro hsought hclear
    have hsub : EndogenousComputeSubscriptions.subscribed m = 0 := by
      unfold EndogenousComputeSubscriptions.subscribed
      simp [hsav, hret]
    have heq : EndogenousComputeSubscriptions.subscribed m = m.sought :=
      hclear
    rw [hsub] at heq
    linarith
  · have h := ComputeSecondaryOwnershipMarket.price_signal_not_capacity
      hfund hg hc 0 0 0
    exact ⟨h.1, h.2.1⟩

end RepeatedComputeIssuanceVoting

#print axioms RepeatedComputeIssuanceVoting.RepeatedVote
#print axioms RepeatedComputeIssuanceVoting.votePath
#print axioms RepeatedComputeIssuanceVoting.lamAt
#print axioms RepeatedComputeIssuanceVoting.vote_path_simplex
#print axioms RepeatedComputeIssuanceVoting.retaken_vote_step
#print axioms RepeatedComputeIssuanceVoting.frozen_regressions
#print axioms RepeatedComputeIssuanceVoting.flip_dynamics
#print axioms RepeatedComputeIssuanceVoting.settlement_date_varying
#print axioms RepeatedComputeIssuanceVoting.priced_repeated_issue
#print axioms RepeatedComputeIssuanceVoting.retaken_vote_not_stable
#print axioms RepeatedComputeIssuanceVoting.vote_not_funding
