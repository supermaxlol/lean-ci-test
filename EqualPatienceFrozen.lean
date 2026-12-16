/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import EqualPatienceN
import GovernedEconomy
import EndogenousStationaryGE
import UnequalPatienceComputeGE
import UnequalPatienceComputeVoting
import ConstrainedShares
import VotedOwnership

/-!
# Equal patience, frozen or not (Stage 1258)

Milestone 2, who owns what, second stage. Stage 1257 stated the
one share successor of the joined economy: Stage 909 `stepK` at
derived log weights `weightsOf par i = par.βi i` and the Stage
1253 capped voted rule `lamUsed`. This stage asks what that
successor does when patience is equal, `par.βi i = c` for every
type with `0 < c`, regime by regime. The answer is not simply
"frozen", and the stage name must not be read as claiming it:
shares are frozen exactly in the no-grant regime, they move
geometrically to uniform under a grant, and only the vote is
frozen there. Equal weights make the saving step the identity
(Stage 1127 `equal_weights_keep`), so every regime is decided
by issuance alone.

**Results.**

* `successor_eq_issue`: at equal patience the joined successor
  is bare issuance at the used rule; the saving step contributes
  nothing.
* `frozen_no_grant` (headline): equal patience and used rule
  `lamUsed = 1` at every date give `sharePathOf … t = x0` for
  every `t`, any issuance rate `γi ≥ 0`, any initial split.
  `frozen_lo_one`: a constitution with low rule `lo = 1` is a
  sufficient condition, since the used rule is then `1` whatever
  the vote. This packaged path statement is the small genuine
  corollary; no named `∀ t, … = x0` theorem exists in the base.
* `frozen_iff`: one-step constancy at every simplex split, at a
  constant rule `lam`, holds exactly when `lam = 1 ∨ γi = 0`
  (at least two types). The `γi = 0` trivial regime is stated
  explicitly; outside these two cases some split moves.
* `grant_moves_shares` (NEGATIVE): equal patience, `γi > 0` and
  constant used rule `lam < 1` do **not** freeze shares. The
  path is Stage 893's joint path, the deviation from uniform
  decays exactly by `rho γi lam ^ t`, shares converge to
  uniform, and a non-uniform start has moved by date one. Only
  the vote is frozen in this regime (`vote_frozen`, Stage 1181
  `vote_weights_follow`; Stage 1228
  `equal_patience_regression` is the retaken-vote form).
  Attainability of a used rule below one is exhibited, not
  assumed: `grant_rule_attainable` computes `lamUsed = 0` at a
  capped three-type split. With an uncapped share-weighted
  vote the rule is always `1` (Stage 882
  `share_weighted_freezes`), so the grant regime needs the cap,
  a low rule that wins, or a supplied constant rule — named,
  not hidden.
* `indeterminacy_dynamic` (NEGATIVE): at low rule `lo = 1`
  every simplex split is a stationary share path — the
  stationary set is the whole simplex, against Stage 893
  `stationary_unique` singleton uniform under grant — joined
  with Stage 1131 `distribution_free`: aggregates are pinned,
  the division is exactly the unidentified component.
* `ge_regression`: Stage 1131 holdings at the stationary
  aggregate equal initial holdings at every date, identified
  with the frozen share path at common patience and full
  depreciation. Partial depreciation breaks the identification
  (Stages 1180/1184 are the boundary; shares then move and
  nothing here claims otherwise).
* `crra_equal_frozen`: CRRA weights at equal patience are
  constant, so the successor is again bare issuance and the
  no-grant path is frozen verbatim; curvature does not thaw
  equal patience.
* `equal_patience_witness`: non-vacuity. Two types, patience
  `(2/3, 2/3)`, unequal split `(3/4, 1/4)`, constitution low
  rule `1`, issuance rate `1/4`: validity, simplex, computed
  used rule `1` and successor equal to the split, so frozen
  does not mean uniform. Grant companion at constant rule
  `lam = 0`: date-one shares `(7/10, 3/10)`, deviation formula
  evaluated, movement exhibited.

**Built on.** Stage 882 `VotedOwnership` (`issue`, `issue_one`,
`rho`, `votedRule`), Stage 885 `GrantSaving` (`jointPath`),
Stage 893 `EqualPatienceN` (`jointPath_dev`,
`jointPath_converges`, `stationary_unique`), Stage 909
`ConstrainedShares` (`stepK`, `saveStep`), Stage 1127
`GovernedEconomy` (`equal_weights_keep`), Stage 1131
`EndogenousStationaryGE` (`distribution_free`), Stage 1181
`UnequalPatienceComputeGE` (`sharePath`, `vote_weights_follow`),
Stage 1228 `UnequalPatienceComputeVoting`
(`equal_patience_regression`, cited), Stage 1253
`GovernanceFeedbackAndAmendment` (`lamUsed`, via Stage 1257),
Stage 1257 `OwnershipShareMap` (`weightsOf`, `weightsCRRA`,
`shareSuccessor`, `shareSuccessorCRRA`).

**Status: PARTIAL.** Assembly stage: the dynamics are Stages
885/893/909, the freeze ingredients Stages 882/1127, and the
new content is the packaged path freeze on the joined
successor, `frozen_iff`, the regime contrast, and the
indeterminacy join. Supplied throughout: constitution and
menu, agenda and payoff channels (Stage 1253), identity
assignment behind the vote cap (Stage 1231), the issuance-rate
path, and the `par.κ = par.βi` identification where Stage 1257
uses it. Draft, not yet compiled; CI is the first compiler.
Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** Share constancy under grant (refuted below);
that an uncapped share-weighted vote ever delivers a grant
regime; unequal-patience limits (Stage 1259); partial-
depreciation share constancy; governance inside the loop
(Milestone 3); any number about a real economy.
-/

noncomputable section

namespace EqualPatienceFrozen

open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

variable {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- The joined share path at fixed constitution and issuance
rate: iteration of the Stage 1257 successor. Date-varying rule
or rate paths are Stage 909 `pathK` form, not a new path type;
the constant-rule identification is
`sharePathOf_eq_jointPath`. -/
def sharePathOf (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x0 : I → ℝ) : ℕ → I → ℝ
  | 0 => x0
  | t + 1 => OwnershipShareMap.shareSuccessor par c γi
      (sharePathOf par c γi x0 t)

#print axioms EqualPatienceFrozen.sharePathOf

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Equal patience makes the derived log weights constant. -/
theorem weightsOf_eq_const
    (par : ComputeEquilibriumParams I κ J) {c : ℝ}
    (hβeq : ∀ i, par.βi i = c) :
    OwnershipShareMap.weightsOf par = fun _ => c :=
  funext hβeq

#print axioms EqualPatienceFrozen.weightsOf_eq_const

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Saving contributes nothing at equal patience.** The
joined successor is bare issuance at the used rule: equal
weights make `saveStep` the identity (Stage 1127
`equal_weights_keep`). Every regime below is decided by
issuance alone. -/
theorem successor_eq_issue
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ) (hx : VotedOwnership.Simplex x) :
    OwnershipShareMap.shareSuccessor par con γi x
      = VotedOwnership.issue γi
          (GovernanceFeedbackAndAmendment.lamUsed con x) x := by
  unfold OwnershipShareMap.shareSuccessor ConstrainedShares.stepK
  rw [weightsOf_eq_const par hβeq,
    GovernedEconomy.equal_weights_keep hc.ne' hx]

#print axioms EqualPatienceFrozen.successor_eq_issue

omit [DecidableEq I] [Nonempty I] in
/-- A constitution with low rule `1` always uses rule `1`,
whatever the vote: both branches of `votedRule` are `1`. -/
theorem lamUsed_lo_one
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1) (x : I → ℝ) :
    GovernanceFeedbackAndAmendment.lamUsed con x = 1 := by
  unfold GovernanceFeedbackAndAmendment.lamUsed
    VotedOwnership.votedRule
  rw [hlo]
  split_ifs <;> rfl

#print axioms EqualPatienceFrozen.lamUsed_lo_one

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Headline: frozen in the no-grant regime.** Equal
patience and used rule `1` at every date give a constant share
path at any issuance rate and any initial split. Derived.
Supplied: constitution, issuance rate, the rule path. -/
theorem frozen_no_grant
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (hγi : 0 ≤ γi) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed con
      (sharePathOf par con γi x0 t) = 1) :
    ∀ t, sharePathOf par con γi x0 t = x0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show OwnershipShareMap.shareSuccessor par con γi
        (sharePathOf par con γi x0 t) = x0
    rw [ih, successor_eq_issue par hc hβeq con γi x0 hx0,
      show GovernanceFeedbackAndAmendment.lamUsed con x0 = 1 from
        by rw [← ih]; exact hlam t,
      VotedOwnership.issue_one γi x0 hγi]

#print axioms EqualPatienceFrozen.frozen_no_grant

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Frozen under a low rule of one.** The sufficient
constitution condition: `lo = 1` freezes the path with no
hypothesis on the vote. -/
theorem frozen_lo_one
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) :
    ∀ t, sharePathOf par con γi x0 t = x0 :=
  frozen_no_grant par hc hβeq con γi hγi x0 hx0
    (fun _t => lamUsed_lo_one con hlo _)

#print axioms EqualPatienceFrozen.frozen_lo_one

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Frozen exactly in two regimes.** At equal patience and a
constant rule `lam`, one-step constancy at every simplex split
holds exactly when `lam = 1 ∨ γi = 0`, given at least two
types. Outside these cases a vertex split moves. This prevents
the stage name from overclaiming. -/
theorem frozen_iff
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (γi lam : ℝ) (hγi : 0 ≤ γi)
    (hcard : ∃ i j : I, i ≠ j) :
    (∀ x : I → ℝ, VotedOwnership.Simplex x →
      ConstrainedShares.stepK γi lam
          (OwnershipShareMap.weightsOf par) x = x)
      ↔ lam = 1 ∨ γi = 0 := by
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := hcard
    have hx : VotedOwnership.Simplex (Pi.single i (1 : ℝ)) :=
      ⟨fun k => by
          by_cases hk : k = i
          · rw [hk]; simp
          · rw [Pi.single_eq_of_ne hk],
        by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · simp⟩
    have hj := congrFun (h (Pi.single i 1) hx) j
    unfold ConstrainedShares.stepK at hj
    rw [weightsOf_eq_const par hβeq,
      GovernedEconomy.equal_weights_keep hc.ne' hx] at hj
    have h1γ : (0 : ℝ) < 1 + γi := by linarith
    unfold VotedOwnership.issue at hj
    rw [Pi.single_eq_of_ne (Ne.symm hij)] at hj
    simp only [mul_zero, zero_add] at hj
    have hzero : (1 - lam) * γi = 0 := by
      have hcard' : (0 : ℝ) < (Fintype.card I : ℝ) :=
        VotedOwnership.card_pos_real
      field_simp at hj
      linarith [hj]
    rcases mul_eq_zero.1 hzero with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr h1
  · rintro (rfl | rfl) x hx
    · unfold ConstrainedShares.stepK
      rw [weightsOf_eq_const par hβeq,
        GovernedEconomy.equal_weights_keep hc.ne' hx,
        VotedOwnership.issue_one γi x hγi]
    · unfold ConstrainedShares.stepK
      rw [weightsOf_eq_const par hβeq,
        GovernedEconomy.equal_weights_keep hc.ne' hx]
      funext k
      simp [VotedOwnership.issue]

#print axioms EqualPatienceFrozen.frozen_iff

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Constant-rule identification.** When the used rule is a
constant `lam` at every date, the joined path is Stage 893's
joint path at constant patience. No new path dynamics. -/
theorem sharePathOf_eq_jointPath
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi lam : ℝ) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed con
      (sharePathOf par con γi x0 t) = lam)
    (hγi : 0 ≤ γi) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∀ t, sharePathOf par con γi x0 t
      = GrantSaving.jointPath γi lam (fun _ => c) x0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsimplex : VotedOwnership.Simplex
        (sharePathOf par con γi x0 t) := by
      rw [ih]
      exact GrantSaving.jointPath_simplex γi lam (fun _ => c) x0
        hγi hlam0 hlam1 (fun _ => hc) hx0 t
    show OwnershipShareMap.shareSuccessor par con γi
        (sharePathOf par con γi x0 t) = _
    rw [successor_eq_issue par hc hβeq con γi _ hsimplex,
      hlam t, ih]
    have hjs := GrantSaving.jointPath_simplex γi lam (fun _ => c)
      x0 hγi hlam0 hlam1 (fun _ => hc) hx0 t
    have hstep : GrantSaving.jointPath γi lam (fun _ => c) x0
          (t + 1)
        = VotedOwnership.issue γi lam
            (GrantSaving.jointPath γi lam (fun _ => c) x0 t) := by
      show GrantSaving.jointStep γi lam (fun _ => c) _ = _
      exact EqualPatienceN.joint_equal γi lam c hc _ hjs.2
    rw [hstep]

#print axioms EqualPatienceFrozen.sharePathOf_eq_jointPath

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: a grant moves shares.** Equal patience with
positive issuance and constant used rule below one does not
freeze shares: deviation from uniform decays exactly by
`rho γi lam ^ t` (Stage 893 `jointPath_dev`), shares converge
to uniform (Stage 893 `jointPath_converges`), and a
non-uniform start has already moved at date one. Only the
vote is frozen in this regime: `vote_frozen`. -/
theorem grant_moves_shares
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi lam : ℝ) (hγi : 0 < γi) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0)
    (hlam : ∀ t, GovernanceFeedbackAndAmendment.lamUsed con
      (sharePathOf par con γi x0 t) = lam)
    (hmove : ∃ i, x0 i ≠ 1 / (Fintype.card I : ℝ)) :
    (∀ t i, sharePathOf par con γi x0 t i
        - 1 / (Fintype.card I : ℝ)
      = VotedOwnership.rho γi lam ^ t
          * (x0 i - 1 / (Fintype.card I : ℝ))) ∧
    (∀ i, Tendsto (fun t => sharePathOf par con γi x0 t i)
        atTop (𝓝 (1 / (Fintype.card I : ℝ)))) ∧
    sharePathOf par con γi x0 1 ≠ x0 := by
  have hpath := sharePathOf_eq_jointPath par hc hβeq con γi lam
    x0 hx0 hlam hγi.le hlam0 hlam1.le
  refine ⟨fun t i => by
      rw [hpath t]
      exact EqualPatienceN.jointPath_dev γi lam c x0 hγi.le
        hlam0 hlam1.le hc hx0 i t,
    fun i => by
      have h := EqualPatienceN.jointPath_converges γi lam c x0
        hγi hlam0 hlam1 hc hx0 i
      exact h.congr (fun t => by rw [hpath t]),
    fun hEq => ?_⟩
  obtain ⟨i, hi⟩ := hmove
  have hdev := EqualPatienceN.jointPath_dev γi lam c x0 hγi.le
    hlam0 hlam1.le hc hx0 i 1
  rw [← hpath 1, hEq] at hdev
  simp only [pow_one] at hdev
  have hrho : VotedOwnership.rho γi lam ≠ 1 := by
    have hlt := EqualPatienceN.rho_lt_one γi lam hγi hlam1
    exact ne_of_lt hlt
  have hdev' : x0 i - 1 / (Fintype.card I : ℝ) ≠ 0 :=
    sub_ne_zero.2 hi
  have : (1 - VotedOwnership.rho γi lam)
      * (x0 i - 1 / (Fintype.card I : ℝ)) = 0 := by
    linear_combination hdev
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hrho (by linarith)
  · exact hdev' h1

#print axioms EqualPatienceFrozen.grant_moves_shares

omit [DecidableEq I] in
/-- **Only the vote is frozen under grant.** At equal patience
the share-weighted vote along the constant-rule path equals
its initial value at every date (Stage 1181
`vote_weights_follow`), while shares themselves move by
`grant_moves_shares`. Regime contrast, cited in exact form. -/
theorem vote_frozen {γi lam lo c : ℝ} {x0 : I → ℝ}
    (hγi : 0 ≤ γi) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hc : 0 < c)
    (hx0 : VotedOwnership.Simplex x0)
    (hlam : lam = VotedOwnership.votedRule lo x0 x0) :
    ∀ t, VotedOwnership.votedRule lo
        (UnequalPatienceComputeGE.sharePath γi lam
          (fun _ => c) x0 t)
        (UnequalPatienceComputeGE.sharePath γi lam
          (fun _ => c) x0 t)
      = VotedOwnership.votedRule lo x0 x0 :=
  UnequalPatienceComputeGE.vote_weights_follow hγi hlo0 hlo1 hc
    (fun _ => rfl) hx0 hlam

#print axioms EqualPatienceFrozen.vote_frozen

omit [DecidableEq I] in
/-- **Retaken-vote form.** Stage 1228
`equal_patience_regression`, first leg: at constant patience
the retaken vote is its initial value at every date. Cited in
exact form; the share path itself is `grant_moves_shares`. -/
theorem vote_frozen_retaken
    (p : UnequalPatienceComputeVoting.PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i)
    (hx0 : VotedOwnership.Simplex p.x0)
    {c : ℝ} (hc : 0 < c) (hβeq : ∀ i, p.β i = c) :
    ∀ t, RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t
      = VotedOwnership.votedRule p.lo p.x0 p.x0 :=
  (UnequalPatienceComputeVoting.equal_patience_regression p hγ
    hlo0 hlo1 hβ hx0 hc hβeq).1

#print axioms EqualPatienceFrozen.vote_frozen_retaken

/-- **The grant regime is attainable, through the cap.** At
shares `(3/5, 1/5, 1/5)` with vote cap `1/4` the capped weight
above the mean is below the capped weight below it, so a
constitution with low rule `0` uses rule `0`. Without the cap
the share-weighted vote always returns `1` (Stage 882), so
this regime is a governance outcome, not a default. -/
theorem grant_rule_attainable :
    ∃ con : ComputeConstitutionalAmendments.Constitution,
      con.lo = 0 ∧ con.voteCap = 1 / 4 ∧
      GovernanceFeedbackAndAmendment.lamUsed con
          (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) = 0 := by
  have hcapped :
      DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
          (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ)
        = ![1 / 4, 1 / 5, 1 / 5] := by
    funext i
    fin_cases i <;>
      norm_num [DynamicOwnershipVoteCaps.cappedWeights,
        UnilateralControl.capped]
  have hab : VotedOwnership.above ![1 / 4, 1 / 5, 1 / 5]
        (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ)
      < VotedOwnership.below ![1 / 4, 1 / 5, 1 / 5]
          (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) := by
    unfold VotedOwnership.above VotedOwnership.below
    simp only [Finset.sum_filter, Fin.sum_univ_three,
      Fintype.card_fin]
    norm_num
  refine ⟨⟨0, 1 / 2, 2 / 3, 1 / 4, 0, 0, 0, 0⟩, rfl, rfl, ?_⟩
  show (if VotedOwnership.above
        (DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
          (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ))
        (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ)
      < VotedOwnership.below
        (DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
          (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ))
        (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ)
    then (0 : ℝ) else 1) = 0
  rw [hcapped, ite_eq_left hab]

#print axioms EqualPatienceFrozen.grant_rule_attainable

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: indeterminacy made dynamic.** At low rule `1`
the stationary share set is the whole simplex: every split is
a fixed point and a constant path. Under grant the stationary
set collapses to uniform alone (Stage 893
`stationary_unique`). Joined with Stage 1131
`distribution_free`, the ownership division is exactly the
component aggregates do not identify. -/
theorem indeterminacy_dynamic
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1)
    (γi lam : ℝ) (hγi : 0 < γi) (hlam1 : lam < 1) :
    (∀ x : I → ℝ, VotedOwnership.Simplex x →
      OwnershipShareMap.shareSuccessor par con γi x = x) ∧
    {x : I → ℝ | VotedOwnership.Simplex x ∧
        OwnershipShareMap.shareSuccessor par con γi x = x}
      = {x : I → ℝ | VotedOwnership.Simplex x} ∧
    (∀ x : I → ℝ, VotedOwnership.Simplex x →
      GrantSaving.jointStep γi lam (fun _ => c) x = x →
      ∀ i, x i = 1 / (Fintype.card I : ℝ)) := by
  have hfix : ∀ x : I → ℝ, VotedOwnership.Simplex x →
      OwnershipShareMap.shareSuccessor par con γi x = x := by
    intro x hx
    rw [successor_eq_issue par hc hβeq con γi x hx,
      lamUsed_lo_one con hlo x,
      VotedOwnership.issue_one γi x hγi.le]
  refine ⟨hfix, ?_,
    fun x hx hstep i =>
      EqualPatienceN.stationary_unique γi lam c hγi hlam1 hc x
        hx hstep i⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun hx => ⟨hx, hfix x hx⟩⟩

#print axioms EqualPatienceFrozen.indeterminacy_dynamic

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **GE regression.** Stage 1131 holdings at the stationary
aggregate equal initial holdings at every date for any two
divisions with the same aggregate (Stage 1131
`distribution_free`, cited in exact form), identified with
the frozen share path at common patience and full
depreciation. Partial depreciation is the boundary: Stages
1180/1184, shares then move, not claimed here. -/
theorem ge_regression
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, sharePathOf par con γi x0 t = x0) ∧
    (∀ {A α β : ℝ} {ι : Type*} [Fintype ι], 0 < A → 0 < α →
      α < 1 → 0 < β →
      ∀ (h h' : JointHouseholdSaving.Households ι
          (EndogenousStationaryGE.Ks A α β)) (t : ℕ),
        ∑ i, JointHouseholdSaving.kap A α β
            (EndogenousStationaryGE.Ks A α β) h i t
          = ∑ i, JointHouseholdSaving.kap A α β
              (EndogenousStationaryGE.Ks A α β) h' i t ∧
        (∀ i, JointHouseholdSaving.kap A α β
            (EndogenousStationaryGE.Ks A α β) h i t = h.k0 i) ∧
        (∀ i, JointHouseholdSaving.kap A α β
            (EndogenousStationaryGE.Ks A α β) h' i t
          = h'.k0 i)) :=
  ⟨frozen_lo_one par hc hβeq con hlo γi hγi x0 hx0,
    fun hA hα hα1 hβ h h' t =>
      EndogenousStationaryGE.distribution_free hA hα hα1 hβ h h'
        t⟩

#print axioms EqualPatienceFrozen.ge_regression

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Curvature does not thaw equal patience.** CRRA weights
at equal patience are the constant `c ^ (1 / par.σ)`, the CRRA
successor is bare issuance, and at low rule `1` every split
is a fixed point, exactly as in the log case. -/
theorem crra_equal_frozen
    (par : ComputeEquilibriumParams I κ J) {c : ℝ} (hc : 0 < c)
    (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    OwnershipShareMap.weightsCRRA par
        = (fun _ => c ^ (1 / par.σ)) ∧
    OwnershipShareMap.shareSuccessorCRRA par con γi x
      = VotedOwnership.issue γi
          (GovernanceFeedbackAndAmendment.lamUsed con x) x ∧
    OwnershipShareMap.shareSuccessorCRRA par con γi x = x ∧
    ∀ t, (OwnershipShareMap.shareSuccessorCRRA par con γi)^[t]
        x = x := by
  have hw : OwnershipShareMap.weightsCRRA par
      = fun _ => c ^ (1 / par.σ) := by
    funext i
    unfold OwnershipShareMap.weightsCRRA
    rw [hβeq i]
  have hsucc : OwnershipShareMap.shareSuccessorCRRA par con γi x
      = VotedOwnership.issue γi
          (GovernanceFeedbackAndAmendment.lamUsed con x) x := by
    unfold OwnershipShareMap.shareSuccessorCRRA
      ConstrainedShares.stepK
    rw [hw, GovernedEconomy.equal_weights_keep
      (Real.rpow_pos_of_pos hc _).ne' hx]
  have hfix : OwnershipShareMap.shareSuccessorCRRA par con γi x
      = x := by
    rw [hsucc, lamUsed_lo_one con hlo x,
      VotedOwnership.issue_one γi x hγi]
  refine ⟨hw, hsucc, hfix, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, hfix]

#print axioms EqualPatienceFrozen.crra_equal_frozen

/-- Witness parameters: two types, patience and saving
weights both `(2/3, 2/3)`, masses `(1/2, 1/2)`. -/
def witnessParams :
    ComputeEquilibriumParams (Fin 2) (Fin 1) (Fin 1) :=
  ⟨⟨![1 / 2, 1 / 2], fun _ => 2, fun _ => 0, ![2 / 3, 2 / 3], 0,
      8, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 0, 1, ![1 / 2, 1 / 2]⟩,
    1 / 4, 1 / 2, 0, 0, 1 / 4, 1, 1, 1, ![2 / 3, 2 / 3],
    fun _ => 1, fun _ => 1, 1 / 2⟩

#print axioms EqualPatienceFrozen.witnessParams

/-- Witness constitution: low rule `1`, vote cap `1`. -/
def witnessConstitution :
    ComputeConstitutionalAmendments.Constitution :=
  ⟨1, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩

#print axioms EqualPatienceFrozen.witnessConstitution

/-- Witness parameter validity, field by field. -/
theorem witness_valid : ParamsValid witnessParams :=
  ⟨⟨fun i => by fin_cases i <;> norm_num [witnessParams],
      fun i => by fin_cases i <;> norm_num [witnessParams],
      fun _ => by norm_num [witnessParams],
      fun i => by fin_cases i <;> norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      by norm_num [witnessParams], by norm_num [witnessParams],
      ⟨fun i => by fin_cases i <;> norm_num [witnessParams],
        by norm_num [witnessParams, Fin.sum_univ_two]⟩⟩,
    by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams],
    by unfold outflowRate; norm_num [witnessParams],
    by unfold outflowRate; norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams],
    fun i => by fin_cases i <;> norm_num [witnessParams],
    fun i => by fin_cases i <;> norm_num [witnessParams],
    fun _ => by norm_num [witnessParams],
    fun _ => by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams]⟩

#print axioms EqualPatienceFrozen.witness_valid

/-- **Non-vacuity witness.** Every hypothesis of
`frozen_no_grant` and `frozen_lo_one` holds at the explicit
instance: validity, equal patience `(2/3, 2/3)`, unequal split
`(3/4, 1/4)` on the simplex, low rule `1`, issuance rate
`1/4`, computed used rule `1`, successor and whole path equal
to the split — frozen does not mean uniform. Grant companion
at constant rule `lam = 0`: date-one joint shares
`(7/10, 3/10)`, deviation formula evaluated at date one, and
the split has moved. Stage 1244's vacuity audited in Stage
1247 is not repeated. -/
theorem equal_patience_witness :
    ParamsValid witnessParams ∧
    (∀ i, witnessParams.βi i = 2 / 3) ∧
    VotedOwnership.Simplex (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∧
    witnessConstitution.lo = 1 ∧
    GovernanceFeedbackAndAmendment.lamUsed witnessConstitution
        ![3 / 4, 1 / 4] = 1 ∧
    OwnershipShareMap.shareSuccessor witnessParams
        witnessConstitution (1 / 4) ![3 / 4, 1 / 4]
      = ![3 / 4, 1 / 4] ∧
    (∀ t, sharePathOf witnessParams witnessConstitution (1 / 4)
        ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4]) ∧
    GrantSaving.jointPath (1 / 4) 0 (fun _ => (2 / 3 : ℝ))
        ![3 / 4, 1 / 4] 1 = ![7 / 10, 3 / 10] ∧
    GrantSaving.jointPath (1 / 4) 0 (fun _ => (2 / 3 : ℝ))
        ![3 / 4, 1 / 4] 1 0 - 1 / 2
      = VotedOwnership.rho (1 / 4) 0 * (3 / 4 - 1 / 2) ∧
    GrantSaving.jointPath (1 / 4) 0 (fun _ => (2 / 3 : ℝ))
        ![3 / 4, 1 / 4] 1 ≠ ![3 / 4, 1 / 4] := by
  have hβeq : ∀ i, witnessParams.βi i = 2 / 3 := fun i => by
    fin_cases i <;> norm_num [witnessParams]
  have hsimplex : VotedOwnership.Simplex
      (![3 / 4, 1 / 4] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hlam : GovernanceFeedbackAndAmendment.lamUsed
        witnessConstitution ![3 / 4, 1 / 4] = 1 :=
    lamUsed_lo_one witnessConstitution rfl _
  have hsucc : OwnershipShareMap.shareSuccessor witnessParams
        witnessConstitution (1 / 4) ![3 / 4, 1 / 4]
      = ![3 / 4, 1 / 4] := by
    rw [successor_eq_issue witnessParams (by norm_num) hβeq
      witnessConstitution (1 / 4) _ hsimplex, hlam,
      VotedOwnership.issue_one (1 / 4) _ (by norm_num)]
  have hgrant : GrantSaving.jointPath (1 / 4) 0
        (fun _ => (2 / 3 : ℝ)) ![3 / 4, 1 / 4] 1
      = ![7 / 10, 3 / 10] := by
    show GrantSaving.jointStep (1 / 4) 0 (fun _ => (2 / 3 : ℝ))
        ![3 / 4, 1 / 4] = ![7 / 10, 3 / 10]
    unfold GrantSaving.jointStep
    rw [EqualPatienceN.patience_equal (2 / 3) (by norm_num)
      ![3 / 4, 1 / 4] hsimplex.2]
    funext i
    fin_cases i <;>
      norm_num [VotedOwnership.issue, Fintype.card_fin]
  refine ⟨witness_valid, hβeq, hsimplex, rfl, hlam, hsucc,
    frozen_lo_one witnessParams (by norm_num) hβeq
      witnessConstitution rfl (1 / 4) (by norm_num) _ hsimplex,
    hgrant, ?_, ?_⟩
  · have h := EqualPatienceN.jointPath_dev (1 / 4) 0 (2 / 3)
      ![3 / 4, 1 / 4] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hsimplex 0 1
    norm_num [Fintype.card_fin] at h ⊢
    linarith [h]
  · rw [hgrant]
    intro h
    have h0 := congrFun h 0
    norm_num at h0

#print axioms EqualPatienceFrozen.equal_patience_witness

end EqualPatienceFrozen

end
