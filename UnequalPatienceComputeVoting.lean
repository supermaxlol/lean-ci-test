/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RepeatedComputeIssuanceVoting
import UnequalPatienceComputeGE
import OwnerWeights
import VotedOwnership
import ConstrainedShares
import GrantKeepsEveryone
import NoGrantConcentration
import GovernedEconomy
import ComputeGovernance
import NoArbitrageIssue

/-!
# Unequal patience and the retaken vote (Stage 1228)

Stage 1227 retook the issuance vote every date with supplied saving
weights. This stage gives that vote its direction: the saving weights
are the patience profile `β` itself (Stage 1122 `kappa_pinned` —
owners' saving shares pin the weights to patience up to scale), vote
weights are the shares, and the ballot is `{lo, 1}`. Differential
saving concentrates shares on the most patient type (Stage 1181);
here that concentration is fed back into the rule the owners vote for,
and the feedback has two regimes with an exact boundary between
them.

**Supplied:** the patience profile `β`, the ballot `{lo, 1}` and its
menu, the issue size `γ`, and initial shares. Voting is sincere and
share-weighted; strategic voting over future rules is named open
(Stage 883). **Derived:** the two-regime dichotomy on the realised
rule path, rule capture past the one-half crossing, grant-floor
protection under an explicit threshold, the feedback sign, the
equal-patience regression, and the incidence of the captured rule.

* `patience_path`: the path is Stage 1227's `votePath` at saving
  weights `β` and share weights; shares stay on the simplex, positive
  shares stay positive, the voted rule is always on the ballot, and
  the patient set (maximal-`β` types) is nonempty. Saving weights
  that reproduce the owners' saving shares at positive shares are
  `β` up to a positive scale (`kappa_pinned`).
* `concentration_under_retaken_vote`: the dichotomy is on the
  realised rule path, not assumed. If the rule is pro rata from some
  date on, the uniquely most patient type's share tends to one and
  every other share tends to zero (Stage 1181
  `patient_concentration` transported along the tail; the constant
  pro-rata regression is `less_patient_vanishes`). If instead the
  rule stays below some `lamBar < 1` from some date on and `γ > 0`,
  every share is held above the positive grant floor at `lamBar`
  from the next date and no share tends to zero.
* `eventual_rule_capture`: crossing one half is absorbing. Once the
  most patient type holds more than half the shares, weight above
  the equal share beats weight below it at every later date, the
  vote is pro rata forever, its share is non-decreasing along the
  tail, and concentration completes. The design's weaker trigger —
  merely above the equal share — is false, and is corrected here:
  `grant_floor_protects_rule` exhibits a region where the patient
  type is above the equal share forever and the grant rule wins
  every date.
* `grant_floor_protects_rule`: the grant rule can be self-protecting.
  With at least three holders, patience spread
  `card I * β j ≤ β i` for every `j ≠ i`, the threshold
  `card I * (1 + γ) < 2 * (card I - 1) * (1 - lo) * γ`, and initial
  shares with every other holder below the equal share and the
  patient type below one half, the vote is `lo` at every date, the
  region is preserved, every share keeps the grant floor, and
  eventual pro-rata capture never happens. The threshold is exact
  for the floor bound used; sharpness of the spread condition is
  named open.
* `feedback_speed`: capturing the rule accelerates capture of
  shares. For a holder behind after saving, the share ratio to the
  patient type is weakly decreasing in the issuance rule, with exact
  difference `(s i - s j) * γ * (lam2 - lam1) * (1 + γ) / card I`
  before normalisation; along the path the ratio shrinks by at most
  the patience ratio `β j / β i` per date, exactly that factor on
  pro-rata dates, and strictly less under a grant. Two economies
  differing only in the ballot's low rule are ordered after one
  date. A multi-date comparison of two diverging paths is not
  claimed.
* `equal_patience_regression`: constant `β` recovers the frozen
  vote of Stages 1127/1181 along the retaken path, the path is
  Stage 1181's constant-rule `sharePath` at the date-0 voted rule,
  and every type is patient. Worked example continuing the Stage
  1186 lineage: two types with `β = ![1/2, 5/6]`, `γ = 1`, `lo = 0`,
  equal initial shares — pro rata wins at date 0, shares are
  `![3/8, 5/8]` at date 1, pro rata wins every date, and the patient
  share tends to one.
* `captured_rule_incidence`: under capture the grant leg is voted
  away — `(1 - lamAt t) * γ = 0` from the crossing date, holder loss
  at the no-arbitrage price is zero there (Stage 1145
  `grant_vote_transfers` gives the positive loss on grant dates),
  and aggregate saving `aggPatience β (x t)` tends to the most
  patient type's `β i`, strictly above the population mean patience
  when anyone is less patient. The economy's effective patience is
  selected by the vote dynamics, not by population average.
* `patience_captures_rule` (NEGATIVE): the Stage 1127/1227
  three-owner economy with patience `![1, 1, 3]` votes the grant
  rule at date 0 and pro rata at every later date; the equal grant
  — the only equalising leg — is voted away permanently and the
  patient share tends to one, although every date's vote is sincere,
  share-weighted and majoritarian in the Stage 882 sense. Majority
  rule at each date does not imply majority benefit over dates.
* `no_interior_governance_steady_state` (NEGATIVE): with unequal
  patience there is no interior steady state outside the floor
  regime. Constant interior shares with a constant voted rule force
  the rule to be the grant rule `lo < 1` with every share above the
  issuance floor (Stage 1181 `no_interior_stationary_unequal` rules
  out the pro-rata case); a constant interior retaken-vote path
  votes `lo` at every date. Existence of a floor-regime fixed point
  is characterised, not proved.

**Built on.** Stage 1227 (`RepeatedVote`, `votePath`, `lamAt`,
`vote_path_simplex`, `frozen_regressions`, `flip_dynamics`), Stage
1181 (`sharePath`, `patient_concentration`, `aggPatience`,
`stationary_distribution`, `no_interior_stationary_unequal`), Stage
1122 (`kappa_pinned`), Stage 882 (`Simplex`, `issue`, `below`,
`above`, `votedRule`, `below_invariant`, `issue_one`,
`equal_part_floor`), `ConstrainedShares` (`saveStep`, `stepK`,
`unconstrained_is_special`), Stage 904 (`floor_pos`), Stage 903
(`less_patient_vanishes`), Stage 1127 (`saving_flips_vote`), Stage
1145 (`grant_vote_transfers`), `NoArbitrageIssue` (`pstar`,
`pstar_one`). Stage 956 `top_takes_all` is the same concentration
content under a `DecidableEq` hypothesis and is not imported; Stage
1181's form is used instead.

**Status: PARTIAL.** The direction of the retaken vote is proved for
a binary ballot with sincere share-weighted voting and supplied
prices. Strategic voting over the future rule, menu choice (Stage
1230), coalitions at the produced weights (Stage 1229) and general
equilibrium assembly (Wave 10) remain open.

**Not claimed.** Any real voting rule, platform, or number about a
real economy, or that concentration is desirable: the theorems say
where the rule goes, not where it should.
-/

namespace UnequalPatienceComputeVoting

open Finset Filter Topology

variable {I : Type*} [Fintype I]

/-- An unequal-patience vote: issue size `γ`, ballot low rule `lo`
(the high rule is 1, full pro rata), patience profile `β`, and
initial shares `x0`. Saving weights are `β` and vote weights are the
shares. -/
structure PatienceVote (I : Type*) where
  γ : ℝ
  lo : ℝ
  β : I → ℝ
  x0 : I → ℝ

/-- The Stage 1227 repeated vote at saving weights `β` and share
weights. -/
def toRepeated (p : PatienceVote I) :
    RepeatedComputeIssuanceVoting.RepeatedVote I :=
  ⟨p.γ, p.lo, fun _ => p.β, id, p.x0⟩

/-- The patient set: types of maximal patience. -/
noncomputable def patientSet (p : PatienceVote I) : Finset I :=
  Finset.univ.filter (fun i => ∀ j, p.β j ≤ p.β i)

/-- **The patience path.** Shares stay on the simplex, positive
shares stay positive, the voted rule is the share-weighted vote on
current shares and always lies on the ballot, each step is saving at
patience weights then issuance at the voted rule, the patient set is
the maximal-patience types and is nonempty, and saving weights
reproducing the owners' saving shares are patience up to scale. -/
theorem patience_path [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0) :
    (∀ t, VotedOwnership.Simplex
        (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)) ∧
      (∀ i, 0 < p.x0 i → ∀ t,
        0 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ∧
      (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t
        = VotedOwnership.votedRule p.lo
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)) ∧
      (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = p.lo ∨
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
      (∀ t, RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1)
        = VotedOwnership.issue p.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
          (ConstrainedShares.saveStep p.β
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t))) ∧
      (∀ i, i ∈ patientSet p ↔ ∀ j, p.β j ≤ p.β i) ∧
      (∃ i, i ∈ patientSet p) ∧
      ((∀ i, 0 < p.x0 i) → ∀ κ : I → ℝ, (∀ i, 0 < κ i) →
        (∀ i, ConstrainedShares.saveStep κ p.x0 i
          = ConstrainedShares.saveStep p.β p.x0 i) →
        ∃ c, 0 < c ∧ ∀ i, κ i = c * p.β i) := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < p.x0 i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, p.x0 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hx0.1 i)
    rw [hx0.2] at hsum
    norm_num at hsum
  have hsimplex : ∀ t, VotedOwnership.Simplex
      (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t) :=
    fun t => (RepeatedComputeIssuanceVoting.vote_path_simplex
      (toRepeated p) i0 hγ hlo0 hlo1 (fun _ i => (hβ i).le)
      (fun _ => hβ i0) hx0 hi0 t).1
  have hpos : ∀ i, 0 < p.x0 i → ∀ t,
      0 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i :=
    fun i hi t => (RepeatedComputeIssuanceVoting.vote_path_simplex
      (toRepeated p) i hγ hlo0 hlo1 (fun _ j => (hβ j).le)
      (fun _ => hβ i) hx0 hi t).2.1
  have hballot : ∀ t,
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = p.lo ∨
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 :=
    fun t => (RepeatedComputeIssuanceVoting.vote_path_simplex
      (toRepeated p) i0 hγ hlo0 hlo1 (fun _ i => (hβ i).le)
      (fun _ => hβ i0) hx0 hi0 t).2.2.1
  refine ⟨hsimplex, hpos, fun t => rfl, hballot, fun t => rfl,
    fun i => by simp [patientSet], ?_, fun hxpos κ hκ hsave => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ p.β
      Finset.univ_nonempty
    exact ⟨i, by simp [patientSet, hi]⟩
  · exact OwnerWeights.kappa_pinned (κ := κ) (β := p.β) (x := p.x0)
      hκ hβ hxpos hsave

/-- **Two regimes on the realised rule path.** If the vote is pro
rata from some date on, the uniquely most patient type concentrates
all ownership; if the vote stays bounded away from pro rata, the
grant floor keeps every holder in. The constant pro-rata path is
the Stage 903/1181 regression. -/
theorem concentration_under_retaken_vote [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i) :
    ((∃ T, ∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) →
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i)
        atTop (𝓝 1) ∧
      (∀ j, j ≠ i → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
      ∃ T, (∀ t, T ≤ t →
          RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
        ∀ s t, T ≤ s → s ≤ t →
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) s i ≤
            RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ∧
    (∀ lamBar T, lamBar < 1 →
      (∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t ≤ lamBar) →
      0 < p.γ →
      (∀ t, T ≤ t → ∀ j, (1 - lamBar) * p.γ / (Fintype.card I : ℝ)
          / (1 + p.γ) ≤
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j) ∧
      ∀ j, ¬ Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t j)
      atTop (𝓝 0)) := by
  obtain ⟨hsimplex, hpos, -, -, hstep, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  refine ⟨fun hT => ?_, fun lamBar T hlamBar hT hγpos => ?_,
    fun j hj => ?_⟩
  · obtain ⟨T, hT⟩ := hT
    have hshift : ∀ t,
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (T + t)
          = UnequalPatienceComputeGE.sharePath p.γ 1 p.β
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) T) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h1 : T + (t + 1) = (T + t) + 1 := by omega
        rw [h1, hstep (T + t), hT (T + t) (Nat.le_add_right T t), ih]
        show VotedOwnership.issue p.γ 1
            (ConstrainedShares.saveStep p.β
              (UnequalPatienceComputeGE.sharePath p.γ 1 p.β
                (RepeatedComputeIssuanceVoting.votePath (toRepeated p) T) t))
          = ConstrainedShares.pathK p.γ 1 (fun _ => p.β)
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) T) (t + 1)
        rw [ConstrainedShares.pathK_succ]
        rfl
    obtain ⟨hmono, hvanish, hlim⟩ :=
      UnequalPatienceComputeGE.patient_concentration (γ := p.γ)
        (β := p.β)
        (x0 := RepeatedComputeIssuanceVoting.votePath (toRepeated p) T)
        (i := i) hγ hβ (hsimplex T) (hpos i hi0 T) hmax
    have hlim' : Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + T) i)
        atTop (𝓝 1) := by
      have heq : (fun t =>
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + T) i)
          = fun t => UnequalPatienceComputeGE.sharePath p.γ 1 p.β
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) T) t i := by
        funext t
        rw [Nat.add_comm t T, hshift t]
      rw [heq]
      exact hlim
    have hvanish' : ∀ j, j ≠ i → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0) := by
      intro j hj
      have h1 : Tendsto (fun t =>
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + T) j)
          atTop (𝓝 0) := by
        have heq : (fun t =>
            RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + T) j)
            = fun t => UnequalPatienceComputeGE.sharePath p.γ 1 p.β
              (RepeatedComputeIssuanceVoting.votePath (toRepeated p) T) t j := by
          funext t
          rw [Nat.add_comm t T, hshift t]
        rw [heq]
        exact hvanish j hj
      exact (tendsto_add_atTop_iff_nat T).mp h1
    refine ⟨(tendsto_add_atTop_iff_nat T).mp hlim', hvanish', T, hT,
      fun s t hs hst => ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨b, hb⟩ : ∃ b, t = T + b := ⟨t - T, by omega⟩
    have hab : a ≤ b := by omega
    rw [hshift a, hb, hshift b]
    exact hmono hab
  · have hfloor : ∀ t, T ≤ t → ∀ j, (1 - lamBar) * p.γ
        / (Fintype.card I : ℝ) / (1 + p.γ) ≤
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j := by
      intro t ht j
      have h1 := (RepeatedComputeIssuanceVoting.vote_path_simplex
        (toRepeated p) i hγ hlo0 hlo1 (fun _ k => (hβ k).le)
        (fun _ => hβ i) hx0 hi0 t).2.2.2.1 j
      have h1' : (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
            * p.γ / (Fintype.card I : ℝ) / (1 + p.γ) ≤
          RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j :=
        h1
      refine le_trans ?_ h1'
      rw [div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + p.γ),
        div_le_div_iff_of_pos_right
          (VotedOwnership.card_pos_real (I := I))]
      exact mul_le_mul_of_nonneg_right (by linarith [hT t ht]) hγ
    refine ⟨hfloor, fun j hlim => ?_⟩
    have hfpos : 0 < (1 - lamBar) * p.γ / (Fintype.card I : ℝ)
        / (1 + p.γ) :=
      GrantKeepsEveryone.floor_pos (I := I) p.γ lamBar hγpos hlamBar
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hlim.eventually (gt_mem_nhds hfpos))
    have hM := hN (max N (T + 1)) (le_max_left N (T + 1))
    have hge : T ≤ max N (T + 1) - 1 := by
      have := le_max_right N (T + 1)
      omega
    have hfl := hfloor (max N (T + 1) - 1) hge j
    rw [Nat.sub_add_cancel (by
      have := le_max_right N (T + 1)
      omega : 1 ≤ max N (T + 1))] at hfl
    linarith
  · have h1 := NoGrantConcentration.less_patient_vanishes p.γ hγ p.β p.x0
      hβ hx0 j i hi0 (hmax j hj)
    refine h1.congr (fun t => ?_)
    show GrantSaving.jointPath p.γ 1 p.β p.x0 t j
      = UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t j
    rw [show UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t
        = ConstrainedShares.pathK p.γ 1 (fun _ => p.β) p.x0 t from rfl,
      ConstrainedShares.unconstrained_is_special]

/-- **Crossing one half captures the rule.** Once the most patient
type holds more than half the shares, the share-weighted vote is pro
rata at every later date, its share never falls back, and ownership
concentrates completely. Merely above the equal share does not
suffice — see `grant_floor_protects_rule`. -/
theorem eventual_rule_capture [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i) :
    (∀ T, 1 / 2 <
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) T i →
      (∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 ∧
        1 / 2 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ∧
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i)
        atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
    (1 / 2 < p.x0 i → ∀ t,
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) := by
  obtain ⟨hsimplex, -, hlameq, -, hstep, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  have hvote : ∀ t, 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i →
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 := by
    intro t ht
    rw [hlameq t]
    unfold VotedOwnership.votedRule
    rw [ite_eq_right]
    set x := RepeatedComputeIssuanceVoting.votePath (toRepeated p) t with hx
    classical
    have hsum_le : VotedOwnership.below x x + VotedOwnership.above x x
        ≤ 1 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j => x j < 1 / (Fintype.card I : ℝ)))
          (Finset.univ.filter
            (fun j => 1 / (Fintype.card I : ℝ) < x j)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        linarith
      have hunion : (Finset.univ.filter
            (fun j => x j < 1 / (Fintype.card I : ℝ))) ∪
          (Finset.univ.filter (fun j => 1 / (Fintype.card I : ℝ) < x j))
          ⊆ Finset.univ := Finset.subset_univ _
      have h1 : ∑ j ∈ (Finset.univ.filter
            (fun j => x j < 1 / (Fintype.card I : ℝ))) ∪
          (Finset.univ.filter (fun j => 1 / (Fintype.card I : ℝ) < x j)),
          x j ≤ ∑ j, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion
          (fun j _ _ => (hsimplex t).1 j)
      rw [Finset.sum_union hdisj, (hsimplex t).2] at h1
      exact h1
    by_cases hcard : 1 / (Fintype.card I : ℝ) < x i
    · have habove : x i ≤ VotedOwnership.above x x :=
        Finset.single_le_sum (f := x) (fun j _ => (hsimplex t).1 j)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hcard⟩)
      intro hlt
      linarith
    · push Not at hcard
      have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
        VotedOwnership.card_pos_real (I := I)
      have hcard2 : (Fintype.card I : ℝ) < 2 := by
        by_contra h
        push Not at h
        have h1 : (1 : ℝ) / (Fintype.card I : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h
        linarith
      have hcard1 : Fintype.card I = 1 := by
        have hpos1 : 0 < Fintype.card I := Fintype.card_pos
        have hlt2 : Fintype.card I < 2 := by exact_mod_cast hcard2
        omega
      obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hcard1
      have hia : i = a := ha i
      have hxi : x i = 1 := by
        have huniv : (Finset.univ : Finset I) = {a} :=
          Finset.eq_singleton_iff_unique_mem.2
            ⟨Finset.mem_univ a, fun b _ => ha b⟩
        have h := (hsimplex t).2
        rw [huniv, Finset.sum_singleton] at h
        rw [hia]
        exact h
      have hbelow : VotedOwnership.below x x = 0 := by
        unfold VotedOwnership.below
        rw [Finset.filter_false_of_mem (fun j _ => ?_), Finset.sum_empty]
        have hja : j = a := ha j
        rw [hja, ← hia, hxi, hcard1]
        norm_num
      have habove : VotedOwnership.above x x = 0 := by
        unfold VotedOwnership.above
        rw [Finset.filter_false_of_mem (fun j _ => ?_), Finset.sum_empty]
        have hja : j = a := ha j
        rw [hja, ← hia, hxi, hcard1]
        norm_num
      rw [hbelow, habove]
      norm_num
  have hpersist : ∀ t, 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i →
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i ≤
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) i := by
    intro t ht
    set x := RepeatedComputeIssuanceVoting.votePath (toRepeated p) t with hx
    have hagg_pos : 0 < ∑ j, p.β j * x j :=
      lt_of_lt_of_le (mul_pos (hβ i) (by linarith : 0 < x i))
        (Finset.single_le_sum
          (fun j _ => mul_nonneg (hβ j).le ((hsimplex t).1 j))
          (Finset.mem_univ i))
    have hagg_le : ∑ j, p.β j * x j ≤ p.β i := by
      calc ∑ j, p.β j * x j ≤ ∑ j, p.β i * x j := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hji : j = i
            · subst hji
              exact le_refl _
            · exact mul_le_mul_of_nonneg_right (hmax j hji).le
                ((hsimplex t).1 j)
        _ = p.β i := by rw [← Finset.mul_sum, (hsimplex t).2, mul_one]
    have hnext : RepeatedComputeIssuanceVoting.votePath (toRepeated p)
        (t + 1) i = p.β i * x i / ∑ j, p.β j * x j := by
      rw [hstep t, hvote t ht, VotedOwnership.issue_one p.γ _ hγ]
      rfl
    rw [hnext, le_div_iff₀ hagg_pos]
    nlinarith [mul_le_mul_of_nonneg_right hagg_le ((hsimplex t).1 i)]
  have hmain : ∀ T, 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) T i →
      ∀ t, T ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 ∧
        1 / 2 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i := by
    intro T hT t ht
    have hhalf : ∀ t, T ≤ t → 1 / 2 <
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hT
      | succ t ht ih => exact lt_of_lt_of_le ih (hpersist t ih)
    exact ⟨hvote t (hhalf t ht), hhalf t ht⟩
  refine ⟨fun T hT => ?_, fun h0 t => ?_⟩
  · obtain ⟨hlim, hvanish, -⟩ :=
      (concentration_under_retaken_vote p hγ hlo0 hlo1 hβ hx0 hi0
        hmax).1 ⟨T, fun t ht => (hmain T hT t ht).1⟩
    exact ⟨hmain T hT, hlim, hvanish⟩
  · exact (hmain 0 h0 t (Nat.zero_le t)).1

/-- **The grant floor protects the rule.** With at least three
holders, patience spread `card I * β j ≤ β i` away from the patient
type, and the threshold
`card I * (1 + γ) < 2 * (card I - 1) * (1 - lo) * γ`, an initial
region with every other holder below the equal share and the patient
type below one half is preserved forever: the grant rule wins every
date although the patient type is above the equal share throughout,
and pro-rata capture never happens. -/
theorem grant_floor_protects_rule [Nonempty I] [DecidableEq I]
    (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hcard : 3 ≤ Fintype.card I)
    (hspread : ∀ j, j ≠ i → (Fintype.card I : ℝ) * p.β j ≤ p.β i)
    (hthresh : (Fintype.card I : ℝ) * (1 + p.γ)
      < 2 * ((Fintype.card I : ℝ) - 1) * (1 - p.lo) * p.γ)
    (hregion0 : (∀ j, j ≠ i → p.x0 j < 1 / (Fintype.card I : ℝ)) ∧
      p.x0 i < 1 / 2) :
    (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = p.lo ∧
      (∀ j, j ≠ i →
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j
          < 1 / (Fintype.card I : ℝ)) ∧
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i < 1 / 2 ∧
      1 / (Fintype.card I : ℝ) <
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ∧
    (∀ t j, (1 - p.lo) * p.γ / (Fintype.card I : ℝ) / (1 + p.γ) ≤
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j) ∧
    ¬ ∃ T, ∀ t, T ≤ t →
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 := by
  obtain ⟨hsimplex, -, hlameq, -, hstep, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  set n : ℝ := (Fintype.card I : ℝ) with hn_def
  set x : ℕ → I → ℝ :=
    RepeatedComputeIssuanceVoting.votePath (toRepeated p) with hx_def
  have hn3 : (3 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hcard
  have hn : 0 < n := by linarith
  have hn0 : n ≠ 0 := hn.ne'
  have hγ1 : (1 + p.γ) ≠ 0 := by linarith
  have hγpos : 0 < p.γ := by
    by_contra h
    push Not at h
    have hγ0 : p.γ = 0 := le_antisymm h hγ
    rw [hγ0] at hthresh
    simp at hthresh
    linarith
  have hlo1' : p.lo < 1 := by
    by_contra h
    push Not at h
    have hloeq : p.lo = 1 := le_antisymm hlo1 h
    rw [hloeq] at hthresh
    simp at hthresh
    have hpos : 0 < n * (1 + p.γ) := mul_pos hn (by linarith)
    linarith
  have hF : 1 / 2 < (n - 1) * ((1 - p.lo) * p.γ / n / (1 + p.γ)) := by
    have h1 : (1 / 2) * (n * (1 + p.γ)) < (n - 1) * ((1 - p.lo) * p.γ) := by
      have h := hthresh
      ring_nf at h ⊢
      linarith
    have h2 : (n - 1) * ((1 - p.lo) * p.γ / n / (1 + p.γ))
        = ((n - 1) * ((1 - p.lo) * p.γ)) / (n * (1 + p.γ)) := by
      field_simp
    rw [h2, lt_div_iff₀ (mul_pos hn (by linarith : (0 : ℝ) < 1 + p.γ))]
    exact h1
  have habove_mean : ∀ t, (∀ j, j ≠ i → x t j < 1 / n) → 1 / n < x t i := by
    intro t hreg
    have herase_ne : (Finset.univ.erase i).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
        by_contra h
        push Not at h
        have h1 : Fintype.card I = 1 :=
          Fintype.card_eq_one_iff.2 ⟨i, fun b => h b⟩
        omega
      exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, x t j < (n - 1) / n := by
      calc ∑ j ∈ Finset.univ.erase i, x t j
          < ∑ _j ∈ Finset.univ.erase i, (1 / n) :=
            Finset.sum_lt_sum_of_nonempty herase_ne
              (fun j hj => hreg j (Finset.ne_of_mem_erase hj))
        _ = (n - 1) / n := by
            rw [Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ Fintype.card I), Nat.cast_one,
              ← hn_def]
            field_simp
    have hxi : x t i = 1 - ∑ j ∈ Finset.univ.erase i, x t j := by
      have h := Finset.add_sum_erase Finset.univ (x t) (Finset.mem_univ i)
      rw [(hsimplex t).2] at h
      linarith
    have hmean : (1 : ℝ) - (n - 1) / n = 1 / n := by
      field_simp
      ring
    rw [hxi]
    linarith
  have hvote : ∀ t, (∀ j, j ≠ i → x t j < 1 / n) → x t i < 1 / 2 →
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = p.lo := by
    intro t hreg hi_half
    have hi_mean := habove_mean t hreg
    have hbelow : VotedOwnership.below (x t) (x t) = 1 - x t i := by
      unfold VotedOwnership.below
      rw [← hn_def]
      have hfilter : Finset.univ.filter (fun j => x t j < 1 / n)
          = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · intro hj
          refine fun hji => ?_
          subst hji
          linarith
        · intro hj
          exact hreg j hj
      rw [hfilter]
      have h := Finset.add_sum_erase Finset.univ (x t) (Finset.mem_univ i)
      rw [(hsimplex t).2] at h
      linarith
    have habove : VotedOwnership.above (x t) (x t) = x t i := by
      unfold VotedOwnership.above
      rw [← hn_def]
      have hfilter : Finset.univ.filter (fun j => 1 / n < x t j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hji
          exact not_lt.2 (hreg j hji).le hj
        · intro hji
          subst hji
          exact hi_mean
      rw [hfilter, Finset.sum_singleton]
    rw [hlameq t]
    unfold VotedOwnership.votedRule
    rw [ite_eq_left (by rw [habove, hbelow]; linarith)]
  have hregion : ∀ t, (∀ j, j ≠ i → x t j < 1 / n) ∧ x t i < 1 / 2 := by
    intro t
    induction t with
    | zero => exact ⟨hregion0.1, hregion0.2⟩
    | succ t ih =>
      obtain ⟨hreg, hi_half⟩ := ih
      have hi_mean := habove_mean t hreg
      have hlam := hvote t hreg hi_half
      have hagg_pos : 0 < ∑ j, p.β j * x t j :=
        lt_of_lt_of_le (mul_pos (hβ i) (by
            have h1 : (0 : ℝ) < 1 / n := by positivity
            linarith))
          (Finset.single_le_sum
            (fun j _ => mul_nonneg (hβ j).le ((hsimplex t).1 j))
            (Finset.mem_univ i))
      have hagg_ge : p.β i * x t i ≤ ∑ j, p.β j * x t j :=
        Finset.single_le_sum
          (fun j _ => mul_nonneg (hβ j).le ((hsimplex t).1 j))
          (Finset.mem_univ i)
      constructor
      · intro j hj
        have hsj : ConstrainedShares.saveStep p.β (x t) j < 1 / n := by
          show p.β j * x t j / (∑ k, p.β k * x t k) < 1 / n
          rw [div_lt_iff₀ hagg_pos]
          have h1 : n * (p.β j * x t j) < ∑ k, p.β k * x t k := by
            calc n * (p.β j * x t j) = (n * p.β j) * x t j := by ring
              _ ≤ p.β i * x t j :=
                  mul_le_mul_of_nonneg_right (hspread j hj)
                    ((hsimplex t).1 j)
              _ < p.β i * (1 / n) :=
                  mul_lt_mul_of_pos_left (hreg j hj) (hβ i)
              _ < p.β i * x t i :=
                  mul_lt_mul_of_pos_left hi_mean (hβ i)
              _ ≤ ∑ k, p.β k * x t k := hagg_ge
          have h2 : (1 / n) * (∑ k, p.β k * x t k)
              = (∑ k, p.β k * x t k) / n := by ring
          rw [h2, lt_div_iff₀ hn, mul_comm]
          exact h1
        have hnext : x (t + 1) j = VotedOwnership.issue p.γ p.lo
            (ConstrainedShares.saveStep p.β (x t)) j := by
          rw [hstep t, hlam]
        rw [hnext]
        exact (VotedOwnership.below_invariant p.γ p.lo
          (ConstrainedShares.saveStep p.β (x t)) j hγ hlo0).2 hsj
      · have hfloor_t : ∀ j, (1 - p.lo) * p.γ / n / (1 + p.γ)
            ≤ x (t + 1) j := by
          intro j
          have h1 := (RepeatedComputeIssuanceVoting.vote_path_simplex
            (toRepeated p) i hγ hlo0 hlo1 (fun _ k => (hβ k).le)
            (fun _ => hβ i) hx0 (by
              have h1 : (0 : ℝ) < 1 / n := by positivity
              have h2 : 1 / n < p.x0 i := habove_mean 0 hregion0.1
              exact lt_trans h1 h2) t).2.2.2.1 j
          rwa [hlam] at h1
        have hsum_erase : (n - 1) * ((1 - p.lo) * p.γ / n / (1 + p.γ))
            ≤ ∑ j ∈ Finset.univ.erase i, x (t + 1) j := by
          calc (n - 1) * ((1 - p.lo) * p.γ / n / (1 + p.γ))
              = ∑ _j ∈ Finset.univ.erase i,
                  ((1 - p.lo) * p.γ / n / (1 + p.γ)) := by
                rw [Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ Fintype.card I),
                  Nat.cast_one, ← hn_def]
            _ ≤ ∑ j ∈ Finset.univ.erase i, x (t + 1) j :=
                Finset.sum_le_sum fun j _ => hfloor_t j
        have hxi : x (t + 1) i
            = 1 - ∑ j ∈ Finset.univ.erase i, x (t + 1) j := by
          have h := Finset.add_sum_erase Finset.univ (x (t + 1))
            (Finset.mem_univ i)
          rw [(hsimplex (t + 1)).2] at h
          linarith
        rw [hxi]
        linarith
  refine ⟨fun t => ⟨hvote t (hregion t).1 (hregion t).2, (hregion t).1,
      (hregion t).2, habove_mean t (hregion t).1⟩, fun t j => ?_,
    fun hT => ?_⟩
  · have h1 := (RepeatedComputeIssuanceVoting.vote_path_simplex
      (toRepeated p) i hγ hlo0 hlo1 (fun _ k => (hβ k).le)
      (fun _ => hβ i) hx0 (by
        have h1 : (0 : ℝ) < 1 / n := by positivity
        have h2 : 1 / n < p.x0 i := habove_mean 0 hregion0.1
        exact lt_trans h1 h2) t).2.2.2.1 j
    rwa [hvote t (hregion t).1 (hregion t).2] at h1
  · obtain ⟨T, hT⟩ := hT
    have h1 := hT T le_rfl
    rw [hvote T (hregion T).1 (hregion T).2] at h1
    linarith

/-- **Feedback: the rule moves concentration speed.** For a holder
behind after saving, a higher issuance rule weakly shrinks its share
ratio to the patient type; along the path the ratio falls by at most
the patience ratio per date, exactly that factor on pro-rata dates.
Two economies differing only in the ballot's low rule are ordered
after one date. -/
theorem feedback_speed [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i j : I} :
    (∀ lam1 lam2, 0 ≤ lam1 → lam1 ≤ lam2 → lam2 ≤ 1 →
      ∀ s : I → ℝ, (∀ k, 0 ≤ s k) → 0 < s i → s j ≤ s i →
      VotedOwnership.issue p.γ lam2 s j
          / VotedOwnership.issue p.γ lam2 s i ≤
        VotedOwnership.issue p.γ lam1 s j
          / VotedOwnership.issue p.γ lam1 s i) ∧
    (∀ t, 0 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i →
      0 < RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j →
      p.β j * RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j ≤
        p.β i * RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i →
      (p.β j / p.β i) *
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j
            / RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i) ≤
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j
          / RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) i ∧
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j
          / RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) i
        ≤ 1 ∧
      (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 →
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) j
            / RepeatedComputeIssuanceVoting.votePath (toRepeated p) (t + 1) i
          = (p.β j / p.β i) *
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j
              / RepeatedComputeIssuanceVoting.votePath (toRepeated p) t i))) ∧
    (∀ q : PatienceVote I, q.γ = p.γ → q.β = p.β → q.x0 = p.x0 →
      0 ≤ q.lo → q.lo ≤ 1 → p.lo ≤ q.lo →
      (∀ k, 0 ≤ ConstrainedShares.saveStep p.β p.x0 k) →
      0 < ConstrainedShares.saveStep p.β p.x0 i →
      ConstrainedShares.saveStep p.β p.x0 j ≤
        ConstrainedShares.saveStep p.β p.x0 i →
      RepeatedComputeIssuanceVoting.votePath (toRepeated q) 1 j
          / RepeatedComputeIssuanceVoting.votePath (toRepeated q) 1 i ≤
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1 j
          / RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1 i) := by
  obtain ⟨hsimplex, -, hlameq, hlamballot, hstep, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real (I := I)
  have hcompare : ∀ lam1 lam2, 0 ≤ lam1 → lam1 ≤ lam2 → lam2 ≤ 1 →
      ∀ s : I → ℝ, (∀ k, 0 ≤ s k) → 0 < s i → s j ≤ s i →
      VotedOwnership.issue p.γ lam2 s j
          / VotedOwnership.issue p.γ lam2 s i ≤
        VotedOwnership.issue p.γ lam1 s j
          / VotedOwnership.issue p.γ lam1 s i := by
    intro lam1 lam2 hlam1 hlam12 hlam2 s hs hsi hsji
    have hden : ∀ lam, 0 ≤ lam → lam ≤ 1 →
        0 < (1 + lam * p.γ) * s i
          + (1 - lam) * p.γ / (Fintype.card I : ℝ) := by
      intro lam hlam0 hlam1'
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by nlinarith [mul_nonneg hlam0 hγ]) hsi)
        (div_nonneg (mul_nonneg (by linarith) hγ) hn.le)
    have hratio : ∀ lam, VotedOwnership.issue p.γ lam s j
        / VotedOwnership.issue p.γ lam s i
        = ((1 + lam * p.γ) * s j
            + (1 - lam) * p.γ / (Fintype.card I : ℝ))
          / ((1 + lam * p.γ) * s i
            + (1 - lam) * p.γ / (Fintype.card I : ℝ)) := by
      intro lam
      unfold VotedOwnership.issue
      rw [div_div_div_cancel_right₀ (by linarith : (1 + p.γ) ≠ 0)]
    rw [hratio lam2, hratio lam1,
      div_le_div_iff₀ (hden lam2 (le_trans hlam1 hlam12) hlam2)
        (hden lam1 hlam1 (le_trans hlam12 hlam2))]
    have hdiff : ((1 + lam1 * p.γ) * s j
          + (1 - lam1) * p.γ / (Fintype.card I : ℝ))
        * ((1 + lam2 * p.γ) * s i
          + (1 - lam2) * p.γ / (Fintype.card I : ℝ))
        - ((1 + lam2 * p.γ) * s j
          + (1 - lam2) * p.γ / (Fintype.card I : ℝ))
        * ((1 + lam1 * p.γ) * s i
          + (1 - lam1) * p.γ / (Fintype.card I : ℝ))
        = (s i - s j) * p.γ * (lam2 - lam1) * (1 + p.γ)
          / (Fintype.card I : ℝ) := by
      field_simp [hn.ne']
      ring
    have hnonneg : 0 ≤ (s i - s j) * p.γ * (lam2 - lam1) * (1 + p.γ)
        / (Fintype.card I : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (sub_nonneg.2 hsji) hγ) (sub_nonneg.2 hlam12)) (by linarith)) hn.le
    linarith
  refine ⟨hcompare, fun t hxi hxj hle => ?_, fun q hqγ hqβ hqx0 hqlo0
      hqlo1 hploq hsnn hsi hsji => ?_⟩
  · set x := RepeatedComputeIssuanceVoting.votePath (toRepeated p) with hx_def
    have hagg_pos : 0 < ∑ k, p.β k * x t k :=
      lt_of_lt_of_le (mul_pos (hβ i) hxi)
        (Finset.single_le_sum
          (fun k _ => mul_nonneg (hβ k).le ((hsimplex t).1 k))
          (Finset.mem_univ i))
    have hsj_le : ConstrainedShares.saveStep p.β (x t) j ≤
        ConstrainedShares.saveStep p.β (x t) i := by
      show p.β j * x t j / (∑ k, p.β k * x t k)
        ≤ p.β i * x t i / (∑ k, p.β k * x t k)
      exact (div_le_div_iff_of_pos_right hagg_pos).2 hle
    have hsnn : ∀ k, 0 ≤ ConstrainedShares.saveStep p.β (x t) k :=
      fun k => ConstrainedShares.saveStep_nonneg p.β (x t)
        (fun m => (hβ m).le) (hsimplex t).1 k
    have hsi : 0 < ConstrainedShares.saveStep p.β (x t) i := by
      show 0 < p.β i * x t i / (∑ k, p.β k * x t k)
      exact div_pos (mul_pos (hβ i) hxi) hagg_pos
    have hlam_bounds : 0 ≤ RepeatedComputeIssuanceVoting.lamAt
          (toRepeated p) t ∧
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t ≤ 1 := by
      rcases hlamballot t with h | h <;> rw [h] <;> constructor <;> linarith
    have hratio_eq : ConstrainedShares.saveStep p.β (x t) j
        / ConstrainedShares.saveStep p.β (x t) i
        = (p.β j / p.β i) * (x t j / x t i) := by
      show (p.β j * x t j / (∑ k, p.β k * x t k))
          / (p.β i * x t i / (∑ k, p.β k * x t k))
        = (p.β j / p.β i) * (x t j / x t i)
      rw [div_div_div_cancel_right₀ hagg_pos.ne', div_mul_div_comm]
    have hnext : ∀ k, x (t + 1) k = VotedOwnership.issue p.γ
        (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
        (ConstrainedShares.saveStep p.β (x t)) k := fun k => by
      rw [hstep t]
    have hle1 : x (t + 1) j ≤ x (t + 1) i := by
      rw [hnext j, hnext i]
      unfold VotedOwnership.issue
      rw [div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + p.γ)]
      have hcoeff : (0 : ℝ) ≤ 1
          + RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t * p.γ := by
        nlinarith [mul_nonneg hlam_bounds.1 hγ]
      have h1 := mul_le_mul_of_nonneg_left hsj_le hcoeff
      linarith
    have hpos_next : 0 < x (t + 1) i := by
      rw [hnext i]
      unfold VotedOwnership.issue
      exact div_pos (add_pos_of_pos_of_nonneg
        (mul_pos (by
          nlinarith [mul_nonneg hlam_bounds.1 hγ]) hsi)
        (div_nonneg (mul_nonneg (by linarith [hlam_bounds.2]) hγ) hn.le))
        (by linarith)
    refine ⟨?_, (div_le_one hpos_next).2 hle1, fun hlam1 => ?_⟩
    · have h1 := hcompare
        (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) 1
        hlam_bounds.1 hlam_bounds.2 le_rfl
        (ConstrainedShares.saveStep p.β (x t)) hsnn hsi hsj_le
      rw [VotedOwnership.issue_one p.γ _ hγ] at h1
      rw [hnext j, hnext i, ← hratio_eq]
      exact h1
    · rw [hnext j, hnext i, hlam1, VotedOwnership.issue_one p.γ _ hγ,
        hratio_eq]
  · have hlam_le : RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0 ≤
        RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0 := by
      have hp : RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0
          = VotedOwnership.votedRule p.lo p.x0 p.x0 := hlameq 0
      have hq : RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0
          = VotedOwnership.votedRule q.lo p.x0 p.x0 := by
        show VotedOwnership.votedRule q.lo
            (RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0)
            (RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0)
          = VotedOwnership.votedRule q.lo p.x0 p.x0
        rw [show RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0
          = p.x0 from hqx0]
      rw [hp, hq]
      unfold VotedOwnership.votedRule
      split_ifs
      · exact hploq
      · exact le_refl 1
    have hlam_p : 0 ≤ RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0 ∧
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0 ≤ 1 := by
      rcases hlamballot 0 with h | h <;> rw [h] <;> constructor <;> linarith
    have hlam_q : RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0 ≤ 1 := by
      have hq : RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0
          = VotedOwnership.votedRule q.lo p.x0 p.x0 := by
        show VotedOwnership.votedRule q.lo
            (RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0)
            (RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0)
          = VotedOwnership.votedRule q.lo p.x0 p.x0
        rw [show RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0
          = p.x0 from hqx0]
      rw [hq]
      unfold VotedOwnership.votedRule
      split_ifs <;> linarith
    have hnext_p : ∀ k,
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1 k
          = VotedOwnership.issue p.γ
            (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0)
            (ConstrainedShares.saveStep p.β p.x0) k :=
        fun k => congrFun (hstep 0) k
    have hnext_q : ∀ k,
        RepeatedComputeIssuanceVoting.votePath (toRepeated q) 1 k
          = VotedOwnership.issue p.γ
            (RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0)
            (ConstrainedShares.saveStep p.β p.x0) k := by
      intro k
      show VotedOwnership.issue q.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0)
          (ConstrainedShares.saveStep q.β
            (RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0)) k
        = VotedOwnership.issue p.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0)
          (ConstrainedShares.saveStep p.β p.x0) k
      rw [hqγ, hqβ,
        show RepeatedComputeIssuanceVoting.votePath (toRepeated q) 0
          = p.x0 from hqx0]
    rw [hnext_q j, hnext_q i, hnext_p j, hnext_p i]
    exact hcompare _ _ hlam_p.1 hlam_le hlam_q
      (ConstrainedShares.saveStep p.β p.x0) hsnn hsi hsji

/-- **Equal patience freezes the retaken vote.** Constant patience
recovers Stages 1127/1181 along the retaken path and every type is
patient; the two-type example `β = ![1/2, 5/6]` captures from date
0. -/
theorem equal_patience_regression [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {c : ℝ} (hc : 0 < c) (hβeq : ∀ i, p.β i = c) :
    (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t
        = VotedOwnership.votedRule p.lo p.x0 p.x0) ∧
    (∀ t, RepeatedComputeIssuanceVoting.votePath (toRepeated p) t
        = UnequalPatienceComputeGE.sharePath p.γ
          (VotedOwnership.votedRule p.lo p.x0 p.x0) p.β p.x0 t) ∧
    patientSet p = Finset.univ ∧
    ∃ q : PatienceVote (Fin 2), q.γ = 1 ∧ q.lo = 0 ∧
      q.β = ![1 / 2, 5 / 6] ∧ q.x0 = ![1 / 2, 1 / 2] ∧
      RepeatedComputeIssuanceVoting.lamAt (toRepeated q) 0 = 1 ∧
      RepeatedComputeIssuanceVoting.votePath (toRepeated q) 1
        = ![3 / 8, 5 / 8] ∧
      (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated q) t = 1) ∧
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated q) t 1)
        atTop (𝓝 1) ∧
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated q) t 0)
        atTop (𝓝 0) := by
  obtain ⟨-, -, hlameq, -, -, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  have hβfun : p.β = fun _ => c := funext hβeq
  obtain ⟨-, ⟨hpath, hvote⟩, -⟩ :=
    RepeatedComputeIssuanceVoting.frozen_regressions (toRepeated p)
      (c := c) hc rfl (fun t => by
        show p.β = fun _ => c
        exact hβfun) hγ hlo0 hlo1 hx0
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [hlameq t, hpath t]
    exact hvote t
  · rw [hpath t, hβfun]
    rfl
  · ext i
    simp [patientSet, hβeq]
  · have hlam0 : RepeatedComputeIssuanceVoting.lamAt
        (toRepeated ⟨1, 0, ![1 / 2, 5 / 6], ![1 / 2, 1 / 2]⟩) 0 = 1 := by
      show VotedOwnership.votedRule 0 ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] = 1
      simp [VotedOwnership.votedRule, VotedOwnership.above,
        VotedOwnership.below, Finset.sum_filter, Fin.sum_univ_two]
    have hx1 : RepeatedComputeIssuanceVoting.votePath
        (toRepeated ⟨1, 0, ![1 / 2, 5 / 6], ![1 / 2, 1 / 2]⟩) 1
        = ![3 / 8, 5 / 8] := by
      show VotedOwnership.issue 1
          (VotedOwnership.votedRule 0 ![1 / 2, 1 / 2] ![1 / 2, 1 / 2])
          (ConstrainedShares.saveStep ![1 / 2, 5 / 6] ![1 / 2, 1 / 2])
        = ![3 / 8, 5 / 8]
      have hlam0' : VotedOwnership.votedRule 0 ![1 / 2, 1 / 2]
          ![1 / 2, 1 / 2] = 1 := by
        simp [VotedOwnership.votedRule, VotedOwnership.above,
          VotedOwnership.below, Finset.sum_filter, Fin.sum_univ_two]
      rw [hlam0', VotedOwnership.issue_one (1 : ℝ) _ (by norm_num)]
      funext k
      fin_cases k <;>
        simp [ConstrainedShares.saveStep, Fin.sum_univ_two] <;> norm_num
    have hsimp2 : VotedOwnership.Simplex ![1 / 2, 1 / 2] := by
      constructor
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two]
    have hcap := (eventual_rule_capture
      (⟨1, 0, ![1 / 2, 5 / 6], ![1 / 2, 1 / 2]⟩ : PatienceVote (Fin 2))
      (by norm_num) (by norm_num) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hsimp2
      (i := 1) (by norm_num)
      (fun j hj => by
        fin_cases j
        · norm_num
        · exact absurd rfl hj)).1 1 (by
      rw [hx1]
      norm_num)
    refine ⟨⟨1, 0, ![1 / 2, 5 / 6], ![1 / 2, 1 / 2]⟩,
      rfl, rfl, rfl, rfl, hlam0, hx1, fun t => ?_, hcap.2.1,
      hcap.2.2 0 (by norm_num)⟩
    by_cases ht : t = 0
    · subst ht
      exact hlam0
    · exact (hcap.1 t (by omega)).1

/-- **Incidence of the captured rule.** Past the crossing the grant
leg is zero and holder loss at the no-arbitrage price is zero, while
on grant dates the loss is the positive grant value (Stage 1145).
Aggregate saving tends to the most patient type's patience, above
the population mean: effective patience is selected by the vote
dynamics. -/
theorem captured_rule_incidence [Nonempty I] (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (T : ℕ) (hT : 1 / 2 <
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) T i) :
    (∀ t, T ≤ t →
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
    (∀ t, T ≤ t →
      (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) * p.γ
        = 0) ∧
    Tendsto (fun t =>
      (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) * p.γ)
      atTop (𝓝 0) ∧
    (∀ (V0 : ℕ → ℝ), (∀ t, 0 < V0 t) → ∀ t, T ≤ t →
      V0 t - NoArbitrageIssue.pstar (V0 t) p.γ
        (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) = 0) ∧
    (∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t < 1 →
      0 < p.γ → ∀ V0 : ℝ, 0 < V0 →
      0 < V0 - NoArbitrageIssue.pstar V0 p.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) ∧
      V0 - NoArbitrageIssue.pstar V0 p.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
        = (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
          * p.γ * NoArbitrageIssue.pstar V0 p.γ
            (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)) ∧
    Tendsto (fun t => UnequalPatienceComputeGE.aggPatience p.β
      (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t))
      atTop (𝓝 (p.β i)) ∧
    ((∃ j, p.β j < p.β i) →
      (∑ j, p.β j) / (Fintype.card I : ℝ) < p.β i) := by
  obtain ⟨hcap, hlim, hvanish⟩ :=
    (eventual_rule_capture p hγ hlo0 hlo1 hβ hx0 hi0 hmax).1 T hT
  have hlam : ∀ t, T ≤ t →
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1 :=
    fun t ht => (hcap t ht).1
  refine ⟨hlam, fun t ht => by rw [hlam t ht]; norm_num,
    tendsto_atTop_of_eventually_const (i₀ := T) (fun t ht => by
      rw [hlam t ht]; norm_num),
    fun V0 _ t ht => by
      rw [hlam t ht, NoArbitrageIssue.pstar_one, sub_self],
    fun t hlt hγpos V0 hV0 =>
      ComputeGovernance.grant_vote_transfers (V0 := V0) (γ := p.γ)
        (lam := RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t)
        hV0 hγpos hlt, ?_, fun hmean => ?_⟩
  · classical
    have hterm : ∀ j, Tendsto (fun t => p.β j *
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 (p.β j * (if j = i then 1 else 0))) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa using tendsto_const_nhds.mul hlim
      · simpa [hji] using tendsto_const_nhds.mul (hvanish j hji)
    have hsum := tendsto_finsetSum Finset.univ
      (fun j _ => hterm j)
    have hlimval : ∑ j, p.β j * (if j = i then (1 : ℝ) else 0) = p.β i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    rw [hlimval] at hsum
    exact hsum
  · obtain ⟨j, hj⟩ := hmean
    have hn : (0 : ℝ) < (Fintype.card I : ℝ) :=
      VotedOwnership.card_pos_real (I := I)
    have hsum_lt : ∑ k, p.β k < (Fintype.card I : ℝ) * p.β i := by
      calc ∑ k, p.β k < ∑ _k, p.β i := by
            refine Finset.sum_lt_sum (fun k _ => ?_)
              ⟨j, Finset.mem_univ j, hj⟩
            by_cases hki : k = i
            · subst hki
              exact le_refl _
            · exact (hmax k hki).le
        _ = (Fintype.card I : ℝ) * p.β i := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_lt_iff₀ hn]
    linarith [hsum_lt]

/-- **NEGATIVE: patience captures the rule.** The three-owner economy
with patience `![1, 1, 3]` votes the grant rule at date 0 and pro
rata at every later date; the equal grant is voted away permanently
and ownership concentrates on the patient type, although every
date's vote is sincere and share-weighted. -/
theorem patience_captures_rule :
    ∃ p : PatienceVote (Fin 3), p.γ = 1 ∧ p.lo = 0 ∧
      p.β = ![1, 1, 3] ∧ p.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0 = 0 ∧
      RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1
        = ![1 / 4, 1 / 4, 1 / 2] ∧
      (∀ t, 1 ≤ t →
        RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = 1) ∧
      (∀ t, 1 ≤ t →
        (1 - RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t) * p.γ
          = 0) ∧
      Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t 2)
        atTop (𝓝 1) ∧
      (∀ j, j ≠ 2 → Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath (toRepeated p) t j)
        atTop (𝓝 0)) ∧
      ∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t
        = VotedOwnership.votedRule p.lo
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t)
          (RepeatedComputeIssuanceVoting.votePath (toRepeated p) t) := by
  obtain ⟨v, hvγ, hvlo, hvwt, hvx0, hvsave, hvlam0, -, hvlam⟩ :=
    RepeatedComputeIssuanceVoting.flip_dynamics
  have hveq : toRepeated ⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩ = v := by
    obtain ⟨γ, lo, saveW, wt, x0⟩ := v
    dsimp only at hvγ hvlo hvwt hvx0
    subst hvγ
    subst hvlo
    subst hvwt
    subst hvx0
    have hsaveW : saveW = fun _ => ![1, 1, 3] := funext hvsave
    subst hsaveW
    rfl
  obtain ⟨hflip, hsave, -, -⟩ :=
    GovernedEconomy.saving_flips_vote (lo := (0 : ℝ)) (by norm_num)
  have hx1 : RepeatedComputeIssuanceVoting.votePath
      (toRepeated ⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩) 1
      = ![1 / 4, 1 / 4, 1 / 2] := by
    show VotedOwnership.issue 1
        (VotedOwnership.votedRule 0 ![3 / 10, 3 / 10, 2 / 5]
          ![3 / 10, 3 / 10, 2 / 5])
        (ConstrainedShares.saveStep ![1, 1, 3] ![3 / 10, 3 / 10, 2 / 5])
      = ![1 / 4, 1 / 4, 1 / 2]
    rw [show VotedOwnership.votedRule 0 ![3 / 10, 3 / 10, 2 / 5]
        ![3 / 10, 3 / 10, 2 / 5] = 0 from hflip, hsave]
    funext k
    fin_cases k <;> simp [VotedOwnership.issue] <;> norm_num
  have hsimp3 : VotedOwnership.Simplex ![3 / 10, 3 / 10, 2 / 5] := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  have hcap := (eventual_rule_capture
    (⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩ : PatienceVote (Fin 3))
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    hsimp3
    (i := 2) (by norm_num)
    (fun j hj => by
      fin_cases j
      · norm_num
      · norm_num
      · exact absurd rfl hj)).1 2 (by
    obtain ⟨-, -, -, -, hstep, -, -, -⟩ := patience_path
      (⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩ : PatienceVote (Fin 3))
      (by norm_num) (by norm_num) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hsimp3
    have hlam1 : RepeatedComputeIssuanceVoting.lamAt
        (toRepeated ⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩) 1 = 1 := by
      rw [hveq]
      exact hvlam 1 le_rfl
    have hx2 : RepeatedComputeIssuanceVoting.votePath
        (toRepeated ⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩) 2 2
        = 3 / 4 := by
      have h1 := congrFun (hstep 1) 2
      rw [hlam1, hx1] at h1
      rw [h1]
      show VotedOwnership.issue 1 1
          (ConstrainedShares.saveStep ![1, 1, 3] ![1 / 4, 1 / 4, 1 / 2]) 2
        = 3 / 4
      rw [VotedOwnership.issue_one (1 : ℝ) _ (by norm_num)]
      simp [ConstrainedShares.saveStep, Fin.sum_univ_three]
      norm_num
    rw [hx2]
    norm_num)
  refine ⟨⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩,
    rfl, rfl, rfl, rfl, ?_, hx1, ?_, ?_, hcap.2.1, hcap.2.2, ?_⟩
  · rw [hveq]
    exact hvlam0
  · intro t ht
    rw [hveq]
    exact hvlam t ht
  · intro t ht
    have h1 : RepeatedComputeIssuanceVoting.lamAt
        (toRepeated ⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩) t = 1 := by
      rw [hveq]
      exact hvlam t ht
    rw [h1]
    norm_num
  · intro t
    exact (patience_path
      (⟨1, 0, ![1, 1, 3], ![3 / 10, 3 / 10, 2 / 5]⟩ : PatienceVote (Fin 3))
      (by norm_num) (by norm_num) (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      hsimp3).2.2.1 t

/-- **NEGATIVE: no interior governance steady state outside the
floor regime.** Constant interior shares under a constant voted rule
force the grant rule `lo < 1` and the issuance floor; a constant
interior retaken-vote path votes `lo` at every date. -/
theorem no_interior_governance_steady_state [Nonempty I]
    (p : PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    (huneq : ∃ i j, p.β i ≠ p.β j) :
    (∀ (x : I → ℝ) (lam : ℝ), VotedOwnership.Simplex x →
      (∀ i, 0 < x i) →
      ConstrainedShares.stepK p.γ lam p.β x = x →
      lam = VotedOwnership.votedRule p.lo x x →
      lam = p.lo ∧ p.lo < 1 ∧
      (0 < p.γ → ∀ i, (1 - lam) * p.γ / (Fintype.card I : ℝ)
        / (1 + p.γ) ≤ x i)) ∧
    (∀ x : I → ℝ,
      (∀ t, RepeatedComputeIssuanceVoting.votePath (toRepeated p) t = x) →
      (∀ i, 0 < x i) →
      ∀ t, RepeatedComputeIssuanceVoting.lamAt (toRepeated p) t = p.lo ∧
        p.lo < 1) := by
  have hscalar : ∀ (x : I → ℝ) (lam : ℝ), VotedOwnership.Simplex x →
      (∀ i, 0 < x i) →
      ConstrainedShares.stepK p.γ lam p.β x = x →
      lam = VotedOwnership.votedRule p.lo x x →
      lam = p.lo ∧ p.lo < 1 ∧
      (0 < p.γ → ∀ i, (1 - lam) * p.γ / (Fintype.card I : ℝ)
        / (1 + p.γ) ≤ x i) := by
    intro x lam hx hxpos hstat hlam
    have hlam0 : 0 ≤ lam := by
      rw [hlam]
      exact VotedOwnership.votedRule_nonneg p.lo x x hlo0
    have hlam1 : lam ≤ 1 := by
      rw [hlam]
      unfold VotedOwnership.votedRule
      split_ifs <;> linarith
    have hlam_ne : lam ≠ 1 := by
      intro h1
      obtain ⟨i, j, hij⟩ := huneq
      rw [h1] at hstat
      exact (UnequalPatienceComputeGE.no_interior_stationary_unequal
        (γ := p.γ) (β := p.β) (x := x) hγ hβ hx hxpos).1 i j hij hstat
    have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_ne
    have hlam_lo : lam = p.lo := by
      rw [hlam]
      unfold VotedOwnership.votedRule
      split_ifs with h
      · rfl
      · exact absurd (by
          rw [hlam]
          unfold VotedOwnership.votedRule
          rw [ite_eq_right h]) hlam_ne
    refine ⟨hlam_lo, by rw [← hlam_lo]; exact hlam_lt, fun hγpos i => ?_⟩
    exact (UnequalPatienceComputeGE.stationary_distribution (γ := p.γ)
      (lam := lam) (β := p.β) (x := x) hγ hlam0 hlam1 hβ hx).2.2
      hstat hγpos hlam_lt i |>.1
  refine ⟨hscalar, fun x hpath hxpos t => ?_⟩
  obtain ⟨hsimplex, -, hlameq, -, hstep, -, -, -⟩ :=
    patience_path p hγ hlo0 hlo1 hβ hx0
  have hx0' : p.x0 = x := hpath 0
  have hstat : ConstrainedShares.stepK p.γ
      (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0) p.β x = x := by
    show VotedOwnership.issue p.γ
        (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0)
        (ConstrainedShares.saveStep p.β x) = x
    have h1 : RepeatedComputeIssuanceVoting.votePath (toRepeated p) 1
        = VotedOwnership.issue p.γ
          (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0)
          (ConstrainedShares.saveStep p.β
            (RepeatedComputeIssuanceVoting.votePath (toRepeated p) 0)) :=
      hstep 0
    rw [hpath 1, hpath 0] at h1
    exact h1.symm
  have hlam0 : RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0
      = VotedOwnership.votedRule p.lo x x := by
    rw [hlameq 0, hpath 0]
  obtain ⟨hlo_eq, hlo_lt, -⟩ := hscalar x
    (RepeatedComputeIssuanceVoting.lamAt (toRepeated p) 0)
    (by rw [← hpath 0]; exact hsimplex 0) hxpos hstat hlam0
  refine ⟨?_, hlo_lt⟩
  rw [hlameq t, hpath t, ← hlam0]
  exact hlo_eq

end UnequalPatienceComputeVoting

#print axioms UnequalPatienceComputeVoting.PatienceVote
#print axioms UnequalPatienceComputeVoting.toRepeated
#print axioms UnequalPatienceComputeVoting.patientSet
#print axioms UnequalPatienceComputeVoting.patience_path
#print axioms UnequalPatienceComputeVoting.concentration_under_retaken_vote
#print axioms UnequalPatienceComputeVoting.eventual_rule_capture
#print axioms UnequalPatienceComputeVoting.grant_floor_protects_rule
#print axioms UnequalPatienceComputeVoting.feedback_speed
#print axioms UnequalPatienceComputeVoting.equal_patience_regression
#print axioms UnequalPatienceComputeVoting.captured_rule_incidence
#print axioms UnequalPatienceComputeVoting.patience_captures_rule
#print axioms UnequalPatienceComputeVoting.no_interior_governance_steady_state
