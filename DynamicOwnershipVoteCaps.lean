/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnilateralControl
import CycleGovernance
import UnequalPatienceComputeGE
import RepeatedComputeIssuanceVoting
import ComputeGovernanceCoalitions
import GrantKeepsEveryone
import CaptureConcentration
import ComputeGovernance
import ControlRights
import VotedOwnership
import ConstrainedShares
import NoArbitrageIssue
import UnequalPatienceComputeVoting

/-!
# Dynamic ownership vote caps (Stage 1231)

Stage 1084 proved the static cap: counting votes as `min (x i) κ`
leaves no member decisive alone at quota `q` provided the
self-referential condition `κ ≤ q * (capped total)` holds
(`UnilateralControl.cap_blocks`). The condition must be re-verified
as shares move, and Stage 1084 explicitly did not claim that caps
cannot be evaded by splitting holdings among nominees. This stage
makes the cap dynamic and closes the evasion arithmetic. Capped
weights are tracked along the Stage 1227 retaken-vote path and the
Stage 1181 concentration path; the cap's distortion of majority
rule is priced; and splitting one holding over `n` identities is
computed exactly, together with the identity cost that would deter
it. Ownership, capped vote weight and the rule the vote sets are
three distinct objects throughout: shares `x t`, weights
`cappedWeights κ (x t)`, quota `q`.

**Supplied:** the cap level `κ` (its choice is a Stage 1230
constitution field; here supplied, or bounded by the stated grant
floor), the quota `q`, the identity assignment behind any split,
and the per-identity cost `c`. No stage proves identities are
unique in the world, and this stage does not either: every
splitting statement is arithmetic given a supplied assignment of
identities to a holder. **Derived:** dated cap validity and its
break threshold, distortion exhibits and bounds, splitting
arithmetic, the deterrence threshold and its incidence, and the
floor–cap complementarity condition.

**Results.**

* `cap_holds_along_path`: on the Stage 1227 path with the vote taken
  at capped weights, if the voted rule stays at most `L < 1` then
  the grant floor `(1 - L) * γ / card / (1 + γ)` is positive
  (Stage 904 `floor_pos`) and every share stays above the smaller
  of the initial floor and the grant floor; under the stated
  condition `κ ≤ q * (card * min f κ)` the cap condition holds at
  every date and no singleton is ever decisive. Equal shares with
  `1 / card ≤ κ ≤ q` recover Stage 1145 `cap_no_dictator`.
* `cap_breaks_under_concentration`: on the Stage 1181 full-sale
  path (`lam = 1`, uniquely most patient type `i`), the
  capped total tends to `κ`, not to `κ + (card - 1) * floor`:
  at `lam = 1` there is no grant floor and the other shares tend
  to zero. The break threshold is exactly `q = 1`: for every
  `q < 1` the cap condition eventually fails and the patient type
  becomes decisive alone even under capped weights; at `q = 1` it
  eventually holds. Either way the patient type's capped weight
  eventually exceeds the capped weight of all others combined
  (decisive in effect), and its share eventually exceeds `κ`
  (Stage 1181 `cap_binds_eventually`).
* `patience_capture_breaks_cap`: a Stage 1228 patience vote starting
  above one half votes pro rata at every date. Its retaken-vote path
  is then the Stage 1181 full-sale path. The capped total tends to
  the cap there. Every quota below one eventually fails the cap
  condition with the patient type decisive under capped weights.
* `cap_distortion_priced`: capped majority and share majority
  disagree in both directions, exhibited at explicit weights:
  shares `![3/5, 1/5, 1/5]` at cap `1/4` let the two small holders
  decide under capped weights though they cannot under shares;
  shares `![11/20, 9/40, 9/40]` at cap `3/10` stop the large
  holder deciding though shares let it. In general a coalition's
  capped-away weight is at most the total capped-away weight
  `∑ i, (x i - min (x i) κ)`, with equality for the whole register;
  when the distorted rule is a grant rule `lam < 1` the transfer
  incidence is Stage 1145 `grant_vote_transfers`. The Stage 406
  share-normalised cap is carried as a contrast: its total is at
  most one (`CycleGovernance.capped_total_le_one`), a different
  normalisation from the Stage 1084 cap used here.
* `splitting_evades_cap`: a holder with share `x i > κ` split over
  `n` identities carries capped weight exactly `min (x i) (n * κ)`;
  once `n * κ ≥ x i` the full uncapped weight `x i` is recovered,
  and below that threshold capped weight is strictly increasing in
  `n`. A cap without identity cost is a tax on honesty.
* `identity_cost_deters_splitting`: with per-identity cost `c`,
  value `v` per unit of recovered weight and the Stage 1080 gain
  form, splitting into `n > 1` identities that recovers the full
  holding is unprofitable exactly when `c` is at least
  `v * (x i - κ) / (n - 1)` if the splitter pays for the extra
  identities, and exactly when `c` is at least `card` times that
  if the identity cost is socialised over all holders and the
  splitter pays only its share. Identity infrastructure is a
  governance cost; who pays it moves the deterrence threshold by
  the factor `card`.
* `cap_floor_complementarity`: a grant floor `f ≤ κ` bounds every
  capped weight ratio by `κ / f`; jointly, `κ ≤ q * (card * min f κ)`
  excludes a decisive singleton and `κ < (1 - q) * (card * min f κ)`
  excludes a blocking singleton (Stage 1229
  `blocking_characterisation`). The floor itself is supplied by
  issuance: Stage 1181 `stationary_distribution` gives the floor
  form after one step. Either instrument alone leaves a channel
  the other closes, exhibited: cap alone with tiny other holders
  still lets the large holder decide; floor alone does not stop a
  majority holder deciding uncapped.
* `cap_not_decentralisation` (NEGATIVE): shares `![3/5, 1/5, 1/5]`
  at cap `2/5`, quota `1/2`, held constant: the cap condition holds
  at every date and no singleton is ever decisive, yet the large
  holder plus any one ally is decisive, the others together are
  not, and every decisive coalition contains the large holder — a
  veto player with formal non-dictatorship. (The stronger
  "no coalition without the patient type blocks" form is false by
  complementarity: the others block exactly because the patient
  type alone cannot decide. The veto form is the true content.)
  The Herfindahl index exceeds `1/4` (Stage 1083 `majority_floor`).
* `cap_evasion_free_lunch` (NEGATIVE): at zero identity cost the
  exhibited holder splits into four identities, recovers its full
  `3/5` while the others stay capped at `3/20` each, and decides
  alone against the split register, though honestly capped it
  could not decide at all. Asymmetric evasion is worse than no
  cap: the honest are capped, the splitter is not.

**Built on.** `UnilateralControl` (Stage 1084: `capped`,
`cap_blocks`, `cap_dictator_contrast`; splitting evasion explicitly
open there, closed here as arithmetic); `CycleGovernance` (Stage
406: share-normalised `capped`, `equalVote`,
`capped_total_le_one` — same name, reversed arguments, always
qualified); `UnequalPatienceComputeGE` (Stage 1181: `sharePath`,
`share_dynamics`, `patient_concentration`, `cap_binds_eventually`,
`stationary_distribution`); `RepeatedComputeIssuanceVoting` (Stage
1227: `RepeatedVote`, `votePath`, `lamAt`, `vote_path_simplex` —
the capped-weight hook its weight function allows);
`ComputeGovernanceCoalitions` (Stage 1229: `Blocking`,
`blocking_characterisation`); `GrantKeepsEveryone` (Stage 904:
`floor_pos`); `CaptureConcentration` (Stage 1083: `herf`,
`majority_floor`); `ComputeGovernance` (Stage 1145:
`cap_no_dictator`, `uncapped_dictator`, `grant_vote_transfers`);
`ControlRights` (Stage 1080: `gain`); Stage 1228
(`PatienceVote`, `toRepeated`, `patience_path`,
`eventual_rule_capture`); `VotingPower` (Stage 1081:
`weight`, `Decisive`, `single_decisive_iff`, reached through the
modules above).

**Status: PARTIAL.** Dated cap validity, the exact break threshold
`q = 1`, distortion bounds, splitting arithmetic and deterrence
thresholds are proved given supplied cap, quota, identity
assignment and identity cost. The composition theorem binds the
concentration leg to the Stage 1228 patience path after capture.
Identity uniqueness in the world is not
claimed and cannot be proved inside the model; the cap level's
choice is Stage 1230's constitutional question.

**Not claimed.** That any registry can enforce one identity per
holder, that the stated identity cost is the cost any real system
faces, or that a cap at any level decentralises control — the
first NEGATIVE is exactly that it need not. Power indices are not
computed (Stage 1081 boundary retained).
-/

namespace DynamicOwnershipVoteCaps

open Finset Filter Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Capped vote weights at cap `κ`: Stage 1084 `capped`, named for
the dated use. Not the Stage 406 share-normalised cap. -/
def cappedWeights (κ : ℝ) (x : I → ℝ) : I → ℝ :=
  UnilateralControl.capped x κ

/-- The Stage 1084 cap condition at shares `x`: the cap is no larger
than quota `q` times the capped total. Self-referential; must be
re-verified as shares move. -/
def CapHolds (κ q : ℝ) (x : I → ℝ) : Prop :=
  κ ≤ q * VotingPower.weight (cappedWeights κ x) Finset.univ

/-- One holder's share divided over `n` identities: the evasion
exhibit object. The assignment of identities to the holder is
supplied; nothing here proves identities are unique in the world. -/
noncomputable def splitHolding (x : I → ℝ) (i : I) (n : ℕ) : Fin n → ℝ :=
  fun _ => x i / n

#print axioms DynamicOwnershipVoteCaps.cappedWeights
#print axioms DynamicOwnershipVoteCaps.CapHolds
#print axioms DynamicOwnershipVoteCaps.splitHolding

/-- **The cap holds along the retaken-vote path under a grant
floor.** With the Stage 1227 vote taken at capped weights and the
voted rule bounded by `L < 1`, the grant floor is positive and
every share stays above `f = min f0 (grant floor)`; under
`κ ≤ q * (card * min f κ)` the cap condition holds at every date
and no singleton is decisive at any date. Equal shares recover
Stage 1145 `cap_no_dictator`. -/
theorem cap_holds_along_path [Nonempty I]
    (v : RepeatedComputeIssuanceVoting.RepeatedVote I)
    {κ q L f0 : ℝ} (i0 : I)
    (hwt : v.wt = fun s => cappedWeights κ s)
    (hγ : 0 < v.γ) (hlo0 : 0 ≤ v.lo) (hlo1 : v.lo ≤ 1)
    (hsave0 : ∀ t i, 0 ≤ v.saveW t i)
    (hsave : ∀ t, 0 < v.saveW t i0)
    (hx0 : VotedOwnership.Simplex v.x0) (hi0 : 0 < v.x0 i0)
    (hf0 : ∀ i, f0 ≤ v.x0 i)
    (hL : ∀ t, RepeatedComputeIssuanceVoting.lamAt v t ≤ L)
    (hL1 : L < 1) (hq : 0 ≤ q)
    (hκq : κ ≤ q * ((Fintype.card I : ℝ) *
      min (min f0 ((1 - L) * v.γ / (Fintype.card I : ℝ) / (1 + v.γ))) κ)) :
    (0 < (1 - L) * v.γ / (Fintype.card I : ℝ) / (1 + v.γ)) ∧
    (∀ t, RepeatedComputeIssuanceVoting.lamAt v t =
      VotedOwnership.votedRule v.lo
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath v t))
        (RepeatedComputeIssuanceVoting.votePath v t)) ∧
    (∀ t, CapHolds κ q (RepeatedComputeIssuanceVoting.votePath v t)) ∧
    (∀ t i, ¬ VotingPower.Decisive
      (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath v t)) q {i}) ∧
    (1 / (Fintype.card I : ℝ) ≤ κ → κ ≤ q → ∀ i : I,
      ¬ VotingPower.Decisive
        (cappedWeights κ (fun _ : I => 1 / (Fintype.card I : ℝ))) q {i}) := by
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  set f1 : ℝ := (1 - L) * v.γ / (Fintype.card I : ℝ) / (1 + v.γ) with hf1
  set f : ℝ := min f0 f1 with hf
  have hfloor_pos : 0 < f1 :=
    GrantKeepsEveryone.floor_pos (I := I) v.γ L hγ hL1
  have hshare_floor : ∀ t i, f ≤ RepeatedComputeIssuanceVoting.votePath v t i := by
    intro t i
    cases t with
    | zero =>
      show f ≤ v.x0 i
      exact le_trans (min_le_left f0 f1) (hf0 i)
    | succ t =>
      have hstep := (RepeatedComputeIssuanceVoting.vote_path_simplex v i0
        hγ.le hlo0 hlo1 hsave0 hsave hx0 hi0 t).2.2.2.1 i
      have hnum : (1 - L) * v.γ ≤
          (1 - RepeatedComputeIssuanceVoting.lamAt v t) * v.γ :=
        mul_le_mul_of_nonneg_right (by linarith [hL t]) hγ.le
      have hdiv1 : (1 - L) * v.γ / (Fintype.card I : ℝ) ≤
          (1 - RepeatedComputeIssuanceVoting.lamAt v t) * v.γ /
            (Fintype.card I : ℝ) :=
        (div_le_div_iff_of_pos_right hcard).mpr hnum
      have hdiv2 : f1 ≤ (1 - RepeatedComputeIssuanceVoting.lamAt v t) * v.γ /
            (Fintype.card I : ℝ) / (1 + v.γ) :=
        (div_le_div_iff_of_pos_right
          (by linarith : (0 : ℝ) < 1 + v.γ)).mpr hdiv1
      exact le_trans (min_le_right f0 f1) (le_trans hdiv2 hstep)
  have htotal : ∀ t, (Fintype.card I : ℝ) * min f κ ≤
      VotingPower.weight
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath v t))
        Finset.univ := by
    intro t
    unfold VotingPower.weight cappedWeights UnilateralControl.capped
    calc (Fintype.card I : ℝ) * min f κ
        = ∑ _i : I, min f κ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : I, min (RepeatedComputeIssuanceVoting.votePath v t i) κ :=
          Finset.sum_le_sum fun i _ =>
            min_le_min (hshare_floor t i) le_rfl
  have hcap : ∀ t, CapHolds κ q
      (RepeatedComputeIssuanceVoting.votePath v t) := by
    intro t
    show κ ≤ q * VotingPower.weight
      (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath v t))
      Finset.univ
    exact le_trans hκq (mul_le_mul_of_nonneg_left (htotal t) hq)
  refine ⟨hfloor_pos, fun t => ?_, hcap, fun t i => ?_, fun hκ1 hκq' i => ?_⟩
  · unfold RepeatedComputeIssuanceVoting.lamAt
    rw [hwt]
  · exact UnilateralControl.cap_blocks (hcap t) i
  · refine ComputeGovernance.cap_no_dictator ?_ i
    show κ ≤ q * VotingPower.weight
      (cappedWeights κ (fun _ : I => 1 / (Fintype.card I : ℝ))) Finset.univ
    have hvec : cappedWeights κ (fun _ : I => 1 / (Fintype.card I : ℝ))
        = fun _ : I => 1 / (Fintype.card I : ℝ) := by
      funext j
      show min (1 / (Fintype.card I : ℝ)) κ = 1 / (Fintype.card I : ℝ)
      exact min_eq_left hκ1
    rw [hvec]
    unfold VotingPower.weight
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hcard.ne', mul_one]
    exact hκq'

#print axioms DynamicOwnershipVoteCaps.cap_holds_along_path

/-- **Concentration breaks the cap, threshold exactly `q = 1`.** On
the Stage 1181 full-sale path with uniquely most patient type `i`
(the Stage 1228 capture regime), the capped
total tends to `κ`. For every quota `q < 1` the cap condition
eventually fails and `i` is eventually decisive alone under capped
weights; at `q = 1` the condition eventually holds. In all cases
`i`'s capped weight eventually exceeds all others' combined, and
its share eventually exceeds the cap. -/
theorem cap_breaks_under_concentration [Nonempty I]
    {γ κ : ℝ} {β x0 : I → ℝ} {i : I}
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun t => VotingPower.weight
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        Finset.univ) atTop (𝓝 κ) ∧
    (∃ t, κ < UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
    (∀ q : ℝ, q < 1 → ∃ T, ∀ t ≥ T,
      ¬ CapHolds κ q (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) ∧
      VotingPower.Decisive
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        q {i}) ∧
    (∃ T, ∀ t ≥ T,
      CapHolds κ 1 (UnequalPatienceComputeGE.sharePath γ 1 β x0 t)) ∧
    (∃ T, ∀ t ≥ T,
      ∑ j ∈ Finset.univ.erase i,
          cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) j
        < cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) i) := by
  have hconc := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
  have hsimp := (UnequalPatienceComputeGE.share_dynamics
    (γ := γ) (lam := 1) (β := β) (x0 := x0)
    hγ zero_le_one le_rfl hβ hx0).1
  have htotal : ∀ t, VotingPower.weight
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        Finset.univ
      = min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) κ
        + ∑ j ∈ Finset.univ.erase i,
            min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t j) κ := by
    intro t
    unfold VotingPower.weight cappedWeights UnilateralControl.capped
    exact (Finset.add_sum_erase Finset.univ
      (fun j => min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t j) κ)
      (Finset.mem_univ i)).symm
  have hconst : Tendsto (fun _ : ℕ => κ) atTop (𝓝 κ) :=
    tendsto_const_nhds
  have hi_lim : Tendsto
      (fun t => min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) κ)
      atTop (𝓝 κ) := by
    have h := hconc.2.2.min hconst
    rwa [min_eq_right hκ1.le] at h
  have herase_lim : Tendsto
      (fun t => ∑ j ∈ Finset.univ.erase i,
        min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t j) κ)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ.erase i) (fun j hj =>
      (hconc.2.1 j (Finset.ne_of_mem_erase hj)).min hconst)
    simpa [min_eq_left hκ0.le] using h
  have hlim : Tendsto (fun t => VotingPower.weight
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        Finset.univ) atTop (𝓝 κ) := by
    have h := hi_lim.add herase_lim
    rw [add_zero] at h
    exact Tendsto.congr (fun t => (htotal t).symm) h
  have hev_share : ∀ᶠ t in atTop,
      κ < UnequalPatienceComputeGE.sharePath γ 1 β x0 t i :=
    hconc.2.2.eventually (eventually_gt_nhds hκ1)
  refine ⟨hlim, ?_, fun q hq => ?_, ?_, ?_⟩
  · exact (UnequalPatienceComputeGE.cap_binds_eventually
      (γ := γ) (κ := κ) (β := β) (x0 := x0) (i := i)
      hγ hβ hx0 hi0 hmax hκ1).1
  · have hlt : q * κ < κ := by
      have hpos : 0 < (1 - q) * κ := mul_pos (by linarith) hκ0
      linarith
    have hev : ∀ᶠ t in atTop,
        q * VotingPower.weight
            (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
            Finset.univ < κ ∧
          κ < UnequalPatienceComputeGE.sharePath γ 1 β x0 t i :=
      ((hlim.const_mul q).eventually (Iio_mem_nhds hlt)).and hev_share
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hT t ht
    refine ⟨fun hcap => not_le.mpr ht1 hcap, ?_⟩
    rw [VotingPower.single_decisive_iff]
    show q * VotingPower.weight
        (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
        Finset.univ
      < min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) κ
    rw [min_eq_right ht2.le]
    exact ht1
  · obtain ⟨T, hT⟩ := eventually_atTop.1 hev_share
    refine ⟨T, fun t ht => ?_⟩
    have ht2 := hT t ht
    show κ ≤ 1 * VotingPower.weight
      (cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t))
      Finset.univ
    rw [htotal t, min_eq_right ht2.le, one_mul]
    have herase_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i,
        min (UnequalPatienceComputeGE.sharePath γ 1 β x0 t j) κ :=
      Finset.sum_nonneg fun j _ =>
        le_min ((hsimp t).1 j) hκ0.le
    linarith
  · have hothers : ∀ t, ∑ j ∈ Finset.univ.erase i,
          cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) j
        ≤ 1 - UnequalPatienceComputeGE.sharePath γ 1 β x0 t i := by
      intro t
      have hsum : (∑ j ∈ Finset.univ.erase i,
            UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
          + UnequalPatienceComputeGE.sharePath γ 1 β x0 t i = 1 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        exact (hsimp t).2
      have hle : ∑ j ∈ Finset.univ.erase i,
            cappedWeights κ (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) j
          ≤ ∑ j ∈ Finset.univ.erase i,
            UnequalPatienceComputeGE.sharePath γ 1 β x0 t j :=
        Finset.sum_le_sum fun j _ => min_le_left _ _
      linarith
    have hgap : Tendsto
        (fun t => 1 - UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
        atTop (𝓝 0) := by
      have hconst1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      simpa using hconst1.sub hconc.2.2
    have hev : ∀ᶠ t in atTop,
        1 - UnequalPatienceComputeGE.sharePath γ 1 β x0 t i < κ ∧
          κ < UnequalPatienceComputeGE.sharePath γ 1 β x0 t i :=
      (hgap.eventually (Iio_mem_nhds hκ0)).and hev_share
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hT t ht
    have hi_cap : cappedWeights κ
        (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) i = κ :=
      min_eq_right ht2.le
    rw [hi_cap]
    exact lt_of_le_of_lt (hothers t) ht1

#print axioms DynamicOwnershipVoteCaps.cap_breaks_under_concentration

omit [DecidableEq I] in
/-- **The cap distorts majority rule in both directions, and the
distortion is bounded by the capped-away weight.** Exhibited:
small holders decide capped but not by shares; a large holder
decides by shares but not capped. In general no coalition loses
more weight to the cap than the register as a whole. A grant rule
enacted by the distorted majority transfers value exactly as in
Stage 1145. The Stage 406 share-normalised cap totals at most one,
a different normalisation. -/
theorem cap_distortion_priced :
    (VotingPower.Decisive (cappedWeights (1 / 4) ![3 / 5, 1 / 5, 1 / 5])
        (1 / 2) ({0}ᶜ : Finset (Fin 3)) ∧
      ¬ VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5] (1 / 2)
        ({0}ᶜ : Finset (Fin 3))) ∧
    (VotingPower.Decisive ![11 / 20, 9 / 40, 9 / 40] (1 / 2) {0} ∧
      ¬ VotingPower.Decisive
        (cappedWeights (3 / 10) ![11 / 20, 9 / 40, 9 / 40]) (1 / 2) {0}) ∧
    (∀ (x : I → ℝ) (κ : ℝ) (S : Finset I),
      VotingPower.weight x S
          - VotingPower.weight (cappedWeights κ x) S
        ≤ ∑ i, (x i - min (x i) κ)) ∧
    (∀ (x : I → ℝ) (κ : ℝ),
      VotingPower.weight x Finset.univ
          - VotingPower.weight (cappedWeights κ x) Finset.univ
        = ∑ i, (x i - min (x i) κ)) ∧
    (∀ V0 γ lam : ℝ, 0 < V0 → 0 < γ → lam < 1 →
      0 < V0 - NoArbitrageIssue.pstar V0 γ lam ∧
        V0 - NoArbitrageIssue.pstar V0 γ lam
          = (1 - lam) * γ * NoArbitrageIssue.pstar V0 γ lam) ∧
    (∀ (c N : ℝ) (a : I → ℝ), 0 < N → ∑ i, a i = N →
      (∑ i, CycleGovernance.capped c N a i) ≤ 1 ∧
        ∀ i : I, CycleGovernance.equalVote i = 1 / (Fintype.card I : ℝ)) := by
  have hcap1 : cappedWeights (1 / 4) ![3 / 5, 1 / 5, 1 / 5]
      = ![1 / 4, 1 / 5, 1 / 5] := by
    funext i
    fin_cases i <;> norm_num [cappedWeights, UnilateralControl.capped]
  have hcap2 : cappedWeights (3 / 10) ![11 / 20, 9 / 40, 9 / 40]
      = ![3 / 10, 9 / 40, 9 / 40] := by
    funext i
    fin_cases i <;> norm_num [cappedWeights, UnilateralControl.capped]
  have hdiff : ∀ (x : I → ℝ) (κ : ℝ) (S : Finset I),
      VotingPower.weight x S
          - VotingPower.weight (cappedWeights κ x) S
        = ∑ i ∈ S, (x i - min (x i) κ) := by
    intro x κ S
    unfold VotingPower.weight cappedWeights UnilateralControl.capped
    rw [← Finset.sum_sub_distrib]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x κ S => ?_, fun x κ => ?_,
    fun V0 γ lam hV hγ hl =>
      ComputeGovernance.grant_vote_transfers (V0 := V0) (γ := γ)
        (lam := lam) hV hγ hl,
    fun c N a hN ha => ⟨CycleGovernance.capped_total_le_one hN c a ha,
      fun i => rfl⟩⟩
  · rw [hcap1]
    have htot : VotingPower.weight ![1 / 4, 1 / 5, 1 / 5] Finset.univ
        = 13 / 20 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    have hcompl : VotingPower.weight ![1 / 4, 1 / 5, 1 / 5] {0}
        + VotingPower.weight ![1 / 4, 1 / 5, 1 / 5] ({0}ᶜ : Finset (Fin 3))
        = 13 / 20 := by
      rw [← htot]
      unfold VotingPower.weight
      exact Finset.sum_add_sum_compl {0} _
    have h0 : VotingPower.weight ![1 / 4, 1 / 5, 1 / 5] {0} = 1 / 4 := by
      norm_num [VotingPower.weight]
    unfold VotingPower.Decisive
    rw [htot]
    linarith
  · have htot : VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] Finset.univ
        = 1 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    have hcompl : VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] {0}
        + VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] ({0}ᶜ : Finset (Fin 3))
        = 1 := by
      calc VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] {0}
            + VotingPower.weight ![3 / 5, 1 / 5, 1 / 5]
              ({0}ᶜ : Finset (Fin 3))
          = VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] Finset.univ := by
            unfold VotingPower.weight
            exact Finset.sum_add_sum_compl {0} _
        _ = 1 := htot
    have h0 : VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] {0} = 3 / 5 := by
      norm_num [VotingPower.weight]
    unfold VotingPower.Decisive
    rw [htot]
    push Not
    linarith
  · have htot : VotingPower.weight ![11 / 20, 9 / 40, 9 / 40] Finset.univ
        = 1 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    have h0 : VotingPower.weight ![11 / 20, 9 / 40, 9 / 40] {0}
        = 11 / 20 := by
      norm_num [VotingPower.weight]
    unfold VotingPower.Decisive
    rw [htot, h0]
    norm_num
  · rw [hcap2]
    have htot : VotingPower.weight ![3 / 10, 9 / 40, 9 / 40] Finset.univ
        = 3 / 4 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    have h0 : VotingPower.weight ![3 / 10, 9 / 40, 9 / 40] {0}
        = 3 / 10 := by
      norm_num [VotingPower.weight]
    unfold VotingPower.Decisive
    rw [htot, h0]
    push Not
    norm_num
  · rw [hdiff x κ S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun i _ _ => sub_nonneg.mpr (min_le_left _ _)
  · rw [hdiff x κ Finset.univ]

#print axioms DynamicOwnershipVoteCaps.cap_distortion_priced

omit [Fintype I] [DecidableEq I] in
/-- **Splitting evades the cap, exactly.** A holder above the cap
split over `n` identities carries capped weight `min (x i) (n * κ)`:
full uncapped weight once `n * κ ≥ x i`, strictly increasing in `n`
below that threshold. The identity assignment is supplied. -/
theorem splitting_evades_cap (x : I → ℝ) (i : I) {κ : ℝ}
    (hκ : 0 < κ) (hx : κ < x i) (n : ℕ) (hn : 0 < n) :
    (∑ j : Fin n, min (splitHolding x i n j) κ = min (x i) (n * κ)) ∧
    (x i ≤ n * κ →
      ∑ j : Fin n, min (splitHolding x i n j) κ = x i) ∧
    (∀ m : ℕ, 0 < m → m < n → n * κ ≤ x i →
      (∑ j : Fin m, min (splitHolding x i m j) κ)
        < ∑ j : Fin n, min (splitHolding x i n j) κ) ∧
    cappedWeights κ x i = κ := by
  have hform : ∀ k : ℕ, 0 < k →
      (∑ j : Fin k, min (splitHolding x i k j) κ)
        = min (x i) (k * κ) := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hsum : (∑ j : Fin k, min (splitHolding x i k j) κ)
        = k * min (x i / k) κ := by
      simp [splitHolding, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum]
    rcases le_total (x i) (k * κ) with h | h
    · have hle : x i / k ≤ κ := (div_le_iff₀ hk').mpr (by
        rw [mul_comm]; exact h)
      rw [min_eq_left hle, min_eq_left h,
        mul_div_cancel₀ _ hk'.ne']
    · have hle : κ ≤ x i / k := (le_div_iff₀ hk').mpr (by
        rw [mul_comm]; exact h)
      rw [min_eq_right hle, min_eq_right h]
  refine ⟨hform n hn, fun h => ?_, fun m hm hmn hle => ?_,
    min_eq_right hx.le⟩
  · rw [hform n hn, min_eq_left h]
  · rw [hform m hm, hform n hn, min_eq_right hle,
      min_eq_right (le_trans (by
        have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
        have := mul_lt_mul_of_pos_right hmn' hκ
        linarith) hle)]
    have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    exact mul_lt_mul_of_pos_right hmn' hκ

#print axioms DynamicOwnershipVoteCaps.splitting_evades_cap

omit [DecidableEq I] in
/-- **Identity cost deters splitting at an exact threshold, and
incidence moves it.** Splitting into `n > 1` identities recovering
the full holding gains `v * (x i - κ)` of weight value (Stage 1080
gain form). If the splitter pays for the `n - 1` extra identities
at cost `c` each, splitting is unprofitable exactly when
`v * (x i - κ) / (n - 1) ≤ c`. If the identity cost is socialised
over all `card I` holders and the splitter pays only its share,
the threshold is `card I` times higher: deterrence is weaker by
exactly the socialisation factor. -/
theorem identity_cost_deters_splitting [Nonempty I]
    (x : I → ℝ) (i : I) {κ v c : ℝ}
    (hκ : 0 < κ) (hx : κ < x i) (n : ℕ) (hn : 1 < n)
    (hrec : x i ≤ n * κ) :
    ((∑ j : Fin n, min (splitHolding x i n j) κ)
        - cappedWeights κ x i = x i - κ) ∧
    (ControlRights.gain (x i - κ) v (-(((n : ℝ) - 1) * c))
        = v * (x i - κ) - ((n : ℝ) - 1) * c) ∧
    (ControlRights.gain (x i - κ) v (-(((n : ℝ) - 1) * c)) ≤ 0 ↔
      v * (x i - κ) / ((n : ℝ) - 1) ≤ c) ∧
    (ControlRights.gain (x i - κ) v
        (-(((n : ℝ) - 1) * c / (Fintype.card I : ℝ))) ≤ 0 ↔
      (Fintype.card I : ℝ) * (v * (x i - κ)) / ((n : ℝ) - 1) ≤ c) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  have hgain : ControlRights.gain (x i - κ) v (-(((n : ℝ) - 1) * c))
      = v * (x i - κ) - ((n : ℝ) - 1) * c := by
    unfold ControlRights.gain
    ring
  have hgain_soc : ControlRights.gain (x i - κ) v
        (-(((n : ℝ) - 1) * c / (Fintype.card I : ℝ)))
      = v * (x i - κ) - ((n : ℝ) - 1) * c / (Fintype.card I : ℝ) := by
    unfold ControlRights.gain
    ring
  refine ⟨?_, hgain, ?_, ?_⟩
  · have hsplit := (splitting_evades_cap x i hκ hx n
      (by omega)).2.1 hrec
    have hcap : cappedWeights κ x i = κ :=
      (splitting_evades_cap x i hκ hx n (by omega)).2.2.2
    rw [hsplit, hcap]
  · rw [hgain, div_le_iff₀ hn1]
    constructor <;> intro h <;> linarith
  · rw [hgain_soc, div_le_iff₀ hn1]
    constructor
    · intro h
      have h1 : v * (x i - κ)
          ≤ ((n : ℝ) - 1) * c / (Fintype.card I : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hcard.le
      rw [div_mul_cancel₀ _ hcard.ne'] at h2
      linarith
    · intro h
      have h1 : v * (x i - κ)
          ≤ ((n : ℝ) - 1) * c / (Fintype.card I : ℝ) := by
        rw [le_div_iff₀ hcard]
        linarith
      linarith

#print axioms DynamicOwnershipVoteCaps.identity_cost_deters_splitting

/-- **Floor and cap are complements.** A floor `f ≤ κ` on every
share bounds capped weight ratios by `κ / f`; the joint conditions
exclude decisive and blocking singletons respectively. The floor
form is supplied by issuance (Stage 1181
`stationary_distribution`). Either instrument alone leaves a
channel the other closes, exhibited. -/
theorem cap_floor_complementarity [Nonempty I]
    {x : I → ℝ} {f κ q : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hf : ∀ i, f ≤ x i)
    (hf0 : 0 < f) (hfκ : f ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ i j, cappedWeights κ x i / cappedWeights κ x j ≤ κ / f) ∧
    (κ ≤ q * ((Fintype.card I : ℝ) * min f κ) →
      ∀ i, ¬ VotingPower.Decisive (cappedWeights κ x) q {i}) ∧
    (κ < (1 - q) * ((Fintype.card I : ℝ) * min f κ) →
      ∀ i, ¬ ComputeGovernanceCoalitions.Blocking
        (cappedWeights κ x) q {i}) ∧
    (∀ (γ lam : ℝ) (β : I → ℝ), 0 ≤ γ → 0 ≤ lam → lam ≤ 1 →
      (∀ i, 0 < β i) → VotedOwnership.Simplex x →
      0 < γ → lam < 1 → ∀ i,
        (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ConstrainedShares.stepK γ lam β x i) ∧
    VotingPower.Decisive (cappedWeights (1 / 4) ![9 / 10, 1 / 20, 1 / 20])
        (1 / 2) {0} ∧
    VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5] (1 / 2) {0} := by
  have hκ0 : 0 ≤ κ := le_trans hf0.le hfκ
  have hcap_nonneg : ∀ i, 0 ≤ cappedWeights κ x i :=
    fun i => le_min (hx0 i) hκ0
  have hcap_ge : ∀ i, f ≤ cappedWeights κ x i :=
    fun i => le_min (hf i) hfκ
  have htotal : (Fintype.card I : ℝ) * min f κ ≤
      VotingPower.weight (cappedWeights κ x) Finset.univ := by
    unfold VotingPower.weight cappedWeights UnilateralControl.capped
    calc (Fintype.card I : ℝ) * min f κ
        = ∑ _i : I, min f κ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : I, min (x i) κ :=
          Finset.sum_le_sum fun i _ => min_le_min (hf i) le_rfl
  refine ⟨fun i j => ?_, fun hκq i => ?_, fun hκq i hblock => ?_,
    fun γ lam β hγ hl0 hl1 hβ hx hγpos hlam i => ?_, ?_, ?_⟩
  · have hj : 0 < cappedWeights κ x j :=
      lt_of_lt_of_le hf0 (hcap_ge j)
    rw [div_le_iff₀ hj]
    have h1 : κ / f * f ≤ κ / f * cappedWeights κ x j :=
      mul_le_mul_of_nonneg_left (hcap_ge j)
        (div_nonneg hκ0 hf0.le)
    rw [div_mul_cancel₀ κ hf0.ne'] at h1
    exact le_trans (min_le_right _ _) h1
  · exact UnilateralControl.cap_blocks
      (le_trans hκq (mul_le_mul_of_nonneg_left htotal hq0)) i
  · have hchar := (ComputeGovernanceCoalitions.blocking_characterisation
      (w := cappedWeights κ x) (q := q) (S := {i}) hcap_nonneg).1
    have hle := hchar.mp hblock
    have hsing : VotingPower.weight (cappedWeights κ x) {i}
        = cappedWeights κ x i := by
      unfold VotingPower.weight
      rw [Finset.sum_singleton]
    rw [hsing] at hle
    have h2 : (1 - q) * ((Fintype.card I : ℝ) * min f κ)
        ≤ (1 - q) * VotingPower.weight (cappedWeights κ x) Finset.univ :=
      mul_le_mul_of_nonneg_left htotal (by linarith)
    have h3 : cappedWeights κ x i ≤ κ := min_le_right _ _
    linarith
  · exact ((UnequalPatienceComputeGE.stationary_distribution
      (γ := γ) (lam := lam) (β := β) (x := x)
      hγ hl0 hl1 hβ hx).2.1 hγpos hlam i).1
  · have hcap : cappedWeights (1 / 4) ![9 / 10, 1 / 20, 1 / 20]
        = ![1 / 4, 1 / 20, 1 / 20] := by
      funext i
      fin_cases i <;> norm_num [cappedWeights, UnilateralControl.capped]
    rw [hcap]
    have htot : VotingPower.weight ![1 / 4, 1 / 20, 1 / 20] Finset.univ
        = 7 / 20 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    have h0 : VotingPower.weight ![1 / 4, 1 / 20, 1 / 20] {0}
        = 1 / 4 := by
      norm_num [VotingPower.weight]
    unfold VotingPower.Decisive
    rw [htot, h0]
    norm_num
  · refine ComputeGovernance.uncapped_dictator ?_
    have htot : VotingPower.weight ![3 / 5, 1 / 5, 1 / 5] Finset.univ
        = 1 := by
      norm_num [VotingPower.weight, Fin.sum_univ_three]
    rw [htot]
    norm_num

#print axioms DynamicOwnershipVoteCaps.cap_floor_complementarity

/-- **NEGATIVE: a cap is not decentralisation.** Shares
`![3/5, 1/5, 1 / 5]` at cap `2/5`, quota `1/2`, held constant: the
cap condition holds at every date and no singleton is ever
decisive, yet the large holder plus any one ally decides, the
others together do not, and every decisive coalition contains the
large holder. Formal non-dictatorship with effective control: a
veto player. Concentration is real: the Herfindahl index exceeds
`1/4`. -/
theorem cap_not_decentralisation :
    (∀ _t : ℕ, CapHolds (2 / 5) (1 / 2) ![3 / 5, 1 / 5, 1 / 5] ∧
      ∀ i, ¬ VotingPower.Decisive
        (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    VotingPower.Decisive (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5])
        (1 / 2) {0, 1} ∧
    VotingPower.Decisive (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5])
        (1 / 2) {0, 2} ∧
    ¬ VotingPower.Decisive (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5])
        (1 / 2) ({0}ᶜ : Finset (Fin 3)) ∧
    (∀ S : Finset (Fin 3),
      VotingPower.Decisive (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5])
          (1 / 2) S →
        (0 : Fin 3) ∈ S) ∧
    1 / 4 < CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] := by
  have hcap : cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5]
      = ![2 / 5, 1 / 5, 1 / 5] := by
    funext i
    fin_cases i <;> norm_num [cappedWeights, UnilateralControl.capped]
  have htot : VotingPower.weight ![2 / 5, 1 / 5, 1 / 5] Finset.univ
      = 4 / 5 := by
    norm_num [VotingPower.weight, Fin.sum_univ_three]
  have hcompl : ∀ j : Fin 3,
      VotingPower.weight ![2 / 5, 1 / 5, 1 / 5] {j}
        + VotingPower.weight ![2 / 5, 1 / 5, 1 / 5] ({j}ᶜ : Finset (Fin 3))
        = 4 / 5 := by
    intro j
    rw [← htot]
    unfold VotingPower.weight
    exact Finset.sum_add_sum_compl {j} _
  have hsing : ∀ j : Fin 3,
      VotingPower.weight ![2 / 5, 1 / 5, 1 / 5] {j}
        = ![2 / 5, 1 / 5, 1 / 5] j := by
    intro j
    unfold VotingPower.weight
    rw [Finset.sum_singleton]
  refine ⟨fun _t => ⟨?_, fun i => ?_⟩, ?_, ?_, ?_, fun S hS => ?_, ?_⟩
  · show (2 / 5 : ℝ) ≤ 1 / 2 * VotingPower.weight
      (cappedWeights (2 / 5) ![3 / 5, 1 / 5, 1 / 5]) Finset.univ
    rw [hcap, htot]
    norm_num
  · rw [hcap]
    fin_cases i <;>
      norm_num [VotingPower.Decisive, VotingPower.weight,
        Fin.sum_univ_three]
  · rw [hcap, show ({0, 1} : Finset (Fin 3)) = {2}ᶜ from by decide]
    have h2 := hcompl 2
    rw [hsing 2] at h2
    unfold VotingPower.Decisive
    rw [htot]
    norm_num at h2 ⊢
    linarith
  · rw [hcap, show ({0, 2} : Finset (Fin 3)) = {1}ᶜ from by decide]
    have h1 := hcompl 1
    rw [hsing 1] at h1
    unfold VotingPower.Decisive
    rw [htot]
    norm_num at h1 ⊢
    linarith
  · rw [hcap]
    have h0 := hcompl 0
    rw [hsing 0] at h0
    unfold VotingPower.Decisive
    rw [htot]
    push Not
    norm_num at h0 ⊢
    linarith
  · by_contra h0mem
    rw [hcap] at hS
    have hsub : S ⊆ ({0}ᶜ : Finset (Fin 3)) := by
      intro j hj
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact h0mem hj
    have hle : VotingPower.weight ![2 / 5, 1 / 5, 1 / 5] S
        ≤ VotingPower.weight ![2 / 5, 1 / 5, 1 / 5]
            ({0}ᶜ : Finset (Fin 3)) := by
      unfold VotingPower.weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => by fin_cases j <;> norm_num)
    have h0 := hcompl 0
    rw [hsing 0] at h0
    unfold VotingPower.Decisive at hS
    rw [htot] at hS
    norm_num at h0
    linarith
  · exact CaptureConcentration.majority_floor (s := ![3 / 5, 1 / 5, 1 / 5])
      (k := 0) (by norm_num)

#print axioms DynamicOwnershipVoteCaps.cap_not_decentralisation

/-- **NEGATIVE: at zero identity cost, evasion is a free lunch and
asymmetric.** The holder of `3/5` splits into four identities and
recovers its full weight while the others stay capped at `3/20`
each, below their `1/5` shares; against the split register it
decides alone at quota `1/2`, though honestly capped no singleton
could decide. The honest are capped, the splitter is not. -/
theorem cap_evasion_free_lunch :
    (∑ j : Fin 4, min (splitHolding ![3 / 5, 1 / 5, 1 / 5] 0 4 j) (3 / 20)
        = 3 / 5) ∧
    cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5] 0 = 3 / 20 ∧
    (∀ i, ¬ VotingPower.Decisive
      (cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    (∑ j : Fin 4, min (splitHolding ![3 / 5, 1 / 5, 1 / 5] 0 4 j) (3 / 20))
        + (cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5] 1
          + cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5] 2)
      = 9 / 10 ∧
    (1 / 2 : ℝ) * (9 / 10) < 3 / 5 ∧
    cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5] 1
        < ![3 / 5, 1 / 5, 1 / 5] 1 ∧
    cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5] 2
        < ![3 / 5, 1 / 5, 1 / 5] 2 := by
  have hsplit : (∑ j : Fin 4,
        min (splitHolding ![3 / 5, 1 / 5, 1 / 5] 0 4 j) (3 / 20))
      = 3 / 5 := by
    have h := (splitting_evades_cap ![3 / 5, 1 / 5, 1 / 5] 0
      (κ := 3 / 20) (by norm_num) (by norm_num) 4
      (by norm_num)).2.1 (by norm_num)
    simpa using h
  have hcap : cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5]
      = ![3 / 20, 3 / 20, 3 / 20] := by
    funext i
    fin_cases i <;> norm_num [cappedWeights, UnilateralControl.capped]
  refine ⟨hsplit, ?_, fun i => ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [hcap]
    norm_num
  · refine UnilateralControl.cap_blocks ?_ i
    show (3 / 20 : ℝ) ≤ 1 / 2 * VotingPower.weight
      (cappedWeights (3 / 20) ![3 / 5, 1 / 5, 1 / 5]) Finset.univ
    rw [hcap]
    norm_num [VotingPower.weight, Fin.sum_univ_three]
  · rw [hsplit, hcap]
    norm_num
  · rw [hcap]
    norm_num
  · rw [hcap]
    norm_num

#print axioms DynamicOwnershipVoteCaps.cap_evasion_free_lunch


/-- **Composition with Stage 1228.** A patience vote starting above
one half votes pro rata at every date. Its retaken-vote path is
then the full-sale share path. The cap results transfer to that
path. The capped total tends to the cap. Every quota below one
eventually fails the cap condition. The patient type is then
decisive alone under capped weights. At quota one the cap
condition eventually holds. -/
theorem patience_capture_breaks_cap [Nonempty I]
    (p : UnequalPatienceComputeVoting.PatienceVote I) {i : I}
    {κ : ℝ}
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ j, 0 < p.β j) (hx0 : VotedOwnership.Simplex p.x0)
    (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (hcross : 1 / 2 < p.x0 i) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (∀ t, RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
    (∀ t, RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t
      = UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t) ∧
    Tendsto (fun t => VotingPower.weight
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t))
        Finset.univ) atTop (𝓝 κ) ∧
    (∀ q : ℝ, q < 1 → ∃ T, ∀ t ≥ T,
      ¬ CapHolds κ q (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) ∧
      VotingPower.Decisive
        (cappedWeights κ (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t)) q {i}) ∧
    (∃ T, ∀ t ≥ T, CapHolds κ 1
      (RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t)) := by
  have hcap := UnequalPatienceComputeVoting.eventual_rule_capture
    p hγ hlo0 hlo1 hβ hx0 hi0 hmax
  have hlam : ∀ t, RepeatedComputeIssuanceVoting.lamAt
      (UnequalPatienceComputeVoting.toRepeated p) t = 1 :=
    hcap.2 hcross
  have hstep := (UnequalPatienceComputeVoting.patience_path
    p hγ hlo0 hlo1 hβ hx0).2.2.2.2.1
  have hpath : ∀ t, RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) t
      = UnequalPatienceComputeGE.sharePath p.γ 1 p.β p.x0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hstep t, hlam t, ih]
      rfl
  have hbreak := cap_breaks_under_concentration (γ := p.γ)
    (κ := κ) (β := p.β) (x0 := p.x0) (i := i)
    hγ hβ hx0 hi0 hmax hκ0 hκ1
  refine ⟨hlam, hpath, ?_, fun q hq => ?_, ?_⟩
  · exact hbreak.1.congr (fun t => by rw [hpath t])
  · obtain ⟨T, hT⟩ := hbreak.2.2.1 q hq
    exact ⟨T, fun t ht => by
      have h := hT t ht
      rw [← hpath t] at h
      exact h⟩
  · obtain ⟨T, hT⟩ := hbreak.2.2.2.1
    exact ⟨T, fun t ht => by
      have h := hT t ht
      rw [← hpath t] at h
      exact h⟩

#print axioms DynamicOwnershipVoteCaps.patience_capture_breaks_cap

end DynamicOwnershipVoteCaps
