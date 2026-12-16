/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import UnequalPatienceLimit
import CaptureConcentration
import ComputeGovernanceCoalitions
import DynamicOwnershipVoteCaps
import ReciprocalOwnership
import CycleOwnershipDynamics

/-!
# Concentration bounds (Stage 1262)

Milestone 2, who owns what: quantitative bounds on the top share
and on the Herfindahl index along the joined share path of Stages
1257/1259, from a share floor, from patience gaps, and from vote
caps. The index is Stage 1083 `CaptureConcentration.herf` only;
the two other identical definitions in the base (Stage 422
`CycleOwnershipDynamics.hhi`, Stage 881
`ReciprocalOwnership.herf`) are bridged by one-line lemmas, not
redefined. No fourth Herfindahl is introduced.

**Results.**

* `herf_eq_hhi`, `herf_eq_reciprocal`: the three definitions
  agree; bounds below are stated once, in `herf`.
* `floor_bounds_top`: a share floor `f` for every holder (grant
  floor of Stages 1259/1260, levy floor of Stage 1261, taken here
  as the named hypothesis `∀ i, f ≤ x i`) bounds every share by
  `1 - (card I - 1) * f`, hence `herf ≤ 1 - (card I - 1) * f`
  (Stage 1083 `herfindahl_le_max`), with `1 / card I ≤ herf`
  (Stage 1083 `herfindahl_ge`). The floor-to-top join is new; the
  static lemmas are cited.
* `patience_gap_rate`: at full pro rata the ratio of any share to
  a positive holder's share equals the patience ratio power times
  the initial ratio (Stage 1259 `ratio_step_joined`), so it is
  bounded by that quantity, and the top holder's share is at
  least `1 / (1 + ∑ j, (β j / β i) ^ t * (x0 j / x0 i))` along
  the path. In the unique-maximum regime `herf → 1` along the
  path (`herf_tendsto_one`): the base implies this (Stage 1181
  `patient_concentration`, wrapped by Stage 1259
  `limit_no_grant_unique_max`) but does not state it.
* `cap_bounds_vote_not_shares` (NEGATIVE): a vote cap bounds
  capped voting weight, not cash-flow concentration. At
  `![3/5, 1/5, 1/5]` with cap `2/5` and quota `1/2` the cap
  condition holds at every date and no singleton is decisive
  (Stage 1231 `cap_not_decentralisation`), yet the top share is
  `3/5 > 1/2` and `herf = 11/25 > 1/4`. Splitting one holding
  over identities lowers measured concentration further with
  real concentration unchanged (Stage 1231
  `splitting_evades_cap`, cited in `bounds_regressions`).
* `cap_holds_pathwise_joined`: under a pathwise floor regime
  (every date's shares floored at `f > 0`, the form delivered by
  a grant with `lamUsed ≤ L < 1` and `γi ≥ γmin > 0`, or by a
  levy `τ > 0`; the floor itself is the named hypothesis, its
  derivation is Stages 1259–1261) plus the explicit cap/quota
  inequality of Stage 1231 `cap_floor_complementarity`, no
  singleton is decisive at capped weights at any date, and where
  no singleton is decisive at raw shares the index is at most
  the quota (Stage 1229 `concentration_power_link`).
  `cap_breaks_joined` is the converse regime: full pro rata with
  a unique patience maximum drives the top share to one, so for
  any quota `q < 1` the top holder is eventually decisive at raw
  shares and `herf` eventually exceeds `q`; the threshold
  `q = 1` is exact in the sense of Stage 1231
  `cap_breaks_under_concentration`, cited in
  `bounds_regressions`.
* `no_exact_herf_recursion` (NEGATIVE): bounds only. No function
  of the current index predicts the next index under unequal
  saving weights (Stage 881 `macro_not_exact`, transported to
  `herf` vocabulary; Stage 881's `saveStep` is its own, not
  Stage 909 `ConstrainedShares.saveStep` — the names collide
  and are always qualified here).
* `bounds_regressions`: Stage 1083 static bounds, Stage 1229
  decisive/index link, Stage 1231 splitting and cap-break
  threshold, and the Stage 422 turnover bound stated and
  distinguished (different dynamics: turnover mix, not the
  joined saving step; not applied here).

**Built on.** Stages 1257 (`weightsOf`), 1259
(`ratio_step_joined`), 1181 (`patient_concentration`, cited
directly in place of its Stage 1259 wrapper
`limit_no_grant_unique_max`, whose statement carries
`[Fintype κ] [Fintype J] [DecidableEq J]` instances this
stage does not assume), 1083
(`herf`, `herfindahl_ge`, `herfindahl_le_max`), 1229
(`concentration_power_link`), 1231 (`CapHolds`,
`cappedWeights`, `cap_not_decentralisation`,
`cap_floor_complementarity`, `splitting_evades_cap`,
`cap_breaks_under_concentration`), 881 (`macro_not_exact`), 422
(`hhi`, `hhi_path_le`).

**Status.** PARTIAL. The floor regime and the cap/quota
inequality are named hypotheses; deriving the floor from the
joined economy's grant/levy parameters is Stages 1259–1261, and
Stage 1261 was not yet drafted when this stage was written, so
its floor enters only through the hypothesis form. Date-varying
issuance rule or rate is not covered (Stage 1259's open item,
inherited).

**Not claimed.** That a cap decentralises control (the NEGATIVE
above is the opposite); that concentration bounds are exact
(`no_exact_herf_recursion`); that identity assignment is
verified (splitting is measured against supplied identities);
any welfare ranking of concentration levels.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

namespace ConcentrationBounds

variable {I κ J : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Bridge: Stage 1083 `herf` is Stage 422 `hhi`. -/
theorem herf_eq_hhi (x : I → ℝ) :
    CaptureConcentration.herf x = CycleOwnershipDynamics.hhi x :=
  rfl

omit [DecidableEq I] in
/-- Bridge: Stage 1083 `herf` is Stage 881 `herf`. -/
theorem herf_eq_reciprocal (x : I → ℝ) :
    CaptureConcentration.herf x = ReciprocalOwnership.herf x :=
  rfl

#print axioms ConcentrationBounds.herf_eq_hhi
#print axioms ConcentrationBounds.herf_eq_reciprocal

/-- **A share floor bounds the top share and the index.** If
every holder's share is at least `f` (grant floor of Stages
1259/1260 or levy floor of Stage 1261, as named hypothesis) and
shares sum to one, every share is at most
`1 - (card I - 1) * f`, the index is at most that bound, and at
least `1 / card I`. -/
theorem floor_bounds_top [Nonempty I] {x : I → ℝ} {f : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1)
    (hf : ∀ i, f ≤ x i) :
    (∀ i, x i ≤ 1 - ((Fintype.card I : ℝ) - 1) * f) ∧
    CaptureConcentration.herf x ≤
      1 - ((Fintype.card I : ℝ) - 1) * f ∧
    1 / (Fintype.card I : ℝ) ≤ CaptureConcentration.herf x := by
  have htop : ∀ i, x i ≤ 1 - ((Fintype.card I : ℝ) - 1) * f := by
    intro i
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    rw [hx] at hsplit
    have hfloor : ((Fintype.card I : ℝ) - 1) * f ≤
        ∑ j ∈ Finset.univ.erase i, x j := by
      have hcard : (Finset.univ.erase i).card = Fintype.card I - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have h1 : ∑ _j ∈ Finset.univ.erase i, f ≤
          ∑ j ∈ Finset.univ.erase i, x j :=
        Finset.sum_le_sum fun j _ => hf j
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      have hpos : (0 : ℝ) < Fintype.card I := by
        exact_mod_cast Fintype.card_pos
      have hcast : ((Fintype.card I - 1 : ℕ) : ℝ) =
          (Fintype.card I : ℝ) - 1 := by
        rw [Nat.cast_sub (by
          have : 0 < Fintype.card I := Fintype.card_pos
          omega)]
        simp
      rw [hcast] at h1
      exact h1
    linarith
  refine ⟨htop, ?_, CaptureConcentration.herfindahl_ge hx⟩
  exact CaptureConcentration.herfindahl_le_max hx0 hx htop

#print axioms ConcentrationBounds.floor_bounds_top

omit [DecidableEq I] in
/-- **Patience-gap rate along the joined path.** At full pro
rata (`lamUsed = 1` form of Stage 1259), the ratio of holder
`j`'s share to a positive holder `i`'s share at date `t` equals
`(β j / β i) ^ t * (x0 j / x0 i)`, hence is bounded by it; and
holder `i`'s share itself is at least
`1 / (1 + ∑ j, (β j / β i) ^ t * (x0 j / x0 i))` whenever the
path shares are nonnegative and sum to one. -/
theorem patience_gap_rate [Nonempty I]
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (t : ℕ) :
    (∀ j, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i ≤
      (par.βi j / par.βi i) ^ t * (x0 j / x0 i)) ∧
    1 / (1 + ∑ j, (par.βi j / par.βi i) ^ t * (x0 j / x0 i)) ≤
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i := by
  have hratio : ∀ j, UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t j /
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i =
      (par.βi j / par.βi i) ^ t * (x0 j / x0 i) := fun j =>
    UnequalPatienceLimit.ratio_step_joined γ hγ
      (OwnershipShareMap.weightsOf par) x0 (fun k => hβ k) hx0 i j
      hi0 t
  refine ⟨fun j => le_of_eq (hratio j), ?_⟩
  -- The path is a simplex path with holder `i` positive, so
  -- `1 = ∑ j, share j = share i * (1 + ∑ j, ratio j)` form gives
  -- the lower bound. Use the simplex facts from Stage 1181's
  -- share dynamics through Stage 1259's positivity.
  have hpos : 0 < UnequalPatienceComputeGE.sharePath γ 1
      (OwnershipShareMap.weightsOf par) x0 t i :=
    (UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := 1)
      (β := OwnershipShareMap.weightsOf par) (x0 := x0) hγ
      zero_le_one le_rfl (fun k => hβ k) hx0).2.1 i hi0 t
  have hsimplex : VotedOwnership.Simplex
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t) :=
    (UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := 1)
      (β := OwnershipShareMap.weightsOf par) (x0 := x0) hγ
      zero_le_one le_rfl (fun k => hβ k) hx0).1 t
  set s := UnequalPatienceComputeGE.sharePath γ 1
    (OwnershipShareMap.weightsOf par) x0 t with hs
  have hsum : (∑ j, (par.βi j / par.βi i) ^ t * (x0 j / x0 i)) =
      (1 - s i) / s i + 1 := by
    have hterm : ∀ j, (par.βi j / par.βi i) ^ t * (x0 j / x0 i) =
        s j / s i := fun j => (hratio j).symm
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div,
      hsimplex.2]
    field_simp
    ring
  have hden : (0 : ℝ) < 1 + ∑ j, (par.βi j / par.βi i) ^ t *
      (x0 j / x0 i) := by
    rw [hsum]
    have : (0 : ℝ) ≤ (1 - s i) / s i := by
      apply div_nonneg _ hpos.le
      have hle : s i ≤ 1 := by
        have h := Finset.single_le_sum (f := s)
          (fun j _ => hsimplex.1 j) (Finset.mem_univ i)
        rw [hsimplex.2] at h
        exact h
      linarith
    linarith
  rw [div_le_iff₀ hden]
  rw [hsum]
  field_simp
  have hle : s i ≤ 1 := by
    have h := Finset.single_le_sum (f := s)
      (fun j _ => hsimplex.1 j) (Finset.mem_univ i)
    rw [hsimplex.2] at h
    exact h
  nlinarith [hpos, hle, sq_nonneg (s i)]

#print axioms ConcentrationBounds.patience_gap_rate

/-- **Unique patience maximum: the index tends to one.** New
statement; the share limits are Stage 1181
`patient_concentration` at the joined weights, the result
Stage 1259 `limit_no_grant_unique_max` wraps. The Stage 1259
statement itself carries `[Fintype κ] [Fintype J]
[DecidableEq J]` instances (its module's `variable` line)
that this stage does not assume, so the Stage 1181 form,
which needs only `[Nonempty I]`, is cited directly and the
statement below is unchanged. -/
theorem herf_tendsto_one
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Tendsto (fun t => CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t)) atTop (𝓝 1) := by
  have : Nonempty I := ⟨i⟩
  have hlim := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := OwnershipShareMap.weightsOf par) (x0 := x0)
    (i := i) hγ (fun j => hβ j) hx0 hi0 (fun j hj => hmax j hj)
  have hterm : ∀ j, Tendsto (fun t =>
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t j) ^ 2) atTop
      (𝓝 (if j = i then 1 else 0)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      have h := hlim.2.2.pow 2
      simpa using h
    · simp only [hj, ↓reduceIte]
      have h := (hlim.2.1 j hj).pow 2
      simpa using h
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hone : (∑ j, if j = i then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => (1 : ℝ))]
    simp
  rw [hone] at hsum
  exact hsum

#print axioms ConcentrationBounds.herf_tendsto_one

/-- **NEGATIVE: vote caps bound voting weight, not cash-flow
concentration.** Cap condition holds and no singleton is
decisive at capped weights, yet the top share exceeds the quota
and the index exceeds `1/4` (Stage 1231 exhibit, index computed
here). -/
theorem cap_bounds_vote_not_shares :
    (∀ _t : ℕ, DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
    CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] = 11 / 25 ∧
    (1 / 4 : ℝ) < CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] := by
  have h := DynamicOwnershipVoteCaps.cap_not_decentralisation
  refine ⟨h.1, by norm_num, ?_, h.2.2.2.2.2⟩
  norm_num [CaptureConcentration.herf, Fin.sum_univ_three]

#print axioms ConcentrationBounds.cap_bounds_vote_not_shares

/-- **Pathwise cap under a floor regime.** If every date's
shares are floored at `f` with `0 < f ≤ κcap` (the form a grant
or levy floor delivers; derivation is Stages 1259–1261) and the
cap/quota inequality of Stage 1231 holds, then at every date no
singleton is decisive at capped weights; and at any date where
no singleton is decisive at raw shares, the index is at most
the quota (Stage 1229). -/
theorem cap_holds_pathwise_joined [Nonempty I]
    {x : ℕ → I → ℝ} {f κcap q : ℝ}
    (hx0 : ∀ t i, 0 ≤ x t i) (hx : ∀ t, ∑ i, x t i = 1)
    (hf : ∀ t i, f ≤ x t i) (hf0 : 0 < f) (hfκ : f ≤ κcap)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcap : κcap ≤ q * ((Fintype.card I : ℝ) * min f κcap)) :
    (∀ t i, ¬ VotingPower.Decisive
      (DynamicOwnershipVoteCaps.cappedWeights κcap (x t)) q {i}) ∧
    ∀ t, (∀ i, ¬ VotingPower.Decisive (x t) q {i}) →
      CaptureConcentration.herf (x t) ≤ q := by
  constructor
  · intro t
    exact (DynamicOwnershipVoteCaps.cap_floor_complementarity
      (hx0 t) (hf t) hf0 hfκ hq0 hq1).2.1 hcap
  · intro t hnone
    exact ((ComputeGovernanceCoalitions.concentration_power_link
      (hx0 t) (hx t)).2.2 q hnone).2

#print axioms ConcentrationBounds.cap_holds_pathwise_joined

/-- **Converse regime: full pro rata breaks every quota below
one.** With a unique patience maximum the top share tends to
one (Stage 1181 `patient_concentration` at the joined
weights, as in `herf_tendsto_one` above, for the instance
reason given there), so eventually the top holder is decisive
at raw shares for any `q < 1` (Stage 1229 link) and the index
eventually exceeds `q`. -/
theorem cap_breaks_joined [Nonempty I]
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i)
    {q : ℝ} (hq : q < 1) :
    ∀ᶠ t in atTop,
      VotingPower.Decisive
        (UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t) q {i} ∧
      q < CaptureConcentration.herf
        (UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t) := by
  have hlim := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := OwnershipShareMap.weightsOf par) (x0 := x0)
    (i := i) hγ (fun j => hβ j) hx0 hi0 (fun j hj => hmax j hj)
  have htop : ∀ᶠ t in atTop, q <
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i :=
    hlim.2.2.eventually (eventually_gt_nhds hq)
  have hherf : ∀ᶠ t in atTop, q < CaptureConcentration.herf
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t) :=
    (herf_tendsto_one par γ hγ hβ x0 hx0 i hi0 hmax).eventually
      (eventually_gt_nhds hq)
  filter_upwards [htop, hherf] with t ht hh
  refine ⟨?_, hh⟩
  have hsimplex : VotedOwnership.Simplex
      (UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t) :=
    (UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := 1)
      (β := OwnershipShareMap.weightsOf par) (x0 := x0) hγ
      zero_le_one le_rfl (fun k => hβ k) hx0).1 t
  exact ((ComputeGovernanceCoalitions.concentration_power_link
    hsimplex.1 hsimplex.2).1 q i).2 ht

#print axioms ConcentrationBounds.cap_breaks_joined

/-- **NEGATIVE: no exact index recursion.** Bounds only: no
function of the current Herfindahl index predicts the next
index under unequal saving weights (Stage 881 `macro_not_exact`
in `herf` vocabulary; Stage 881's `saveStep` is its own, not
Stage 909's). -/
theorem no_exact_herf_recursion :
    ¬ ∃ G : ℝ → ℝ, ∀ sv x : Fin 2 → ℝ,
      CaptureConcentration.herf (ReciprocalOwnership.saveStep 1 sv x) =
        G (CaptureConcentration.herf x) := by
  intro h
  exact ReciprocalOwnership.macro_not_exact h

#print axioms ConcentrationBounds.no_exact_herf_recursion

omit [DecidableEq I] in
/-- Regressions: Stage 1083 static bounds and Stage 1229 link
restated at joined vocabulary; Stage 1231 splitting (measured
concentration falls under splitting, identity supplied) and
cap-break threshold cited; Stage 422 turnover bound stated and
distinguished — different dynamics, not applied. -/
theorem bounds_regressions [Nonempty I] {x : I → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1) :
    (1 / (Fintype.card I : ℝ) ≤ CaptureConcentration.herf x) ∧
    (∀ q : ℝ, (∀ i, ¬ VotingPower.Decisive x q {i}) →
      CaptureConcentration.herf x ≤ q) ∧
    (∀ (l : ℝ), 0 ≤ l → l ≤ 1 → ∀ e x0 : I → ℝ, ∀ t,
      CycleOwnershipDynamics.hhi
          (CycleOwnershipDynamics.path l e x0 t) ≤
        (1 - l) ^ t * CycleOwnershipDynamics.hhi x0 +
          (1 - (1 - l) ^ t) * CycleOwnershipDynamics.hhi e) := by
  refine ⟨CaptureConcentration.herfindahl_ge hx, fun q hnone =>
    ((ComputeGovernanceCoalitions.concentration_power_link hx0 hx).2.2
      q hnone).2, fun l hl0 hl1 e x0 t =>
    CycleOwnershipDynamics.hhi_path_le hl0 hl1 e x0 t⟩

#print axioms ConcentrationBounds.bounds_regressions

/-- **Non-vacuity witness.** `Fin 3` cap exhibit with every
quantity computed (`CapHolds`, no decisive singleton,
`herf = 11/25`), and `Fin 2` floor instance: shares
`![9/10, 1/10]` meet floor `f = 1/10`, so `floor_bounds_top`
applies with top bound `9/10` and index bound `9/10` evaluated,
index itself `41/50`. -/
theorem concentration_witness :
    DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧
    (∀ i, ¬ VotingPower.Decisive
      (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
        ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] = 11 / 25 ∧
    (∀ i, ![9 / 10, 1 / 10] i ≤
      1 - ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 10)) ∧
    CaptureConcentration.herf ![9 / 10, 1 / 10] ≤
      1 - ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 10) ∧
    CaptureConcentration.herf ![9 / 10, 1 / 10] = 41 / 50 := by
  have hcap := cap_bounds_vote_not_shares
  have hfloor := floor_bounds_top (x := ![9 / 10, 1 / 10])
    (f := 1 / 10)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i; fin_cases i <;> norm_num)
  refine ⟨hcap.1 0 |>.1, hcap.1 0 |>.2, hcap.2.2.1, hfloor.1,
    hfloor.2.1, ?_⟩
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two]

#print axioms ConcentrationBounds.concentration_witness

end ConcentrationBounds
