/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import HandToMouth
import WorkerCapital
import JointHouseholdSaving
import EndogenousStationaryGE
import WorkerSavingPartialDepreciation
import ConstrainedShares
import GrantKeepsEveryone
import EndogenousLabourAndHours
import ComputeOwnershipDistribution
import ManySaverInvariant
import UnequalPatienceComputeGE

/-!
# Zero-capital exit (Stage 1260)

Milestone 2, who owns what. A worker starting with no capital and
no shares: can saving alone ever make them an owner, and if not,
what does? Zero is absorbing in every general-equilibrium module
of the base — Stage 1129 `no_capital_stays`, Stage 1130
`worker_owns_nothing`, Stage 1131's limit — and exits existed
only in share space (the issuance grant floor of Stages
882/904/909) or for one date (Stage 1180
`worker_share_positive`). This stage joins them on the Stage 1257
successor: the share path is Stage 909 `pathK` at constant saving
weights, a grant is one date with issuance `γi > 0` and rule
`lam < 1` (equivalently a positive equal-part floor), and capital
holdings are share times aggregate capital, so positivity of
share is positivity of holdings with aggregate clearing
unchanged. No population dynamics: the type `I` is fixed and zero
is a holdings value, not an entrant type; entry and exit of types
remain open, no base object exists.

**Results.**

* `zero_absorbing_no_grant` (NEGATIVE): at full pro rata
  (`lam = 1`) a zero share stays zero at every date on the joined
  path, and in general equilibrium a zero initial holding stays
  zero at every date (Stages 1129/1130 cited). Saving alone does
  not create ownership.
* `grant_exit_shares`: one grant date (`γi > 0`, `lam < 1`) makes
  every share positive, with the explicit equal-part floor, and
  positivity is then preserved forever under full pro rata
  thereafter. Positive is not bounded away from zero: under a
  uniquely most patient type the grant recipient's share still
  tends to zero (Stage 1181 `patient_concentration` cited).
* `floor_exit_limit` (headline): a persistent floor
  (`γi > 0`, `lam < 1` at every date) keeps the zero-start
  worker's share at or above the explicit floor from date one,
  so the share does not tend to zero, and dividend income in
  Stage 1248 form is positive whenever the rent bill and mass
  are. Even saving nothing, the share is exactly the floor
  (Stage 909 `hand_to_mouth_exact` cited).
* `grant_exit_capital`: holdings are share times capital; the
  grant recipient's holdings are positive at positive capital,
  aggregate holdings clear exactly at aggregate capital before
  and after the grant, and the other holders' aggregate is
  aggregate capital minus the recipient's positive holdings —
  exit is redistribution of claims, incidence signed, aggregate
  path unchanged.
* `threshold_exit_partial_depreciation`: Stage 1180's one-date
  threshold iterated — if wealth equals the wage at one initial
  date and `(1 - β) * H t < β * w t` at every date from there,
  under the optimal rule the worker carries a positive amount
  and a positive share of next capital at every such date, with
  no grant; after the first date wealth is above the wage, which
  is the content of the result (invariant `w t ≤ a t`, proved by
  induction). Below the threshold
  hand-to-mouth is optimal along the path (Stage 1180 cited) and
  the constant-state trichotomy at `β * Rc = 1` is Stage 1180
  `accumulation_threshold`, cited not re-proved. The threshold
  hypothesis is named, not derived from state: deriving it from
  Stage 1248/1249 wage and income at domain states is not done
  here and the header says so.
* `exit_not_insurance` (NEGATIVE): a positive share does not
  insure the wage — Stage 1180 `ownership_not_insurance`
  transported to the grant recipient — and
  `grant_dilutes_incumbents`: issuance below full pro rata moves
  each incumbent's share by the exact signed amount
  `(1 - lam) * γi * (1 / card I - s j) / (1 + γi)`, so
  above-equal holders lose, and the issue price is diluted by
  exactly the grant value (Stage 1144 `grant_dilutes` cited).
  Exit is a transfer, priced.
* `zero_exit_witness`: non-vacuity. `Fin 2`, worker share path
  from `![0, 1]`, weights `![1/2, 5/6]`: at `γi = 1/4`,
  `lam = 0` the worker's successor share is exactly `1/10`, the
  floor value, holdings at capital `10` are `1 > 0`; at
  `lam = 1` the worker's share is `0` at every date, computed
  from `zero_absorbing_no_grant`. The hypotheses of
  `grant_exit_capital` hold at this instance; the further
  parameters of `floor_exit_limit` (`par`, state, `L`, `C`,
  rent positivity, positive mass) are not supplied here, so
  that headline's dividend leg is not witnessed by this
  instance. `threshold_exit_witness` discharges every
  hypothesis of the repaired threshold theorem at explicit
  numbers.

**Built on.** Stage 909 `ConstrainedShares` (`pathK`, `stepK`,
`floor_any_saving`, `hand_to_mouth_exact`, `saveStep_nonneg`),
Stage 882 `VotedOwnership` (`issue`, `equal_part_floor`,
`equal_part_positive`, `issue_one`, `Simplex`), Stage 985
`ManySaverInvariant` (`step_simplex`), Stage 1128 `HandToMouth`,
Stage 1129 `WorkerCapital` (`no_capital_stays`), Stage 1130
`JointHouseholdSaving` (`worker_owns_nothing`), Stage 1131
`EndogenousStationaryGE`, Stage 1144
`ComputeOwnershipDistribution` (`grant_dilutes`), Stage 1180
`WorkerSavingPartialDepreciation` (`worker_share_positive`,
`hand_to_mouth_optimal_path`, `accumulation_threshold`,
`ownership_not_insurance`), Stage 1181
`UnequalPatienceComputeGE` (`patient_concentration`), Stage 1248
`EndogenousLabourAndHours` (`dividendIncome`), Stage 1257
`OwnershipShareMap` (the successor this path iterates).

**Status: PARTIAL.** Floor algebra and hand-to-mouth optimality
are cited; new content is the capital/clearing join, aggregate
invariance with signed incidence, threshold iteration, and the
NEGATIVE transports. Supplied throughout: constitution and menu
behind `lam`, identity assignment, prices and returns, the
threshold sequence `H`, and successor adequacy (Stage 1254).
Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Population entry or exit of types; that the
threshold condition is derived from state; that a one-off grant
bounds the share away from zero (refuted below); that ownership
insures wage risk (refuted below); governance inside the loop
(Milestone 3); any number about a real economy.
-/

noncomputable section

namespace ZeroCapitalExit

open Finset Filter Topology
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Capital holdings of type `i` at aggregate capital `K`:
share times capital. The join from share space to capital. -/
def holdings (x : I → ℝ) (K : ℝ) (i : I) : ℝ :=
  x i * K

#print axioms ZeroCapitalExit.holdings

omit [DecidableEq I] [Nonempty I] in
/-- **NEGATIVE: zero is absorbing without a grant.** At full pro
rata a zero share stays zero at every date on the joined path;
in general equilibrium a zero initial holding stays zero at
every date. Saving alone does not create ownership. -/
theorem zero_absorbing_no_grant (γi : ℝ) (hγi : 0 ≤ γi)
    (κ x0 : I → ℝ) (i : I) (hi : x0 i = 0) :
    (∀ t, ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t i = 0)
      ∧ ∀ {ι : Type*} [Fintype ι] {A α β K0 : ℝ},
        0 < A → 0 < α → 0 < β → 0 < K0 →
        ∀ (h : JointHouseholdSaving.Households ι K0) (j : ι),
          h.k0 j = 0 → ∀ t, JointHouseholdSaving.kap A α β K0 h j t = 0 := by
  refine ⟨fun t => ?_, fun hA hα hβ hK0 h j hj t =>
    JointHouseholdSaving.worker_owns_nothing hA hα hβ hK0 h hj t⟩
  induction t with
  | zero => exact hi
  | succ t ih =>
    rw [ConstrainedShares.pathK_succ]
    have hsave : ConstrainedShares.saveStep κ
        (ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t) i = 0 := by
      unfold ConstrainedShares.saveStep
      rw [ih]
      simp
    rw [VotedOwnership.issue_one γi _ hγi]
    exact hsave

#print axioms ZeroCapitalExit.zero_absorbing_no_grant

omit [DecidableEq I] [Nonempty I] in
/-- Positivity of a share is preserved under full pro rata when
the type saves a positive fraction and shares are non-negative. -/
theorem positivity_preserved (γi : ℝ) (hγi : 0 ≤ γi)
    (κ x : I → ℝ) (hκ : ∀ j, 0 < κ j) (hx : ∀ j, 0 ≤ x j)
    (i : I) (hi : 0 < x i) :
    ∀ t, 0 < ConstrainedShares.pathK γi 1 (fun _ => κ) x t i
      ∧ ∀ j, 0 ≤ ConstrainedShares.pathK γi 1 (fun _ => κ) x t j := by
  intro t
  induction t with
  | zero => exact ⟨hi, hx⟩
  | succ t ih =>
    rw [ConstrainedShares.pathK_succ,
      VotedOwnership.issue_one γi _ hγi]
    have hsum : 0 < ∑ j, κ j
        * ConstrainedShares.pathK γi 1 (fun _ => κ) x t j :=
      lt_of_lt_of_le (mul_pos (hκ i) ih.1)
        (Finset.single_le_sum
          (fun j _ => mul_nonneg (hκ j).le (ih.2 j))
          (Finset.mem_univ i))
    refine ⟨?_, fun j => ConstrainedShares.saveStep_nonneg κ _
      (fun j => (hκ j).le) ih.2 j⟩
    unfold ConstrainedShares.saveStep
    exact div_pos (mul_pos (hκ i) ih.1) hsum

#print axioms ZeroCapitalExit.positivity_preserved

omit [DecidableEq I] in
/-- **One grant date exits zero.** Issuance with rule below full
pro rata makes every share positive with the explicit floor, and
positivity persists under full pro rata thereafter. Positive is
not bounded away from zero: against a uniquely most patient
type the recipient's share still tends to zero. -/
theorem grant_exit_shares (γi lam : ℝ) (hγi : 0 < γi)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κ x : I → ℝ) (hκ : ∀ j, 0 < κ j) (hx : ∀ j, 0 ≤ x j)
    (i : I) :
    (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
        ≤ ConstrainedShares.stepK γi lam κ x i
      ∧ 0 < ConstrainedShares.stepK γi lam κ x i
      ∧ ∀ t, 0 < ConstrainedShares.pathK γi 1 (fun _ => κ)
          (ConstrainedShares.stepK γi lam κ x) t i := by
  have hsave_nn : ∀ j, 0 ≤ ConstrainedShares.saveStep κ x j :=
    fun j => ConstrainedShares.saveStep_nonneg κ x
      (fun j => (hκ j).le) hx j
  have hfloor := VotedOwnership.equal_part_floor γi lam
    (ConstrainedShares.saveStep κ x) hγi.le hl0 hsave_nn i
  have hpos : 0 < ConstrainedShares.stepK γi lam κ x i :=
    VotedOwnership.equal_part_positive γi lam
      (ConstrainedShares.saveStep κ x) hγi hl0 hl1 hsave_nn i
  have hnn : ∀ j, 0 ≤ ConstrainedShares.stepK γi lam κ x j :=
    fun j => VotedOwnership.equal_part_positive γi lam
      (ConstrainedShares.saveStep κ x) hγi hl0 hl1 hsave_nn j |>.le
  exact ⟨hfloor, hpos, fun t =>
    (positivity_preserved γi hγi.le κ _ hκ hnn i hpos t).1⟩

#print axioms ZeroCapitalExit.grant_exit_shares

omit [DecidableEq I] in
/-- **Positive need not stay away from zero.** Against a uniquely
most patient type, at full pro rata every less patient share —
including a grant recipient's — tends to zero. -/
theorem grant_share_can_vanish (γi : ℝ) (hγi : 0 ≤ γi)
    (β x0 : I → ℝ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (i j : I)
    (hj : 0 < x0 j) (hmax : ∀ k, k ≠ j → β k < β j)
    (hij : i ≠ j) :
    Tendsto (fun t => UnequalPatienceComputeGE.sharePath γi 1 β x0 t i)
      atTop (𝓝 0) :=
  (UnequalPatienceComputeGE.patient_concentration hγi hβ hx0 hj
    hmax).2.1 i hij

#print axioms ZeroCapitalExit.grant_share_can_vanish

omit [DecidableEq I] in
/-- **Headline: a persistent floor exits zero for good.** With
issuance and rule below full pro rata at every date, the
zero-start worker's share is at or above the explicit floor from
date one, does not tend to zero, and dividend income in Stage
1248 form is positive at positive rent bill and mass. Saving
nothing, the share is exactly the floor. -/
theorem floor_exit_limit {κin J P : Type*} [Fintype κin] [Fintype J]
    [DecidableEq J]
    (γi lam : ℝ) (hγi : 0 < γi) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κ x0 : I → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hx0 : ∀ j, 0 ≤ x0 j)
    (i : I) (_hi : x0 i = 0)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κin J)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (L C : ℝ)
    (hshare : s.x i
      = ConstrainedShares.pathK γi lam (fun _ => κ) x0 1 i)
    (hrent : 0 < ComputeAugmentedProduction.rentC par.A par.α par.γ
      s.K L C * s.K)
    (hμ : 0 < par.μ i) :
    (∀ t, (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
        ≤ ConstrainedShares.pathK γi lam (fun _ => κ) x0 (t + 1) i)
      ∧ ¬ Tendsto
          (fun t => ConstrainedShares.pathK γi lam (fun _ => κ) x0 t i)
          atTop (𝓝 0)
      ∧ 0 < EndogenousLabourAndHours.dividendIncome par s L C i
      ∧ (κ i = 0 → ConstrainedShares.stepK γi lam κ x0 i
          = (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)) := by
  have hfloor : ∀ t, (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
      ≤ ConstrainedShares.pathK γi lam (fun _ => κ) x0 (t + 1) i :=
    fun t => ConstrainedShares.floor_any_saving γi lam
      (fun _ => κ) x0 hγi.le hl0 hl1.le (fun _ j => hκ j) hx0 t i
  have hfloor_pos : 0 < (1 - lam) * γi / (Fintype.card I : ℝ)
      / (1 + γi) :=
    GrantKeepsEveryone.floor_pos γi lam hγi hl1
  refine ⟨hfloor, fun htend => ?_, ?_, fun hκi =>
    ConstrainedShares.hand_to_mouth_exact γi lam κ x0 i hκi⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (htend.eventually (gt_mem_nhds hfloor_pos))
    have h1 := hN (N + 1) (by omega)
    have h2 := hfloor N
    linarith
  · unfold EndogenousLabourAndHours.dividendIncome
    rw [hshare]
    exact div_pos (mul_pos (lt_of_lt_of_le hfloor_pos (hfloor 0))
      hrent) hμ

#print axioms ZeroCapitalExit.floor_exit_limit

/-- **Exit in capital, with clearing.** The grant recipient's
holdings are positive at positive capital; aggregate holdings
clear exactly at aggregate capital after the grant; the other
holders' aggregate is capital minus the recipient's positive
holdings. Aggregate capital is unchanged: exit redistributes
claims, incidence signed. -/
theorem grant_exit_capital (γi lam : ℝ) (hγi : 0 < γi)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κ x : I → ℝ) (hκ : ∀ j, 0 < κ j)
    (hx : VotedOwnership.Simplex x) (i : I) (_hi : x i = 0)
    (K : ℝ) (hK : 0 < K) :
    0 < holdings (ConstrainedShares.stepK γi lam κ x) K i
      ∧ ∑ j, holdings (ConstrainedShares.stepK γi lam κ x) K j = K
      ∧ ∑ j ∈ Finset.univ \ {i},
          holdings (ConstrainedShares.stepK γi lam κ x) K j
        = K - holdings (ConstrainedShares.stepK γi lam κ x) K i
      ∧ ∑ j ∈ Finset.univ \ {i},
          holdings (ConstrainedShares.stepK γi lam κ x) K j < K := by
  have hpos : 0 < ConstrainedShares.stepK γi lam κ x i :=
    (grant_exit_shares γi lam hγi hl0 hl1 κ x hκ hx.1 i).2.1
  have hsimplex : VotedOwnership.Simplex
      (ConstrainedShares.stepK γi lam κ x) :=
    ManySaverInvariant.step_simplex γi lam κ x hγi.le hl0 hl1.le hκ hx
  have hsum : ∑ j, holdings (ConstrainedShares.stepK γi lam κ x) K j
      = K := by
    unfold holdings
    rw [← Finset.sum_mul, hsimplex.2, one_mul]
  have hsplit : ∑ j ∈ Finset.univ \ {i},
        holdings (ConstrainedShares.stepK γi lam κ x) K j
      = K - holdings (ConstrainedShares.stepK γi lam κ x) K i := by
    have h := Finset.sum_sdiff (Finset.subset_univ {i})
      (f := fun j => holdings (ConstrainedShares.stepK γi lam κ x) K j)
    rw [hsum] at h
    simp only [Finset.sum_singleton] at h
    linarith
  exact ⟨mul_pos hpos hK, hsum, hsplit, by
    rw [hsplit]
    have : 0 < holdings (ConstrainedShares.stepK γi lam κ x) K i :=
      mul_pos hpos hK
    linarith⟩

#print axioms ZeroCapitalExit.grant_exit_capital

/-- **Threshold exit without any grant, iterated.** Wealth
equals the wage at the initial date `T` only; if the Stage 1180
threshold holds at every date from `T`, under the optimal rule
the worker carries a positive amount and a positive share of
next capital at every such date. The invariant is `w t ≤ a t`:
it holds at `T` by the initial condition, and the threshold
gives a positive carry, so wealth at `t + 1` exceeds the wage
there. (An earlier statement quantified the initial equality
over every date, which contradicted its own conclusion and was
vacuous; repaired in place.) The threshold hypothesis is
named, not derived from state. Below the threshold
hand-to-mouth is optimal along the path, and the constant-state
trichotomy is Stage 1180's. -/
theorem threshold_exit_partial_depreciation
    {β : ℝ} {R w H a c K : ℕ → ℝ} (T : ℕ)
    (hR : ∀ t, T ≤ t → 0 < R (t + 1))
    (hK : ∀ t, T ≤ t → 0 < K (t + 1))
    (hat : a T = w T)
    (hrule : ∀ t, T ≤ t → c t = (1 - β) * (w t + H t))
    (ha : ∀ t, T ≤ t → a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (habove : ∀ t, T ≤ t → (1 - β) * H t < β * w t) :
    ∀ t, T ≤ t → 0 < a t - c t ∧ w (t + 1) < a (t + 1)
      ∧ 0 < (a (t + 1) - w (t + 1)) / K (t + 1) := by
  have step : ∀ t, T ≤ t → w t ≤ a t →
      (0 < a t - c t ∧ w (t + 1) < a (t + 1)
        ∧ 0 < (a (t + 1) - w (t + 1)) / K (t + 1))
        ∧ w (t + 1) ≤ a (t + 1) := by
    intro t ht hinv
    have hcarry : 0 < a t - c t := by
      rw [hrule t ht]
      linarith [habove t ht]
    have hnext : w (t + 1) < a (t + 1) := by
      rw [ha t ht]
      have := mul_pos (hR t ht) hcarry
      linarith
    exact ⟨⟨hcarry, hnext, div_pos (by linarith) (hK t ht)⟩,
      hnext.le⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact (step T le_rfl hat.ge).1
  | succ t ht ih =>
    exact (step (t + 1) (Nat.le_succ_of_le ht) ih.2.1.le).1

#print axioms ZeroCapitalExit.threshold_exit_partial_depreciation

/-- **Witness for the repaired threshold theorem.** `T = 0`,
`β = 1/2`, wage `2`, `H = 1`, return `1`, capital `4`, wealth
`a t = 2 + t / 2`, consumption `3 / 2`. Every hypothesis holds
by computation: initial wealth equals the wage, the threshold
is `1 / 2 < 1`, carry at date zero is `1 / 2`, wealth at date
one is `5 / 2`, and the share of next capital is `1 / 8`. -/
theorem threshold_exit_witness :
    (∀ t : ℕ, 0 ≤ t → 0 < (fun t => 2 + (t : ℝ) / 2) t - 3 / 2
      ∧ 2 < (fun t => 2 + (t : ℝ) / 2) (t + 1)
      ∧ 0 < ((fun t => 2 + (t : ℝ) / 2) (t + 1) - 2) / 4)
    ∧ (2 + (0 : ℝ) / 2) - 3 / 2 = 1 / 2
    ∧ 2 + ((0 + 1 : ℕ) : ℝ) / 2 = 5 / 2
    ∧ (5 / 2 - 2) / 4 = 1 / 8 := by
  refine ⟨fun t ht => ?_, by norm_num, by norm_num, by norm_num⟩
  have h := threshold_exit_partial_depreciation (β := 1 / 2)
    (R := fun _ => 1) (w := fun _ => 2) (H := fun _ => 1)
    (a := fun t => 2 + (t : ℝ) / 2) (c := fun _ => 3 / 2)
    (K := fun _ => 4) 0
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (by norm_num)
    (fun _ _ => by norm_num)
    (fun t _ => by push_cast; ring)
    (fun _ _ => by norm_num) t ht
  simpa only [Nat.cast_add, Nat.cast_one] using h

#print axioms ZeroCapitalExit.threshold_exit_witness

/-- Below the threshold: hand-to-mouth optimal along the state
path, and the constant-state trichotomy at `β * Rc = 1`. Both
cited from Stage 1180, not re-proved. -/
theorem below_threshold_stays_zero
    {A α γ β δ : ℝ} {K L C a c : ℕ → ℝ}
    (hβ : 0 < β)
    (hR : ∀ t, 0 < WorkerSavingPartialDepreciation.retPath
      A α γ δ K L C t)
    (hw : ∀ t, 0 < WorkerSavingPartialDepreciation.wagePath
      A α γ K L C t)
    (ha0 : a 0 = WorkerSavingPartialDepreciation.wagePath
      A α γ K L C 0)
    (ha : ∀ t, a (t + 1)
      = WorkerSavingPartialDepreciation.retPath A α γ δ K L C (t + 1)
        * (a t - c t)
        + WorkerSavingPartialDepreciation.wagePath A α γ K L C (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β
        * WorkerSavingPartialDepreciation.retPath A α γ δ K L C (t + 1)
        * WorkerSavingPartialDepreciation.wagePath A α γ K L C t
      ≤ WorkerSavingPartialDepreciation.wagePath A α γ K L C (t + 1))
    {Rc wc : ℝ} (hRc : 1 < Rc) (hwc : 0 < wc) :
    (∀ n, ∑ t ∈ Finset.range n, β ^ t
        * (Real.log (c t)
          - Real.log (WorkerSavingPartialDepreciation.wagePath
              A α γ K L C t)) ≤ 0)
      ∧ ((0 < wc - (1 - β) * (wc + wc / (Rc - 1)) ↔ 1 < β * Rc)
        ∧ (wc - (1 - β) * (wc + wc / (Rc - 1)) = 0 ↔ β * Rc = 1)
        ∧ (wc - (1 - β) * (wc + wc / (Rc - 1)) < 0 ↔ β * Rc < 1)
        ∧ (β * Rc * wc ≤ wc ↔ β * Rc ≤ 1)) :=
  ⟨fun n => WorkerSavingPartialDepreciation.hand_to_mouth_optimal_path
      hβ hR hw ha0 ha hc hnb hcond n,
    WorkerSavingPartialDepreciation.accumulation_threshold hRc hwc⟩

#print axioms ZeroCapitalExit.below_threshold_stays_zero

/-- **NEGATIVE: exit is not insurance.** Hand-to-mouth
consumption is the wage, moving one-for-one with it however
positive the grant recipient's share; below the threshold the
unconstrained optimum would borrow, by the signed gap. Stage
1180 transported. -/
theorem exit_not_insurance {β w H : ℝ} {cw cc : ℕ → ℝ} {s t : ℕ}
    (hbelow : β * w < (1 - β) * H)
    (hhtm : ∀ u, cc u = cw u) (hmove : cw s ≠ cw t) :
    w - (1 - β) * (w + H) < 0
      ∧ (1 - β) * (w + H) - w = (1 - β) * H - β * w
      ∧ 0 < (1 - β) * H - β * w
      ∧ cc s ≠ cc t :=
  WorkerSavingPartialDepreciation.ownership_not_insurance
    hbelow hhtm hmove

#print axioms ZeroCapitalExit.exit_not_insurance

omit [DecidableEq I] in
/-- **The grant dilutes incumbents, exactly.** Issuance below
full pro rata moves each holder's share by the signed amount
`(1 - lam) * γi * (1 / card I - s j) / (1 + γi)`: above-equal
holders lose share, below-equal gain, and the issue price is
diluted by exactly the grant value. Exit is a transfer. -/
theorem grant_dilutes_incumbents (γi lam : ℝ) (hγi : 0 < γi)
    (hl1 : lam < 1) (s : I → ℝ) (j : I) {V0 : ℝ} (hV : 0 < V0) :
    VotedOwnership.issue γi lam s j - s j
        = (1 - lam) * γi * (1 / (Fintype.card I : ℝ) - s j) / (1 + γi)
      ∧ (1 / (Fintype.card I : ℝ) < s j
          → VotedOwnership.issue γi lam s j < s j)
      ∧ NoArbitrageIssue.pstar V0 γi lam < V0
      ∧ V0 - NoArbitrageIssue.pstar V0 γi lam
          = (1 - lam) * γi * NoArbitrageIssue.pstar V0 γi lam := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have h1γ : (0 : ℝ) < 1 + γi := by linarith
  have hident : VotedOwnership.issue γi lam s j - s j
      = (1 - lam) * γi * (1 / (Fintype.card I : ℝ) - s j)
        / (1 + γi) := by
    unfold VotedOwnership.issue
    field_simp
    ring
  refine ⟨hident, fun hj => ?_,
    ComputeOwnershipDistribution.grant_dilutes hV hγi hl1⟩
  have hneg : (1 - lam) * γi * (1 / (Fintype.card I : ℝ) - s j)
      / (1 + γi) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by linarith) hγi)
        (by linarith)) h1γ
  linarith

#print axioms ZeroCapitalExit.grant_dilutes_incumbents

/-- **Non-vacuity witness.** `Fin 2`, worker from `![0, 1]`,
weights `![1/2, 5/6]`: grant regime `γi = 1/4`, `lam = 0` gives
worker successor share exactly `1/10` and holdings `1` at
capital `10`; no-grant regime `lam = 1` keeps the worker at
zero at every date. -/
theorem zero_exit_witness :
    ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6] ![0, 1] 0
        = 1 / 10
      ∧ holdings (ConstrainedShares.stepK (1 / 4) 0
          ![1 / 2, 5 / 6] ![0, 1]) 10 0 = 1
      ∧ (∀ t, ConstrainedShares.pathK (1 / 4) 1
          (fun _ => ![1 / 2, 5 / 6]) ![0, 1] t 0 = 0)
      ∧ VotedOwnership.Simplex ![0, 1] := by
  have hstep : ConstrainedShares.stepK (1 / 4) 0
      ![1 / 2, 5 / 6] ![0, 1] 0 = 1 / 10 := by
    have hsave : ConstrainedShares.saveStep ![1 / 2, 5 / 6]
        ![0, 1] 0 = 0 := by
      unfold ConstrainedShares.saveStep
      norm_num [Fin.sum_univ_two]
    unfold ConstrainedShares.stepK VotedOwnership.issue
    rw [hsave]
    norm_num [Fintype.card_fin]
  refine ⟨hstep, by unfold holdings; rw [hstep]; norm_num,
    fun t => (zero_absorbing_no_grant.{0, 0} (1 / 4) (by norm_num)
      ![1 / 2, 5 / 6] ![0, 1] 0 (by norm_num)).1 t, ?_⟩
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

#print axioms ZeroCapitalExit.zero_exit_witness

end ZeroCapitalExit

end
