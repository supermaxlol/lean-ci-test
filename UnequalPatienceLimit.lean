/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import UnequalPatienceComputeGE
import GrantSaving
import PatienceConverge
import GrantKeepsEveryone
import NoGrantConcentration
import UnequalPatienceComputeVoting

/-!
# Unequal patience limit (Stage 1259)

Milestone 2, who owns what, on the joined share map of Stage
1257: saving weights are patience `par.βi` in the log case and
`(par.βi i) ^ (1 / par.σ)` in the CRRA case, issuance is the
Stage 1253 capped voted rule `lamUsed`, and the successor is
Stage 909 `stepK` at those arguments. This stage names the limit
set by patience ranking and issuance rule. It proves no new
dynamics where the base already has the result: the unique-maximum
concentration is Stage 1181, the grant interior limit is Stages
885/992, the cross-multiplied ratio identity is Stage 903 (the
design note that the base keeps it in proof only is corrected
here: Stage 903 exports it, and this stage exports the division
form on the joined path), and the retaken-vote dichotomy at
share weights is Stage 1228. The tie modules 919/940/941/993 were
checked: they cover weights equal on a set and zero elsewhere, or
a stationary tie split, not a general tied maximum with arbitrary
sub-maximal weights, so the tied-maximum limit below is the new
regime, proved from an explicit formula for the no-grant path.
The CRRA ratio transport and the dichotomy at capped weights are
also new in joined form.

**Results.**

* `patientSetOf`: maximal-patience types, identified with Stage
  1228 `patientSet`.
* `ratio_step_joined`: share ratio to any positive holder shrinks
  by the weight ratio each date, division form of Stage 903.
* `sharePath_one_explicit`: no-grant path in closed form,
  `w i ^ t * x0 i / ∑ k, w k ^ t * x0 k`.
* `limit_no_grant_unique_max`: full pro rata, unique maximiser:
  monotone concentration to one, others to zero (Stage 1181 at
  joined weights), ratio identity attached.
* `limit_no_grant_tied_max`: full pro rata, tied argmax set `P`
  with positive initial mass: limit `x0 i / ∑ j ∈ P, x0 j` on
  `P`, zero off `P`. The initial split inside `P` is remembered
  exactly.
* `limit_grant_interior`: constant issuance rate and constant
  rule `lam < 1`: unique interior stationary split, global
  convergence from every simplex start, patience order, explicit
  floor (Stages 885/992 at joined weights). Date-varying
  issuance rate or rule is **not** proved here and is named open
  below; the joined economy does not give constancy for free.
* `no_floor_no_interior` (NEGATIVE): full pro rata with unequal
  patience admits no interior stationary division; above-average
  patience strictly gains. An interior limit needs a grant floor,
  a levy, or a floor instrument (Stages 1261, 1285).
* `crra_limit`: CRRA weights preserve the patience ranking, the
  concentration and ratio hold with ratio base
  `(par.βi j / par.βi i) ^ (1 / par.σ)`, and curvature one
  recovers the log weights.
* `endogenous_rule_dichotomy`: on the joined path itself, at
  capped vote weights: eventually full pro rata gives
  concentration; eventually bounded away from full pro rata with
  positive issuance gives an explicit floor and nobody vanishes.
  This is proved directly at capped weights, so no cap
  non-binding hypothesis is needed; Stage 1228 is the
  share-weighted form of the same dichotomy.
* `limit_not_identified_from_aggregates` (NEGATIVE): two initial
  splits with the same patient mass and the same aggregate
  patience have different limits. Aggregates do not identify who
  ends up owning what; compare Stage 1131 `distribution_free`
  and the Stage 1245 identification fibres.
* `unequal_patience_witness`: non-vacuity. Unique maximum at
  patience `(1/2, 5/6)` with ratio `3/5` evaluated; tied maximum
  at `(5/6, 5/6, 1/2)` from `(1/2, 1/4, 1/4)` with limit
  `(2/3, 1/3, 0)`; grant regime at issuance `1/4`, rule `1/2`,
  floor `1/20`, patience order in the limit. Every hypothesis
  of the three limit theorems holds at these instances.

**Built on.** Stage 882 `VotedOwnership` (`issue`,
`equal_part_floor`, `Simplex`), Stage 885 `GrantSaving`
(`jointPath`, `stationary_exists`), Stage 903
`NoGrantConcentration` (`ratio_identity`), Stage 904
`GrantKeepsEveryone` (`floor_pos`, `not_vanish`), Stage 909
`ConstrainedShares` (`saveStep`, `stepK`,
`unconstrained_is_special`), Stage 992 `PatienceConverge`
(`joint_converges`, `patience_order`), Stage 1181
`UnequalPatienceComputeGE` (`sharePath`, `share_dynamics`,
`patient_concentration`, `stationary_distribution`,
`no_interior_stationary_unequal`, `aggPatience`), Stage 1228
`UnequalPatienceComputeVoting` (`patientSet`,
`concentration_under_retaken_vote`), Stage 1253
`GovernanceFeedbackAndAmendment` (`lamUsed`), Stage 1257
`OwnershipShareMap` (`weightsOf`, `weightsCRRA`,
`shareSuccessor`, `lamUsed_mem_Icc`, witness parameters).

**Status: PARTIAL.** Assembly plus the tied-maximum, CRRA-ratio
and capped-weight dichotomy regimes. Supplied throughout:
constitution and vote cap, agenda and payoff channels behind
`lamUsed` (Stage 1253), identity assignment behind the cap
(Stage 1231), the issuance rate path, and the
`par.κ = par.βi` identification where `StepWith` is meant
(Stage 1257). The grant theorem is constant-regime only.
Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Convergence under date-varying issuance rate or
rule in the grant regime (named open); that the vote ever
reaches either dichotomy regime (Stage 1228 gives regions, not a
global direction); levy or floor design (Stages 1261, 1285);
concentration bounds (Stage 1262); governance inside the loop
(Milestone 3); any number about a real economy.
-/

noncomputable section

namespace UnequalPatienceLimit

open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

variable {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]

/-- Maximal-weight types at weights `w`: the argmax set. -/
def patientSetOfW (w : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => ∀ j, w j ≤ w i)

#print axioms UnequalPatienceLimit.patientSetOfW

/-- Maximal-patience types of the joined economy. -/
def patientSetOf (par : ComputeEquilibriumParams I κ J) :
    Finset I :=
  patientSetOfW par.βi

#print axioms UnequalPatienceLimit.patientSetOf

omit [DecidableEq I] [Nonempty I] in
/-- Membership in the patient set is maximality. -/
theorem mem_patientSetOfW (w : I → ℝ) (i : I) :
    i ∈ patientSetOfW w ↔ ∀ j, w j ≤ w i := by
  simp [patientSetOfW]

#print axioms UnequalPatienceLimit.mem_patientSetOfW

omit [DecidableEq I] in
/-- The patient set is nonempty: some type is maximally patient. -/
theorem patientSetOfW_nonempty (w : I → ℝ) :
    (patientSetOfW w).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w
    Finset.univ_nonempty
  exact ⟨i, by simp [patientSetOfW, hi]⟩

#print axioms UnequalPatienceLimit.patientSetOfW_nonempty

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- The patient set is Stage 1228's `patientSet` at patience
`par.βi`, definitionally the same filter. -/
theorem patientSetOf_eq_patientSet
    (par : ComputeEquilibriumParams I κ J) (γi lo : ℝ)
    (x0 : I → ℝ) :
    patientSetOf par =
      UnequalPatienceComputeVoting.patientSet
        ⟨γi, lo, par.βi, x0⟩ := by
  ext i
  simp [patientSetOf, patientSetOfW,
    UnequalPatienceComputeVoting.patientSet]

#print axioms UnequalPatienceLimit.patientSetOf_eq_patientSet

omit [DecidableEq I] [Nonempty I] in
/-- The Stage 1181 share path is the Stage 885 joint path:
Stage 909 `unconstrained_is_special` at constant weights. -/
theorem sharePath_eq_jointPath (γ lam : ℝ) (w x0 : I → ℝ)
    (t : ℕ) :
    UnequalPatienceComputeGE.sharePath γ lam w x0 t =
      GrantSaving.jointPath γ lam w x0 t :=
  ConstrainedShares.unconstrained_is_special γ lam w x0 t

#print axioms UnequalPatienceLimit.sharePath_eq_jointPath

omit [DecidableEq I] in
/-- **Ratio identity on the joined path, division form.** Under
full pro rata the share ratio to a positive holder shrinks by
the weight ratio every date. Division form of Stage 903
`ratio_identity`, exported here for Stage 1262. -/
theorem ratio_step_joined (γ : ℝ) (hγ : 0 ≤ γ) (w x0 : I → ℝ)
    (hw : ∀ k, 0 < w k) (hx0 : VotedOwnership.Simplex x0)
    (i j : I) (hi : 0 < x0 i) (t : ℕ) :
    UnequalPatienceComputeGE.sharePath γ 1 w x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1 w x0 t i =
      (w j / w i) ^ t * (x0 j / x0 i) := by
  have hpos : 0 < UnequalPatienceComputeGE.sharePath γ 1 w x0 t i :=
    (UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := 1)
      (β := w) (x0 := x0) hγ zero_le_one le_rfl hw hx0).2.1 i hi t
  have h := NoGrantConcentration.ratio_identity γ hγ w x0 i j t
  simp only [← sharePath_eq_jointPath] at h
  rw [div_pow, div_mul_div_comm,
    div_eq_div_iff hpos.ne'
      (mul_ne_zero (pow_ne_zero t (hw i).ne') hi.ne')]
  linear_combination h

#print axioms UnequalPatienceLimit.ratio_step_joined

omit [DecidableEq I] in
/-- **Explicit no-grant path.** Full pro rata shares are
initial shares reweighted by weight powers, renormalised. -/
theorem sharePath_one_explicit (γ : ℝ) (hγ : 0 ≤ γ)
    (w x0 : I → ℝ) (hw : ∀ k, 0 < w k)
    (hx0 : VotedOwnership.Simplex x0) (t : ℕ) (i : I) :
    UnequalPatienceComputeGE.sharePath γ 1 w x0 t i =
      w i ^ t * x0 i / ∑ k, w k ^ t * x0 k := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < x0 i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, x0 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hx0.1 i)
    rw [hx0.2] at hsum
    norm_num at hsum
  have hD : ∀ t : ℕ, 0 < ∑ k, w k ^ t * x0 k := by
    intro t
    refine lt_of_lt_of_le
      (mul_pos (pow_pos (hw i0) t) hi0) ?_
    exact Finset.single_le_sum
      (fun k _ => mul_nonneg (pow_nonneg (hw k).le t) (hx0.1 k))
      (Finset.mem_univ i0)
  obtain ⟨-, -, hstep⟩ :=
    UnequalPatienceComputeGE.share_dynamics (γ := γ) (lam := 1)
      (β := w) (x0 := x0) hγ zero_le_one le_rfl hw hx0
  induction t generalizing i with
  | zero => simp [UnequalPatienceComputeGE.sharePath,
      ConstrainedShares.pathK, hx0.2]
  | succ t ih =>
    have hsucc : ∀ j,
        UnequalPatienceComputeGE.sharePath γ 1 w x0 (t + 1) j =
          w j * UnequalPatienceComputeGE.sharePath γ 1 w x0 t j /
            ∑ k, w k *
              UnequalPatienceComputeGE.sharePath γ 1 w x0 t k := by
      intro j
      rw [hstep t j, VotedOwnership.issue_one γ _ hγ]
      rfl
    rw [hsucc i, ih i]
    have hden : ∑ k, w k *
          UnequalPatienceComputeGE.sharePath γ 1 w x0 t k =
        (∑ k, w k ^ (t + 1) * x0 k) /
          (∑ k, w k ^ t * x0 k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih k, pow_succ]
      field_simp
    have hS : (∑ k, w k ^ t * x0 k) ≠ 0 := (hD t).ne'
    have hS1 : (∑ k, w k ^ (t + 1) * x0 k) ≠ 0 :=
      (hD (t + 1)).ne'
    rw [hden, pow_succ (w i) t]
    field_simp

#print axioms UnequalPatienceLimit.sharePath_one_explicit

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Unique maximum, full pro rata: concentration.** Stage 1181
`patient_concentration` at the joined log weights, with the
ratio identity attached. -/
theorem limit_no_grant_unique_max
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t j) atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsOf par) x0 t i) atTop (𝓝 1) ∧
    ∀ j t, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i =
      (par.βi j / par.βi i) ^ t * (x0 j / x0 i) := by
  have hc := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := OwnershipShareMap.weightsOf par) (x0 := x0)
    (i := i) hγ (fun j => hβ j) hx0 hi0 (fun j hj => hmax j hj)
  refine ⟨hc.1, hc.2.1, hc.2.2, fun j t => ?_⟩
  exact ratio_step_joined γ hγ (OwnershipShareMap.weightsOf par)
    x0 (fun k => hβ k) hx0 i j hi0 t

#print axioms UnequalPatienceLimit.limit_no_grant_unique_max

/-- **Tied maximum, full pro rata: the limit remembers the
initial split inside the patient set.** General tied maximum
with arbitrary sub-maximal weights; the tie modules 919/940/
941/993 cover equal-on-a-set weights, not this form. -/
theorem limit_no_grant_tied_max (γ : ℝ) (hγ : 0 ≤ γ)
    (w x0 : I → ℝ) (hw : ∀ k, 0 < w k)
    (hx0 : VotedOwnership.Simplex x0)
    (hP : 0 < ∑ j ∈ patientSetOfW w, x0 j) (i : I) :
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1 w x0 t i) atTop
      (𝓝 (if i ∈ patientSetOfW w then
        x0 i / ∑ j ∈ patientSetOfW w, x0 j else 0)) := by
  obtain ⟨i0, hi0P⟩ := patientSetOfW_nonempty w
  have hmax : ∀ j, w j ≤ w i0 := (mem_patientSetOfW w i0).mp hi0P
  set b := w i0 with hb
  have hbpos : 0 < b := hw i0
  have hterm : ∀ k : I, Tendsto
      (fun t : ℕ => (w k / b) ^ t * x0 k) atTop
      (𝓝 (if k ∈ patientSetOfW w then x0 k else 0)) := by
    intro k
    by_cases hk : k ∈ patientSetOfW w
    · have hkw : w k = b :=
        le_antisymm (hmax k)
          ((mem_patientSetOfW w k).mp hk i0)
      simp only [hk, ↓reduceIte]
      rw [hkw, div_self hbpos.ne']
      simp
    · have hlt : w k < b := by
        refine lt_of_le_of_ne (hmax k) fun h => hk ?_
        rw [mem_patientSetOfW]
        intro j
        rw [h]
        exact hmax j
      simp only [hk, ↓reduceIte]
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hw k).le hbpos.le)
        ((div_lt_one hbpos).mpr hlt)).mul_const (x0 k)
      simpa using h
  have hden : Tendsto
      (fun t : ℕ => ∑ k, (w k / b) ^ t * x0 k) atTop
      (𝓝 (∑ j ∈ patientSetOfW w, x0 j)) := by
    have hsum := tendsto_finsetSum Finset.univ
      (fun k _ => hterm k)
    have heq : ∑ k, (if k ∈ patientSetOfW w then x0 k else 0) =
        ∑ j ∈ patientSetOfW w, x0 j := by
      rw [← Finset.sum_subset (Finset.subset_univ _)
        (fun k _ hk => ite_eq_right hk)]
      exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
    rwa [heq] at hsum
  have hform : ∀ t : ℕ,
      UnequalPatienceComputeGE.sharePath γ 1 w x0 t i =
        ((w i / b) ^ t * x0 i) /
          (∑ k, (w k / b) ^ t * x0 k) := by
    intro t
    rw [sharePath_one_explicit γ hγ w x0 hw hx0 t i]
    have hden' : ∑ k, (w k / b) ^ t * x0 k =
        (∑ k, w k ^ t * x0 k) / b ^ t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow]
      ring
    have hnum' : (w i / b) ^ t * x0 i =
        (w i ^ t * x0 i) / b ^ t := by
      rw [div_pow]
      ring
    rw [hden', hnum',
      div_div_div_cancel_right₀ (pow_ne_zero t hbpos.ne')]
  simp only [hform]
  by_cases hi : i ∈ patientSetOfW w
  · simp only [hi, ↓reduceIte]
    have h := (hterm i).div hden hP.ne'
    simp only [hi, ↓reduceIte] at h
    exact h
  · simp only [hi, ↓reduceIte]
    have h := (hterm i).div hden hP.ne'
    simp only [hi, ↓reduceIte, zero_div] at h
    exact h

#print axioms UnequalPatienceLimit.limit_no_grant_tied_max

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Grant regime, constant form: unique interior limit.**
Constant issuance rate and constant rule below full pro rata:
unique stationary split, global convergence, patience order,
explicit floor. Stages 885/992 at joined weights; date-varying
regimes are named open, not assumed. -/
theorem limit_grant_interior
    (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ j, 0 < par.βi j) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam
        (OwnershipShareMap.weightsOf par) ss = ss ∧
      (∀ x0 : I → ℝ, VotedOwnership.Simplex x0 → ∀ i,
        Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath γ lam
            (OwnershipShareMap.weightsOf par) x0 t i)
          atTop (𝓝 (ss i))) ∧
      (∀ ss' : I → ℝ, VotedOwnership.Simplex ss' →
        ConstrainedShares.stepK γ lam
          (OwnershipShareMap.weightsOf par) ss' = ss' →
        ss' = ss) ∧
      (∀ i j, par.βi i < par.βi j → ss i < ss j) ∧
      ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ ss i ∧
        0 < ss i := by
  obtain ⟨ss, ⟨hss, hfix, hconv⟩, huniq⟩ :=
    PatienceConverge.joint_converges γ lam
      (OwnershipShareMap.weightsOf par) hγ hl0 hl1
      (fun j => hβ j)
  have huniq' : ∀ ss' : I → ℝ, VotedOwnership.Simplex ss' →
      ConstrainedShares.stepK γ lam
        (OwnershipShareMap.weightsOf par) ss' = ss' →
      ss' = ss := by
    intro ss' hss' hfix'
    funext i
    have hconst : ∀ t, GrantSaving.jointPath γ lam
        (OwnershipShareMap.weightsOf par) ss' t = ss' := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        show GrantSaving.jointStep γ lam
            (OwnershipShareMap.weightsOf par)
            (GrantSaving.jointPath γ lam
              (OwnershipShareMap.weightsOf par) ss' t) = ss'
        rw [ih]
        exact hfix'
    have hlim := hconv ss' hss' i
    simp only [hconst] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  refine ⟨ss, hss, hfix, fun x0 hx0 i => ?_, huniq',
    fun i j hij => PatienceConverge.patience_order γ lam
      (OwnershipShareMap.weightsOf par) ss hγ hl0 hl1
      (fun k => hβ k) hss hfix i j hij,
    fun i => ?_⟩
  · have heq : (fun t =>
        UnequalPatienceComputeGE.sharePath γ lam
          (OwnershipShareMap.weightsOf par) x0 t i) =
        (fun t => GrantSaving.jointPath γ lam
          (OwnershipShareMap.weightsOf par) x0 t i) :=
      funext fun t => congrFun (sharePath_eq_jointPath γ lam _ x0 t) i
    rw [heq]
    exact hconv x0 hx0 i
  · exact (UnequalPatienceComputeGE.stationary_distribution
      (γ := γ) (lam := lam)
      (β := OwnershipShareMap.weightsOf par) (x := ss)
      hγ.le hl0 hl1.le (fun j => hβ j) hss).2.2 hfix hγ hl1 i

#print axioms UnequalPatienceLimit.limit_grant_interior

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: no floor, no interior.** Full pro rata with
unequal patience admits no interior stationary division, and
above-average patience strictly gains share. Stage 1181. -/
theorem no_floor_no_interior
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) :
    ((∃ i j, par.βi i ≠ par.βi j) →
      ¬ ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
        (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK γ 1
          (OwnershipShareMap.weightsOf par) x = x) ∧
    ∀ x : I → ℝ, VotedOwnership.Simplex x → (∀ i, 0 < x i) →
      ∀ i, UnequalPatienceComputeGE.aggPatience
            (OwnershipShareMap.weightsOf par) x < par.βi i →
        x i < ConstrainedShares.stepK γ 1
          (OwnershipShareMap.weightsOf par) x i := by
  constructor
  · rintro ⟨i, j, hij⟩ ⟨x, hx, hxpos, hfix⟩
    exact (UnequalPatienceComputeGE.no_interior_stationary_unequal
      (γ := γ) (β := OwnershipShareMap.weightsOf par) (x := x)
      hγ (fun k => hβ k) hx hxpos).1 i j hij hfix
  · intro x hx hxpos i hi
    exact (UnequalPatienceComputeGE.no_interior_stationary_unequal
      (γ := γ) (β := OwnershipShareMap.weightsOf par) (x := x)
      hγ (fun k => hβ k) hx hxpos).2 i hi

#print axioms UnequalPatienceLimit.no_floor_no_interior

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **CRRA weights: ranking preserved, ratio powered.**
Concentration at `weightsCRRA` with ratio base
`(par.βi j / par.βi i) ^ (1 / par.σ)`; curvature one recovers
the log weights. -/
theorem crra_limit (par : ComputeEquilibriumParams I κ J)
    (γ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 < par.σ)
    (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    (∀ j, j ≠ i →
      OwnershipShareMap.weightsCRRA par j <
        OwnershipShareMap.weightsCRRA par i) ∧
    Monotone (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t i) ∧
    (∀ j, j ≠ i → Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t j)
      atTop (𝓝 0)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath γ 1
        (OwnershipShareMap.weightsCRRA par) x0 t i)
      atTop (𝓝 1) ∧
    (∀ j t, UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsCRRA par) x0 t j /
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsCRRA par) x0 t i =
      ((par.βi j / par.βi i) ^ (1 / par.σ)) ^ t *
        (x0 j / x0 i)) ∧
    (par.σ = 1 → OwnershipShareMap.weightsCRRA par =
      OwnershipShareMap.weightsOf par) := by
  have hw : ∀ k, 0 < OwnershipShareMap.weightsCRRA par k :=
    fun k => Real.rpow_pos_of_pos (hβ k) _
  have hrank : ∀ j, j ≠ i →
      OwnershipShareMap.weightsCRRA par j <
        OwnershipShareMap.weightsCRRA par i :=
    fun j hj => Real.rpow_lt_rpow (hβ j).le (hmax j hj)
      (one_div_pos.mpr hσ)
  have hc := UnequalPatienceComputeGE.patient_concentration
    (γ := γ) (β := OwnershipShareMap.weightsCRRA par) (x0 := x0)
    (i := i) hγ hw hx0 hi0 hrank
  refine ⟨hrank, hc.1, hc.2.1, hc.2.2, fun j t => ?_,
    fun hσ1 => ?_⟩
  · have hr := ratio_step_joined γ hγ
      (OwnershipShareMap.weightsCRRA par) x0 hw hx0 i j hi0 t
    have hbase : OwnershipShareMap.weightsCRRA par j /
          OwnershipShareMap.weightsCRRA par i =
        (par.βi j / par.βi i) ^ (1 / par.σ) := by
      unfold OwnershipShareMap.weightsCRRA
      rw [Real.div_rpow (hβ j).le (hβ i).le]
    rwa [hbase] at hr
  · funext k
    unfold OwnershipShareMap.weightsCRRA
      OwnershipShareMap.weightsOf
    rw [hσ1, div_one, Real.rpow_one]

#print axioms UnequalPatienceLimit.crra_limit

/-- The joined share path: iterate the Stage 1257 successor at
constant issuance rate, constitution fixed. No new dynamics:
each step is `shareSuccessor`. -/
def joinedPath (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ : ℝ) (x0 : I → ℝ) : ℕ → I → ℝ
  | 0 => x0
  | t + 1 => OwnershipShareMap.shareSuccessor par c γ
      (joinedPath par c γ x0 t)

#print axioms UnequalPatienceLimit.joinedPath

omit [Fintype κ] [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- The joined path stays on the simplex and positive shares
stay positive, at any constitution with low rule in `[0, 1]`. -/
theorem joinedPath_simplex_pos
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ : ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, VotedOwnership.Simplex (joinedPath par c γ x0 t)) ∧
    ∀ i, 0 < x0 i → ∀ t, 0 < joinedPath par c γ x0 t i := by
  have key : ∀ t, VotedOwnership.Simplex (joinedPath par c γ x0 t) ∧
      ∀ i, 0 < x0 i → 0 < joinedPath par c γ x0 t i := by
    intro t
    induction t with
    | zero => exact ⟨hx0, fun i hi => hi⟩
    | succ t ih =>
      obtain ⟨hsimplex, hpos⟩ := ih
      have hlam := OwnershipShareMap.lamUsed_mem_Icc c
        (joinedPath par c γ x0 t) hlo0 hlo1
      constructor
      · show VotedOwnership.Simplex
          (OwnershipShareMap.shareSuccessor par c γ
            (joinedPath par c γ x0 t))
        unfold OwnershipShareMap.shareSuccessor
        exact ManySaverInvariant.step_simplex γ _ _
          (joinedPath par c γ x0 t) hγ hlam.1 hlam.2
          (fun j => hβ j) hsimplex
      · intro i hi
        show 0 < OwnershipShareMap.shareSuccessor par c γ
          (joinedPath par c γ x0 t) i
        unfold OwnershipShareMap.shareSuccessor
          ConstrainedShares.stepK VotedOwnership.issue
          ConstrainedShares.saveStep
          OwnershipShareMap.weightsOf
        have hden : 0 < ∑ j, par.βi j *
            joinedPath par c γ x0 t j := by
          refine lt_of_lt_of_le
            (mul_pos (hβ i) (hpos i hi)) ?_
          exact Finset.single_le_sum
            (fun j _ => mul_nonneg (hβ j).le (hsimplex.1 j))
            (Finset.mem_univ i)
        have hspos : 0 < par.βi i *
              joinedPath par c γ x0 t i /
            ∑ j, par.βi j * joinedPath par c γ x0 t j :=
          div_pos (mul_pos (hβ i) (hpos i hi)) hden
        refine div_pos ?_ (by linarith)
        refine add_pos_of_pos_of_nonneg ?_ ?_
        · exact mul_pos (by
            have := mul_nonneg hlam.1 hγ
            linarith) hspos
        · exact div_nonneg
            (mul_nonneg (by linarith [hlam.2]) hγ)
            (Nat.cast_nonneg _)
  exact ⟨fun t => (key t).1, fun i hi t => (key t).2 i hi⟩

#print axioms UnequalPatienceLimit.joinedPath_simplex_pos

omit [Fintype κ] [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- **Endogenous rule dichotomy at capped weights.** On the
joined path: eventually full pro rata concentrates ownership on
the unique most patient type; eventually bounded away from full
pro rata, with positive issuance, floors every share and nobody
vanishes. Proved directly at capped weights; Stage 1228 is the
share-weighted form. Which regime the vote reaches is not
claimed. -/
theorem endogenous_rule_dichotomy
    (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γ : ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    ((∃ T, ∀ t, T ≤ t →
        GovernanceFeedbackAndAmendment.lamUsed c
          (joinedPath par c γ x0 t) = 1) →
      Tendsto (fun t => joinedPath par c γ x0 t i)
        atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => joinedPath par c γ x0 t j)
        atTop (𝓝 0)) ∧
    (∀ lamBar T, lamBar < 1 →
      (∀ t, T ≤ t →
        GovernanceFeedbackAndAmendment.lamUsed c
          (joinedPath par c γ x0 t) ≤ lamBar) →
      0 < γ →
      (∀ t, T ≤ t → ∀ j,
        (1 - lamBar) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
          joinedPath par c γ x0 (t + 1) j) ∧
      ∀ j, ¬ Tendsto (fun t => joinedPath par c γ x0 t j)
        atTop (𝓝 0)) := by
  obtain ⟨hsimplex, hpos⟩ := joinedPath_simplex_pos par c γ hγ
    hlo0 hlo1 hβ x0 hx0
  constructor
  · rintro ⟨T, hT⟩
    have hshift : ∀ n, joinedPath par c γ x0 (T + n) =
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par)
          (joinedPath par c γ x0 T) n := by
      intro n
      induction n with
      | zero => simp [UnequalPatienceComputeGE.sharePath,
          ConstrainedShares.pathK]
      | succ n ih =>
        have hlam : GovernanceFeedbackAndAmendment.lamUsed c
            (joinedPath par c γ x0 (T + n)) = 1 :=
          hT (T + n) (Nat.le_add_right T n)
        show OwnershipShareMap.shareSuccessor par c γ
            (joinedPath par c γ x0 (T + n)) = _
        unfold OwnershipShareMap.shareSuccessor
        rw [hlam, ih]
        rfl
    have hc := UnequalPatienceComputeGE.patient_concentration
      (γ := γ) (β := OwnershipShareMap.weightsOf par)
      (x0 := joinedPath par c γ x0 T) (i := i) hγ
      (fun j => hβ j) (hsimplex T) (hpos i hi0 T)
      (fun j hj => hmax j hj)
    constructor
    · have h := hc.2.2
      have heq : (fun n => joinedPath par c γ x0 (n + T) i) =
          (fun n => UnequalPatienceComputeGE.sharePath γ 1
            (OwnershipShareMap.weightsOf par)
            (joinedPath par c γ x0 T) n i) :=
        funext fun n => by
          rw [add_comm n T, hshift n]
      exact (tendsto_add_atTop_iff_nat T).mp (heq ▸ h)
    · intro j hj
      have h := hc.2.1 j hj
      have heq : (fun n => joinedPath par c γ x0 (n + T) j) =
          (fun n => UnequalPatienceComputeGE.sharePath γ 1
            (OwnershipShareMap.weightsOf par)
            (joinedPath par c γ x0 T) n j) :=
        funext fun n => by
          rw [add_comm n T, hshift n]
      exact (tendsto_add_atTop_iff_nat T).mp (heq ▸ h)
  · intro lamBar T hlamBar hT hγpos
    have hfloor : ∀ t, T ≤ t → ∀ j,
        (1 - lamBar) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤
          joinedPath par c γ x0 (t + 1) j := by
      intro t ht j
      have hlam := OwnershipShareMap.lamUsed_mem_Icc c
        (joinedPath par c γ x0 t) hlo0 hlo1
      have hstep : joinedPath par c γ x0 (t + 1) j =
          VotedOwnership.issue γ
            (GovernanceFeedbackAndAmendment.lamUsed c
              (joinedPath par c γ x0 t))
            (ConstrainedShares.saveStep
              (OwnershipShareMap.weightsOf par)
              (joinedPath par c γ x0 t)) j := rfl
      rw [hstep]
      refine le_trans ?_
        (VotedOwnership.equal_part_floor γ _
          (ConstrainedShares.saveStep
            (OwnershipShareMap.weightsOf par)
            (joinedPath par c γ x0 t)) hγ hlam.1
          (ConstrainedShares.saveStep_nonneg _ _
            (fun k => (hβ k).le) (hsimplex t).1) j)
      gcongr
      exact hT t ht
    refine ⟨hfloor, fun j hj => ?_⟩
    have hposfloor : 0 < (1 - lamBar) * γ /
        (Fintype.card I : ℝ) / (1 + γ) :=
      GrantKeepsEveryone.floor_pos γ lamBar hγpos hlamBar
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hj.eventually (gt_mem_nhds hposfloor))
    have h1 := hN (max N (T + 1)) (le_max_left N (T + 1))
    have h2 := hfloor (max N (T + 1) - 1)
      (by omega) j
    rw [show max N (T + 1) - 1 + 1 = max N (T + 1) by omega]
      at h2
    linarith

#print axioms UnequalPatienceLimit.endogenous_rule_dichotomy

/-- **NEGATIVE: the limit is not identified from aggregates.**
Two initial splits with the same patient mass and the same
aggregate patience converge to different limits at type `0`:
`2/3` against `1/3`. Who ends up owning what is history, not an
aggregate. -/
theorem limit_not_identified_from_aggregates :
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 0)
      atTop (𝓝 (2 / 3)) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) t 0)
      atTop (𝓝 (1 / 3)) ∧
    (∑ j ∈ patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ),
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j) =
      ∑ j ∈ patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ),
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) j ∧
    UnequalPatienceComputeGE.aggPatience
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) =
      UnequalPatienceComputeGE.aggPatience
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∧
    (2 / 3 : ℝ) ≠ 1 / 3 := by
  have hP : patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ) =
      {0, 1} := by
    ext i
    fin_cases i <;>
      simp [patientSetOfW] <;> norm_num <;> first | (intro j; fin_cases j <;> norm_num) | exact ⟨0, by norm_num⟩
  have hw : ∀ k, 0 < (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ) k :=
    fun k => by fin_cases k <;> norm_num
  have hsimplex₁ : VotedOwnership.Simplex
      (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩
  have hsimplex₂ : VotedOwnership.Simplex
      (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩
  have hlim₁ := limit_no_grant_tied_max (1 / 4) (by norm_num)
    (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
    (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) hw hsimplex₁
    (by rw [hP]; norm_num [Finset.sum_insert, Finset.sum_singleton])
    0
  have hlim₂ := limit_no_grant_tied_max (1 / 4) (by norm_num)
    (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
    (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) hw hsimplex₂
    (by rw [hP]; norm_num [Finset.sum_insert, Finset.sum_singleton])
    0
  rw [hP] at hlim₁ hlim₂
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hlim₁ hlim₂
  refine ⟨hlim₁, hlim₂, ?_, ?_, by norm_num⟩
  · rw [hP]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  · unfold UnequalPatienceComputeGE.aggPatience
    norm_num [Fin.sum_univ_three]

#print axioms UnequalPatienceLimit.limit_not_identified_from_aggregates

/-- **Non-vacuity witnesses.** Unique maximum, tied maximum and
grant regime, each with every hypothesis of its limit theorem
verified at explicit numbers and the limit values computed. -/
theorem unequal_patience_witness :
    (∀ j, 0 < (OwnershipShareMap.witnessParamsOf 1).βi j) ∧
    (∀ j, j ≠ 1 →
      (OwnershipShareMap.witnessParamsOf 1).βi j <
        (OwnershipShareMap.witnessParamsOf 1).βi 1) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) ∧
    (∀ t, UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 0 /
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1 =
      (3 / 5) ^ t) ∧
    Tendsto (fun t =>
      UnequalPatienceComputeGE.sharePath (1 / 4) 1
        (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 2)
      atTop (𝓝 0) ∧
    ∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK (1 / 4) (1 / 2)
        (OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1)) ss = ss ∧
      ss 0 < ss 1 ∧
      ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i := by
  have hβ : ∀ j, 0 <
      (OwnershipShareMap.witnessParamsOf 1).βi j :=
    fun j => by
      fin_cases j <;> norm_num [OwnershipShareMap.witnessParamsOf]
  have hmax : ∀ j, j ≠ 1 →
      (OwnershipShareMap.witnessParamsOf 1).βi j <
        (OwnershipShareMap.witnessParamsOf 1).βi 1 :=
    fun j hj => by
      fin_cases j
      · norm_num [OwnershipShareMap.witnessParamsOf]
      · exact absurd rfl hj
  have hsimplex : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hconc := limit_no_grant_unique_max
    (OwnershipShareMap.witnessParamsOf 1) (1 / 4) (by norm_num)
    hβ (![1 / 2, 1 / 2] : Fin 2 → ℝ) hsimplex 1 (by norm_num)
    hmax
  have htied := limit_no_grant_tied_max (1 / 4) (by norm_num)
    (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
    (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
    (fun k => by fin_cases k <;> norm_num)
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩
    (by
      have hP : patientSetOfW
          (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ) = {0, 1} := by
        ext i
        fin_cases i <;>
          simp [patientSetOfW] <;> norm_num <;> first | (intro j; fin_cases j <;> norm_num) | exact ⟨0, by norm_num⟩
      rw [hP]
      norm_num [Finset.sum_insert, Finset.sum_singleton]) 2
  have hP2 : (2 : Fin 3) ∉
      patientSetOfW (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ) := by
    simp only [patientSetOfW, Finset.mem_filter, Finset.mem_univ,
      true_and, not_forall]
    exact ⟨0, by norm_num [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]⟩
  rw [ite_eq_right hP2] at htied
  obtain ⟨ss, hss, hfix, -, -, horder, hfloor⟩ :=
    limit_grant_interior (OwnershipShareMap.witnessParamsOf 1)
      (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hβ
  refine ⟨hβ, hmax, hconc.2.2.1, fun t => ?_, htied,
    ss, hss, hfix, ?_, fun i => ?_⟩
  · have hr := hconc.2.2.2 0 t
    have hβ0 : (OwnershipShareMap.witnessParamsOf 1).βi 0 =
        1 / 2 := by
      norm_num [OwnershipShareMap.witnessParamsOf]
    have hβ1 : (OwnershipShareMap.witnessParamsOf 1).βi 1 =
        5 / 6 := by
      norm_num [OwnershipShareMap.witnessParamsOf]
    rw [hβ0, hβ1] at hr
    norm_num at hr
    exact hr
  · exact horder 0 1 (by
      norm_num [OwnershipShareMap.witnessParamsOf])
  · have h := hfloor i
    norm_num at h ⊢
    exact h

#print axioms UnequalPatienceLimit.unequal_patience_witness

end UnequalPatienceLimit

end
