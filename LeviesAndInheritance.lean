/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import ZeroCapitalExit
import Inheritance
import TaxRedistribution
import GovernanceComparison
import ControlInheritance
import ConstrainedShares
import UnequalPatienceComputeGE
import FixedPointTheorems.brouwer

/-!
# Levies and inheritance (Stage 1261)

Milestone 2, who owns what. Which levy or inheritance rules give
an interior limit on the joined share map, what levy revenue
funds, and below which threshold a levy does not stop
concentration. The levy algebra itself is old: Stage 1086
`Inheritance.levy` with `levy_closed`/`levy_converges`, Stage
1087 `TaxRedistribution.post`, Stage 1088
`GovernanceComparison.mix`, Stage 359 `ControlInheritance` are
all the affine step `x ↦ (1 - τ) x + τ · (equal share)`, proved
many times, never coupled to saving, issuance, a grant pool or a
budget inside the economy. This stage does not re-prove that
algebra. It composes the levy step after the Stage 1257 share
successor (Stage 909 `stepK` at derived weights `w`, issuance
`γi`, rule `lam`; the hardest case `lam = 1`, full pro rata, is
included throughout), couples levy revenue to the Stage 1260
zero-capital grant, and prices the threshold at which a levy is
too small to move concentration.

Order of operations, stated once: saving and issuance first
(`stepK`), levy after. The levy therefore taxes the shares the
economy has just produced and redistributes the take equally in
the same date; the grant it funds is the equal part itself, not
a separate instrument (the equivalence with an issuance grant is
`levy_vs_grant_equivalence` below, with the incidence difference
named).

**Results.**

* `levyStep_identifications`: the levy step is one step of
  Stage 1086 `Inheritance.levy`, is Stage 1087
  `TaxRedistribution.post` on simplex shares (mean share is
  `1 / card I`), and is Stage 1088 `GovernanceComparison.mix`
  at total `1`. Identification, not new algebra.
* `levy_interior_limit`: for constant `τ ∈ (0, 1]`, any
  patience ranking, any `lam ∈ [0, 1]` including `lam = 1`,
  the composed path stays on the simplex and every share is at
  least `τ / card I` from the first date on — interiority is
  unconditional. An interior stationary share vector exists
  (Brouwer on the simplex). Global convergence and uniqueness
  are proved under the explicit contraction threshold
  `(1 - τ) * L < 1` with
  `L = wmax / wmin + card I * wmax ^ 2 / wmin ^ 2` the
  sup-norm Lipschitz bound of the saving step proved here;
  below that threshold convergence is not claimed in this
  stage (the interior floor and stationary existence still
  hold). Any `τ > 0` gives an interior limit point; the
  NEGATIVE below is about the concentration level, not
  interiority, and the two must not be conflated.
* `levy_funds_grant`: budget identity inside the economy.
  Gross levy take on aggregate claims value `V` is `τ * V`,
  exactly the aggregate equal-part grant pool; a zero-share
  worker receives share `τ / card I`, value `τ / card I * V`,
  financed by the take with no external funds; net incidence
  is signed, `τ * (1 / card I - x i)`, above-equal holders
  pay, below-equal holders receive. Stage 1087
  `post_total`/`post_gap` and Stage 1260
  `grant_dilutes_incumbents` cited for the income form and the
  issuance-grant comparison.
* `small_levy_concentration` (NEGATIVE): a levy below an
  explicit threshold does not stop concentration. On `Fin 2`
  with weights `a < b`, any stationary top share is at least
  any given bound `B ∈ (1/2, 1)` whenever
  `τ ≤ (1 - B) * (b - a) / b`; majority persists in
  particular. At `τ = 0` the composed path is the Stage 1181
  share path and `patient_concentration` applies verbatim
  (Stage 1086 `no_levy_persists` cited). Interiority from
  `levy_interior_limit` and a top share above `B` hold
  simultaneously: the levy floors the bottom without capping
  the top.
* `inheritance_division_limit`: a dynasty share divided among
  `k` heirs each date, against a saving advantage bounded by
  the weight ratio `wmax / wmin`, tends to zero exactly in the
  regime `wmax < k * wmin` (division beats patience), by a
  geometric bound. Pure division is Stage 1086
  `division_vanishes`, cited; the contrast is Stage 359
  `pro_rata_majority_persists`: pro-rata issuance alone never
  dissolves a majority, division does. Estate is a share of
  claims; capital-stock-at-death and heir identity (the type
  `I` is fixed) are named open.
* `levy_vs_grant_equivalence`: the levy step and the issuance
  grant are the same affine family. On simplex shares,
  `levyStep τ = issue γi lam` at every share vector if and
  only if `τ = (1 - lam) * γi / (1 + γi)`. Same one-step map,
  different incidence: the levy taxes existing shares and its
  revenue is the grant pool above; the grant dilutes through
  new units at rate `γi` and has no revenue leg. Instruments
  must not be double-counted in Stages 1262–1263.
* `levy_not_voted_not_optimal` (NEGATIVE): `τ` is supplied.
  Distinct levy rates both satisfy every conclusion of this
  stage; no equation here selects `τ` by voting (Milestone 3)
  or welfare optimisation, and the saving weights are
  unchanged by the levy — the saving response to taxation is
  not modelled. Boundary on record, matching the stated
  limits of Stages 1086–1087.
* `levy_witness`: non-vacuity. `Fin 2`, weights `![1/2, 5/6]`,
  `x0 = ![0, 1]`, `τ = 1/4`, `lam = 1`, `γi = 1/4`: the
  composed successor is `![1/8, 7/8]`, worker share exactly
  the floor `τ / 2 = 1/8`; `![1/4, 3/4]` is stationary, top
  share `3/4` — interior with majority intact. At `τ = 9/10`
  the contraction threshold holds (`(1/10) * (65/9) = 13/18
  < 1`), and at `τ = 1/20` the small-levy threshold for bound
  `3/4` holds (`1/20 ≤ 1/10`). Every hypothesis of the main
  theorems is satisfied at this instance.

**Built on.** Stage 1257 `OwnershipShareMap` (the successor
this stage composes; weights `weightsOf` are its derived
weights, taken here as `w`), Stage 1260 `ZeroCapitalExit`
(`grant_dilutes_incumbents`, the grant the revenue funds),
Stage 909 `ConstrainedShares` (`stepK`, `saveStep`,
`saveStep_simplex`), Stage 882 `VotedOwnership` (`issue`,
`issue_one`, `issue_simplex`, `Simplex`), Stage 1086
`Inheritance` (`levy`, `levy_total`, `levy_converges`,
`no_levy_persists`, `division_vanishes`), Stage 1087
`TaxRedistribution` (`post`, `post_total`, `post_gap`), Stage
1088 `GovernanceComparison` (`mix`, `mix_total`, `mix_floor`),
Stage 359 `ControlInheritance` (`pro_rata_majority_persists`),
Stage 1181 `UnequalPatienceComputeGE`
(`patient_concentration`, `sharePath`). Stage 1259
`UnequalPatienceLimit` had not landed at drafting time; the
`τ = 0` concentration leg therefore cites Stage 1181 directly,
and the tied-maximum and CRRA regimes of 1259 are not used.

**Status: PARTIAL.** Affine levy algebra is cited, not
re-proved. New content is the composed-map interior floor and
stationary existence on the joined successor, the explicit
contraction threshold with uniqueness and convergence above it,
the revenue/grant budget join, the small-levy concentration
threshold, the division-versus-patience condition, and the
instrument equivalence. Supplied throughout: the levy rate
`τ`, constitution and menu behind `lam`, identity assignment,
prices and the aggregate claims value `V`, heir identity, and
successor adequacy (Stage 1254). Convergence below the
contraction threshold, the patience order of the stationary
vector, and capital-stock-at-death are not proved here. Draft,
not yet compiled; CI is the first compiler. Manifest, lakefile
and axiom-log entries follow CI confirmation.

**Not claimed.** That any `τ > 0` bounds concentration (refuted
below); that `τ` is voted, optimal, or welfare-improving; that
saving responds to the levy; population change through heirs;
governance inside the loop (Milestone 3); vote-cap bounds
(Stage 1262); any number about a real economy.
-/

noncomputable section

namespace LeviesAndInheritance

open Finset Filter Topology
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The levy step on shares: tax the fraction `τ` of every
share, redistribute the take equally. Stage 1086 one-step form;
identifications are proved in `levyStep_identifications`. -/
def levyStep (τ : ℝ) (x : I → ℝ) : I → ℝ :=
  fun i => (1 - τ) * x i + τ / (Fintype.card I : ℝ)

#print axioms LeviesAndInheritance.levyStep

/-- The composed successor: saving and issuance first (Stage
909 `stepK` at weights `w`, issuance `γi`, rule `lam`), levy
after. At `w = OwnershipShareMap.weightsOf par` this is the
Stage 1257 successor with a levy appended. -/
def levySuccessor (γi lam : ℝ) (w : I → ℝ) (τ : ℝ) (x : I → ℝ) :
    I → ℝ :=
  levyStep τ (ConstrainedShares.stepK γi lam w x)

#print axioms LeviesAndInheritance.levySuccessor

/-- The composed share path at constant parameters. -/
def levyPath (γi lam : ℝ) (w : I → ℝ) (τ : ℝ) (x0 : I → ℝ) :
    ℕ → I → ℝ
  | 0 => x0
  | t + 1 => levySuccessor γi lam w τ (levyPath γi lam w τ x0 t)

#print axioms LeviesAndInheritance.levyPath

/-- Gross levy revenue on aggregate claims value `V`. -/
def levyRevenue (τ V : ℝ) : ℝ := τ * V

#print axioms LeviesAndInheritance.levyRevenue

/-- The equal-part grant each type receives, in value terms,
when the levy take on aggregate value `V` is redistributed
equally. -/
def grantPerCapita (τ V : ℝ) : ℝ :=
  τ / (Fintype.card I : ℝ) * V

#print axioms LeviesAndInheritance.grantPerCapita

omit [DecidableEq I] in
/-- Identification, not new algebra: the levy step is one step
of Stage 1086 `Inheritance.levy`, is Stage 1087
`TaxRedistribution.post` on simplex shares, and is Stage 1088
`GovernanceComparison.mix` at total one. -/
theorem levyStep_identifications (τ : ℝ) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) (i : I) :
    levyStep τ x i
        = Inheritance.levy τ (Fintype.card I : ℝ) (x i) 1
      ∧ levyStep τ x i = TaxRedistribution.post τ x i
      ∧ levyStep τ x i = GovernanceComparison.mix τ 1 x i := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  refine ⟨?_, ?_, ?_⟩
  · show (1 - τ) * x i + τ / (Fintype.card I : ℝ) = _
    rw [Inheritance.levy, Inheritance.levy]
  · unfold levyStep TaxRedistribution.post TaxRedistribution.mean
    rw [hx.2]
    ring
  · unfold levyStep GovernanceComparison.mix
    ring

#print axioms LeviesAndInheritance.levyStep_identifications

omit [DecidableEq I] in
/-- The levy step preserves the simplex and floors every share
at `τ / card I`. Sum preservation is Stage 1086 `levy_total`. -/
theorem levyStep_simplex_floor {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {x : I → ℝ} (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex (levyStep τ x)
      ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ levyStep τ x i := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · unfold levyStep
      exact add_nonneg (mul_nonneg (by linarith) (hx.1 i))
        (div_nonneg hτ0 hcard.le)
    · exact Inheritance.levy_total hx.2 τ hcard.ne'
  · intro i
    unfold levyStep
    have h : 0 ≤ (1 - τ) * x i :=
      mul_nonneg (by linarith) (hx.1 i)
    linarith

#print axioms LeviesAndInheritance.levyStep_simplex_floor

omit [DecidableEq I] in
/-- One composed step preserves the simplex: Stage 909 saving
step, Stage 882 issuance, then the levy floor. -/
theorem levySuccessor_simplex_floor {γi lam τ : ℝ} {w x : I → ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hw : ∀ i, 0 < w i)
    (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex (levySuccessor γi lam w τ x)
      ∧ ∀ i, τ / (Fintype.card I : ℝ)
          ≤ levySuccessor γi lam w τ x i := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < x i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, x i = 0 :=
      sum_eq_zero fun i _ => le_antisymm (h i) (hx.1 i)
    rw [hx.2] at hsum
    norm_num at hsum
  have hpos : 0 < ∑ j, w j * x j :=
    lt_of_lt_of_le (mul_pos (hw i0) hi0)
      (single_le_sum (fun j _ => mul_nonneg (hw j).le (hx.1 j))
        (mem_univ i0))
  have hsave : VotedOwnership.Simplex
      (ConstrainedShares.saveStep w x) :=
    ConstrainedShares.saveStep_simplex w x
      (fun i => (hw i).le) hx.1 hpos
  have hstep : VotedOwnership.Simplex
      (ConstrainedShares.stepK γi lam w x) :=
    VotedOwnership.issue_simplex γi lam _ hγi hl0 hl1 hsave
  exact levyStep_simplex_floor hτ0 hτ1 hstep

#print axioms LeviesAndInheritance.levySuccessor_simplex_floor

omit [DecidableEq I] in
/-- Sup-norm Lipschitz bound for the saving step on the
simplex, in bound form: coordinate differences bounded by `B`
before the step are bounded by `L * B` after it, with
`L = wmax / wmin + card I * wmax ^ 2 / wmin ^ 2`. -/
theorem saveStep_diff_bound {w x y : I → ℝ} {wmin wmax B : ℝ}
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin)
    (hx : VotedOwnership.Simplex x)
    (hy : VotedOwnership.Simplex y)
    (hB : 0 ≤ B) (hdiff : ∀ j, |x j - y j| ≤ B) (i : I) :
    |ConstrainedShares.saveStep w x i
        - ConstrainedShares.saveStep w y i|
      ≤ (wmax / wmin
          + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) * B := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have hwmaxpos : 0 < wmax := lt_of_lt_of_le hwminpos
    (le_trans (hwmin i) (hwmax i))
  set Dx := ∑ j, w j * x j with hDxdef
  set Dy := ∑ j, w j * y j with hDydef
  have hDxlo : wmin ≤ Dx := by
    have h : ∑ j, wmin * x j ≤ Dx :=
      sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hwmin j) (hx.1 j)
    rwa [← Finset.mul_sum, hx.2, mul_one] at h
  have hDylo : wmin ≤ Dy := by
    have h : ∑ j, wmin * y j ≤ Dy :=
      sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hwmin j) (hy.1 j)
    rwa [← Finset.mul_sum, hy.2, mul_one] at h
  have hDxpos : 0 < Dx := lt_of_lt_of_le hwminpos hDxlo
  have hDypos : 0 < Dy := lt_of_lt_of_le hwminpos hDylo
  have hyi : y i ≤ 1 := by
    have h := single_le_sum (fun j _ => hy.1 j) (mem_univ i)
    rwa [hy.2] at h
  have hDdiff : |Dy - Dx| ≤ (Fintype.card I : ℝ) * wmax * B := by
    have h1 : |Dy - Dx| ≤ ∑ j, |w j * (y j - x j)| := by
      have heq : Dy - Dx = ∑ j, w j * (y j - x j) := by
        rw [hDxdef, hDydef, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [heq]
      exact Finset.abs_sum_le_sum_abs _ _
    refine le_trans h1 ?_
    refine le_trans (sum_le_sum (g := fun _ => wmax * B)
      fun j _ => ?_) ?_
    · rw [abs_mul, abs_sub_comm (y j) (x j)]
      exact mul_le_mul
        (by rw [abs_of_pos (lt_of_lt_of_le hwminpos (hwmin j))]
            exact hwmax j) (hdiff j) (abs_nonneg _)
        hwmaxpos.le
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_assoc]
  have hident : ConstrainedShares.saveStep w x i
        - ConstrainedShares.saveStep w y i
      = w i * (x i - y i) / Dx
        + w i * y i * (Dy - Dx) / (Dx * Dy) := by
    unfold ConstrainedShares.saveStep
    rw [← hDxdef, ← hDydef]
    field_simp
    ring
  rw [hident]
  refine le_trans (abs_add_le _ _) ?_
  have hterm1 : |w i * (x i - y i) / Dx| ≤ wmax * B / wmin := by
    rw [abs_div, abs_of_pos hDxpos]
    refine div_le_div₀ (mul_nonneg hwmaxpos.le hB) ?_ hwminpos hDxlo
    rw [abs_mul]
    exact mul_le_mul
      (by rw [abs_of_pos (lt_of_lt_of_le hwminpos (hwmin i))]
          exact hwmax i) (hdiff i) (abs_nonneg _) hwmaxpos.le
  have hterm2 : |w i * y i * (Dy - Dx) / (Dx * Dy)|
      ≤ (Fintype.card I : ℝ) * wmax ^ 2 * B / wmin ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hDxpos hDypos)]
    refine div_le_div₀
      (mul_nonneg (mul_nonneg hcard.le (pow_nonneg hwmaxpos.le 2))
        hB) ?_ (pow_pos hwminpos 2) ?_
    · rw [abs_mul, abs_mul]
      have hwi : |w i| ≤ wmax := by
        rw [abs_of_pos (lt_of_lt_of_le hwminpos (hwmin i))]
        exact hwmax i
      have hyi' : |y i| ≤ 1 := by
        rw [abs_of_nonneg (hy.1 i)]; exact hyi
      calc |w i| * |y i| * |Dy - Dx|
          ≤ wmax * 1 * ((Fintype.card I : ℝ) * wmax * B) :=
            mul_le_mul (mul_le_mul hwi hyi' (abs_nonneg _)
              hwmaxpos.le) hDdiff (abs_nonneg _)
              (mul_nonneg hwmaxpos.le zero_le_one)
        _ = (Fintype.card I : ℝ) * wmax ^ 2 * B := by ring
    · calc wmin ^ 2 = wmin * wmin := by ring
        _ ≤ Dx * Dy :=
            mul_le_mul hDxlo hDylo hwminpos.le hDxpos.le
  refine le_trans (add_le_add hterm1 hterm2) (le_of_eq ?_)
  have hwminne : wmin ≠ 0 := hwminpos.ne'
  field_simp

#print axioms LeviesAndInheritance.saveStep_diff_bound

omit [DecidableEq I] in
/-- Coordinate-difference bound for the composed successor:
issuance is affine with factor at most one, the levy scales
differences by `1 - τ`. -/
theorem levySuccessor_diff_bound {γi lam τ : ℝ} {w x y : I → ℝ}
    {wmin wmax B : ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin)
    (hx : VotedOwnership.Simplex x)
    (hy : VotedOwnership.Simplex y)
    (hB : 0 ≤ B) (hdiff : ∀ j, |x j - y j| ≤ B) (i : I) :
    |levySuccessor γi lam w τ x i - levySuccessor γi lam w τ y i|
      ≤ (1 - τ) * (wmax / wmin
          + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) * B := by
  have hLnn : 0 ≤ wmax / wmin
      + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2 := by
    have hwmaxpos : 0 < wmax := lt_of_lt_of_le hwminpos
      (le_trans (hwmin i) (hwmax i))
    positivity
  have hissue : |ConstrainedShares.stepK γi lam w x i
        - ConstrainedShares.stepK γi lam w y i|
      ≤ |ConstrainedShares.saveStep w x i
          - ConstrainedShares.saveStep w y i| := by
    have hident : ConstrainedShares.stepK γi lam w x i
          - ConstrainedShares.stepK γi lam w y i
        = ((1 + lam * γi) / (1 + γi))
          * (ConstrainedShares.saveStep w x i
            - ConstrainedShares.saveStep w y i) := by
      unfold ConstrainedShares.stepK VotedOwnership.issue
      field_simp
      ring
    rw [hident, abs_mul]
    have hfactor : |(1 + lam * γi) / (1 + γi)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
      nlinarith
    calc |(1 + lam * γi) / (1 + γi)|
          * |ConstrainedShares.saveStep w x i
            - ConstrainedShares.saveStep w y i|
        ≤ 1 * |ConstrainedShares.saveStep w x i
            - ConstrainedShares.saveStep w y i| :=
          mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
      _ = |ConstrainedShares.saveStep w x i
            - ConstrainedShares.saveStep w y i| := one_mul _
  have hlevy : levySuccessor γi lam w τ x i
        - levySuccessor γi lam w τ y i
      = (1 - τ) * (ConstrainedShares.stepK γi lam w x i
          - ConstrainedShares.stepK γi lam w y i) := by
    unfold levySuccessor levyStep
    ring
  rw [hlevy, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
  calc (1 - τ) * |ConstrainedShares.stepK γi lam w x i
          - ConstrainedShares.stepK γi lam w y i|
      ≤ (1 - τ) * ((wmax / wmin
          + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) * B) :=
        mul_le_mul_of_nonneg_left
          (le_trans hissue
            (saveStep_diff_bound hwmin hwmax hwminpos hx hy hB
              hdiff i)) (by linarith)
    _ = (1 - τ) * (wmax / wmin
          + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) * B := by
        ring

#print axioms LeviesAndInheritance.levySuccessor_diff_bound

omit [DecidableEq I] in
/-- **Interior limit.** Any constant levy `τ ∈ (0, 1]` floors
every share at `τ / card I` from the first date, at any patience
ranking and any rule including full pro rata; an interior
stationary vector exists; above the explicit contraction
threshold the stationary vector is unique and the path converges
to it from every simplex start. -/
theorem levy_interior_limit {γi lam τ : ℝ} {w x0 : I → ℝ}
    {wmin wmax : ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin) (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, VotedOwnership.Simplex (levyPath γi lam w τ x0 t))
      ∧ (∀ t i, τ / (Fintype.card I : ℝ)
          ≤ levyPath γi lam w τ x0 (t + 1) i)
      ∧ (∃ xstar, VotedOwnership.Simplex xstar
          ∧ levySuccessor γi lam w τ xstar = xstar
          ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i)
      ∧ ((1 - τ) * (wmax / wmin
            + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) < 1
          → ∃! xstar, VotedOwnership.Simplex xstar
              ∧ levySuccessor γi lam w τ xstar = xstar
              ∧ Tendsto (levyPath γi lam w τ x0) atTop
                  (𝓝 xstar)) := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have hw : ∀ i, 0 < w i :=
    fun i => lt_of_lt_of_le hwminpos (hwmin i)
  have hpath : ∀ t, VotedOwnership.Simplex
      (levyPath γi lam w τ x0 t) := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      exact (levySuccessor_simplex_floor hγi hl0 hl1 hτ0.le hτ1
        hw ih).1
  have hfloor : ∀ t i, τ / (Fintype.card I : ℝ)
      ≤ levyPath γi lam w τ x0 (t + 1) i :=
    fun t i => (levySuccessor_simplex_floor hγi hl0 hl1 hτ0.le
      hτ1 hw (hpath t)).2 i
  -- Stationary existence by Brouwer on the simplex.
  set S : Set (I → ℝ) := {x | VotedOwnership.Simplex x} with hSdef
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
          ← Finset.mul_sum, hx.2, hy.2, mul_one, mul_one]
      rw [h, hab]
  have hclosed : IsClosed S := by
    have h1 : IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} := by
      have he : {x : I → ℝ | ∀ i, 0 ≤ x i}
          = ⋂ i, {x : I → ℝ | 0 ≤ x i} := by
        ext x
        simp
      rw [he]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : I → ℝ | ∑ i, x i = 1} :=
      isClosed_eq
        (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const
    have heq : S = {x : I → ℝ | ∀ i, 0 ≤ x i}
        ∩ {x : I → ℝ | ∑ i, x i = 1} := rfl
    rw [heq]
    exact h1.inter h2
  have hnorm1 : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    intro x hx
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    have h := single_le_sum (fun j _ => hx.1 j) (mem_univ i)
    rwa [hx.2] at h
  have hbounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff]
    refine ⟨2, fun x hx y hy => ?_⟩
    calc dist x y ≤ ‖x‖ + ‖y‖ := by
          rw [dist_eq_norm]
          exact norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (hnorm1 x hx) (hnorm1 y hy)
      _ = 2 := by norm_num
  have hcomp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hne : S.Nonempty := by
    refine ⟨fun _ => 1 / (Fintype.card I : ℝ), ?_, ?_⟩
    · intro i
      positivity
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
  have hcont : ContinuousOn (levySuccessor γi lam w τ) S := by
    have hD : ContinuousOn (fun x : I → ℝ => ∑ j, w j * x j) S :=
      continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (continuousOn_apply j S)
    have hDne : ∀ x ∈ S, (∑ j, w j * x j) ≠ 0 := by
      intro x hx
      have hge : wmin ≤ ∑ j, w j * x j := by
        have h : ∑ j, wmin * x j ≤ ∑ j, w j * x j :=
          sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hwmin j) (hx.1 j)
        rwa [← Finset.mul_sum, hx.2, mul_one] at h
      exact ne_of_gt (lt_of_lt_of_le hwminpos hge)
    apply continuousOn_pi.mpr
    intro i
    have hsave : ContinuousOn
        (fun x : I → ℝ => w i * x i / ∑ j, w j * x j) S :=
      (continuousOn_const.mul (continuousOn_apply i S)).div hD hDne
    have hstep : ContinuousOn
        (fun x : I → ℝ => ((1 + lam * γi)
            * (w i * x i / ∑ j, w j * x j)
          + (1 - lam) * γi / (Fintype.card I : ℝ)) / (1 + γi)) S :=
      ((continuousOn_const.mul hsave).add
        continuousOn_const).div_const _
    have hlevy : ContinuousOn
        (fun x : I → ℝ => (1 - τ)
            * (((1 + lam * γi) * (w i * x i / ∑ j, w j * x j)
              + (1 - lam) * γi / (Fintype.card I : ℝ)) / (1 + γi))
          + τ / (Fintype.card I : ℝ)) S :=
      (continuousOn_const.mul hstep).add continuousOn_const
    exact hlevy.congr fun x _ => rfl
  obtain ⟨xstar, hxstar, hfix, hfloorstar⟩ :
      ∃ xstar, VotedOwnership.Simplex xstar
        ∧ levySuccessor γi lam w τ xstar = xstar
        ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i := by
    let f : C(S, S) :=
      ⟨fun x => ⟨levySuccessor γi lam w τ x.1,
          (levySuccessor_simplex_floor hγi hl0 hl1 hτ0.le hτ1 hw
            x.2).1⟩,
        (hcont.comp_continuous continuous_subtype_val
          (fun x => x.2)).subtype_mk _⟩
    obtain ⟨x, hx⟩ := brouwer_fixed_point S hconv hcomp hne f
    have hfix : levySuccessor γi lam w τ x.1 = x.1 :=
      congrArg Subtype.val hx
    exact ⟨x.1, x.2, hfix, fun i => by
      rw [← hfix]
      exact (levySuccessor_simplex_floor hγi hl0 hl1 hτ0.le hτ1
        hw x.2).2 i⟩
  refine ⟨hpath, hfloor, ⟨xstar, hxstar, hfix, hfloorstar⟩, ?_⟩
  intro hq
  set q := (1 - τ) * (wmax / wmin
    + (Fintype.card I : ℝ) * wmax ^ 2 / wmin ^ 2) with hqdef
  have hwmaxpos : 0 < wmax := lt_of_lt_of_le hwminpos
    (le_trans (hwmin (Classical.arbitrary I))
      (hwmax (Classical.arbitrary I)))
  have hq0 : 0 ≤ q := by
    rw [hqdef]
    apply mul_nonneg (by linarith)
    positivity
  have hdiffbound : ∀ {x y : I → ℝ} {B : ℝ},
      VotedOwnership.Simplex x → VotedOwnership.Simplex y
      → 0 ≤ B → (∀ j, |x j - y j| ≤ B) → ∀ i,
      |levySuccessor γi lam w τ x i
          - levySuccessor γi lam w τ y i| ≤ q * B :=
    fun hx hy hB hd i =>
      levySuccessor_diff_bound hγi hl0 hl1 hτ0.le hτ1 hwmin
        hwmax hwminpos hx hy hB hd i
  have hconv' : Tendsto (levyPath γi lam w τ x0) atTop
      (𝓝 xstar) := by
    have hbound : ∀ t i,
        |levyPath γi lam w τ x0 t i - xstar i| ≤ q ^ t := by
      intro t
      induction t with
      | zero =>
        intro i
        have h1 : x0 i ≤ 1 := by
          have h := single_le_sum (fun j _ => hx0.1 j)
            (mem_univ i)
          rwa [hx0.2] at h
        have h2 : xstar i ≤ 1 := by
          have h := single_le_sum (fun j _ => hxstar.1 j)
            (mem_univ i)
          rwa [hxstar.2] at h
        rw [pow_zero]
        show |x0 i - xstar i| ≤ 1
        exact abs_le.mpr
          ⟨by linarith [hx0.1 i, hxstar.1 i],
            by linarith [hx0.1 i, hxstar.1 i]⟩
      | succ t ih =>
        intro i
        have hstep := hdiffbound (hpath t) hxstar
          (pow_nonneg hq0 t) ih i
        rw [hfix] at hstep
        calc |levyPath γi lam w τ x0 (t + 1) i - xstar i|
            ≤ q * q ^ t := hstep
          _ = q ^ (t + 1) := by rw [pow_succ]; ring
    rw [tendsto_pi_nhds]
    intro i
    have hpow : Tendsto (fun t : ℕ => q ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
    have hzero : Tendsto
        (fun t => levyPath γi lam w τ x0 t i - xstar i) atTop
        (𝓝 0) :=
      squeeze_zero_norm
        (fun t => by
          simpa [Real.norm_eq_abs] using hbound t i) hpow
    have := hzero.add_const (xstar i)
    simpa using this
  refine ⟨xstar, ⟨hxstar, hfix, hconv'⟩, ?_⟩
  rintro y ⟨hy, hyfix, -⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ
    (fun i => |y i - xstar i|) ⟨Classical.arbitrary I,
      mem_univ _⟩
  have hB : |y i0 - xstar i0|
      ≤ q * |y i0 - xstar i0| := by
    have h := hdiffbound hy hxstar (abs_nonneg _)
      (fun j => hi0 j (mem_univ j)) i0
    rwa [hyfix, hfix] at h
  have hzero : |y i0 - xstar i0| = 0 := by
    by_contra hne
    have hpos : 0 < |y i0 - xstar i0| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have : q * |y i0 - xstar i0| < |y i0 - xstar i0| := by
      calc q * |y i0 - xstar i0|
          < 1 * |y i0 - xstar i0| :=
            mul_lt_mul_of_pos_right hq hpos
        _ = |y i0 - xstar i0| := one_mul _
    linarith
  funext i
  have hi : |y i - xstar i| = 0 :=
    le_antisymm (le_trans (hi0 i (mem_univ i))
      (le_of_eq hzero)) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi)

#print axioms LeviesAndInheritance.levy_interior_limit

omit [DecidableEq I] in
/-- **Levy revenue funds the grant.** Gross take equals the
aggregate equal-part pool; the zero-share worker's floor share
is financed exactly; net incidence is signed. Budget closes
inside the economy, no external funds. -/
theorem levy_funds_grant {τ V γi lam : ℝ} {x : I → ℝ} {j : I}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hV : 0 < V)
    (hx : VotedOwnership.Simplex x)
    (hγi : 0 < γi) (hl1 : lam < 1) :
    (∑ _i : I, grantPerCapita (I := I) τ V) = levyRevenue τ V
      ∧ (∑ i, levyStep τ x i * V) = V
      ∧ (∀ i, levyStep τ x i - x i
          = τ * (1 / (Fintype.card I : ℝ) - x i))
      ∧ (x j = 0 → levyStep τ x j * V
          = grantPerCapita (I := I) τ V)
      ∧ (∀ i k, levyStep τ x i - levyStep τ x k
          = (1 - τ) * (x i - x k))
      ∧ VotedOwnership.issue γi lam x j - x j
          = (1 - lam) * γi
            * (1 / (Fintype.card I : ℝ) - x j) / (1 + γi) := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have hcne : (Fintype.card I : ℝ) ≠ 0 := hcard.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold grantPerCapita levyRevenue
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · rw [← Finset.sum_mul]
    have hsum : ∑ i, levyStep τ x i = 1 :=
      (levyStep_simplex_floor hτ0 hτ1 hx).1.2
    rw [hsum, one_mul]
  · intro i
    unfold levyStep
    field_simp
    ring
  · intro hj
    unfold levyStep grantPerCapita
    rw [hj]
    ring
  · intro i k
    have h := TaxRedistribution.post_gap τ x i k
    rwa [← (levyStep_identifications τ x hx i).2.1,
      ← (levyStep_identifications τ x hx k).2.1] at h
  · exact (ZeroCapitalExit.grant_dilutes_incumbents γi lam hγi
      hl1 x j hV).1

#print axioms LeviesAndInheritance.levy_funds_grant

omit [DecidableEq I] [Nonempty I] in
/-- At zero levy the composed path is the Stage 1181 share
path. -/
theorem levyPath_zero (γi lam : ℝ) (w x0 : I → ℝ) (t : ℕ) :
    levyPath γi lam w 0 x0 t
      = UnequalPatienceComputeGE.sharePath γi lam w x0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show levySuccessor γi lam w 0 (levyPath γi lam w 0 x0 t) = _
    rw [ih]
    unfold levySuccessor levyStep
      UnequalPatienceComputeGE.sharePath
    rw [ConstrainedShares.pathK_succ]
    funext i
    simp [ConstrainedShares.stepK]

#print axioms LeviesAndInheritance.levyPath_zero

omit [DecidableEq I] in
/-- **NEGATIVE: a small levy does not stop concentration.**
On `Fin 2` with weights `a < b`, every stationary top share is
at least any bound `B ∈ (1/2, 1)` when the levy is at or below
the explicit threshold `(1 - B) * (b - a) / b`; at `τ = 0`
concentration is Stage 1181 `patient_concentration` verbatim.
Interiority and a top share above `B` coexist. -/
theorem small_levy_concentration {a b B τ γi : ℝ}
    {x : Fin 2 → ℝ}
    (ha : 0 < a) (hab : a < b) (hB1 : 1 / 2 < B) (hB2 : B < 1)
    (hτ0 : 0 < τ) (hτle : τ ≤ (1 - B) * (b - a) / b)
    (hγi : 0 ≤ γi) (hx : VotedOwnership.Simplex x)
    (hfix : levySuccessor γi 1 ![a, b] τ x = x) :
    B ≤ x 1
      ∧ (∀ (w x0 : I → ℝ) (i : I), 0 ≤ γi
          → (∀ j, 0 < w j) → VotedOwnership.Simplex x0
          → 0 < x0 i → (∀ j, j ≠ i → w j < w i)
          → Tendsto (fun t => levyPath γi 1 w 0 x0 t i) atTop
              (𝓝 1)) := by
  constructor
  · -- Coordinate equation at the top type.
    have hb : 0 < b := lt_trans ha hab
    have hsum : x 0 + x 1 = 1 := by
      have h := hx.2
      rwa [Fin.sum_univ_two] at h
    have hx1nn : 0 ≤ x 1 := hx.1 1
    have hx1le : x 1 ≤ 1 := by linarith [hx.1 0]
    have hcoord : x 1 = (1 - τ)
        * (b * x 1 / (a * x 0 + b * x 1)) + τ / 2 := by
      have h := congrFun hfix 1
      unfold levySuccessor levyStep ConstrainedShares.stepK
        ConstrainedShares.saveStep at h
      rw [VotedOwnership.issue_one γi _ hγi] at h
      simp only [Fin.sum_univ_two, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h
      have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
      rw [hcard] at h
      linarith [h]
    by_contra hlt
    push Not at hlt
    set D := a * x 0 + b * x 1 with hDdef
    set DB := a * (1 - B) + b * B with hDBdef
    have hDpos : 0 < D := by
      rw [hDdef]
      have h1 : 0 ≤ a * x 0 := mul_nonneg ha.le (hx.1 0)
      have h2 : 0 ≤ b * x 1 := mul_nonneg hb.le hx1nn
      by_contra hcon
      push Not at hcon
      have e1 : a * x 0 = 0 := le_antisymm (by linarith) h1
      have e2 : b * x 1 = 0 := le_antisymm (by linarith) h2
      have : x 0 = 0 := by
        rcases mul_eq_zero.mp e1 with h | h
        · linarith
        · exact h
      have : x 1 = 0 := by
        rcases mul_eq_zero.mp e2 with h | h
        · linarith
        · exact h
      linarith
    have hDBpos : 0 < DB := by
      rw [hDBdef]
      positivity
    have hDle : D ≤ DB := by
      rw [hDdef, hDBdef]
      have e : a * x 0 + b * x 1 = a + (b - a) * x 1 := by
        have hx0eq : x 0 = 1 - x 1 := by linarith
        rw [hx0eq]
        ring
      have e' : a * (1 - B) + b * B = a + (b - a) * B := by ring
      rw [e, e']
      have hmul : (b - a) * x 1 ≤ (b - a) * B :=
        mul_le_mul_of_nonneg_left hlt.le (by linarith)
      exact add_le_add_right hmul a
    have hsave : b * x 1 / DB ≤ b * x 1 / D :=
      div_le_div_of_nonneg_left (mul_nonneg hb.le hx1nn) hDpos hDle
    have hthresh : DB ≤ (1 - τ) * b := by
      have hτb : τ * b ≤ (1 - B) * (b - a) := by
        have h := mul_le_mul_of_nonneg_right hτle hb.le
        rwa [div_mul_cancel₀ _ hb.ne'] at h
      rw [hDBdef]
      linarith
    have hge : x 1 ≤ (1 - τ) * (b * x 1 / DB) := by
      rw [show (1 - τ) * (b * x 1 / DB)
          = ((1 - τ) * (b * x 1)) / DB by ring,
        le_div_iff₀ hDBpos]
      calc x 1 * DB ≤ x 1 * ((1 - τ) * b) :=
            mul_le_mul_of_nonneg_left hthresh hx1nn
        _ = (1 - τ) * (b * x 1) := by ring
    have hτ1 : τ ≤ 1 := by
      have h1 : (1 - B) * (b - a) / b ≤ 1 := by
        rw [div_le_one hb]
        nlinarith
      linarith
    have : x 1 + τ / 2 ≤ x 1 := by
      calc x 1 + τ / 2
          ≤ (1 - τ) * (b * x 1 / DB) + τ / 2 := by linarith
        _ ≤ (1 - τ) * (b * x 1 / D) + τ / 2 := by
            have hmul : (1 - τ) * (b * x 1 / DB)
                ≤ (1 - τ) * (b * x 1 / D) :=
              mul_le_mul_of_nonneg_left hsave (by linarith)
            exact add_le_add_left hmul _
        _ = x 1 := by rw [← hcoord]
    linarith
  · intro w x0 i hγi' hw hx0 hi0 hmax
    have h := (UnequalPatienceComputeGE.patient_concentration
      (γ := γi) (β := w) (x0 := x0) (i := i) hγi' hw hx0 hi0
      hmax).2.2
    exact h.congr fun t => by rw [levyPath_zero]

#print axioms LeviesAndInheritance.small_levy_concentration

/-- **Inheritance division beats patience exactly when
`wmax < k * wmin`.** A dynasty share divided among `k` heirs
each date, with saving advantage at most the weight ratio,
tends to zero in that regime. Pure division (Stage 1086
`division_vanishes`) and the pro-rata contrast (Stage 359
`pro_rata_majority_persists`) cited. -/
theorem inheritance_division_limit {k wmin wmax : ℝ}
    {x : ℕ → ℝ}
    (hk : wmax < k * wmin) (hk2 : 2 ≤ k) (hwminpos : 0 < wmin)
    (hwmaxpos : 0 < wmax) (_hx0 : 0 ≤ x 0)
    (hstep : ∀ t, x (t + 1) ≤ (wmax / (k * wmin)) * x t)
    (hxnn : ∀ t, 0 ≤ x t) :
    Tendsto x atTop (𝓝 0)
      ∧ Tendsto (Inheritance.divide k (x 0)) atTop (𝓝 0)
      ∧ ∀ (g s0 : ℝ) (n : ℕ), 1 + g ≠ 0
          → ControlInheritance.iter g 0 (1 / 2) s0 n = s0 := by
  have hkpos : 0 < k := by
    by_contra h
    push Not at h
    have : k * wmin ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hwminpos.le
    linarith
  set r := wmax / (k * wmin) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (mul_pos hkpos hwminpos)]
    exact hk
  have hbound : ∀ t, x t ≤ r ^ t * x 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc x (t + 1) ≤ r * x t := hstep t
        _ ≤ r * (r ^ t * x 0) :=
            mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (t + 1) * x 0 := by rw [pow_succ]; ring
  refine ⟨?_, ?_, fun g s0 n hg =>
    ControlInheritance.pro_rata_majority_persists g (1 / 2) s0
      hg n⟩
  · have hpow : Tendsto (fun t : ℕ => r ^ t * x 0) atTop
        (𝓝 (0 * x 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _
    rw [zero_mul] at hpow
    exact squeeze_zero hxnn hbound hpow
  · exact Inheritance.division_vanishes hk2 (x 0)

#print axioms LeviesAndInheritance.inheritance_division_limit

/-- **Levy versus grant: same affine family, different
incidence.** The levy step equals the issuance grant at every
simplex share vector if and only if
`τ = (1 - lam) * γi / (1 + γi)`. -/
theorem levy_vs_grant_equivalence {τ γi lam : ℝ}
    (hγi : 0 ≤ γi) (i j : I) (hij : i ≠ j) :
    (∀ x : I → ℝ, VotedOwnership.Simplex x
        → levyStep τ x = VotedOwnership.issue γi lam x)
      ↔ τ = (1 - lam) * γi / (1 + γi) := by
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  constructor
  · intro h
    have hsingle : VotedOwnership.Simplex (Pi.single i 1) := by
      constructor
      · intro k
        by_cases hk : k = i
        · rw [hk, Pi.single_eq_same]
          norm_num
        · rw [Pi.single_eq_of_ne hk]
      · rw [Finset.sum_eq_single i
          (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
          (fun h => absurd (Finset.mem_univ i) h),
          Pi.single_eq_same]
    have hcoord := congrFun (h (Pi.single i 1) hsingle) j
    unfold levyStep VotedOwnership.issue at hcoord
    rw [Pi.single_eq_of_ne (Ne.symm hij)] at hcoord
    simp only [mul_zero, zero_add] at hcoord
    have h1γ : (0 : ℝ) < 1 + γi := by linarith
    have hcne : (Fintype.card I : ℝ) ≠ 0 := hcard.ne'
    have h1γne : (1 + γi) ≠ 0 := h1γ.ne'
    rw [eq_div_iff h1γne]
    have hmul := congrArg
      (fun t => t * ((Fintype.card I : ℝ) * (1 + γi))) hcoord
    field_simp at hmul
    linarith [hmul]
  · intro hτ x hx
    funext k
    unfold levyStep VotedOwnership.issue
    rw [hτ]
    have h1γ : (0 : ℝ) < 1 + γi := by linarith
    have hcne : (Fintype.card I : ℝ) ≠ 0 := hcard.ne'
    have h1γne : (1 + γi) ≠ 0 := h1γ.ne'
    field_simp
    ring

#print axioms LeviesAndInheritance.levy_vs_grant_equivalence

omit [DecidableEq I] in
/-- **NEGATIVE: the levy rate is not selected by the model.**
Distinct rates both satisfy the simplex and floor conclusions;
no equation in this stage derives `τ` from voting or welfare,
and the saving weights entering the successor are the same at
every rate. -/
theorem levy_not_voted_not_optimal {γi lam : ℝ} {w x : I → ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hw : ∀ i, 0 < w i) (hx : VotedOwnership.Simplex x) :
    ∃ τ1 τ2 : ℝ, τ1 ≠ τ2 ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ 0 < τ2 ∧ τ2 ≤ 1
      ∧ VotedOwnership.Simplex (levySuccessor γi lam w τ1 x)
      ∧ VotedOwnership.Simplex (levySuccessor γi lam w τ2 x)
      ∧ (∀ i, τ1 / (Fintype.card I : ℝ)
          ≤ levySuccessor γi lam w τ1 x i)
      ∧ (∀ i, τ2 / (Fintype.card I : ℝ)
          ≤ levySuccessor γi lam w τ2 x i) := by
  refine ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (levySuccessor_simplex_floor hγi hl0 hl1 (by norm_num)
      (by norm_num) hw hx).1
  · exact (levySuccessor_simplex_floor hγi hl0 hl1 (by norm_num)
      (by norm_num) hw hx).1
  · exact (levySuccessor_simplex_floor hγi hl0 hl1 (by norm_num)
      (by norm_num) hw hx).2
  · exact (levySuccessor_simplex_floor hγi hl0 hl1 (by norm_num)
      (by norm_num) hw hx).2

#print axioms LeviesAndInheritance.levy_not_voted_not_optimal

/-- **Non-vacuity witness.** `Fin 2`, weights `![1/2, 5/6]`,
`x0 = ![0, 1]`, `τ = 1/4`, `lam = 1`, `γi = 1/4`: successor
`![1/8, 7/8]` with worker share exactly the floor; `![1/4, 3/4]`
stationary with majority intact; contraction threshold at
`τ = 9/10`; small-levy threshold at `τ = 1/20` for bound
`3/4`. -/
theorem levy_witness :
    levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (1 / 4) ![0, 1]
        = ![1 / 8, 7 / 8]
      ∧ levySuccessor (1 / 4) 1 ![1 / 2, 5 / 6] (1 / 4)
          ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4]
      ∧ (1 - 9 / 10 : ℝ)
          * ((5 / 6) / (1 / 2)
            + 2 * (5 / 6) ^ 2 / (1 / 2) ^ 2) < 1
      ∧ (1 / 20 : ℝ) ≤ (1 - 3 / 4) * (5 / 6 - 1 / 2) / (5 / 6)
      ∧ VotedOwnership.Simplex ![0, 1]
      ∧ VotedOwnership.Simplex ![1 / 4, 3 / 4]
      ∧ (5 / 6 : ℝ) < 2 * (1 / 2) ∧ (2 : ℝ) ≤ 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_, ?_,
    by norm_num, by norm_num⟩
  · funext i
    fin_cases i <;>
      simp [levySuccessor, levyStep, ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue,
        Fin.sum_univ_two] <;> norm_num
  · funext i
    fin_cases i <;>
      simp [levySuccessor, levyStep, ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue,
        Fin.sum_univ_two] <;> norm_num
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num

#print axioms LeviesAndInheritance.levy_witness

end LeviesAndInheritance
