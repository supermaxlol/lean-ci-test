/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CESComplementsUnique
import GrossSubstitutes

/-!
# Gross complements beyond CES: Stone-Geary demand across issues (Stage 1035)

Stage 870 (`CESGrossSubstitutesBoundary`) derived gross substitutes from CES preferences for
`σ ≥ 1` and showed that it fails for every `σ < 1`, with three equilibria at `σ = 1/3` in an
exchange economy. In the multi-issue model (Stage 414, fixed wealth `W`) Stages 471 and 482 proved
uniqueness for CES complements `0 < σ < 1` without gross substitutes, and Stage 471 found two
equilibria at the Leontief limit `σ = 0`. All of these are CES. This stage takes a demand system
outside CES, the linear expenditure system (Stone-Geary), in which issues are strict gross
complements.

**Setting.** Issue `j` has price `q_j > 0` and supply `min (θ_j q_j) K_j` (Stage 414). A
household with wealth `W` first buys subsistence amounts `γ_j ≥ 0` and spends the rest
`rest = W - Σ q_k γ_k` in shares `β_j ≥ 0`. Demand is
`lesDemand j = γ_j + β_j rest / q_j`. An equilibrium (`LESEq`) is a Stage 414 equilibrium
(`MultiJoint`) for this demand with `rest ≥ 0`.

**Demand.**

* `les_spending`: with `Σ β = 1`, spending on all issues is `W`.
* `les_cobb_douglas`: with no subsistence (`γ = 0`) it is CES demand at `σ = 1`.
* `les_gross_complements`: a higher price of another issue with `γ_k > 0` strictly lowers demand
  for issue `j`. `les_not_grossSub`: so the excess demand fails Stage 842's gross-substitutes
  condition, the condition that Stage 870 derives only for `σ ≥ 1`.

**Uniqueness and existence.**

* `les_unique`: if subsistence lies strictly inside capacity (`γ_j < K_j` for every `j`), there is
  at most one equilibrium. The argument is Stage 471's: at an equilibrium
  `q_j (s_j(q_j) - γ_j) = β_j rest`, the left side is strictly increasing where it is
  nonnegative (`H_lt`), and a larger `rest` would raise every price and so lower `rest`.
* `les_exists`: with `γ_j > 0`, `γ_j < K_j`, `Σ β = 1` and `Σ γ_j² / θ_j ≤ W`, an equilibrium
  exists. The proof applies Stage 414's `multi_issue_exists` to an extended demand that rations
  subsistence when `rest < 0`, and shows (`ext_regime`) that no equilibrium lies in that region.
* `les_exists_unique`: under these conditions there is exactly one equilibrium.

**Boundary.** `les_two_equilibria` (**NEGATIVE** when `γ_j = K_j`): with `θ = K = γ = 1`,
`β = 1/2` and `W = 3`, both `q = (1, 2)` and `q = (2, 1)` are equilibria. Subsistence uses all
capacity, `rest = 0`, and only `Σ q` is pinned down. `leontief_bridge`: these are exactly the two
equilibria of Stage 471's perfect-complements example (`leontief_two_equilibria`). So the
condition `γ_j < K_j` cannot be dropped, and it marks where this non-CES system meets the Leontief
limit.

So gross complements do not break uniqueness in the issue model beyond CES either. What matters is
that wealth `W` is fixed and that subsistence leaves room inside capacity. Stage 870's multiplicity
arises in an exchange economy where income moves with prices.

Status: **PROVED** for the claims above (the boundary example is **NEGATIVE**).

**Not claimed here.** One representative demand across issues. Stone-Geary households in an
exchange economy with endowment income (Stage 870's setting) are not covered. Existence is shown
under the sufficient condition `Σ γ_j² / θ_j ≤ W`, not for every primitive. Other non-CES systems
(nested CES, translog) are not treated.
-/

noncomputable section
open scoped BigOperators
open Set Finset

namespace StoneGearyComplements

open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

variable {J : Type*} [Fintype J]

/-- Cost of subsistence. -/
def gsum (γ q : J → ℝ) : ℝ := ∑ k, q k * γ k

/-- Wealth left after subsistence. -/
def rest (W : ℝ) (γ q : J → ℝ) : ℝ := W - gsum γ q

/-- Stone-Geary (linear expenditure) demand. -/
def lesDemand (W : ℝ) (β γ : J → ℝ) (q : J → ℝ) (j : J) : ℝ := γ j + β j * rest W γ q / q j

/-- Demand that rations subsistence pro rata when wealth does not cover it. -/
def extDemand (W : ℝ) (β γ : J → ℝ) (q : J → ℝ) (j : J) : ℝ :=
  γ j * min 1 (W / gsum γ q) + β j * max (rest W γ q) 0 / q j

/-- An equilibrium of the Stone-Geary issue market. -/
def LESEq (θ K : J → ℝ) (W : ℝ) (β γ q : J → ℝ) : Prop :=
  MultiJoint θ K (lesDemand W β γ) q ∧ 0 ≤ rest W γ q

/-- Proceeds above subsistence cost. -/
def H (g θ K x : ℝ) : ℝ := x * (supplyAt θ K x - g)

/-- **Spending adds up to wealth.** -/
theorem les_spending (W : ℝ) (β γ q : J → ℝ) (hq : ∀ j, q j ≠ 0) (hβ1 : ∑ j, β j = 1) :
    ∑ j, q j * lesDemand W β γ q j = W := by
  have h : ∀ j, q j * lesDemand W β γ q j = q j * γ j + β j * rest W γ q := fun j => by
    unfold lesDemand
    have := hq j
    field_simp
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hβ1, one_mul]
  unfold rest gsum
  ring

/-- **No subsistence is Cobb-Douglas, CES at `σ = 1`.** -/
theorem les_cobb_douglas (W : ℝ) (β q : J → ℝ) (hq : ∀ j, 0 < q j) (hβ1 : ∑ j, β j = 1) (j : J) :
    lesDemand W β 0 q j = cesDemand W 1 β q j := by
  unfold lesDemand rest gsum cesDemand cesDen
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_add, sub_self,
    Real.rpow_zero, mul_one, hβ1, div_one, Real.rpow_neg_one]
  have := (hq j).ne'
  field_simp

/-- **Strict gross complements.** -/
theorem les_gross_complements (W : ℝ) (β γ : J → ℝ) {q q' : J → ℝ} (j : J) (hqj : 0 < q j)
    (hβj : 0 < β j) (heq : q j = q' j) (hlt : gsum γ q < gsum γ q') :
    lesDemand W β γ q' j < lesDemand W β γ q j := by
  unfold lesDemand
  rw [← heq]
  have hr : rest W γ q' < rest W γ q := by unfold rest; linarith
  have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr hβj) hqj
  linarith

/-- **Gross substitutes fails.** -/
theorem les_not_grossSub [DecidableEq J] (W : ℝ) (β γ : J → ℝ) (hγ : ∀ i, 0 ≤ γ i) {j k : J}
    (hjk : j ≠ k) (hβj : 0 < β j) (hγk : 0 < γ k) (θ K : J → ℝ) :
    ¬ GrossSubstitutes.GrossSub
      (fun q i => lesDemand W β γ q i - supplyAt (θ i) (K i) (q i)) := by
  intro h
  set p : J → ℝ := fun _ => 1 with hp
  set p' : J → ℝ := Function.update p k 2 with hp'
  have hle : ∀ s, p s ≤ p' s := fun s => by
    by_cases hs : s = k
    · subst hs; simp [hp', hp]
    · simp [hp', hp, Function.update_of_ne hs]
  have hne : p ≠ p' := fun he => by
    have := congrFun he k
    simp [hp', hp] at this
  have hj : p j = p' j := by simp [hp', hp, Function.update_of_ne hjk]
  have hgs := h p p' (fun _ => one_pos) hle hne j hj
  have hsum : gsum γ p < gsum γ p' := by
    unfold gsum
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (hγ i))
      ⟨k, mem_univ k, ?_⟩
    simp only [hp', hp, Function.update_self]
    linarith
  have hc := les_gross_complements W β γ j one_pos hβj hj hsum
  simp only at hgs
  rw [← hj] at hgs
  linarith

theorem supply_mono {θ K x y : ℝ} (hθ : 0 < θ) (hxy : x ≤ y) : supplyAt θ K x ≤ supplyAt θ K y := by
  unfold supplyAt
  exact min_le_min (mul_le_mul_of_nonneg_left hxy hθ.le) le_rfl

/-- **Proceeds above subsistence are strictly increasing where they are nonnegative.** -/
theorem H_lt {g θ K x y : ℝ} (hθ : 0 < θ) (hgK : g < K) (hx : 0 < x) (hxy : x < y)
    (hreg : g ≤ supplyAt θ K x) : H g θ K x < H g θ K y := by
  unfold H
  have hs := supply_mono (K := K) hθ hxy.le
  by_cases hsy : g < supplyAt θ K y
  · have h1 : x * (supplyAt θ K x - g) ≤ x * (supplyAt θ K y - g) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    have h2 : x * (supplyAt θ K y - g) < y * (supplyAt θ K y - g) :=
      mul_lt_mul_of_pos_right hxy (by linarith)
    linarith
  · exfalso
    push Not at hsy
    have hsx : supplyAt θ K x = θ * x := by
      have hlt : min (θ * x) K < K := by
        show supplyAt θ K x < K; linarith
      rcases min_lt_iff.1 hlt with h | h
      · exact min_eq_left h.le
      · exact absurd h (lt_irrefl _)
    have hsy' : supplyAt θ K y = θ * y := by
      have hlt : min (θ * y) K < K := by
        show supplyAt θ K y < K; linarith
      rcases min_lt_iff.1 hlt with h | h
      · exact min_eq_left h.le
      · exact absurd h (lt_irrefl _)
    have : θ * x < θ * y := mul_lt_mul_of_pos_left hxy hθ
    linarith

/-- At an equilibrium, proceeds above subsistence equal the share of the rest. -/
theorem eq_H {θ K : J → ℝ} {W : ℝ} {β γ q : J → ℝ} (h : LESEq θ K W β γ q) (j : J) :
    H (γ j) (θ j) (K j) (q j) = β j * rest W γ q := by
  have hc := h.1.clears j
  have hq := (h.1.price_pos j).ne'
  unfold H
  rw [← hc]
  unfold lesDemand
  field_simp
  ring

theorem reg {θ K : J → ℝ} {W : ℝ} {β γ q : J → ℝ} (h : LESEq θ K W β γ q) (hβ : ∀ j, 0 ≤ β j)
    (j : J) : γ j ≤ supplyAt (θ j) (K j) (q j) := by
  rw [← h.1.clears j]
  unfold lesDemand
  have : 0 ≤ β j * rest W γ q / q j :=
    div_nonneg (mul_nonneg (hβ j) h.2) (h.1.price_pos j).le
  linarith

theorem rest_not_lt {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j) {W : ℝ} {β γ : J → ℝ}
    (hγK : ∀ j, γ j < K j) (hβ : ∀ j, 0 ≤ β j) (hγ : ∀ j, 0 ≤ γ j) {q q' : J → ℝ}
    (h : LESEq θ K W β γ q) (h' : LESEq θ K W β γ q') : ¬ rest W γ q < rest W γ q' := by
  intro hlt
  have hle : ∀ j, q j ≤ q' j := by
    intro j
    by_contra hn
    push Not at hn
    have hH := H_lt (hθ j) (hγK j) (h'.1.price_pos j) hn (reg h' hβ j)
    rw [eq_H h' j, eq_H h j] at hH
    have := mul_le_mul_of_nonneg_left hlt.le (hβ j)
    linarith
  have : gsum γ q ≤ gsum γ q' :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle k) (hγ k)
  unfold rest at hlt
  linarith

/-- **Uniqueness.** -/
theorem les_unique {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j) {W : ℝ} {β γ : J → ℝ}
    (hγK : ∀ j, γ j < K j) (hβ : ∀ j, 0 ≤ β j) (hγ : ∀ j, 0 ≤ γ j) {q q' : J → ℝ}
    (h : LESEq θ K W β γ q) (h' : LESEq θ K W β γ q') : q = q' := by
  have hR : rest W γ q = rest W γ q' :=
    le_antisymm (not_lt.1 (rest_not_lt hθ hγK hβ hγ h' h)) (not_lt.1 (rest_not_lt hθ hγK hβ hγ h h'))
  funext j
  have hH : H (γ j) (θ j) (K j) (q j) = H (γ j) (θ j) (K j) (q' j) := by
    rw [eq_H h j, eq_H h' j, hR]
  rcases lt_trichotomy (q j) (q' j) with hl | he | hg
  · exact absurd hH (H_lt (hθ j) (hγK j) (h.1.price_pos j) hl (reg h hβ j)).ne
  · exact he
  · exact absurd hH (H_lt (hθ j) (hγK j) (h'.1.price_pos j) hg (reg h' hβ j)).ne'

/-! ### Existence -/

theorem ext_eq_les (W : ℝ) (β γ q : J → ℝ) (hG : 0 < gsum γ q) (hR : 0 ≤ rest W γ q) (j : J) :
    extDemand W β γ q j = lesDemand W β γ q j := by
  unfold extDemand lesDemand
  have : 1 ≤ W / gsum γ q := by
    rw [le_div_iff₀ hG]; unfold rest at hR; linarith
  rw [min_eq_left this, max_eq_left hR, mul_one]

theorem gsum_pos [Nonempty J] {γ q : J → ℝ} (hγ : ∀ j, 0 < γ j) (hq : ∀ j, 0 < q j) :
    0 < gsum γ q :=
  Finset.sum_pos (fun k _ => mul_pos (hq k) (hγ k)) Finset.univ_nonempty

/-- **No equilibrium of the extended demand rations subsistence.** -/
theorem ext_regime [Nonempty J] {θ K : J → ℝ} (hθ : ∀ j, 0 < θ j) {W : ℝ} {β γ : J → ℝ}
    (hγ : ∀ j, 0 < γ j) (hγK : ∀ j, γ j < K j) (hsub : ∑ j, γ j ^ 2 / θ j ≤ W) {q : J → ℝ}
    (hm : MultiJoint θ K (extDemand W β γ) q) : 0 ≤ rest W γ q := by
  by_contra hneg
  push Not at hneg
  have hq := hm.price_pos
  have hG0 := gsum_pos hγ hq
  have hWG : W < gsum γ q := by unfold rest at hneg; linarith
  have hmin : min 1 (W / gsum γ q) = W / gsum γ q := min_eq_right ((div_le_one hG0).2 hWG.le)
  have hmax : max (rest W γ q) 0 = 0 := max_eq_right hneg.le
  have hlt : ∀ j, q j * γ j < γ j ^ 2 / θ j := by
    intro j
    have hfrac : W / gsum γ q < 1 := (div_lt_one hG0).2 hWG
    have hD : extDemand W β γ q j < γ j := by
      unfold extDemand
      rw [hmin, hmax, mul_zero, zero_div, add_zero]
      nlinarith [hγ j]
    rw [hm.clears j] at hD
    have hs : supplyAt (θ j) (K j) (q j) = θ j * q j := by
      have h2 : min (θ j * q j) (K j) < K j := by
        show supplyAt (θ j) (K j) (q j) < K j; linarith [hγK j]
      rcases min_lt_iff.1 h2 with h | h
      · exact min_eq_left h.le
      · exact absurd h (lt_irrefl _)
    rw [hs] at hD
    rw [lt_div_iff₀ (hθ j)]
    nlinarith [hγ j]
  have : gsum γ q < ∑ j, γ j ^ 2 / θ j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hlt j
  linarith

theorem gsum_continuous (γ : J → ℝ) : Continuous fun q : J → ℝ => gsum γ q := by
  unfold gsum
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

theorem ext_continuous [Nonempty J] (W : ℝ) (β γ : J → ℝ) (hγ : ∀ j, 0 < γ j) (lo hi : J → ℝ)
    (hlo : ∀ j, 0 < lo j) (j : J) : ContinuousOn (fun q => extDemand W β γ q j) (Icc lo hi) := by
  have qpos : ∀ q ∈ Icc lo hi, ∀ j, 0 < q j := fun q hq j => lt_of_lt_of_le (hlo j) (hq.1 j)
  have hgc := gsum_continuous γ
  have hr : Continuous fun q : J → ℝ => rest W γ q := continuous_const.sub hgc
  unfold extDemand
  exact ContinuousOn.add (continuousOn_const.mul (continuous_min.comp_continuousOn (continuousOn_const.prodMk
    (continuousOn_const.div hgc.continuousOn fun q hq => (gsum_pos hγ (qpos q hq)).ne'))))
    (ContinuousOn.div (continuousOn_const.mul (continuous_max.comp_continuousOn
      (hr.continuousOn.prodMk continuousOn_const)))
      (continuous_apply j).continuousOn fun q hq => (qpos q hq j).ne')

theorem ext_budget [Nonempty J] {W : ℝ} (hW : 0 < W) {β γ : J → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hβ1 : ∑ j, β j = 1) (hγ : ∀ j, 0 < γ j) {q : J → ℝ} (hq : ∀ j, 0 < q j) (j : J) :
    q j * extDemand W β γ q j ≤ W := by
  have hqj := hq j
  have hG := gsum_pos hγ hq
  have hterm : q j * γ j ≤ gsum γ q :=
    Finset.single_le_sum (f := fun k => q k * γ k)
      (fun k _ => mul_nonneg (hq k).le (hγ k).le) (mem_univ j)
  have hβj1 : β j ≤ 1 := hβ1 ▸ Finset.single_le_sum (fun k _ => hβ k) (mem_univ j)
  have hqγ : 0 ≤ q j * γ j := mul_nonneg hqj.le (hγ j).le
  have e : q j * extDemand W β γ q j =
      q j * γ j * min 1 (W / gsum γ q) + β j * max (rest W γ q) 0 := by
    unfold extDemand
    have := hqj.ne'
    field_simp
  rw [e]
  rcases le_or_gt 0 (rest W γ q) with hR | hR
  · rw [max_eq_left hR]
    have h1 : q j * γ j * min 1 (W / gsum γ q) ≤ q j * γ j :=
      mul_le_of_le_one_right hqγ (min_le_left _ _)
    have h2 : β j * rest W γ q ≤ rest W γ q := mul_le_of_le_one_left hR hβj1
    unfold rest at h2 ⊢
    linarith
  · rw [max_eq_right hR.le, mul_zero, add_zero]
    have h1 : q j * γ j * min 1 (W / gsum γ q) ≤ q j * γ j * (W / gsum γ q) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hqγ
    have h2 : q j * γ j * (W / gsum γ q) ≤ gsum γ q * (W / gsum γ q) :=
      mul_le_mul_of_nonneg_right hterm (div_nonneg hW.le hG.le)
    have h3 : gsum γ q * (W / gsum γ q) = W := by field_simp
    linarith

theorem ext_low [Nonempty J] {W : ℝ} (hW : 0 < W) {β γ : J → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hγ : ∀ j, 0 < γ j) {q hi : J → ℝ} (hq : ∀ j, 0 < q j) (hqhi : ∀ j, q j ≤ hi j) (j : J) :
    γ j * min 1 (W / gsum γ hi) ≤ extDemand W β γ q j := by
  have hG := gsum_pos hγ hq
  have hGle : gsum γ q ≤ gsum γ hi :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hqhi k) (hγ k).le
  have hmle : min 1 (W / gsum γ hi) ≤ min 1 (W / gsum γ q) :=
    min_le_min le_rfl (div_le_div_of_nonneg_left hW.le hG hGle)
  have h4 : γ j * min 1 (W / gsum γ hi) ≤ γ j * min 1 (W / gsum γ q) :=
    mul_le_mul_of_nonneg_left hmle (hγ j).le
  have h5 : 0 ≤ β j * max (rest W γ q) 0 / q j :=
    div_nonneg (mul_nonneg (hβ j) (le_max_right _ _)) (hq j).le
  unfold extDemand
  linarith

theorem hi_bounds {θ K : ℝ} (hθ : 0 < θ) (hK : 0 < K) {W : ℝ} (hW : 0 < W) :
    1 ≤ 1 + K / θ + W / K ∧ W ≤ (1 + K / θ + W / K) * supplyAt θ K (1 + K / θ + W / K) := by
  have a1 := div_nonneg hK.le hθ.le
  have a2 := div_nonneg hW.le hK.le
  refine ⟨by linarith, ?_⟩
  have hKθ : K ≤ θ * (1 + K / θ + W / K) := by
    have e1 : θ * (1 + K / θ + W / K) = θ + K + θ * (W / K) := by
      field_simp
    have := mul_nonneg hθ.le a2
    linarith
  have hs : supplyAt θ K (1 + K / θ + W / K) = K := min_eq_right hKθ
  rw [hs]
  have e2 : (1 + K / θ + W / K) * K = K + K / θ * K + W := by
    field_simp
  have := mul_nonneg a1 hK.le
  linarith

/-- **Existence.** -/
theorem les_exists [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W : ℝ}
    (hW : 0 < W) {β γ : J → ℝ} (hβ : ∀ j, 0 ≤ β j) (hβ1 : ∑ j, β j = 1) (hγ : ∀ j, 0 < γ j)
    (hγK : ∀ j, γ j < K j) (hsub : ∑ j, γ j ^ 2 / θ j ≤ W) : ∃ q, LESEq θ K W β γ q := by
  obtain ⟨hi, hhi⟩ : ∃ hi : J → ℝ, hi = fun j => 1 + K j / θ j + W / K j := ⟨_, rfl⟩
  have hhb : ∀ j, 1 ≤ hi j ∧ W ≤ hi j * supplyAt (θ j) (K j) (hi j) := fun j => by
    rw [hhi]; exact hi_bounds (hθ j) (hK j) hW
  have hhi0 : ∀ j, 0 < hi j := fun j => lt_of_lt_of_le one_pos (hhb j).1
  obtain ⟨mhi, hmhi⟩ : ∃ m : ℝ, m = min 1 (W / gsum γ hi) := ⟨_, rfl⟩
  have hmhi0 : 0 < mhi := hmhi ▸ lt_min one_pos (div_pos hW (gsum_pos hγ hhi0))
  obtain ⟨d, hd⟩ : ∃ d : J → ℝ, d = fun j => γ j * mhi / θ j := ⟨_, rfl⟩
  have hd0 : ∀ j, 0 < d j := fun j => by
    rw [hd]; exact div_pos (mul_pos (hγ j) hmhi0) (hθ j)
  have hθd : ∀ j, θ j * d j = γ j * mhi := fun j => by
    rw [hd]; field_simp [(hθ j).ne']
  obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (d jm) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min one_pos (hd0 jm)
  have hεd : ∀ j, ε ≤ d j := fun j => hε ▸ (min_le_right _ _).trans (hjm j (mem_univ j))
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hlh : (fun _ : J => ε) ≤ hi := fun j => hε1.trans (hhb j).1
  have qpos : ∀ q ∈ Icc (fun _ : J => ε) hi, ∀ j, 0 < q j := fun q hq j =>
    lt_of_lt_of_le hε0 (hq.1 j)
  obtain ⟨q, _, hm⟩ := multi_issue_exists θ K hθ hK (fun _ => ε) hi (fun _ => hε0) hlh W
    (extDemand W β γ) (ext_continuous W β γ hγ _ hi fun _ => hε0)
    (fun q hq j => ext_budget hW hβ hβ1 hγ (qpos q hq) j)
    (fun q hq j _ => by
      have h1 : supplyAt (θ j) (K j) ε ≤ θ j * ε := supply_le
      have h2 : θ j * ε ≤ θ j * d j := mul_le_mul_of_nonneg_left (hεd j) (hθ j).le
      have h3 := ext_low hW hβ hγ (qpos q hq) (fun k => hq.2 k) j
      rw [← hmhi, ← hθd j] at h3
      exact h1.trans (h2.trans h3))
    (fun j => (hhb j).2)
  have hR := ext_regime hθ hγ hγK hsub hm
  have hG := gsum_pos hγ hm.price_pos
  refine ⟨q, ⟨hm.price_pos, hm.firm_optimal, fun j => ?_, hm.funded⟩, hR⟩
  rw [← ext_eq_les W β γ q hG hR j]
  exact hm.clears j

/-- **Exactly one equilibrium.** -/
theorem les_exists_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W : ℝ} (hW : 0 < W) {β γ : J → ℝ} (hβ : ∀ j, 0 ≤ β j) (hβ1 : ∑ j, β j = 1)
    (hγ : ∀ j, 0 < γ j) (hγK : ∀ j, γ j < K j) (hsub : ∑ j, γ j ^ 2 / θ j ≤ W) :
    ∃! q, LESEq θ K W β γ q := by
  obtain ⟨q, hq⟩ := les_exists θ K hθ hK hW hβ hβ1 hγ hγK hsub
  exact ⟨q, hq, fun q' hq' => les_unique hθ hγK hβ (fun j => (hγ j).le) hq' hq⟩

/-! ### Boundary: subsistence at capacity -/

/-- **Two equilibria when subsistence uses all capacity (NEGATIVE).** -/
theorem les_two_equilibria :
    LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![1, 2] ∧
      LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![2, 1] ∧
      (![1, 2] : Fin 2 → ℝ) ≠ ![2, 1] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun he => by have := congrFun he 0; norm_num at this⟩
  · refine ⟨fun j => by fin_cases j <;> norm_num, fun j => supply_optimal one_pos one_pos
      (by fin_cases j <;> norm_num), fun j => ?_, fun j => funded one_pos one_pos
      (by fin_cases j <;> norm_num)⟩
    fin_cases j <;> norm_num [lesDemand, rest, gsum, supplyAt, Fin.sum_univ_two]
  · norm_num [rest, gsum, Fin.sum_univ_two]
  · refine ⟨fun j => by fin_cases j <;> norm_num, fun j => supply_optimal one_pos one_pos
      (by fin_cases j <;> norm_num), fun j => ?_, fun j => funded one_pos one_pos
      (by fin_cases j <;> norm_num)⟩
    fin_cases j <;> norm_num [lesDemand, rest, gsum, supplyAt, Fin.sum_univ_two]
  · norm_num [rest, gsum, Fin.sum_univ_two]

/-- **The same two prices are Stage 471's Leontief equilibria.** -/
theorem leontief_bridge :
    (LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![1, 2] ∧
      LESEq (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 3 (fun _ => 1 / 2) (fun _ => 1) ![2, 1]) ∧
    (MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![1, 2] ∧
      MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (cesDemand 3 0 (fun _ => 1)) ![2, 1]) :=
  ⟨⟨les_two_equilibria.1, les_two_equilibria.2.1⟩,
    ⟨CESComplementsUnique.leontief_two_equilibria.1,
      CESComplementsUnique.leontief_two_equilibria.2.1⟩⟩

end StoneGearyComplements

end

#print axioms StoneGearyComplements.les_spending
#print axioms StoneGearyComplements.les_cobb_douglas
#print axioms StoneGearyComplements.les_gross_complements
#print axioms StoneGearyComplements.les_not_grossSub
#print axioms StoneGearyComplements.supply_mono
#print axioms StoneGearyComplements.H_lt
#print axioms StoneGearyComplements.eq_H
#print axioms StoneGearyComplements.reg
#print axioms StoneGearyComplements.rest_not_lt
#print axioms StoneGearyComplements.les_unique
#print axioms StoneGearyComplements.ext_eq_les
#print axioms StoneGearyComplements.gsum_pos
#print axioms StoneGearyComplements.ext_regime
#print axioms StoneGearyComplements.gsum_continuous
#print axioms StoneGearyComplements.ext_continuous
#print axioms StoneGearyComplements.ext_budget
#print axioms StoneGearyComplements.ext_low
#print axioms StoneGearyComplements.hi_bounds
#print axioms StoneGearyComplements.les_exists
#print axioms StoneGearyComplements.les_exists_unique
#print axioms StoneGearyComplements.les_two_equilibria
#print axioms StoneGearyComplements.leontief_bridge
