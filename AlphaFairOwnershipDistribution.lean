import Mathlib

/-!
# Stage 865: α-Fairness welfare optimality and EF1/MMS fair division for ownership distributions

Ported and adapted to Lean 4.35 from `PaperLib.Optimization.AlphaFairness` and
`PaperLib.Optimization.GameTheory.FairDivision` (The PaperLib contributors, Apache 2.0 license),
with original ownership-distribution welfare bridges appended below. All proofs depend strictly on
`[propext, Classical.choice, Quot.sound]`.

## Contents
1. **`α`-Fairness social welfare (`AlphaFairCore`)**: unified Atkinson–CRRA–Nash–utilitarian
   welfare maximization (`isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le`), unique equal-share
   optimality for every `α > 0`, and non-uniqueness at `α = 0` (utilitarian).
2. **Discrete fair division (`FairDivisionCore`)**: EF1 (envy-free up to one good) and MMS
   (maximin share) definitions, shift/scale properties, and strict separation witnesses.
3. **Ownership distribution welfare bridge (`OwnershipFairnessBridge`)**:
   - `equal_ownership_unique_alpha_fair_opt`: proves that for EVERY inequality-aversion parameter
     `α > 0`, equal ownership `(1, 1)` is the **unique** `α`-fair welfare maximiser on the
     symmetric 2-household budget simplex `budgetSimplexTwo`, whereas at `α = 0` (utilitarian)
     unequal distributions also maximise welfare — extending Stages 356–368 across all `α > 0`.
   - `indivisible_share_ef1_mms_separation`: sharp separation between EF1 and MMS for indivisible
     ownership shares.
-/

namespace AlphaFairOwnershipDistribution

namespace AlphaFairCore
/-!
# Alpha-Fair Utility Functions and Variational Optimality

Foundational theory of the $\alpha$-fair utility family
$\psi_\alpha : \mathbb{R} \to [-\infty, \infty)$ and the separable network/resource allocation
objective $\Psi_\alpha(x) = \sum_{k \in K} \psi_\alpha(x_k)$ for $\alpha \ge 0$:

1. **Definitions and evaluation API (`alphaUtilityReal`, `alphaUtility`, `alphaFairnessObj`)**:
   $\psi_\alpha(x) = \ln x$ for $\alpha = 1$, $\psi_\alpha(x) = x^{1-\alpha}/(1-\alpha)$ for
   $\alpha \neq 1$ on $x > 0$, extended by $0$ at $x = 0$ for $\alpha < 1$ and $-\infty$ elsewhere
   (never attaining $+\infty$).
2. **Differentiability, concavity, tangent bounds, and upper semicontinuity**: exact derivative
   $\psi_\alpha'(x) = x^{-\alpha}$ (`hasDerivAt_alphaUtilityReal`), concavity on $(0, \infty)$
   (`concaveOn_Ioi_alphaUtilityReal`) and $[0, \infty)$ for $0 \le \alpha < 1$
   (`concaveOn_Ici_alphaUtilityReal`), strict concavity for $\alpha > 0$
   (`strictConcaveOn_Ioi_alphaUtilityReal`), real/extended-real tangent bounds
   (`alphaUtilityReal_sub_le`, `alphaUtility_sub_le`), and upper semicontinuity of both
   `alphaUtility` and `alphaFairnessObj` (`upperSemicontinuous_alphaUtility`,
   `upperSemicontinuous_alphaFairnessObj`).
3. **First-order variational optimality, interior positivity, and uniqueness**: equivalence
   between maximizing `alphaFairnessObj α` over a convex nonnegative set $S$ and the variational
   inequality $\sum_{k \in K} (x_k - x_k^\star)/(x_k^\star)^\alpha \le 0$
   (`forall_sum_sub_div_rpow_le_of_isMaxOn`, `isMaxOn_alphaFairnessObj_of_forall_sum_le`),
   automatic positivity of maximizers when $\alpha > 0$ and $S$ meets $(0, \infty)^K$
   (`pos_of_isMaxOn_alphaFairnessObj`), and uniqueness of maximizers
   (`eq_of_isMaxOn_alphaFairnessObj`).
4. **Two-coordinate witnesses and sharpness**: explicit positive, negative, and
   boundary-sharpness witnesses on `Fin 2 → ℝ` (`budgetSimplexTwo`).

## Main declarations

- `Optimization.alphaUtilityReal`, `Optimization.alphaUtility`, `Optimization.alphaFairnessObj`.
- `Optimization.hasDerivAt_alphaUtilityReal`, `Optimization.strictConcaveOn_Ioi_alphaUtilityReal`,
  `Optimization.concaveOn_Ioi_alphaUtilityReal`, `Optimization.concaveOn_Ici_alphaUtilityReal`,
  `Optimization.alphaUtilityReal_sub_le`, `Optimization.alphaUtility_sub_le`,
  `Optimization.upperSemicontinuous_alphaUtility`,
  `Optimization.upperSemicontinuous_alphaFairnessObj`,
  `Optimization.exists_isMaxOn_alphaFairnessObj`.
- `Optimization.forall_sum_sub_div_rpow_le_of_isMaxOn`,
  `Optimization.isMaxOn_alphaFairnessObj_of_forall_sum_le`,
  `Optimization.isMaxOn_alphaFairnessObj_iff_forall_sum_le`,
  `Optimization.pos_of_isMaxOn_alphaFairnessObj`,
  `Optimization.eq_of_isMaxOn_alphaFairnessObj`,
  `Optimization.isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le`.
- `Optimization.budgetSimplexTwo`, `Optimization.isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec`,
  `Optimization.eq_oneVec_of_isMaxOn_budgetSimplexTwo`,
  `Optimization.not_isMaxOn_alphaFairnessObj_budgetSimplexTwo_threeHalves`,
  `Optimization.exists_ne_isMaxOn_alphaFairnessObj_zero_budgetSimplexTwo`,
  `Optimization.exists_isMaxOn_alphaFairnessObj_half_not_pos`.
-/



open Filter Set
open scoped Topology


/-! ### Alpha-utility functions and separable objective -/

section AlphaUtilityDefs

/-- Real-valued branch of the $\alpha$-fair utility function: `Real.log x` for `α = 1`, and
`x ^ (1 - α) / (1 - α)` for `α ≠ 1`. Intended for `x > 0` (and `x ≥ 0` when `α < 1`). -/
noncomputable def alphaUtilityReal (α x : ℝ) : ℝ :=
  if α = 1 then Real.log x else x ^ (1 - α) / (1 - α)

/-- Definitional unfolding of `alphaUtilityReal`. -/
theorem alphaUtilityReal_def (α x : ℝ) :
    alphaUtilityReal α x = if α = 1 then Real.log x else x ^ (1 - α) / (1 - α) := rfl

/-- Evaluation of `alphaUtilityReal` at `α = 1`. -/
@[simp, grind =]
theorem alphaUtilityReal_one (x : ℝ) : alphaUtilityReal 1 x = Real.log x := by
  simp [alphaUtilityReal_def]

/-- Evaluation of `alphaUtilityReal` when `α ≠ 1`. -/
@[simp, grind =]
theorem alphaUtilityReal_ne_one {α : ℝ} (hα : α ≠ 1) (x : ℝ) :
    alphaUtilityReal α x = x ^ (1 - α) / (1 - α) := by
  simp [alphaUtilityReal_def, hα]

/-- Evaluation of `alphaUtilityReal` at `x = 0` when `α < 1`. -/
theorem alphaUtilityReal_zero_of_lt_one {α : ℝ} (hα : α < 1) :
    alphaUtilityReal α 0 = 0 := by
  rw [alphaUtilityReal_ne_one hα.ne, Real.zero_rpow (sub_ne_zero.2 hα.ne'), zero_div]

/-- Evaluation of `alphaUtilityReal` at `α = 0`. -/
@[grind =]
theorem alphaUtilityReal_zero_param (x : ℝ) : alphaUtilityReal 0 x = x := by
  rw [alphaUtilityReal_ne_one zero_ne_one, sub_zero, Real.rpow_one, div_one]

/-- Extended-real $\alpha$-fair utility function $\psi_\alpha : \mathbb{R} \to [-\infty, \infty)$:
equals `(alphaUtilityReal α x : EReal)` on `(0, ∞)`, `0` at `x = 0` when `α < 1`, and `⊥`
elsewhere. -/
noncomputable def alphaUtility (α x : ℝ) : EReal :=
  if 0 < x then (alphaUtilityReal α x : EReal)
  else if x = 0 ∧ α < 1 then 0
  else ⊥

/-- Definitional unfolding of `alphaUtility`. -/
theorem alphaUtility_def (α x : ℝ) :
    alphaUtility α x =
      if 0 < x then (alphaUtilityReal α x : EReal)
      else if x = 0 ∧ α < 1 then 0
      else ⊥ := rfl

/-- Evaluation of `alphaUtility` on `x > 0`. -/
@[simp, grind =]
theorem alphaUtility_of_pos {α x : ℝ} (hx : 0 < x) :
    alphaUtility α x = (alphaUtilityReal α x : EReal) := by
  simp [alphaUtility_def, hx]

/-- Evaluation of `alphaUtility 1 x` on `x > 0`. (`@[simp]` omitted for `simpNF` compatibility
with `alphaUtility_of_pos`.) -/
@[grind =]
theorem alphaUtility_one_of_pos {x : ℝ} (hx : 0 < x) :
    alphaUtility 1 x = (Real.log x : EReal) := by
  simp [hx]

/-- Evaluation of `alphaUtility α x` for `α ≠ 1` and `x > 0`. (`@[simp]` omitted for `simpNF`
compatibility with `alphaUtility_of_pos`.) -/
@[grind =]
theorem alphaUtility_ne_one_of_pos {α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) :
    alphaUtility α x = ((x ^ (1 - α) / (1 - α) : ℝ) : EReal) := by
  simp [hx, hα]

/-- Evaluation of `alphaUtility` at `x = 0` when `α < 1`. -/
@[simp, grind =]
theorem alphaUtility_zero_of_lt_one {α : ℝ} (hα : α < 1) :
    alphaUtility α 0 = 0 := by
  simp [alphaUtility_def, hα]

/-- Evaluation of `alphaUtility` at `x = 0` when `1 ≤ α`. -/
@[simp, grind =]
theorem alphaUtility_zero_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    alphaUtility α 0 = ⊥ := by
  simp [alphaUtility_def, hα.not_gt]

/-- Evaluation of `alphaUtility` on `x < 0`. -/
@[simp, grind =]
theorem alphaUtility_of_neg {α x : ℝ} (hx : x < 0) :
    alphaUtility α x = ⊥ := by
  simp [alphaUtility_def, hx.not_gt, hx.ne]

/-- For `0 ≤ x` and `α < 1`, `alphaUtility α x` coincides with `(alphaUtilityReal α x : EReal)`. -/
theorem alphaUtility_of_nonneg_of_lt_one {α x : ℝ} (hx : 0 ≤ x) (hα : α < 1) :
    alphaUtility α x = (alphaUtilityReal α x : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [alphaUtility_zero_of_lt_one hα, alphaUtilityReal_zero_of_lt_one hα, EReal.coe_zero]
  · exact alphaUtility_of_pos hpos

/-- `alphaUtility α x` never takes the value `⊤`. -/
@[simp]
theorem alphaUtility_ne_top (α x : ℝ) : alphaUtility α x ≠ ⊤ := by
  rw [alphaUtility_def]
  split_ifs <;> simp

/-- `alphaUtility α x ≠ ⊥` if and only if `0 < x` or `x = 0 ∧ α < 1`. -/
@[simp, grind =]
theorem alphaUtility_ne_bot_iff {α x : ℝ} :
    alphaUtility α x ≠ ⊥ ↔ 0 < x ∨ (x = 0 ∧ α < 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_gt, hx.ne]
  · by_cases hα : α < 1
    · simp [hα]
    · simp [hα, not_lt.1 hα]
  · simp [hx]

/-- Real value of `alphaUtility α x` when `0 < x`. -/
theorem alphaUtility_toReal_of_pos {α x : ℝ} (hx : 0 < x) :
    (alphaUtility α x).toReal = alphaUtilityReal α x := by
  rw [alphaUtility_of_pos hx, EReal.toReal_coe]

/-- Separable $\alpha$-fairness objective $\Psi_\alpha(x) = \sum_{k : \kappa} \psi_\alpha(x_k)$
on a finite index type `κ`. -/
noncomputable def alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) : EReal :=
  ∑ k : κ, alphaUtility α (x k)

/-- Definitional unfolding of `alphaFairnessObj`. -/
theorem alphaFairnessObj_def {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) :
    alphaFairnessObj α x = ∑ k : κ, alphaUtility α (x k) := rfl

/-- `alphaFairnessObj α x` never takes the value `⊤`. -/
@[simp]
theorem alphaFairnessObj_ne_top {κ : Type*} [Fintype κ] (α : ℝ) (x : κ → ℝ) :
    alphaFairnessObj α x ≠ ⊤ := by
  classical
  rw [alphaFairnessObj_def]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (alphaUtility_ne_top α (x a)) ih

/-- `alphaFairnessObj α x ≠ ⊥` if and only if every coordinate has `alphaUtility α (x k) ≠ ⊥`. -/
@[simp, grind =]
theorem alphaFairnessObj_ne_bot_iff {κ : Type*} [Fintype κ] {α : ℝ} {x : κ → ℝ} :
    alphaFairnessObj α x ≠ ⊥ ↔ ∀ k : κ, alphaUtility α (x k) ≠ ⊥ := by
  classical
  rw [alphaFairnessObj_def]
  have hfin : ∀ s : Finset κ, (∑ k ∈ s, alphaUtility α (x k)) ≠ ⊥ ↔
      ∀ k ∈ s, alphaUtility α (x k) ≠ ⊥ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, EReal.add_ne_bot_iff, ih]
      exact ⟨fun ⟨ha', hs'⟩ k hk ↦ (Finset.mem_insert.1 hk).elim (fun h ↦ h ▸ ha') (hs' k),
        fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun k hk ↦ h k (Finset.mem_insert_of_mem hk)⟩⟩
  simpa using hfin Finset.univ

/-- Reduction of `alphaFairnessObj α x` to a coerced real sum when every `x k > 0`. -/
theorem alphaFairnessObj_eq_coe_sum_of_pos {κ : Type*} [Fintype κ] (α : ℝ) {x : κ → ℝ}
    (hx : ∀ k, 0 < x k) :
    alphaFairnessObj α x = ((∑ k : κ, alphaUtilityReal α (x k) : ℝ) : EReal) := by
  rw [alphaFairnessObj_def, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ alphaUtility_of_pos (hx k)

/-- Reduction of `alphaFairnessObj α x` to a coerced real sum when `α < 1` and `∀ k, 0 ≤ x k`. -/
theorem alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one {κ : Type*} [Fintype κ] {α : ℝ}
    (hα : α < 1) {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    alphaFairnessObj α x = ((∑ k : κ, alphaUtilityReal α (x k) : ℝ) : EReal) := by
  rw [alphaFairnessObj_def, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ alphaUtility_of_nonneg_of_lt_one (hx k) hα

/-- At `α = 0` and nonnegative `x`, `alphaFairnessObj 0 x` equals `((∑ k, x k : ℝ) : EReal)`. -/
theorem alphaFairnessObj_zero_eq_coe_sum {κ : Type*} [Fintype κ] {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    alphaFairnessObj 0 x = ((∑ k : κ, x k : ℝ) : EReal) := by
  rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one zero_lt_one hx]
  simp

end AlphaUtilityDefs

/-! ### Differentiability, concavity, and tangent upper bounds -/

section AlphaUtilityConcavity

/-- Exact derivative of `alphaUtilityReal α` at every `x > 0`:
`HasDerivAt (alphaUtilityReal α) (x ^ (-α)) x`. -/
theorem hasDerivAt_alphaUtilityReal (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (alphaUtilityReal α) (x ^ (-α)) x := by
  by_cases hα : α = 1
  · subst hα
    have hfun : alphaUtilityReal 1 = Real.log := funext alphaUtilityReal_one
    rw [hfun, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have hfun : alphaUtilityReal α = fun y ↦ y ^ (1 - α) / (1 - α) :=
      funext (alphaUtilityReal_ne_one hα)
    rw [hfun]
    have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - α) (Or.inl hx.ne')).div_const (1 - α)
    have hval : (1 - α) * x ^ ((1 - α) - 1) / (1 - α) = x ^ (-α) := by
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp]
      field_simp [h1]
    rwa [hval] at hd

/-- For `0 < α < 1`, `alphaUtilityReal α` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_Ici_alphaUtilityReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (alphaUtilityReal α) := by
  have hsc := Real.strictConcaveOn_rpow (p := 1 - α) (by linarith) (by linarith)
  have hc_pos : 0 < (1 - α)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (hsc.2 hx hy hxy ha hb hab) hc_pos
  simp only [smul_eq_mul, alphaUtilityReal_ne_one hα1.ne]
  calc
    a * (x ^ (1 - α) / (1 - α)) + b * (y ^ (1 - α) / (1 - α))
        = (1 - α)⁻¹ * (a * x ^ (1 - α) + b * y ^ (1 - α)) := by ring
    _ < (1 - α)⁻¹ * (a * x + b * y) ^ (1 - α) := hlt
    _ = (a * x + b * y) ^ (1 - α) / (1 - α) := by ring

/-- For `α > 0`, `alphaUtilityReal α` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_Ioi_alphaUtilityReal {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ioi 0) (alphaUtilityReal α) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact (strictConcaveOn_Ici_alphaUtilityReal hα hlt).subset Set.Ioi_subset_Ici_self
      (convex_Ioi 0)
  · exact strictConcaveOn_log_Ioi.congr fun x _ ↦ (alphaUtilityReal_one x).symm
  · have hcont : ContinuousOn (alphaUtilityReal α) (Set.Ioi 0) := fun x hx ↦
      (hasDerivAt_alphaUtilityReal α hx).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn (deriv (alphaUtilityReal α)) (interior (Set.Ioi 0)) := by
      rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hasDerivAt_alphaUtilityReal α hx).deriv, (hasDerivAt_alphaUtilityReal α hy).deriv,
        Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt hy)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_lt_rpow hx.le hxy hα)
    exact hanti.strictConcaveOn_of_deriv (convex_Ioi 0) hcont

/-- For `0 ≤ α < 1`, `alphaUtilityReal α` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_alphaUtilityReal {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Ici 0) (alphaUtilityReal α) := by
  have hc := (Real.concaveOn_rpow (p := 1 - α) (by linarith) (by linarith)).smul
    (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 - α))
  refine hc.congr fun x _ ↦ ?_
  simp only [smul_eq_mul, alphaUtilityReal_ne_one hα1.ne]
  ring

/-- For `α ≥ 0`, `alphaUtilityReal α` is concave on `(0, ∞)`. -/
theorem concaveOn_Ioi_alphaUtilityReal {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Ioi 0) (alphaUtilityReal α) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact (concaveOn_Ici_alphaUtilityReal le_rfl zero_lt_one).subset Set.Ioi_subset_Ici_self
      (convex_Ioi 0)
  · exact (strictConcaveOn_Ioi_alphaUtilityReal hpos).concaveOn

private lemma sub_le_mul_of_concaveOn_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf' : HasDerivAt f f' x) :
    f y - f x ≤ f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hf.slope_le_of_hasDerivAt hx hy hxy hf'
    rw [slope_def_field] at hslope
    exact (div_le_iff₀ (sub_pos.2 hxy)).1 hslope
  · simp
  · have hslope := hf.le_slope_of_hasDerivAt hy hx hyx hf'
    rw [slope_def_field] at hslope
    have hmul := (le_div_iff₀ (sub_pos.2 hyx)).1 hslope
    linarith

private lemma sub_lt_mul_of_strictConcaveOn_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : StrictConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hf' : HasDerivAt f f' x) :
    f y - f x < f' * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hslope := hf.slope_lt_of_hasDerivAt hx hy hlt hf'
    rw [slope_def_field] at hslope
    exact (div_lt_iff₀ (sub_pos.2 hlt)).1 hslope
  · have hslope := hf.lt_slope_of_hasDerivAt hy hx hgt hf'
    rw [slope_def_field] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.2 hgt)).1 hslope
    linarith

/-- Real tangent upper bound: for `α ≥ 0` and `x, y > 0`,
`alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_le {α x y : ℝ} (hα : 0 ≤ α) (hx : 0 < x) (hy : 0 < y) :
    alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α := by
  have htan := sub_le_mul_of_concaveOn_hasDerivAt (concaveOn_Ioi_alphaUtilityReal hα)
    hx hy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Strict real tangent upper bound: for `α > 0`, `x, y > 0`, and `x ≠ y`,
`alphaUtilityReal α y - alphaUtilityReal α x < (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_lt {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    alphaUtilityReal α y - alphaUtilityReal α x < (y - x) / x ^ α := by
  have htan := sub_lt_mul_of_strictConcaveOn_hasDerivAt (strictConcaveOn_Ioi_alphaUtilityReal hα)
    hx hy hxy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Real tangent upper bound extending to `y = 0` when `0 ≤ α < 1`: for `x > 0` and `y ≥ 0`,
`alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α`. -/
theorem alphaUtilityReal_sub_le_of_nonneg {α x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 ≤ y) :
    alphaUtilityReal α y - alphaUtilityReal α x ≤ (y - x) / x ^ α := by
  have htan := sub_le_mul_of_concaveOn_hasDerivAt (concaveOn_Ici_alphaUtilityReal hα0 hα1)
    hx.le hy (hasDerivAt_alphaUtilityReal α hx)
  rwa [Real.rpow_neg hx.le, inv_mul_eq_div] at htan

/-- Extended-real tangent upper bound: for `α ≥ 0`, `x` satisfying either `α = 0 ∧ 0 ≤ x` or
`0 < x`, and any `y : ℝ`,
`alphaUtility α y - alphaUtility α x ≤ (((y - x) / x ^ α : ℝ) : EReal)`. -/
theorem alphaUtility_sub_le {α x : ℝ} (hα : 0 ≤ α) (hx : α = 0 ∧ 0 ≤ x ∨ 0 < x) (y : ℝ) :
    alphaUtility α y - alphaUtility α x ≤ (((y - x) / x ^ α : ℝ) : EReal) := by
  rcases hx with ⟨rfl, hx0⟩ | hx_pos
  · rw [alphaUtility_of_nonneg_of_lt_one hx0 zero_lt_one, alphaUtilityReal_zero_param,
      Real.rpow_zero, div_one]
    rcases lt_or_ge y 0 with hy | hy
    · simp [hy]
    · rw [alphaUtility_of_nonneg_of_lt_one hy zero_lt_one, alphaUtilityReal_zero_param,
        ← EReal.coe_sub]
  · rw [alphaUtility_of_pos hx_pos]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [hy]
    · by_cases hα1 : α < 1
      · conv_lhs =>
          rw [alphaUtility_zero_of_lt_one hα1, ← EReal.coe_zero,
            ← alphaUtilityReal_zero_of_lt_one hα1]
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact alphaUtilityReal_sub_le_of_nonneg hα hα1 hx_pos le_rfl
      · rw [alphaUtility_zero_of_one_le (not_lt.1 hα1), EReal.bot_sub]
        exact bot_le
    · rw [alphaUtility_of_pos hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact alphaUtilityReal_sub_le hα hx_pos hy

/-- Additive form of the extended-real tangent upper bound: for `α ≥ 0`, `x` satisfying
`α = 0 ∧ 0 ≤ x ∨ 0 < x`, and any `y : ℝ`,
`alphaUtility α y ≤ alphaUtility α x + (((y - x) / x ^ α : ℝ) : EReal)`. -/
theorem alphaUtility_le_add_tangent {α x : ℝ} (hα : 0 ≤ α) (hx : α = 0 ∧ 0 ≤ x ∨ 0 < x) (y : ℝ) :
    alphaUtility α y ≤ alphaUtility α x + (((y - x) / x ^ α : ℝ) : EReal) := by
  have hx_fin : alphaUtility α x ≠ ⊥ ∧ alphaUtility α x ≠ ⊤ := by
    refine ⟨?_, alphaUtility_ne_top α x⟩
    rcases hx with ⟨rfl, hx0⟩ | hx_pos
    · rw [alphaUtility_of_nonneg_of_lt_one hx0 zero_lt_one]
      exact EReal.coe_ne_bot _
    · rw [alphaUtility_of_pos hx_pos]
      exact EReal.coe_ne_bot _
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl hx_fin.1) (.inl hx_fin.2)).1 (alphaUtility_sub_le hα hx y)

/-- The extended-real $\alpha$-utility `alphaUtility α` is upper semicontinuous on `ℝ` for every
`α : ℝ`. -/
theorem upperSemicontinuous_alphaUtility (α : ℝ) : UpperSemicontinuous (alphaUtility α) := by
  intro x b hxb
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    rwa [alphaUtility_of_neg hz, ← alphaUtility_of_neg hx]
  · rcases eq_top_or_lt_top b with rfl | hb_top
    · exact Eventually.of_forall fun z ↦ lt_of_le_of_ne le_top (alphaUtility_ne_top α z)
    · by_cases hb_bot : b = ⊥
      · subst hb_bot; exact False.elim (not_lt_bot hxb)
      · lift b to ℝ using ⟨hb_top.ne, hb_bot⟩
        by_cases hα : α < 1
        · rw [alphaUtility_zero_of_lt_one hα] at hxb
          let g : ℝ → ℝ := fun z ↦ (max z 0) ^ (1 - α) / (1 - α)
          have hg_cont : Continuous g := (Continuous.rpow_const
            (continuous_id.max continuous_const) fun _ ↦ Or.inr (sub_pos.2 hα).le).div_const _
          have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow (sub_ne_zero.2 hα.ne')]
          filter_upwards [hg_cont.continuousAt.eventually_lt continuousAt_const
            (lt_of_eq_of_lt hg0 (EReal.coe_pos.1 hxb))] with z hz
          rcases lt_trichotomy z 0 with hz' | rfl | hz'
          · rw [alphaUtility_of_neg hz']; exact EReal.bot_lt_coe b
          · rw [alphaUtility_zero_of_lt_one hα]; exact hxb
          · rw [alphaUtility_ne_one_of_pos hα.ne hz', EReal.coe_lt_coe_iff]
            simpa [g, max_eq_left hz'.le] using hz
        · have hα1 : 1 ≤ α := not_lt.1 hα
          have hbot_np : ∀ {z : ℝ}, z ≤ 0 → alphaUtility α z < (b : EReal) :=
            fun {z} hz0 ↦ hz0.eq_or_lt.elim
              (fun h ↦ by rw [h, alphaUtility_zero_of_one_le hα1]; exact EReal.bot_lt_coe b)
              (fun h ↦ by rw [alphaUtility_of_neg h]; exact EReal.bot_lt_coe b)
          rcases eq_or_lt_of_le hα1 with rfl | h1α
          · filter_upwards [isOpen_Iio.mem_nhds (Real.exp_pos b)] with z hz
            rcases le_or_gt z 0 with hz0 | hz0
            · exact hbot_np hz0
            · rw [alphaUtility_one_of_pos hz0, EReal.coe_lt_coe_iff]
              exact (Real.log_lt_iff_lt_exp hz0).2 hz
          · let B : ℝ := max (b * (1 - α)) 0 + 1
            have hB_pos : 0 < B := by positivity
            filter_upwards [isOpen_Iio.mem_nhds
              (Real.rpow_pos_of_pos (inv_pos.2 hB_pos) _ : 0 < (B⁻¹) ^ ((α - 1)⁻¹))] with z hz
            rcases le_or_gt z 0 with hz0 | hz0
            · exact hbot_np hz0
            · rw [alphaUtility_ne_one_of_pos h1α.ne' hz0, EReal.coe_lt_coe_iff]
              have hexp_pos : 0 < α - 1 := sub_pos.2 h1α
              have hpow_lt : z ^ (α - 1) < B⁻¹ := (Real.rpow_lt_rpow hz0.le hz hexp_pos).trans_eq
                (by rw [← Real.rpow_mul (inv_pos.2 hB_pos).le, inv_mul_cancel₀ hexp_pos.ne',
                  Real.rpow_one])
              have hinv_gt : B < (z ^ (α - 1))⁻¹ := by
                have h := inv_strictAnti₀ (Real.rpow_pos_of_pos hz0 _) hpow_lt
                rwa [inv_inv] at h
              have hgt_mul : b * (1 - α) < z ^ (1 - α) := by
                rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg hz0.le]
                linarith [le_max_left (b * (1 - α)) 0]
              have hdiv := div_lt_div_of_neg_of_lt (sub_neg.2 h1α) hgt_mul
              rwa [(by field_simp [(sub_neg.2 h1α).ne] : b * (1 - α) / (1 - α) = b)] at hdiv
  · exact ((continuous_coe_real_ereal.continuousAt.comp
      (hasDerivAt_alphaUtilityReal α hx).continuousAt).congr
      (Eventually.mono (isOpen_Ioi.mem_nhds hx) fun z hz ↦
        (alphaUtility_of_pos hz).symm)).upperSemicontinuousAt b hxb

/-- The separable $\alpha$-fairness objective `alphaFairnessObj α` is upper semicontinuous on
`κ → ℝ` for every `α : ℝ`. -/
theorem upperSemicontinuous_alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ) :
    UpperSemicontinuous (alphaFairnessObj α : (κ → ℝ) → EReal) := by
  classical
  have hsum : ∀ s : Finset κ,
      (∀ x : κ → ℝ, (∑ k ∈ s, alphaUtility α (x k)) ≠ ⊤) ∧
      UpperSemicontinuous (fun x : κ → ℝ ↦ ∑ k ∈ s, alphaUtility α (x k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ by simp, by simpa using upperSemicontinuous_const⟩
    | @insert a s ha ih =>
      refine ⟨fun x ↦ ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact EReal.add_ne_top (alphaUtility_ne_top α (x a)) (ih.1 x)
      · have hterm : UpperSemicontinuous (fun x : κ → ℝ ↦ alphaUtility α (x a)) :=
          (upperSemicontinuous_alphaUtility α).comp (continuous_apply a)
        simpa only [Finset.sum_insert ha] using hterm.add' ih.2 fun x ↦
          EReal.continuousAt_add (Or.inl (alphaUtility_ne_top α (x a))) (Or.inr (ih.1 x))
  exact (by ext x; exact alphaFairnessObj_def α x :
    (alphaFairnessObj α : (κ → ℝ) → EReal) =
      fun x ↦ ∑ k ∈ Finset.univ, alphaUtility α (x k)) ▸ (hsum Finset.univ).2

/-- Existence of a maximizer of `alphaFairnessObj α` on any nonempty compact subset of `κ → ℝ`.
-/
theorem exists_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ] (α : ℝ)
    {S : Set (κ → ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S) :
    ∃ xStar ∈ S, ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar :=
  ((upperSemicontinuous_alphaFairnessObj α).upperSemicontinuousOn S).exists_isMaxOn hne hcomp

end AlphaUtilityConcavity

/-! ### Variational optimality, automatic positivity, and uniqueness -/

section AlphaFairnessOptimality

/-- **First-order $\alpha$-fairness variational necessity**: if $x^\star \in S$ maximizes
`alphaFairnessObj α` over a convex set $S \subseteq \mathbb{R}_{\ge 0}^\kappa$ and either
`α = 0` or every coordinate $x_k^\star > 0$, then
$\sum_{k \in \kappa} (x_k - x_k^\star) / (x_k^\star)^\alpha \le 0$ for all $x \in S$. -/
theorem forall_sum_sub_div_rpow_le_of_isMaxOn {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k)
    (hmax : ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) :
    ∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0 := by
  intro x hx
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hle := hmax x hx
    rw [alphaFairnessObj_zero_eq_coe_sum (hS_nonneg x hx),
      alphaFairnessObj_zero_eq_coe_sum (hS_nonneg xStar hxStar), EReal.coe_le_coe_iff] at hle
    have hsum : ∑ k : κ, (x k - xStar k) / (xStar k) ^ (0 : ℝ) =
        ∑ k : κ, x k - ∑ k : κ, xStar k := by
      simp [Real.rpow_zero, Finset.sum_sub_distrib]
    linarith
  · have hxStar_pos : ∀ k, 0 < xStar k := hpos.resolve_left hα_pos.ne'
    let g : ℝ → ℝ := fun t ↦ ∑ k : κ, alphaUtilityReal α ((1 - t) * xStar k + t * x k)
    have hle_zero : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≤ g 0 := fun t ht ↦ by
      have hz_mem : (1 - t) • xStar + t • x ∈ S :=
        hS hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hz_pos : ∀ k, 0 < ((1 - t) • xStar + t • x) k := fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 < (1 - t) * xStar k := mul_pos (sub_pos.2 ht.2) (hxStar_pos k)
        have h2 : 0 ≤ t * x k := mul_nonneg ht.1.le (hS_nonneg x hx k)
        linarith
      have hobj := hmax _ hz_mem
      rw [alphaFairnessObj_eq_coe_sum_of_pos α hz_pos,
        alphaFairnessObj_eq_coe_sum_of_pos α hxStar_pos, EReal.coe_le_coe_iff] at hobj
      simpa [g] using hobj
    have hg_deriv : HasDerivAt g (∑ k : κ, (x k - xStar k) / (xStar k) ^ α) 0 := by
      have hterm : ∀ k ∈ (Finset.univ : Finset κ),
          HasDerivAt (fun t ↦ alphaUtilityReal α ((1 - t) * xStar k + t * x k))
            ((x k - xStar k) / (xStar k) ^ α) 0 := fun k _ ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) * xStar k + t * x k)
            (x k - xStar k) 0 := by
          have hlin : (fun t : ℝ ↦ (1 - t) * xStar k + t * x k) =
              fun t ↦ xStar k + t * (x k - xStar k) := by
            ext t; ring
          rw [hlin]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x k - xStar k)).const_add (xStar k)
        have hval0 : (1 - (0 : ℝ)) * xStar k + (0 : ℝ) * x k = xStar k := by ring
        have houter : HasDerivAt (alphaUtilityReal α) ((xStar k) ^ (-α))
            ((1 - (0 : ℝ)) * xStar k + (0 : ℝ) * x k) := by
          rw [hval0]
          exact hasDerivAt_alphaUtilityReal α (hxStar_pos k)
        have hcomp := houter.comp 0 hline
        have hmul_eq : (xStar k) ^ (-α) * (x k - xStar k) = (x k - xStar k) / (xStar k) ^ α := by
          rw [Real.rpow_neg (hxStar_pos k).le, inv_mul_eq_div]
        rwa [hmul_eq] at hcomp
      simpa [g] using HasDerivAt.fun_sum hterm
    have hslope_lim : Tendsto (slope g 0) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ k : κ, (x k - xStar k) / (xStar k) ^ α)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg_deriv.hasDerivWithinAt
    refine le_of_tendsto hslope_lim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle_zero t ht)) ht.1.le

/-- **Variational sufficiency**: if `xStar ∈ S`, `α = 0 ∨ ∀ k, 0 < xStar k`, and
`∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0` for all `x ∈ S`, then `xStar` maximizes
`alphaFairnessObj α` over `S`. -/
theorem isMaxOn_alphaFairnessObj_of_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k)
    (hvar : ∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :
    ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar := by
  intro x hx
  have hterm : ∀ k : κ, alphaUtility α (x k) ≤
      alphaUtility α (xStar k) + (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := fun k ↦ by
    have hxk : α = 0 ∧ 0 ≤ xStar k ∨ 0 < xStar k := by
      rcases hpos with rfl | hpos_k
      · exact Or.inl ⟨rfl, hS_nonneg xStar hxStar k⟩
      · exact Or.inr (hpos_k k)
    exact alphaUtility_le_add_tangent hα hxk (x k)
  calc
    alphaFairnessObj α x
        = ∑ k : κ, alphaUtility α (x k) := rfl
    _ ≤ ∑ k : κ, (alphaUtility α (xStar k) + (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : κ, alphaUtility α (xStar k)) +
          ∑ k : κ, (((x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := Finset.sum_add_distrib
    _ = alphaFairnessObj α xStar +
          ((∑ k : κ, (x k - xStar k) / (xStar k) ^ α : ℝ) : EReal) := by
        rw [alphaFairnessObj_def, EReal.coe_finsetSum]
    _ ≤ alphaFairnessObj α xStar + (0 : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hvar x hx))
    _ = alphaFairnessObj α xStar := add_zero _

/-- **Variational characterization**: for a convex set `S ⊆ ℝ_{≥ 0}^κ` and `xStar ∈ S` with
`α = 0 ∨ ∀ k, 0 < xStar k`, `xStar` maximizes `alphaFairnessObj α` on `S` if and only if
`∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0`. -/
theorem isMaxOn_alphaFairnessObj_iff_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 ≤ α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) (hpos : α = 0 ∨ ∀ k, 0 < xStar k) :
    (∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) ↔
      (∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :=
  ⟨forall_sum_sub_div_rpow_le_of_isMaxOn hα hS hS_nonneg hxStar hpos,
    isMaxOn_alphaFairnessObj_of_forall_sum_le hα hS_nonneg hxStar hpos⟩

/-- **Automatic interior positivity**: if `0 < α`, `S` is convex with nonnegative coordinates and
contains at least one strictly positive point `x₀ ∈ S`, then every maximizer `xStar ∈ S` of
`alphaFairnessObj α` on `S` has strictly positive coordinates everywhere. -/
theorem pos_of_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S)
    (hmax : ∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) :
    ∀ k, 0 < xStar k := by
  classical
  rcases hx₀ with ⟨x₀, hx₀_mem, hx₀_pos⟩
  rcases le_or_gt 1 α with hα1 | hα1
  · have hbot_x₀ : alphaFairnessObj α x₀ ≠ ⊥ := by
      rw [alphaFairnessObj_ne_bot_iff]
      intro k
      rw [alphaUtility_of_pos (hx₀_pos k)]
      exact EReal.coe_ne_bot _
    have hbot_star : alphaFairnessObj α xStar ≠ ⊥ := by
      intro hbot
      have hle := hmax x₀ hx₀_mem
      rw [hbot] at hle
      exact hbot_x₀ (le_bot_iff.1 hle)
    intro k
    have hk_ne_bot := alphaFairnessObj_ne_bot_iff.1 hbot_star k
    rcases eq_or_lt_of_le (hS_nonneg xStar hxStar k) with hk0 | hk_pos
    · rw [← hk0, alphaUtility_zero_of_one_le hα1] at hk_ne_bot
      exact False.elim (hk_ne_bot rfl)
    · exact hk_pos
  · by_contra hnot
    push Not at hnot
    obtain ⟨j, hj_le⟩ := hnot
    have hj0 : xStar j = 0 := le_antisymm hj_le (hS_nonneg xStar hxStar j)
    let c : ℝ := (x₀ j) ^ (1 - α) / (1 - α)
    let B : ℝ := ∑ k ∈ Finset.univ.erase j,
      (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k))
    have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos (hx₀_pos j) _) (by linarith)
    let M : ℝ := |B| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min 1 ((c / M) ^ (1 / α))
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hc_pos hM_pos) _)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let z : κ → ℝ := (1 - t) • xStar + t • x₀
    have hz_mem : z ∈ S := hS hxStar hx₀_mem (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hobj_le : alphaFairnessObj α z ≤ alphaFairnessObj α xStar := hmax z hz_mem
    rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (hS_nonneg z hz_mem),
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (hS_nonneg xStar hxStar),
      EReal.coe_le_coe_iff] at hobj_le
    have hdiff_nonpos : ∑ k : κ, (alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hj_term : alphaUtilityReal α (z j) - alphaUtilityReal α (xStar j) = c * t ^ (1 - α) := by
      have hzj : z j = t * x₀ j := by
        simp [z, hj0]
      rw [hj0, alphaUtilityReal_zero_of_lt_one hα1, sub_zero, hzj, alphaUtilityReal_ne_one hα1.ne,
        Real.mul_rpow ht_pos.le (hx₀_pos j).le]
      dsimp [c]
      ring
    have hconc := concaveOn_Ici_alphaUtilityReal hα.le hα1
    have hother_term : ∀ k : κ,
        t * (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k)) ≤
          alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k) := fun k ↦ by
      have hk := hconc.2 (hS_nonneg xStar hxStar k) (hS_nonneg x₀ hx₀_mem k)
        (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hk
      have hzk : z k = (1 - t) * xStar k + t * x₀ k := by simp [z]
      rw [hzk]
      linarith
    have hsum_lower : c * t ^ (1 - α) + t * B ≤
        ∑ k : κ, (alphaUtilityReal α (z k) - alphaUtilityReal α (xStar k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj_term]
      refine add_le_add le_rfl ?_
      have hB : t * B = ∑ k ∈ Finset.univ.erase j,
          t * (alphaUtilityReal α (x₀ k) - alphaUtilityReal α (xStar k)) := by
        simp only [B, Finset.mul_sum]
      rw [hB]
      exact Finset.sum_le_sum fun k _ ↦ hother_term k
    have hpow_le : t ^ α ≤ c / M := by
      calc
        t ^ α ≤ ((c / M) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hα.le
        _ = (c / M) ^ ((1 / α) * α) := (Real.rpow_mul (div_pos hc_pos hM_pos).le _ _).symm
        _ = c / M := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    have hM_le : M ≤ c * t ^ (-α) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos α)]
      have hmul := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
      have hcancel : M * (c / M) = c := by field_simp [hM_pos.ne']
      linarith
    have hnegB_lt : -B < M := by
      have hle : -B ≤ |B| := neg_le_abs B
      linarith
    have ht_pow_eq : t ^ (1 - α) = t * t ^ (-α) := by
      conv_rhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    have hpos_sum : 0 < c * t ^ (1 - α) + t * B := by
      rw [ht_pow_eq, show c * (t * t ^ (-α)) + t * B = t * (c * t ^ (-α) + B) by ring]
      exact mul_pos ht_pos (by linarith)
    linarith

/-- **Uniqueness of $\alpha$-fair maximizers**: if `0 < α`, `S` is convex with nonnegative
coordinates and contains a strictly positive point, then any two maximizers `x, y ∈ S` of
`alphaFairnessObj α` over `S` are equal. -/
theorem eq_of_isMaxOn_alphaFairnessObj {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {x y : κ → ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxmax : ∀ z ∈ S, alphaFairnessObj α z ≤ alphaFairnessObj α x)
    (hymax : ∀ z ∈ S, alphaFairnessObj α z ≤ alphaFairnessObj α y) :
    x = y := by
  by_contra hne
  have hx_pos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hx hxmax
  have hy_pos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hy hymax
  have hne_coord : ∃ j : κ, x j ≠ y j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hne_coord
  let m : κ → ℝ := ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  have hm_mem : m ∈ S := hS hx hy (by norm_num) (by norm_num) (by norm_num)
  have hm_pos : ∀ k, 0 < m k := fun k ↦ by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hx_pos k, hy_pos k]
  have hobj_eq : alphaFairnessObj α x = alphaFairnessObj α y :=
    le_antisymm (hymax x hx) (hxmax y hy)
  rw [alphaFairnessObj_eq_coe_sum_of_pos α hx_pos,
    alphaFairnessObj_eq_coe_sum_of_pos α hy_pos, EReal.coe_eq_coe_iff] at hobj_eq
  have hsc := strictConcaveOn_Ioi_alphaUtilityReal hα
  have hle_k : ∀ k ∈ (Finset.univ : Finset κ),
      (1 / 2 : ℝ) * alphaUtilityReal α (x k) + (1 / 2 : ℝ) * alphaUtilityReal α (y k) ≤
        alphaUtilityReal α (m k) := fun k _ ↦ by
    have hk := hsc.concaveOn.2 (hx_pos k) (hy_pos k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [m, smul_eq_mul] using hk
  have hlt_j : (1 / 2 : ℝ) * alphaUtilityReal α (x j) + (1 / 2 : ℝ) * alphaUtilityReal α (y j) <
      alphaUtilityReal α (m j) := by
    have hkj := hsc.2 (hx_pos j) (hy_pos j) hj
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa [m, smul_eq_mul] using hkj
  have hsum_lt := Finset.sum_lt_sum hle_k ⟨j, Finset.mem_univ j, hlt_j⟩
  have hlhs : ∑ k : κ, ((1 / 2 : ℝ) * alphaUtilityReal α (x k) +
      (1 / 2 : ℝ) * alphaUtilityReal α (y k)) = ∑ k : κ, alphaUtilityReal α (x k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hobj_eq]
    ring
  rw [hlhs] at hsum_lt
  have hmax_m := hxmax m hm_mem
  rw [alphaFairnessObj_eq_coe_sum_of_pos α hm_pos,
    alphaFairnessObj_eq_coe_sum_of_pos α hx_pos, EReal.coe_le_coe_iff] at hmax_m
  linarith

/-- Combined variational characterization for `0 < α` under strictly positive feasibility:
`xStar ∈ S` maximizes `alphaFairnessObj α` on `S` if and only if every coordinate of `xStar` is
strictly positive and `∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0`. -/
theorem isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le {κ : Type*} [Fintype κ]
    {α : ℝ} (hα : 0 < α) {S : Set (κ → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ x ∈ S, ∀ k, 0 ≤ x k)
    (hx₀ : ∃ x₀ ∈ S, ∀ k, 0 < x₀ k)
    {xStar : κ → ℝ} (hxStar : xStar ∈ S) :
    (∀ x ∈ S, alphaFairnessObj α x ≤ alphaFairnessObj α xStar) ↔
      (∀ k, 0 < xStar k) ∧ (∀ x ∈ S, ∑ k, (x k - xStar k) / (xStar k) ^ α ≤ 0) :=
  ⟨fun hmax ↦
    have hpos := pos_of_isMaxOn_alphaFairnessObj hα hS hS_nonneg hx₀ hxStar hmax
    ⟨hpos, forall_sum_sub_div_rpow_le_of_isMaxOn hα.le hS hS_nonneg hxStar (Or.inr hpos) hmax⟩,
   fun ⟨hpos, hvar⟩ ↦
    isMaxOn_alphaFairnessObj_of_forall_sum_le hα.le hS_nonneg hxStar (Or.inr hpos) hvar⟩

end AlphaFairnessOptimality

/-! ### Explicit two-coordinate witnesses and sharpness -/

section Witnesses

/-- Two-coordinate nonnegative budget simplex
`{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}`. -/
def budgetSimplexTwo : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}

/-- Definitional unfolding of `budgetSimplexTwo`. -/
theorem budgetSimplexTwo_def :
    budgetSimplexTwo = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2} := rfl

/-- Membership characterization for `budgetSimplexTwo`. -/
@[simp, grind =]
theorem mem_budgetSimplexTwo_iff {x : Fin 2 → ℝ} :
    x ∈ budgetSimplexTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := Iff.rfl

/-- `budgetSimplexTwo` is convex. -/
theorem convex_budgetSimplexTwo : Convex ℝ budgetSimplexTwo := by
  intro x hx y hy a b ha hb hab
  rw [mem_budgetSimplexTwo_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma budgetSimplexTwo_nonneg {x : Fin 2 → ℝ} (hx : x ∈ budgetSimplexTwo) :
    ∀ k : Fin 2, 0 ≤ x k := by
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1

private lemma oneVec_mem_budgetSimplexTwo : ![(1 : ℝ), 1] ∈ budgetSimplexTwo := by
  rw [mem_budgetSimplexTwo_iff]
  norm_num

private lemma threeHalves_mem_budgetSimplexTwo : ![(3 / 2 : ℝ), 1 / 2] ∈ budgetSimplexTwo := by
  rw [mem_budgetSimplexTwo_iff]
  norm_num

/-- **Positive two-coordinate witness**: for every `α ≥ 0`, `![(1 : ℝ), 1]` satisfies the
first-order variational inequality and maximizes `alphaFairnessObj α` on `budgetSimplexTwo`. -/
theorem isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec {α : ℝ} (hα : 0 ≤ α) :
    (∀ x ∈ budgetSimplexTwo, ∑ k : Fin 2, (x k - ![(1 : ℝ), 1] k) / (![(1 : ℝ), 1] k) ^ α ≤ 0) ∧
      (∀ x ∈ budgetSimplexTwo, alphaFairnessObj α x ≤ alphaFairnessObj α ![(1 : ℝ), 1]) := by
  have hvar : ∀ x ∈ budgetSimplexTwo,
      ∑ k : Fin 2, (x k - ![(1 : ℝ), 1] k) / (![(1 : ℝ), 1] k) ^ α ≤ 0 := fun x hx ↦ by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, div_one]
    linarith [hx.2.2]
  exact ⟨hvar, isMaxOn_alphaFairnessObj_of_forall_sum_le hα
    (fun x hx ↦ budgetSimplexTwo_nonneg hx) oneVec_mem_budgetSimplexTwo
    (Or.inr fun k ↦ by fin_cases k <;> norm_num) hvar⟩

/-- **Uniqueness witness on `Fin 2`**: for every `α > 0` (in particular `α = 1`), any maximizer
`x ∈ budgetSimplexTwo` of `alphaFairnessObj α` equals `![(1 : ℝ), 1]`. -/
theorem eq_oneVec_of_isMaxOn_budgetSimplexTwo {α : ℝ} (hα : 0 < α) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSimplexTwo)
    (hmax : ∀ z ∈ budgetSimplexTwo, alphaFairnessObj α z ≤ alphaFairnessObj α x) :
    x = ![(1 : ℝ), 1] :=
  eq_of_isMaxOn_alphaFairnessObj hα convex_budgetSimplexTwo
    (fun z hz ↦ budgetSimplexTwo_nonneg hz)
    ⟨![(1 : ℝ), 1], oneVec_mem_budgetSimplexTwo, fun k ↦ by fin_cases k <;> norm_num⟩
    hx oneVec_mem_budgetSimplexTwo hmax
    (isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec hα.le).2

/-- **Negative two-coordinate witness**: at `α = 1`, `![(3 / 2 : ℝ), 1 / 2]` belongs to
`budgetSimplexTwo`, has strictly smaller objective than `![(1 : ℝ), 1]`, and fails both the
first-order variational condition and maximality for `alphaFairnessObj 1`. -/
theorem not_isMaxOn_alphaFairnessObj_budgetSimplexTwo_threeHalves :
    ![(3 / 2 : ℝ), 1 / 2] ∈ budgetSimplexTwo ∧
      alphaFairnessObj 1 ![(3 / 2 : ℝ), 1 / 2] < alphaFairnessObj 1 ![(1 : ℝ), 1] ∧
      ¬ (∀ x ∈ budgetSimplexTwo,
        ∑ k : Fin 2, (x k - ![(3 / 2 : ℝ), 1 / 2] k) / (![(3 / 2 : ℝ), 1 / 2] k) ^ (1 : ℝ) ≤ 0) ∧
      ¬ (∀ x ∈ budgetSimplexTwo,
        alphaFairnessObj 1 x ≤ alphaFairnessObj 1 ![(3 / 2 : ℝ), 1 / 2]) := by
  refine ⟨threeHalves_mem_budgetSimplexTwo, ?_, ?_, ?_⟩
  · have hpos1 : ∀ k : Fin 2, 0 < ![(1 : ℝ), 1] k := fun k ↦ by fin_cases k <;> norm_num
    have hpos2 : ∀ k : Fin 2, 0 < ![(3 / 2 : ℝ), 1 / 2] k := fun k ↦ by fin_cases k <;> norm_num
    rw [alphaFairnessObj_eq_coe_sum_of_pos 1 hpos2, alphaFairnessObj_eq_coe_sum_of_pos 1 hpos1,
      EReal.coe_lt_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, alphaUtilityReal_one, Real.log_one,
      add_zero]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  · intro hvar
    have h1 := hvar ![(1 : ℝ), 1] oneVec_mem_budgetSimplexTwo
    rw [Fin.sum_univ_two] at h1
    norm_num at h1
  · intro hmax
    have heq := eq_oneVec_of_isMaxOn_budgetSimplexTwo zero_lt_one
      threeHalves_mem_budgetSimplexTwo hmax
    have h0 := congr_fun heq 0
    norm_num at h0

/-- **Sharpness of `0 < α` in `eq_of_isMaxOn_alphaFairnessObj`**: at `α = 0`, both `![(1 : ℝ), 1]`
and `![(3 / 2 : ℝ), 1 / 2]` maximize `alphaFairnessObj 0` on `budgetSimplexTwo` yet are distinct. -/
theorem exists_ne_isMaxOn_alphaFairnessObj_zero_budgetSimplexTwo :
    ∃ x y : Fin 2 → ℝ, x ∈ budgetSimplexTwo ∧ y ∈ budgetSimplexTwo ∧ x ≠ y ∧
      (∀ z ∈ budgetSimplexTwo, alphaFairnessObj 0 z ≤ alphaFairnessObj 0 x) ∧
      (∀ z ∈ budgetSimplexTwo, alphaFairnessObj 0 z ≤ alphaFairnessObj 0 y) := by
  refine ⟨![(1 : ℝ), 1], ![(3 / 2 : ℝ), 1 / 2], oneVec_mem_budgetSimplexTwo,
    threeHalves_mem_budgetSimplexTwo, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · exact (isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec le_rfl).2
  · intro z hz
    rw [alphaFairnessObj_zero_eq_coe_sum (budgetSimplexTwo_nonneg hz),
      alphaFairnessObj_zero_eq_coe_sum (budgetSimplexTwo_nonneg threeHalves_mem_budgetSimplexTwo),
      EReal.coe_le_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hz.2.2]

/-- **Sharpness of strictly positive feasibility in `pos_of_isMaxOn_alphaFairnessObj`**: on the
convex boundary segment `{x : Fin 2 → ℝ | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}`, the allocation
`![(0 : ℝ), 1]` maximizes `alphaFairnessObj (1 / 2)` yet vanishes in coordinate `0`. -/
theorem exists_isMaxOn_alphaFairnessObj_half_not_pos :
    let S₀ : Set (Fin 2 → ℝ) := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    Convex ℝ S₀ ∧ (∀ x ∈ S₀, ∀ k, 0 ≤ x k) ∧
      ![(0 : ℝ), 1] ∈ S₀ ∧
      (∀ x ∈ S₀, alphaFairnessObj (1 / 2) x ≤ alphaFairnessObj (1 / 2) ![(0 : ℝ), 1]) ∧
      ¬ (∀ k, 0 < ![(0 : ℝ), 1] k) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2, hy.2.2]⟩
  · intro x hx k
    fin_cases k
    · exact le_of_eq hx.1.symm
    · exact hx.2.1
  · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro x hx
    have hx_nonneg : ∀ k : Fin 2, 0 ≤ x k := fun k ↦ by
      fin_cases k
      · exact le_of_eq hx.1.symm
      · exact hx.2.1
    have h01_nonneg : ∀ k : Fin 2, 0 ≤ ![(0 : ℝ), 1] k := fun k ↦ by
      fin_cases k <;> norm_num
    rw [alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one (by norm_num) hx_nonneg,
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one (by norm_num) h01_nonneg,
      EReal.coe_le_coe_iff, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx.1]
    rw [alphaUtilityReal_zero_of_lt_one (by norm_num),
      alphaUtilityReal_ne_one (by norm_num), alphaUtilityReal_ne_one (by norm_num),
      Real.one_rpow, zero_add, zero_add]
    have hle1 : (x 1) ^ (1 - (1 / 2 : ℝ)) ≤ (1 : ℝ) :=
      Real.rpow_le_one hx.2.1 hx.2.2 (by norm_num)
    exact div_le_div_of_nonneg_right hle1 (by norm_num)
  · intro hpos
    have h0 := hpos 0
    norm_num at h0

end Witnesses
end AlphaFairCore

namespace FairDivisionCore
/-!
# Discrete Fair Division: Additive Valuations, EF1, Maximin Share, and Invariance

Foundational discrete fair division of indivisible items over arbitrary agent index types `ι`
and item types `α`: additive, nonnegative, binary, bi-valued, and tri-valued set valuations;
allocations, envy, EF1-envy, and EF1 (Lipton–Markakis–Mossel–Saberi 2004); bundle minima,
maximin share (Budish 2011), $\alpha$-MMS, exact MMS, attainment, and existence for identical
valuations and two agents; constant-shift and nonnegative-scaling invariance over
uniform-cardinality bundles; and finite separation and sharpness witnesses.

## Main declarations

- `GameTheory.IsAdditiveOn`, `GameTheory.IsNonnegOn`, `GameTheory.IsBinaryValuationOn`,
  `GameTheory.IsBiValuedValuationOn`, `GameTheory.IsTriValuedValuationOn`: valuation predicates
  and additive calculus.
- `GameTheory.IsAllocationOn`, `GameTheory.EnviesOn`, `GameTheory.EF1EnviesOn`,
  `GameTheory.IsEF1On`: allocations, envy, `isEF1On_iff_not_ef1EnviesOn`, `IsEF1On.of_not_enviesOn`.
- `GameTheory.bundleMin`, `GameTheory.maximinShare`, `GameTheory.IsAlphaMMS`, `GameTheory.IsMMS`:
  maximin share threshold, `exists_mem_maximinShare_eq`, `exists_isMMS_of_identical`, and
  `exists_isMMS_fin2_of_isAdditiveOn`.
- `GameTheory.shiftedVal`, `GameTheory.isEF1On_of_shift_const`,
  `GameTheory.maximinShare_shift_const`, `GameTheory.isMMS_of_shift_const`,
  `GameTheory.maximinShare_smul`, `GameTheory.isMMS_of_nonneg_scale`: invariance theorems.
- Concrete witness theorems on `Fin 2`, `Fin 3`, `Fin 4`, and `Fin 5`.
-/



open scoped BigOperators Function


private def twoVec {β : Type*} (x₀ x₁ : β) : Fin 2 → β :=
  fun i ↦ if i.1 = 0 then x₀ else x₁

private lemma twoVec_zero {β : Type*} (x₀ x₁ : β) : twoVec x₀ x₁ 0 = x₀ := rfl

private lemma twoVec_one {β : Type*} (x₀ x₁ : β) : twoVec x₀ x₁ 1 = x₁ := rfl

private lemma twoVec_mk0 {β : Type*} (x₀ x₁ : β) (h) : twoVec x₀ x₁ ⟨0, h⟩ = x₀ := rfl

private lemma twoVec_mk1 {β : Type*} (x₀ x₁ : β) (h) : twoVec x₀ x₁ ⟨1, h⟩ = x₁ := rfl

private def threeVec {β : Type*} (x₀ x₁ x₂ : β) : Fin 3 → β :=
  fun i ↦ if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else x₂

private lemma threeVec_zero {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 0 = x₀ := rfl

private lemma threeVec_one {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 1 = x₁ := rfl

private lemma threeVec_two {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 2 = x₂ := rfl

private lemma threeVec_mk0 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨0, h⟩ = x₀ := rfl

private lemma threeVec_mk1 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨1, h⟩ = x₁ := rfl

private lemma threeVec_mk2 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨2, h⟩ = x₂ := rfl

/-! ### Valuation predicates and additive calculus -/

section Valuations

variable {α : Type*}

/-- A set function `v : Set α → ℝ` is additive on ground set `E` if every finite subset
`S ⊆ E` has value equal to the sum of its singleton values. -/
def IsAdditiveOn (E : Set α) (v : Set α → ℝ) : Prop :=
  ∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g}

/-- Definitional equality for `IsAdditiveOn`. -/
theorem isAdditiveOn_def (E : Set α) (v : Set α → ℝ) :
    IsAdditiveOn E v =
      (∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g}) := (rfl)

/-- Characterization of `IsAdditiveOn`. -/
theorem isAdditiveOn_iff {E : Set α} {v : Set α → ℝ} :
    IsAdditiveOn E v ↔ ∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g} :=
  Iff.rfl

/-- An additive valuation on `E` assigns value `0` to the empty bundle. -/
theorem IsAdditiveOn.empty {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) : v ∅ = 0 := by
  have h := hv (Set.empty_subset E) Set.finite_empty
  simpa using h

/-- For any finite set `S : Finset α` contained in `E`, an additive valuation `v` on `E`
satisfies `v S = ∑ g ∈ S, v {g}`. -/
theorem IsAdditiveOn.sum_eq_finset {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Finset α} (hSE : (S : Set α) ⊆ E) :
    v (S : Set α) = ∑ g ∈ S, v {g} := by
  rw [hv hSE S.finite_toSet, Finset.finite_toSet_toFinset]

/-- Additivity on disjoint finite subsets `S, T ⊆ E`. -/
theorem IsAdditiveOn.union {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S T : Set α} (hSE : S ⊆ E) (hTE : T ⊆ E) (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) :
    v (S ∪ T) = v S + v T := by
  classical
  have hST : (S ∪ T).Finite := hS.union hT
  have hdisjF : Disjoint hS.toFinset hT.toFinset := by
    refine Finset.disjoint_left.mpr fun g hgS hgT ↦ ?_
    exact Set.disjoint_left.mp hdisj (hS.mem_toFinset.mp hgS) (hT.mem_toFinset.mp hgT)
  rw [hv (Set.union_subset hSE hTE) hST, hv hSE hS, hv hTE hT,
    Set.Finite.toFinset_union hS hT hST, Finset.sum_union hdisjF]

/-- Removing a good `g ∈ S` from a finite subset `S ⊆ E` subtracts its singleton value. -/
theorem IsAdditiveOn.sdiff_singleton {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) {g : α} (hg : g ∈ S) :
    v (S \ {g}) = v S - v {g} := by
  have hdisj : Disjoint (S \ {g}) {g} := Set.disjoint_sdiff_left
  have hunion : (S \ {g}) ∪ {g} = S :=
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hg)
  have hadd := hv.union (Set.sdiff_subset.trans hSE) (Set.singleton_subset_iff.mpr (hSE hg))
    hS.sdiff (Set.finite_singleton g) hdisj
  rw [hunion] at hadd
  linarith

/-- Inserting a fresh good `g ∈ E \ S` into a finite subset `S ⊆ E` adds its singleton value. -/
theorem IsAdditiveOn.insert_of_notMem {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) {g : α} (hgE : g ∈ E) (hgS : g ∉ S) :
    v (insert g S) = v {g} + v S := by
  have hdisj : Disjoint ({g} : Set α) S := Set.disjoint_singleton_left.mpr hgS
  rw [← Set.singleton_union]
  exact hv.union (Set.singleton_subset_iff.mpr hgE) hSE (Set.finite_singleton g) hS hdisj

/-- An additive valuation on `E` sums over any finite pairwise-disjoint family of finite subsets
of `E`. -/
theorem IsAdditiveOn.sum_partition {ι : Type*} [Fintype ι] {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) {A : ι → Set α} (hAE : ∀ i, A i ⊆ E)
    (hAfin : ∀ i, (A i).Finite) (hdisj : Pairwise (Disjoint on A)) :
    v (⋃ i, A i) = ∑ i, v (A i) := by
  classical
  have hU : (⋃ i, A i).Finite := Set.finite_iUnion hAfin
  have htoFin : hU.toFinset = Finset.univ.biUnion fun i ↦ (hAfin i).toFinset := by
    ext g
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
  have hdisjF : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ (hAfin i).toFinset :=
    by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun g hgi hgj ↦ ?_
    exact Set.disjoint_left.mp (hdisj hij)
      ((hAfin i).mem_toFinset.mp hgi) ((hAfin j).mem_toFinset.mp hgj)
  rw [hv (Set.iUnion_subset hAE) hU, htoFin, Finset.sum_biUnion hdisjF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hv (hAE i) (hAfin i)).symm

/-- Restricting an additive valuation to a subset `F ⊆ E` preserves additivity. -/
theorem IsAdditiveOn.mono {E F : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (hFE : F ⊆ E) :
    IsAdditiveOn F v :=
  fun _ hSF hS ↦ hv (hSF.trans hFE) hS

/-- Scaling an additive valuation by a scalar `s : ℝ` preserves additivity on `E`. -/
theorem IsAdditiveOn.smul {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (s : ℝ) :
    IsAdditiveOn E (fun S ↦ s * v S) := by
  intro S hSE hS
  dsimp only
  rw [hv hSE hS, Finset.mul_sum]

/-- The pointwise sum of two additive valuations on `E` is additive on `E`. -/
theorem IsAdditiveOn.add {E : Set α} {v₁ v₂ : Set α → ℝ}
    (hv₁ : IsAdditiveOn E v₁) (hv₂ : IsAdditiveOn E v₂) :
    IsAdditiveOn E (fun S ↦ v₁ S + v₂ S) := by
  intro S hSE hS
  dsimp only
  rw [hv₁ hSE hS, hv₂ hSE hS, Finset.sum_add_distrib]

/-- The pointwise difference of two additive valuations on `E` is additive on `E`. -/
theorem IsAdditiveOn.sub {E : Set α} {v₁ v₂ : Set α → ℝ}
    (hv₁ : IsAdditiveOn E v₁) (hv₂ : IsAdditiveOn E v₂) :
    IsAdditiveOn E (fun S ↦ v₁ S - v₂ S) := by
  intro S hSE hS
  dsimp only
  rw [hv₁ hSE hS, hv₂ hSE hS, Finset.sum_sub_distrib]

/-- A valuation `v` is nonnegative on `E` if every item in `E` has nonnegative singleton value. -/
def IsNonnegOn (E : Set α) (v : Set α → ℝ) : Prop :=
  ∀ g ∈ E, 0 ≤ v {g}

/-- Definitional equality for `IsNonnegOn`. -/
theorem isNonnegOn_def (E : Set α) (v : Set α → ℝ) :
    IsNonnegOn E v = (∀ g ∈ E, 0 ≤ v {g}) := (rfl)

/-- Logical characterization of `IsNonnegOn`. -/
theorem isNonnegOn_iff {E : Set α} {v : Set α → ℝ} :
    IsNonnegOn E v ↔ ∀ g ∈ E, 0 ≤ v {g} :=
  Iff.rfl

/-- An additive valuation with nonnegative singletons on `E` is nonnegative on finite subsets of
`E`. -/
theorem IsAdditiveOn.nonneg_of_isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) (hnn : IsNonnegOn E v) {S : Set α}
    (hSE : S ⊆ E) (hS : S.Finite) :
    0 ≤ v S := by
  rw [hv hSE hS]
  exact Finset.sum_nonneg fun g hg ↦ hnn g (hSE (hS.mem_toFinset.mp hg))

/-- An additive valuation with nonnegative singletons on `E` is monotone on finite subsets of
`E`. -/
theorem IsAdditiveOn.mono_of_isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) (hnn : IsNonnegOn E v) {S T : Set α}
    (hST : S ⊆ T) (hTE : T ⊆ E) (hT : T.Finite) :
    v S ≤ v T := by
  have hS : S.Finite := hT.subset hST
  have hrem_fin : (T \ S).Finite := hT.subset Set.sdiff_subset
  have hdiff : S ∪ (T \ S) = T := Set.union_sdiff_cancel hST
  have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
  have hunion := hv.union (hST.trans hTE) (Set.sdiff_subset.trans hTE) hS hrem_fin hdisj
  rw [hdiff] at hunion
  have hrem := hv.nonneg_of_isNonnegOn hnn (Set.sdiff_subset.trans hTE) hrem_fin
  linarith

/-- A valuation `v` is binary on `E` if it is additive on `E` and assigns value `0` or `1` to
each item in `E`. -/
def IsBinaryValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1

/-- Definitional equality for `IsBinaryValuationOn`. -/
theorem isBinaryValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsBinaryValuationOn E v = (IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1) := (rfl)

/-- Logical characterization of `IsBinaryValuationOn`. -/
theorem isBinaryValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsBinaryValuationOn E v ↔ IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1 :=
  Iff.rfl

/-- A binary valuation on `E` is additive on `E`. -/
theorem IsBinaryValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- A valuation `v` is bi-valued on `E` if it is additive on `E` and all singleton values on `E`
lie in some two-element set `{a, b}`. -/
def IsBiValuedValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b

/-- Definitional equality for `IsBiValuedValuationOn`. -/
theorem isBiValuedValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsBiValuedValuationOn E v =
      (IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b) := (rfl)

/-- Logical characterization of `IsBiValuedValuationOn`. -/
theorem isBiValuedValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsBiValuedValuationOn E v ↔
      IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b :=
  Iff.rfl

/-- A bi-valued valuation on `E` is additive on `E`. -/
theorem IsBiValuedValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- A valuation `v` is tri-valued on `E` if it is additive on `E` and all singleton values on `E`
lie in some three-element set `{a, b, c}`. -/
def IsTriValuedValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c

/-- Definitional equality for `IsTriValuedValuationOn`. -/
theorem isTriValuedValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsTriValuedValuationOn E v =
      (IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c) := (rfl)

/-- Logical characterization of `IsTriValuedValuationOn`. -/
theorem isTriValuedValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsTriValuedValuationOn E v ↔
      IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c :=
  Iff.rfl

/-- A tri-valued valuation on `E` is additive on `E`. -/
theorem IsTriValuedValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- Every binary valuation on `E` is bi-valued on `E`. -/
theorem IsBinaryValuationOn.isBiValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsBiValuedValuationOn E v :=
  ⟨hv.1, 0, 1, hv.2⟩

/-- Every bi-valued valuation on `E` is tri-valued on `E`. -/
theorem IsBiValuedValuationOn.isTriValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) : IsTriValuedValuationOn E v := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨hadd, a, b, b, fun g hg ↦ ?_⟩
  rcases hab g hg with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Every binary valuation on `E` is tri-valued on `E`. -/
theorem IsBinaryValuationOn.isTriValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsTriValuedValuationOn E v :=
  hv.isBiValuedValuationOn.isTriValuedValuationOn

/-- Every binary valuation on `E` is nonnegative on `E`. -/
theorem IsBinaryValuationOn.isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsNonnegOn E v := by
  intro g hg
  rcases hv.2 g hg with h | h <;> simp [h]

end Valuations

/-! ### Allocations and envy-freeness up to one good (EF1) -/

section AllocationsAndEF1

variable {ι α : Type*}

/-- A bundle family `A : ι → Set α` is an allocation of `E` if each bundle is a subset of `E`,
the bundles cover `E`, and distinct agents receive disjoint bundles. -/
def IsAllocationOn (E : Set α) (A : ι → Set α) : Prop :=
  (∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A)

/-- Definitional equality for `IsAllocationOn`. -/
theorem isAllocationOn_def (E : Set α) (A : ι → Set α) :
    IsAllocationOn E A = ((∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A)) := (rfl)

/-- Logical characterization of `IsAllocationOn`. -/
theorem isAllocationOn_iff {E : Set α} {A : ι → Set α} :
    IsAllocationOn E A ↔ (∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A) :=
  Iff.rfl

/-- Every bundle of an allocation of `E` is contained in `E`. -/
theorem IsAllocationOn.subset {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A) (i : ι) :
    A i ⊆ E :=
  hA.1 i

/-- The bundles of an allocation of `E` union to `E`. -/
theorem IsAllocationOn.iUnion_eq {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A) :
    (⋃ i, A i) = E :=
  hA.2.1

/-- The bundles of an allocation of `E` are pairwise disjoint. -/
theorem IsAllocationOn.pairwise_disjoint {E : Set α} {A : ι → Set α}
    (hA : IsAllocationOn E A) : Pairwise (Disjoint on A) :=
  hA.2.2

/-- Bundles assigned to distinct agents in an allocation are disjoint. -/
theorem IsAllocationOn.disjoint {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A)
    {i j : ι} (hij : i ≠ j) : Disjoint (A i) (A j) :=
  hA.2.2 hij

/-- When `E` is finite, every bundle in an allocation of `E` is finite. -/
theorem IsAllocationOn.finite {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A)
    (hE : E.Finite) (i : ι) : (A i).Finite :=
  hE.subset (hA.subset i)

/-- If `E` is finite and `ι` is finite, the set of allocations of `E` is finite. -/
theorem isAllocationOn_finite [Finite ι] {E : Set α} (hE : E.Finite) :
    {A : ι → Set α | IsAllocationOn E A}.Finite :=
  let _ := Fintype.ofFinite ι
  (Set.Finite.pi' fun _ ↦ hE.finite_subsets).subset fun _ hA ↦ hA.subset

/-- Whenever `ι` is nonempty, there exists at least one allocation of `E` (assigning all of `E`
to one agent and `∅` to the rest). -/
theorem isAllocationOn_nonempty [Nonempty ι] (E : Set α) :
    {A : ι → Set α | IsAllocationOn E A}.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i ↦ if i = i₀ then E else ∅, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · ext g
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ by by_cases h : i = i₀ <;> simp_all, fun hg ↦ ⟨i₀, by simp [hg]⟩⟩
  · intro i j hij
    dsimp only [Function.onFun]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- For a finite item set `E` and finite agent set `ι`, an additive valuation sums over the
bundles of any allocation of `E` to `v E`. -/
theorem IsAdditiveOn.sum_of_isAllocationOn [Fintype ι] {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) {A : ι → Set α} (hA : IsAllocationOn E A) (hE : E.Finite) :
    v E = ∑ i, v (A i) := by
  have hsum := hv.sum_partition hA.subset (fun i ↦ hA.finite hE i) hA.pairwise_disjoint
  rwa [hA.iUnion_eq] at hsum

/-- Agent `i` envies agent `j` under allocation `A` if `v i (A i) < v i (A j)`. -/
def EnviesOn (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) : Prop :=
  v i (A i) < v i (A j)

/-- Definitional equality for `EnviesOn`. -/
theorem enviesOn_def (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) :
    EnviesOn v A i j = (v i (A i) < v i (A j)) := (rfl)

/-- Logical characterization of `EnviesOn`. -/
@[simp, grind =]
theorem enviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    EnviesOn v A i j ↔ v i (A i) < v i (A j) :=
  Iff.rfl

/-- Negation characterization of `EnviesOn`. -/
theorem not_enviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    ¬ EnviesOn v A i j ↔ v i (A j) ≤ v i (A i) := by
  simp only [enviesOn_iff, not_lt]

/-- No agent envies themselves. -/
theorem not_enviesOn_self (v : ι → Set α → ℝ) (A : ι → Set α) (i : ι) :
    ¬ EnviesOn v A i i :=
  lt_irrefl _

/-- Agent `i` EF1-envies agent `j` under allocation `A` if `A j` is nonempty and remains strictly
preferred to `A i` after removing any single item `g ∈ A j`. -/
def EF1EnviesOn (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) : Prop :=
  (A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g})

/-- Definitional equality for `EF1EnviesOn`. -/
theorem ef1EnviesOn_def (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) :
    EF1EnviesOn v A i j = ((A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g})) := (rfl)

/-- Logical characterization of `EF1EnviesOn`. -/
theorem ef1EnviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    EF1EnviesOn v A i j ↔ (A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g}) :=
  Iff.rfl

/-- If `i` EF1-envies `j`, then `j`'s bundle is nonempty. -/
theorem EF1EnviesOn.nonempty {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (h : EF1EnviesOn v A i j) : (A j).Nonempty :=
  h.1

/-- If `i` EF1-envies `j`, then `v i (A i) < v i (A j \ {g})` for every `g ∈ A j`. -/
theorem EF1EnviesOn.lt {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (h : EF1EnviesOn v A i j) {g : α} (hg : g ∈ A j) : v i (A i) < v i (A j \ {g}) :=
  h.2 g hg

/-- Under additive nonnegative valuations on `E`, EF1-envy implies ordinary envy whenever `A j`
is a finite subset of `E`. -/
theorem EF1EnviesOn.enviesOn_of_isAdditiveOn_isNonnegOn {E : Set α}
    {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (hsub : A j ⊆ E) (hfin : (A j).Finite)
    (hadd : IsAdditiveOn E (v i)) (hnn : IsNonnegOn E (v i))
    (h : EF1EnviesOn v A i j) :
    EnviesOn v A i j := by
  obtain ⟨g, hg⟩ := h.nonempty
  have hlt := h.lt hg
  have hsdiff := hadd.sdiff_singleton hsub hfin hg
  have hg_nonneg := hnn g (hsub hg)
  rw [enviesOn_iff]
  linarith

/-- Allocation `A` is envy-free up to one good (`IsEF1On`) under `v` if for every pair `(i, j)`
with `(A j).Nonempty`, some item `g ∈ A j` satisfies `v i (A j \ {g}) ≤ v i (A i)`. -/
def IsEF1On (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i)

/-- Definitional equality for `IsEF1On`. -/
theorem isEF1On_def (v : ι → Set α → ℝ) (A : ι → Set α) :
    IsEF1On v A = (∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i)) := (rfl)

/-- Logical characterization of `IsEF1On`. -/
theorem isEF1On_iff {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEF1On v A ↔ ∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i) :=
  Iff.rfl

/-- An allocation is `EF1` if and only if no agent EF1-envies any agent. -/
theorem isEF1On_iff_not_ef1EnviesOn {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEF1On v A ↔ ∀ i j, ¬ EF1EnviesOn v A i j := by
  simp only [isEF1On_iff, ef1EnviesOn_iff]
  push Not
  rfl

/-- Under additive nonnegative valuations on `E`, any envy-free bundle family of finite subsets
of `E` is EF1. -/
theorem IsEF1On.of_not_enviesOn {E : Set α} {v : ι → Set α → ℝ} {A : ι → Set α}
    (hsub : ∀ j, A j ⊆ E) (hfin : ∀ j, (A j).Finite)
    (hadd : ∀ i, IsAdditiveOn E (v i)) (hnn : ∀ i, IsNonnegOn E (v i))
    (hef : ∀ i j, ¬ EnviesOn v A i j) :
    IsEF1On v A := by
  rw [isEF1On_iff_not_ef1EnviesOn]
  intro i j hef1
  exact hef i j (hef1.enviesOn_of_isAdditiveOn_isNonnegOn (hsub j) (hfin j) (hadd i) (hnn i))

/-- Specialization of `IsEF1On.of_not_enviesOn` to allocations of a finite item set `E`. -/
theorem IsEF1On.of_isAllocationOn_not_enviesOn {E : Set α} {v : ι → Set α → ℝ}
    {A : ι → Set α} (hA : IsAllocationOn E A) (hE : E.Finite)
    (hadd : ∀ i, IsAdditiveOn E (v i)) (hnn : ∀ i, IsNonnegOn E (v i))
    (hef : ∀ i j, ¬ EnviesOn v A i j) :
    IsEF1On v A :=
  IsEF1On.of_not_enviesOn hA.subset (fun j ↦ hA.finite hE j) hadd hnn hef

end AllocationsAndEF1

/-! ### Maximin share (MMS) -/

section MaximinShare

variable {ι α : Type*}

/-- Minimum valuation of a bundle across all parts `j : ι` of an allocation `A`. -/
noncomputable def bundleMin [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v (A j))

/-- Definitional equality for `bundleMin`. -/
theorem bundleMin_def [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) :
    bundleMin A v = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v (A j)) := (rfl)

/-- Equivalence between `bundleMin` and the `Finset.min'` of the image values. -/
theorem bundleMin_eq_min' [Fintype ι] [Nonempty ι] [DecidableEq ℝ]
    (A : ι → Set α) (v : Set α → ℝ) :
    bundleMin A v =
      (Finset.univ.image (fun j ↦ v (A j))).min' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
  by
  rw [bundleMin_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.inf'_le (fun j ↦ v (A j)) (Finset.mem_univ j)
  · refine Finset.le_inf' Finset.univ_nonempty (fun j ↦ v (A j)) fun j _ ↦ ?_
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Every bundle value in `A` is at least `bundleMin A v`. -/
theorem bundleMin_le [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) (j : ι) :
    bundleMin A v ≤ v (A j) :=
  Finset.inf'_le (fun j ↦ v (A j)) (Finset.mem_univ j)

/-- A real number `x` is at most `bundleMin A v` iff `x ≤ v (A j)` for every part `j`. -/
theorem le_bundleMin_iff [Fintype ι] [Nonempty ι] {A : ι → Set α} {v : Set α → ℝ} {x : ℝ} :
    x ≤ bundleMin A v ↔ ∀ j, x ≤ v (A j) := by
  rw [bundleMin_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_const]

/-- `bundleMin A v ≤ x` iff some part `j` satisfies `v (A j) ≤ x`. -/
theorem bundleMin_le_iff [Fintype ι] [Nonempty ι] {A : ι → Set α} {v : Set α → ℝ} {x : ℝ} :
    bundleMin A v ≤ x ↔ ∃ j, v (A j) ≤ x := by
  rw [bundleMin_def, Finset.inf'_le_iff]
  simp only [Finset.mem_univ, true_and]

/-- `bundleMin A v` is attained by some bundle `A j`. -/
theorem exists_eq_bundleMin [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) :
    ∃ j, v (A j) = bundleMin A v := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ v (A j))
  exact ⟨j, hj.symm⟩

/-- `bundleMin` of a constant valuation equals that constant. -/
@[simp]
theorem bundleMin_const [Fintype ι] [Nonempty ι] (A : ι → Set α) (c : ℝ) :
    bundleMin A (fun _ ↦ c) = c := by
  rw [bundleMin_def, Finset.inf'_const]

/-- Pointwise monotonicity of `bundleMin`. -/
theorem bundleMin_mono [Fintype ι] [Nonempty ι] {A B : ι → Set α} {v₁ v₂ : Set α → ℝ}
    (h : ∀ j, v₁ (A j) ≤ v₂ (B j)) :
    bundleMin A v₁ ≤ bundleMin B v₂ :=
  le_bundleMin_iff.mpr fun j ↦ (bundleMin_le A v₁ j).trans (h j)

/-- The maximin share of valuation `v` over a family `𝒜` of allocations is the supremum of
`bundleMin A v` over `A ∈ 𝒜`. -/
noncomputable def maximinShare [Fintype ι] [Nonempty ι]
    (𝒜 : Set (ι → Set α)) (v : Set α → ℝ) : ℝ :=
  sSup ((fun A ↦ bundleMin A v) '' 𝒜)

/-- Definitional equality for `maximinShare`. -/
theorem maximinShare_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α)) (v : Set α → ℝ) :
    maximinShare 𝒜 v = sSup ((fun A ↦ bundleMin A v) '' 𝒜) := (rfl)

/-- On a finite nonempty family `𝒜`, `maximinShare 𝒜 v` is attained by some `A ∈ 𝒜`. -/
theorem exists_mem_maximinShare_eq [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) :
    ∃ A ∈ 𝒜, maximinShare 𝒜 v = bundleMin A v := by
  classical
  have hneF : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image hfin.toFinset (fun B ↦ bundleMin B v) hneF
  have hA : A ∈ 𝒜 := hfin.mem_toFinset.mp hA_mem
  refine ⟨A, hA, le_antisymm ?_ ?_⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨B, hB, rfl⟩
    exact hA_max B (hfin.mem_toFinset.mpr hB)
  · exact le_csSup (hfin.image _).bddAbove ⟨A, hA, rfl⟩

/-- Any allocation `A ∈ 𝒜` from a finite family `𝒜` has `bundleMin A v ≤ maximinShare 𝒜 v`. -/
theorem bundleMin_le_maximinShare [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) {A : ι → Set α} (hA : A ∈ 𝒜) :
    bundleMin A v ≤ maximinShare 𝒜 v :=
  le_csSup (hfin.image _).bddAbove ⟨A, hA, rfl⟩

/-- If `x ≤ v (A j)` for all `j` at some `A ∈ 𝒜` (with `𝒜` finite), then `x ≤ maximinShare 𝒜 v`.
-/
theorem le_maximinShare_of_mem [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite)
    {A : ι → Set α} (hA : A ∈ 𝒜) {x : ℝ} (hx : ∀ j, x ≤ v (A j)) :
    x ≤ maximinShare 𝒜 v :=
  (le_bundleMin_iff.mpr hx).trans (bundleMin_le_maximinShare hfin hA)

/-- On a finite nonempty family `𝒜`, `maximinShare 𝒜 v ≤ x` iff `bundleMin A v ≤ x` for all
`A ∈ 𝒜`. -/
theorem maximinShare_le_iff [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) {x : ℝ} :
    maximinShare 𝒜 v ≤ x ↔ ∀ A ∈ 𝒜, bundleMin A v ≤ x := by
  rw [maximinShare_def, csSup_le_iff (hfin.image _).bddAbove (hne.image _)]
  exact Set.forall_mem_image

/-- On a finite nonempty family `𝒜`, `x ≤ maximinShare 𝒜 v` iff some `A ∈ 𝒜` has
`x ≤ bundleMin A v`. -/
theorem le_maximinShare_iff [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) {x : ℝ} :
    x ≤ maximinShare 𝒜 v ↔ ∃ A ∈ 𝒜, x ≤ bundleMin A v := by
  constructor
  · intro hx
    obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne
    exact ⟨A, hA, hmax ▸ hx⟩
  · rintro ⟨A, hA, hx⟩
    exact hx.trans (bundleMin_le_maximinShare hfin hA)

/-- Monotonicity of `maximinShare` under inclusion of finite nonempty allocation families. -/
theorem maximinShare_mono_set [Fintype ι] [Nonempty ι]
    {𝒜 ℬ : Set (ι → Set α)} {v : Set α → ℝ}
    (h𝒜ℬ : 𝒜 ⊆ ℬ) (hfin : ℬ.Finite) (hne : 𝒜.Nonempty) :
    maximinShare 𝒜 v ≤ maximinShare ℬ v :=
  (maximinShare_le_iff (hfin.subset h𝒜ℬ) hne).mpr fun _ hA ↦
    bundleMin_le_maximinShare hfin (h𝒜ℬ hA)

/-- Nonnegativity of `maximinShare` when all bundle values in `𝒜` are nonnegative. -/
theorem maximinShare_nonneg_of_nonneg [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (hv : ∀ A ∈ 𝒜, ∀ j, 0 ≤ v (A j)) :
    0 ≤ maximinShare 𝒜 v := by
  obtain ⟨A, hA⟩ := hne
  exact le_maximinShare_of_mem hfin hA (hv A hA)

/-- Allocation `A` satisfies `c`-approximate maximin share (`IsAlphaMMS`) over `𝒜` under `v` if
each agent `i` obtains at least `c * maximinShare 𝒜 (v i)`. -/
def IsAlphaMMS [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (c : ℝ) (A : ι → Set α) : Prop :=
  ∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i)

/-- Definitional equality for `IsAlphaMMS`. -/
theorem isAlphaMMS_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (c : ℝ) (A : ι → Set α) :
    IsAlphaMMS 𝒜 v c A = (∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i)) := (rfl)

/-- Logical characterization of `IsAlphaMMS`. -/
theorem isAlphaMMS_iff [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {c : ℝ} {A : ι → Set α} :
    IsAlphaMMS 𝒜 v c A ↔ ∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i) :=
  Iff.rfl

/-- Allocation `A` satisfies exact maximin share (`IsMMS`) over `𝒜` under `v` if it satisfies
`1`-approximate MMS. -/
def IsMMS [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  IsAlphaMMS 𝒜 v 1 A

/-- Definitional equality for `IsMMS`. -/
theorem isMMS_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (A : ι → Set α) :
    IsMMS 𝒜 v A = IsAlphaMMS 𝒜 v 1 A := (rfl)

/-- Equivalence between `IsMMS` and `IsAlphaMMS` with factor `1`. -/
theorem isMMS_iff_isAlphaMMS [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsMMS 𝒜 v A ↔ IsAlphaMMS 𝒜 v 1 A :=
  Iff.rfl

/-- Logical characterization of `IsMMS`. -/
theorem isMMS_iff [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsMMS 𝒜 v A ↔ ∀ i, maximinShare 𝒜 (v i) ≤ v i (A i) := by
  simp only [isMMS_iff_isAlphaMMS, isAlphaMMS_iff, one_mul]

/-- An `IsMMS` allocation satisfies `IsAlphaMMS` with factor `1`. -/
theorem IsMMS.isAlphaMMS [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} (h : IsMMS 𝒜 v A) :
    IsAlphaMMS 𝒜 v 1 A :=
  h

/-- For identical valuations across all agents on a finite nonempty family `𝒜`, an exact MMS
allocation always exists inside `𝒜`. -/
theorem exists_isMMS_of_identical [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (v₀ : Set α → ℝ) :
    ∃ A ∈ 𝒜, IsMMS 𝒜 (fun _ ↦ v₀) A := by
  obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne (v := v₀)
  refine ⟨A, hA, isMMS_iff.mpr fun i ↦ ?_⟩
  rw [hmax]
  exact bundleMin_le A v₀ i

/-- Cut-and-choose MMS existence for two agents on a finite item set `E`: if agent `1` has an
additive valuation on `E` (with no restriction on agent `0`'s valuation), there exists an
allocation of `E` satisfying exact `IsMMS`. -/
theorem exists_isMMS_fin2_of_isAdditiveOn {E : Set α} (hE : E.Finite)
    {v : Fin 2 → Set α → ℝ} (hv1 : IsAdditiveOn E (v 1)) :
    ∃ A ∈ {B : Fin 2 → Set α | IsAllocationOn E B},
      IsMMS {B : Fin 2 → Set α | IsAllocationOn E B} v A := by
  let 𝒜 : Set (Fin 2 → Set α) := {B : Fin 2 → Set α | IsAllocationOn E B}
  have hfin : 𝒜.Finite := isAllocationOn_finite hE
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty E
  obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne (v := v 0)
  have hmms1 : maximinShare 𝒜 (v 1) ≤ (v 1 (A 0) + v 1 (A 1)) / 2 := by
    rw [maximinShare_le_iff hfin hne]
    intro B hB
    have hsumB := hv1.sum_of_isAllocationOn hB hE
    have hsumA := hv1.sum_of_isAllocationOn hA hE
    simp only [Fin.sum_univ_two] at hsumB hsumA
    have hb0 : bundleMin B (v 1) ≤ v 1 (B 0) := bundleMin_le B (v 1) 0
    have hb1 : bundleMin B (v 1) ≤ v 1 (B 1) := bundleMin_le B (v 1) 1
    linarith
  by_cases hle : v 1 (A 0) ≤ v 1 (A 1)
  · refine ⟨A, hA, isMMS_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · change maximinShare 𝒜 (v 0) ≤ v 0 (A 0)
      rw [hmax]
      exact bundleMin_le A (v 0) 0
    · change maximinShare 𝒜 (v 1) ≤ v 1 (A 1)
      linarith
  · let A' : Fin 2 → Set α := twoVec (A 1) (A 0)
    have hA' : A' ∈ 𝒜 := by
      refine ⟨fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> exact hA.subset _
      · rw [← hA.iUnion_eq]; ext g
        simp only [Set.mem_iUnion, Fin.exists_fin_two, A', twoVec_zero, twoVec_one]; tauto
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change Disjoint (A 1) (A 0); exact hA.disjoint (by decide : (1 : Fin 2) ≠ 0)
        · change Disjoint (A 0) (A 1); exact hA.disjoint (by decide : (0 : Fin 2) ≠ 1)
        · exact absurd rfl hij
    refine ⟨A', hA', isMMS_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · change maximinShare 𝒜 (v 0) ≤ v 0 (A 1); rw [hmax]; exact bundleMin_le A (v 0) 1
    · change maximinShare 𝒜 (v 1) ≤ v 1 (A 0); linarith

end MaximinShare

/-! ### Shift and scaling invariance -/

section ShiftAndScale

variable {ι α : Type*}

/-- Canonical constant-shifted set function subtracting `c` per item inside `E`. -/
noncomputable def shiftedVal (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) : ℝ :=
  v (S ∩ E) - c * ((S ∩ E).ncard : ℝ)

/-- Definitional equality for `shiftedVal`. -/
theorem shiftedVal_def (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) :
    shiftedVal E v c S = v (S ∩ E) - c * ((S ∩ E).ncard : ℝ) := (rfl)

/-- Evaluation formula for `shiftedVal`. -/
@[simp, grind =]
theorem shiftedVal_apply (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) :
    shiftedVal E v c S = v (S ∩ E) - c * ((S ∩ E).ncard : ℝ) := (rfl)

/-- On singletons `{g}` with `g ∈ E`, `shiftedVal E v c {g} = v {g} - c`. -/
theorem shiftedVal_singleton {E : Set α} {v : Set α → ℝ} {c : ℝ} {g : α} (hg : g ∈ E) :
    shiftedVal E v c {g} = v {g} - c := by
  have hinter : ({g} : Set α) ∩ E = {g} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hg)
  rw [shiftedVal_apply, hinter, Set.ncard_singleton, Nat.cast_one, mul_one]

/-- On subsets `S ⊆ E`, `shiftedVal E v c S = v S - c * (S.ncard : ℝ)`. -/
theorem shiftedVal_eq_of_subset {E : Set α} {v : Set α → ℝ} {c : ℝ} {S : Set α} (hSE : S ⊆ E) :
    shiftedVal E v c S = v S - c * (S.ncard : ℝ) := by
  rw [shiftedVal_apply, Set.inter_eq_left.mpr hSE]

/-- Shifting an additive valuation on `E` by a constant preserves additivity on `E`. -/
theorem isAdditiveOn_shiftedVal {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (c : ℝ) :
    IsAdditiveOn E (shiftedVal E v c) := by
  intro S hSE hS
  rw [shiftedVal_eq_of_subset hSE, hv hSE hS]
  have hsum : ∑ g ∈ hS.toFinset, shiftedVal E v c {g} = ∑ g ∈ hS.toFinset, (v {g} - c) :=
    Finset.sum_congr rfl fun g hg ↦ shiftedVal_singleton (hSE (hS.mem_toFinset.mp hg))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card S hS]
  ring

/-- Constant shifting preserves bi-valuedness of an additive valuation on `E`. -/
theorem IsBiValuedValuationOn.shiftedVal {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) (c : ℝ) :
    IsBiValuedValuationOn E (shiftedVal E v c) := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨isAdditiveOn_shiftedVal hadd c, a - c, b - c, fun g hg ↦ ?_⟩
  rw [shiftedVal_singleton hg]
  rcases hab g hg with h | h <;> simp [h]

/-- Constant shifting preserves tri-valuedness of an additive valuation on `E`. -/
theorem IsTriValuedValuationOn.shiftedVal {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) (c : ℝ) :
    IsTriValuedValuationOn E (shiftedVal E v c) := by
  rcases hv with ⟨hadd, a, b, d, habd⟩
  refine ⟨isAdditiveOn_shiftedVal hadd c, a - c, b - c, d - c, fun g hg ↦ ?_⟩
  rw [shiftedVal_singleton hg]
  rcases habd g hg with h | h | h <;> simp [h]

/-- Scaling preserves bi-valuedness of an additive valuation on `E`. -/
theorem IsBiValuedValuationOn.smul {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) (s : ℝ) :
    IsBiValuedValuationOn E (fun S ↦ s * v S) := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨hadd.smul s, s * a, s * b, fun g hg ↦ ?_⟩
  rcases hab g hg with h | h <;> simp [h]

/-- Scaling preserves tri-valuedness of an additive valuation on `E`. -/
theorem IsTriValuedValuationOn.smul {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) (s : ℝ) :
    IsTriValuedValuationOn E (fun S ↦ s * v S) := by
  rcases hv with ⟨hadd, a, b, d, habd⟩
  refine ⟨hadd.smul s, s * a, s * b, s * d, fun g hg ↦ ?_⟩
  rcases habd g hg with h | h | h <;> simp [h]

/-- If `v` and `v'` are additive on `E` and `v' {g} = v {g} - c` on `E`, then every finite subset
`S ⊆ E` satisfies `v' S = v S - c * (S.ncard : ℝ)`. -/
theorem isAdditiveOn_sub_const_eq {E : Set α} {v v' : Set α → ℝ} {c : ℝ}
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hshift : ∀ g ∈ E, v' {g} = v {g} - c)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) :
    v' S = v S - c * (S.ncard : ℝ) := by
  rw [hv' hSE hS, hv hSE hS]
  have hsum : ∑ g ∈ hS.toFinset, v' {g} = ∑ g ∈ hS.toFinset, (v {g} - c) :=
    Finset.sum_congr rfl fun g hg ↦ hshift g (hSE (hS.mem_toFinset.mp hg))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card S hS]
  ring

/-- On a uniform-cardinality bundle family `A` of finite subsets of `E`, EF1 transfers from
shifted additive valuations `v' i {g} = v i {g} - c i` back to `v` whenever `0 ≤ c i`. -/
theorem isEF1On_of_shift_const {E : Set α} {r : ℕ}
    {v v' : ι → Set α → ℝ} {c : ι → ℝ} {A : ι → Set α}
    (hsub : ∀ k, A k ⊆ E) (hfin : ∀ k, (A k).Finite) (hcard : ∀ k, (A k).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hc : ∀ i, 0 ≤ c i) (hef1 : IsEF1On v' A) :
    IsEF1On v A := by
  intro i j hj
  obtain ⟨g, hg, hle⟩ := hef1 i j hj
  refine ⟨g, hg, ?_⟩
  have hAi := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) (hsub i) (hfin i)
  have hAj := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) (hsub j) (hfin j)
  rw [hcard i] at hAi; rw [hcard j] at hAj
  have hsdiff := (hv i).sdiff_singleton (hsub j) (hfin j) hg
  have hsdiff' := (hv' i).sdiff_singleton (hsub j) (hfin j) hg
  have hsg := hshift i g (hsub j hg)
  linarith [hc i]

/-- Shifting a valuation downward by a constant `d` shifts `bundleMin` by `d`. -/
theorem bundleMin_sub_const [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) (d : ℝ) :
    bundleMin A (fun S ↦ v S - d) = bundleMin A v - d := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_bundleMin A v
  obtain ⟨j₁, hj₁⟩ := exists_eq_bundleMin A (fun S ↦ v S - d)
  exact le_antisymm (by linarith [bundleMin_le A (fun S ↦ v S - d) j₀])
    (by linarith [bundleMin_le A v j₁])

/-- If every bundle in a finite nonempty family `𝒜` is a subset of `E` of finite cardinality `r`
and `v' {g} = v {g} - c` on `E` for additive `v, v'`, then
`maximinShare 𝒜 v = maximinShare 𝒜 v' + c * (r : ℝ)`. -/
theorem maximinShare_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : Set α → ℝ} {c : ℝ}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hshift : ∀ g ∈ E, v' {g} = v {g} - c) :
    maximinShare 𝒜 v = maximinShare 𝒜 v' + c * (r : ℝ) := by
  have hbundle : ∀ B ∈ 𝒜, bundleMin B v' = bundleMin B v - c * (r : ℝ) := fun B hB ↦ by
    have hpt : ∀ j, v' (B j) = v (B j) - c * (r : ℝ) := fun j ↦ by
      rcases h𝒜 B hB j with ⟨hjE, hjfin, hjcard⟩
      rw [isAdditiveOn_sub_const_eq hv hv' hshift hjE hjfin, hjcard]
    have h1 : bundleMin B v' ≤ bundleMin B (fun S ↦ v S - c * (r : ℝ)) :=
      bundleMin_mono fun j ↦ (hpt j).le
    have h2 : bundleMin B (fun S ↦ v S - c * (r : ℝ)) ≤ bundleMin B v' :=
      bundleMin_mono fun j ↦ (hpt j).ge
    rw [le_antisymm h1 h2, bundleMin_sub_const]
  obtain ⟨A₁, hA₁, hmax₁⟩ := exists_mem_maximinShare_eq hfin hne (v := v)
  obtain ⟨A₂, hA₂, hmax₂⟩ := exists_mem_maximinShare_eq hfin hne (v := v')
  exact le_antisymm
    (by linarith [hbundle A₁ hA₁, bundleMin_le_maximinShare hfin hA₁ (v := v')])
    (by linarith [hbundle A₂ hA₂, bundleMin_le_maximinShare hfin hA₂ (v := v)])

/-- On uniform-cardinality feasible bundles of size `r` inside `E`, exact MMS is invariant under
arbitrary per-agent constant shifts `c : ι → ℝ` (with no sign restriction on `c`). -/
theorem isMMS_of_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hA : ∀ i, A i ⊆ E ∧ (A i).Finite ∧ (A i).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A := by
  rw [isMMS_iff] at hmms ⊢
  intro i
  have hmms_eq := maximinShare_shift_const hfin hne h𝒜 (hv i) (hv' i) (hshift i)
  rcases hA i with ⟨hiE, hifin, hicard⟩
  have hval := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) hiE hifin
  rw [hicard] at hval
  linarith [hmms i]

/-- Specialization of `isMMS_of_shift_const` when the target allocation `A` belongs to `𝒜`. -/
theorem isMMS_of_shift_const_of_mem [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hAmem : A ∈ 𝒜)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A :=
  isMMS_of_shift_const hfin hne h𝒜 (h𝒜 A hAmem) hv hv' hshift hmms

/-- Two-way invariance of `IsMMS` under arbitrary per-agent constant shifts on uniform-cardinality
feasible bundles. -/
theorem isMMS_iff_of_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hA : ∀ i, A i ⊆ E ∧ (A i).Finite ∧ (A i).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i) :
    IsMMS 𝒜 v A ↔ IsMMS 𝒜 v' A := by
  refine ⟨fun hmms ↦ ?_, isMMS_of_shift_const hfin hne h𝒜 hA hv hv' hshift⟩
  refine isMMS_of_shift_const hfin hne h𝒜 hA hv' hv (c := fun i ↦ -c i) ?_ hmms
  intro i g hg; linarith [hshift i g hg]

/-- If `v` and `v'` are additive on `E` and `v {g} = s * v' {g}` on `E`, then `v S = s * v' S`
for every finite subset `S ⊆ E`. -/
theorem isAdditiveOn_smul_eq {E : Set α} {v v' : Set α → ℝ} {s : ℝ}
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hscale : ∀ g ∈ E, v {g} = s * v' {g})
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) :
    v S = s * v' S := by
  rw [hv hSE hS, hv' hSE hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g hg ↦ hscale g (hSE (hS.mem_toFinset.mp hg))

/-- Positive (or zero) scalar multiplication commutes with `bundleMin`. -/
theorem bundleMin_smul [Fintype ι] [Nonempty ι]
    (A : ι → Set α) (v : Set α → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    bundleMin A (fun S ↦ s * v S) = s * bundleMin A v := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_bundleMin A v
  obtain ⟨j₁, hj₁⟩ := exists_eq_bundleMin A (fun S ↦ s * v S)
  refine le_antisymm (hj₀ ▸ bundleMin_le A (fun S ↦ s * v S) j₀) ?_
  calc s * bundleMin A v ≤ s * v (A j₁) := mul_le_mul_of_nonneg_left (bundleMin_le A v j₁) hs
    _ = bundleMin A (fun S ↦ s * v S) := hj₁

/-- Positive (or zero) scalar multiplication commutes with `maximinShare` on finite nonempty
allocation families. -/
theorem maximinShare_smul [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} {s : ℝ}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : 0 ≤ s) :
    maximinShare 𝒜 (fun S ↦ s * v S) = s * maximinShare 𝒜 v := by
  obtain ⟨A₁, hA₁, hmax₁⟩ := exists_mem_maximinShare_eq hfin hne (v := fun S ↦ s * v S)
  obtain ⟨A₂, hA₂, hmax₂⟩ := exists_mem_maximinShare_eq hfin hne (v := v)
  refine le_antisymm ?_ ?_
  · calc maximinShare 𝒜 (fun S ↦ s * v S) = s * bundleMin A₁ v := hmax₁ ▸ bundleMin_smul A₁ v hs
      _ ≤ s * maximinShare 𝒜 v := mul_le_mul_of_nonneg_left (bundleMin_le_maximinShare hfin hA₁) hs
  · calc s * maximinShare 𝒜 v = bundleMin A₂ (fun S ↦ s * v S) :=
        hmax₂ ▸ (bundleMin_smul A₂ v hs).symm
      _ ≤ maximinShare 𝒜 (fun S ↦ s * v S) := bundleMin_le_maximinShare hfin hA₂

/-- Nonnegative per-agent scaling preserves `IsAlphaMMS` over any finite nonempty family `𝒜`. -/
theorem isAlphaMMS_of_nonneg_scale [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {s : ι → ℝ} {c : ℝ} {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : ∀ i, 0 ≤ s i)
    (hscale : ∀ i S, v i S = s i * v' i S) (hmms : IsAlphaMMS 𝒜 v' c A) :
    IsAlphaMMS 𝒜 v c A := by
  rw [isAlphaMMS_iff] at hmms ⊢
  intro i
  have hv_eq : v i = fun S ↦ s i * v' i S := funext (hscale i)
  rw [hv_eq, maximinShare_smul hfin hne (hs i)]
  have hmul : s i * (c * maximinShare 𝒜 (v' i)) ≤ s i * v' i (A i) :=
    mul_le_mul_of_nonneg_left (hmms i) (hs i)
  linarith

/-- Nonnegative per-agent scaling preserves exact `IsMMS` over any finite nonempty family `𝒜`. -/
theorem isMMS_of_nonneg_scale [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {s : ι → ℝ} {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : ∀ i, 0 ≤ s i)
    (hscale : ∀ i S, v i S = s i * v' i S) (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A :=
  isAlphaMMS_of_nonneg_scale hfin hne hs hscale hmms

/-- Nonnegative per-agent scaling preserves `IsEF1On`. -/
theorem isEF1On_of_nonneg_scale {v v' : ι → Set α → ℝ} {s : ι → ℝ} {A : ι → Set α}
    (hs : ∀ i, 0 ≤ s i) (hscale : ∀ i S, v i S = s i * v' i S) (hef1 : IsEF1On v' A) :
    IsEF1On v A := by
  intro i j hj
  obtain ⟨g, hg, hle⟩ := hef1 i j hj
  refine ⟨g, hg, ?_⟩
  rw [hscale i (A j \ {g}), hscale i (A i)]
  exact mul_le_mul_of_nonneg_left hle (hs i)

end ShiftAndScale

/-! ### Concrete finite separation and sharpness witnesses -/

section Witnesses

private noncomputable def finWeightVal {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) : ℝ := by
  classical exact ∑ g : Fin n, if g ∈ S then w g else 0

private lemma finWeightVal_singleton {n : ℕ} (w : Fin n → ℝ) (g : Fin n) :
    finWeightVal w {g} = w g := by
  classical simp [finWeightVal]

private lemma finWeightVal_finset {n : ℕ} (w : Fin n → ℝ) (T : Finset (Fin n)) :
    finWeightVal w (T : Set (Fin n)) = ∑ g ∈ T, w g := by
  classical simp [finWeightVal, Finset.sum_ite_mem]

private lemma finWeightVal_univ {n : ℕ} (w : Fin n → ℝ) :
    finWeightVal w Set.univ = ∑ g : Fin n, w g := by
  rw [← Finset.coe_univ, finWeightVal_finset]

private lemma finWeightVal_sdiff_singleton {n : ℕ} (w : Fin n → ℝ) (T : Finset (Fin n))
    (g : Fin n) :
    finWeightVal w ((T : Set (Fin n)) \ {g}) = ∑ x ∈ T.erase g, w x := by
  rw [← Finset.coe_singleton, ← Finset.coe_sdiff, finWeightVal_finset,
    Finset.sdiff_singleton_eq_erase]

private lemma isAdditiveOn_finWeightVal {n : ℕ} (w : Fin n → ℝ) (E : Set (Fin n)) :
    IsAdditiveOn E (finWeightVal w) := by
  intro S _ hS; classical
  have h : ∀ g : Fin n, (if g ∈ S then w g else 0) = if g ∈ hS.toFinset then w g else 0 :=
    fun g ↦ by simp
  simp [finWeightVal, h, Finset.sum_ite_mem]

private lemma isAllocationOn_fin2_finsets {n : ℕ} {S₀ S₁ : Finset (Fin n)}
    (hu : S₀ ∪ S₁ = Finset.univ) (hd : Disjoint S₀ S₁) :
    IsAllocationOn Set.univ (twoVec (S₀ : Set (Fin n)) (S₁ : Set (Fin n))) := by
  refine ⟨fun _ ↦ Set.subset_univ _, ?_, fun i j hij ↦ ?_⟩
  · ext g; refine ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ ?_⟩; simp only [Set.mem_iUnion]
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ g) with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [Function.onFun]
    · exact absurd rfl hij
    · rw [twoVec_mk0, twoVec_mk1, Finset.disjoint_coe]; exact hd
    · rw [twoVec_mk1, twoVec_mk0, Finset.disjoint_coe]; exact hd.symm
    · exact absurd rfl hij

private lemma isAllocationOn_fin3_finsets {n : ℕ} {S₀ S₁ S₂ : Finset (Fin n)}
    (hu : S₀ ∪ S₁ ∪ S₂ = Finset.univ)
    (hd01 : Disjoint S₀ S₁) (hd02 : Disjoint S₀ S₂) (hd12 : Disjoint S₁ S₂) :
    IsAllocationOn Set.univ
      (threeVec (S₀ : Set (Fin n)) (S₁ : Set (Fin n)) (S₂ : Set (Fin n))) := by
  refine ⟨fun _ ↦ Set.subset_univ _, ?_, fun i j hij ↦ ?_⟩
  · ext g; refine ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ ?_⟩; simp only [Set.mem_iUnion]
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ g) with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [Function.onFun]
    · exact absurd rfl hij
    · rw [threeVec_mk0, threeVec_mk1, Finset.disjoint_coe]; exact hd01
    · rw [threeVec_mk0, threeVec_mk2, Finset.disjoint_coe]; exact hd02
    · rw [threeVec_mk1, threeVec_mk0, Finset.disjoint_coe]; exact hd01.symm
    · exact absurd rfl hij
    · rw [threeVec_mk1, threeVec_mk2, Finset.disjoint_coe]; exact hd12
    · rw [threeVec_mk2, threeVec_mk0, Finset.disjoint_coe]; exact hd02.symm
    · rw [threeVec_mk2, threeVec_mk1, Finset.disjoint_coe]; exact hd12.symm
    · exact absurd rfl hij

private lemma maximinShare_fin3_112_le :
    let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
    maximinShare {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B}
      (finWeightVal w) ≤ 2 := by
  intro w
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty Set.univ
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  rw [maximinShare_le_iff hfin hne]; intro B hB
  have hsum := hadd.sum_of_isAllocationOn hB (Set.toFinite Set.univ)
  rw [finWeightVal_univ, Fin.sum_univ_three, Fin.sum_univ_two] at hsum
  have hb0 := bundleMin_le B (finWeightVal w) 0
  have hb1 := bundleMin_le B (finWeightVal w) 1
  norm_num [w] at hsum; linarith

private lemma maximinShare_fin5_unit_le (k : Fin 5) :
    let w : Fin 5 → ℝ := fun g ↦ if g = k then 1 else 0
    maximinShare {B : Fin 3 → Set (Fin 5) | IsAllocationOn Set.univ B}
      (finWeightVal w) ≤ 1 := by
  intro w
  let 𝒜 : Set (Fin 3 → Set (Fin 5)) := {B | IsAllocationOn Set.univ B}
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty Set.univ
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  rw [maximinShare_le_iff hfin hne]; intro B hB
  have hb0 := bundleMin_le B (finWeightVal w) 0
  have hmono := hadd.mono_of_isNonnegOn (fun g _ ↦ by
    rw [finWeightVal_singleton]; dsimp [w]; split_ifs <;> norm_num)
    (hB.subset 0) (Set.subset_univ _) (Set.toFinite Set.univ)
  have hU : finWeightVal w Set.univ = 1 := by
    rw [finWeightVal_univ]; fin_cases k <;> simp [w]
  linarith

/-- Separation of valuation classes on `Fin 3`: there exists a bi-valued additive valuation
that is not binary. -/
theorem exists_isBiValuedValuationOn_not_isBinaryValuationOn :
    ∃ v : Set (Fin 3) → ℝ,
      IsBiValuedValuationOn Set.univ v ∧ ¬ IsBinaryValuationOn Set.univ v := by
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 2
  refine ⟨finWeightVal w, ⟨isAdditiveOn_finWeightVal w Set.univ, 1, 2, fun g _ ↦ ?_⟩, ?_⟩
  · rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · intro hbin; have h1 := hbin.2 1 (Set.mem_univ 1)
    rw [finWeightVal_singleton] at h1; norm_num [w] at h1

/-- Separation of valuation classes on `Fin 3`: there exists a tri-valued additive valuation
that is not bi-valued. -/
theorem exists_isTriValuedValuationOn_not_isBiValuedValuationOn :
    ∃ v : Set (Fin 3) → ℝ,
      IsTriValuedValuationOn Set.univ v ∧ ¬ IsBiValuedValuationOn Set.univ v := by
  let w : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  refine ⟨finWeightVal w, ⟨isAdditiveOn_finWeightVal w Set.univ, 0, 1, 2, fun g _ ↦ ?_⟩, ?_⟩
  · rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · rintro ⟨_, a, b, hab⟩
    have h0 := hab 0 (Set.mem_univ 0); have h1 := hab 1 (Set.mem_univ 1)
    have h2 := hab 2 (Set.mem_univ 2); rw [finWeightVal_singleton] at h0 h1 h2
    simp only [w, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one,
      Nat.mod_succ, Nat.cast_ofNat] at h0 h1 h2
    rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- Separation between additive and nonnegative valuations on `Fin 2`. -/
theorem exists_isAdditiveOn_not_isNonnegOn :
    ∃ v : Set (Fin 2) → ℝ, IsAdditiveOn Set.univ v ∧ ¬ IsNonnegOn Set.univ v := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  refine ⟨finWeightVal w, isAdditiveOn_finWeightVal w Set.univ, fun hnn ↦ ?_⟩
  have h0 := hnn 0 (Set.mem_univ 0); rw [finWeightVal_singleton] at h0; norm_num [w] at h0

/-- Separation between general set functions and additive valuations on `Fin 2`: a unit-demand
valuation is non-additive. -/
theorem exists_not_isAdditiveOn :
    ∃ v : Set (Fin 2) → ℝ, ¬ IsAdditiveOn Set.univ v := by
  classical
  let v : Set (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  refine ⟨v, fun hadd ↦ ?_⟩
  have h := hadd (Set.subset_univ _) (Set.toFinite Set.univ)
  have htoFin : (Set.toFinite (Set.univ : Set (Fin 2))).toFinset = Finset.univ := by ext x; simp
  rw [htoFin, Fin.sum_univ_two] at h; norm_num [v] at h

/-- Witness on `Fin 2` agents and `Fin 3` goods: a binary additive allocation that is `IsEF1On`
yet exhibits strict envy (`EnviesOn`). -/
theorem exists_isAllocationOn_isEF1On_and_enviesOn :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ IsEF1On v A ∧ EnviesOn v A 0 1 := by
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0}
  let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, A, fun _ ↦ ⟨isAdditiveOn_finWeightVal w Set.univ, fun _ _ ↦
    Or.inr (by dsimp [v]; rw [finWeightVal_singleton])⟩, hA, ?_, ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨1, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_one]; refine ⟨1, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₁, w]
  · dsimp [A, v]
    rw [enviesOn_iff, twoVec_zero, twoVec_one, finWeightVal_finset, finWeightVal_finset]
    simp [S₀, S₁, w]

/-- Witness on `Fin 2` agents and `Fin 3` goods: an allocation exhibiting `EF1EnviesOn` and hence
failing `IsEF1On`. -/
theorem exists_isAllocationOn_ef1EnviesOn_not_isEF1On :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ EF1EnviesOn v A 0 1 ∧ ¬ IsEF1On v A := by
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := ∅
  let S₁ : Finset (Fin 3) := Finset.univ
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hef1e : EF1EnviesOn v A 0 1 := by
    refine ⟨⟨0, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩, fun g _ ↦ ?_⟩
    dsimp [A, v]; rw [twoVec_zero, twoVec_one, finWeightVal_sdiff_singleton, finWeightVal_finset]
    fin_cases g <;> simp [S₀, S₁, w]
  refine ⟨v, A, fun _ ↦ ⟨isAdditiveOn_finWeightVal w Set.univ, fun _ _ ↦
    Or.inr (by dsimp [v]; rw [finWeightVal_singleton])⟩, hA, hef1e,
    fun hef1 ↦ (isEF1On_iff_not_ef1EnviesOn.mp hef1) 0 1 hef1e⟩

/-- Witness on `Fin 2` agents and `Fin 3` goods: an allocation with bi-valued additive
valuations that satisfies `IsEF1On` and `IsAlphaMMS _ _ (1 / 2)` yet fails `IsMMS`. -/
theorem exists_isAllocationOn_isEF1On_not_isMMS :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBiValuedValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ IsEF1On v A ∧
      IsAlphaMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v (1 / 2) A ∧
      ¬ IsMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v A := by
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  let M₀ : Finset (Fin 3) := {0, 1}; let M₁ : Finset (Fin 3) := {2}
  let M : Fin 2 → Set (Fin 3) := twoVec (M₀ : Set (Fin 3)) (M₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hM : IsAllocationOn Set.univ M := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  have hmms_eq : maximinShare 𝒜 (finWeightVal w) = 2 := by
    refine le_antisymm maximinShare_fin3_112_le (le_maximinShare_of_mem hfin hM fun j ↦ ?_)
    fin_cases j <;> dsimp [M]
    · rw [twoVec_zero, finWeightVal_finset]; simp [M₀, w]; norm_num
    · rw [twoVec_one, finWeightVal_finset]; simp [M₁, w]
  refine ⟨v, A, fun _ ↦ ⟨hadd, 1, 2, fun g _ ↦ ?_⟩, hA, ?_, ?_, ?_⟩
  · dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · intro i j _; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₁, w]
  · rw [isAlphaMMS_iff]; intro i
    change (1 / 2) * maximinShare 𝒜 (finWeightVal w) ≤ finWeightVal w (A i); rw [hmms_eq]
    fin_cases i <;> dsimp [A]
    · rw [twoVec_zero, finWeightVal_finset]; simp [S₀, w]
    · rw [twoVec_one, finWeightVal_finset]; simp [S₁, w]
  · intro hmms; have h0 := isMMS_iff.mp hmms 0
    change maximinShare 𝒜 (finWeightVal w) ≤ finWeightVal w (A 0) at h0
    rw [hmms_eq] at h0; dsimp [A] at h0
    rw [twoVec_zero, finWeightVal_finset] at h0; simp [S₀, w] at h0

/-- Witness on `Fin 3` agents and `Fin 5` goods: an allocation with binary additive valuations
that satisfies exact `IsMMS` yet fails `IsEF1On`. -/
theorem exists_isAllocationOn_isMMS_not_isEF1On :
    ∃ (v : Fin 3 → Set (Fin 5) → ℝ) (A : Fin 3 → Set (Fin 5)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      IsMMS {B : Fin 3 → Set (Fin 5) | IsAllocationOn Set.univ B} v A ∧
      ¬ IsEF1On v A := by
  let 𝒜 : Set (Fin 3 → Set (Fin 5)) := {B | IsAllocationOn Set.univ B}
  let w₀ : Fin 5 → ℝ := fun _ ↦ 1
  let w₁ : Fin 5 → ℝ := fun g ↦ if g = 1 then 1 else 0
  let w₂ : Fin 5 → ℝ := fun g ↦ if g = 4 then 1 else 0
  let w : Fin 3 → Fin 5 → ℝ := threeVec w₀ w₁ w₂
  let v : Fin 3 → Set (Fin 5) → ℝ := fun i ↦ finWeightVal (w i)
  let S₀ : Finset (Fin 5) := {0}; let S₁ : Finset (Fin 5) := {1, 2, 3}
  let S₂ : Finset (Fin 5) := {4}
  let A : Fin 3 → Set (Fin 5) :=
    threeVec (S₀ : Set (Fin 5)) (S₁ : Set (Fin 5)) (S₂ : Set (Fin 5))
  have hA : IsAllocationOn Set.univ A :=
    isAllocationOn_fin3_finsets (by decide) (by decide) (by decide) (by decide)
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := ⟨A, hA⟩
  have hadd0 : IsAdditiveOn Set.univ (v 0) := isAdditiveOn_finWeightVal (w 0) Set.univ
  have hmms0 : maximinShare 𝒜 (v 0) ≤ 1 := by
    classical
    rw [maximinShare_le_iff hfin hne]; intro B hB; by_contra hgt; rw [not_le] at hgt
    have hcard_eq : ∀ j, v 0 (B j) = ((Finset.univ.filter (· ∈ B j)).card : ℝ) := fun j ↦ by
      dsimp [v, w]; rw [threeVec_zero]; simp [finWeightVal, w₀]
    have hge2 : ∀ j, (2 : ℝ) ≤ v 0 (B j) := fun j ↦ by
      have h1 : 1 < ((Finset.univ.filter (· ∈ B j)).card : ℝ) :=
        (hcard_eq j) ▸ hgt.trans_le (bundleMin_le B (v 0) j)
      have hnat : 2 ≤ (Finset.univ.filter (· ∈ B j)).card := by exact_mod_cast h1
      rw [hcard_eq j]; exact_mod_cast hnat
    have hsum := hadd0.sum_of_isAllocationOn hB (Set.toFinite Set.univ)
    have hU : v 0 Set.univ = 5 := by
      dsimp [v, w]; rw [threeVec_zero, finWeightVal_univ, Fin.sum_univ_five]; norm_num [w₀]
    rw [hU, Fin.sum_univ_three] at hsum; linarith [hge2 0, hge2 1, hge2 2]
  have hmms1 : maximinShare 𝒜 (v 1) ≤ 1 := by
    dsimp [v, w]; rw [threeVec_one]; exact maximinShare_fin5_unit_le 1
  have hmms2 : maximinShare 𝒜 (v 2) ≤ 1 := by
    dsimp [v, w]; rw [threeVec_two]; exact maximinShare_fin5_unit_le 4
  refine ⟨v, A, fun i ↦ ⟨isAdditiveOn_finWeightVal (w i) Set.univ, fun g _ ↦ ?_⟩, hA, ?_, ?_⟩
  · fin_cases i <;> dsimp [v, w] <;> rw [finWeightVal_singleton]
    · rw [threeVec_zero]; simp [w₀]
    · rw [threeVec_one]; fin_cases g <;> simp [w₁]
    · rw [threeVec_two]; fin_cases g <;> simp [w₂]
  · rw [isMMS_iff]; intro i; fin_cases i
    · have hval : v 0 (A 0) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_zero]; rw [finWeightVal_finset]; simp [S₀, w₀]
      change maximinShare 𝒜 (v 0) ≤ v 0 (A 0); linarith
    · have hval : v 1 (A 1) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_one]; rw [finWeightVal_finset]; simp [S₁, w₁]
      change maximinShare 𝒜 (v 1) ≤ v 1 (A 1); linarith
    · have hval : v 2 (A 2) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_two]; rw [finWeightVal_finset]; simp [S₂, w₂]
      change maximinShare 𝒜 (v 2) ≤ v 2 (A 2); linarith
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨1, by dsimp [A]; rw [threeVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [threeVec_one] at hg; simpa using hg
    dsimp [A, v, w] at hle
    simp only [threeVec_zero, threeVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle

/-- Simultaneous `IsMMS` and `IsEF1On` witness on `Fin 2` agents and `Fin 3` goods. -/
theorem exists_isAllocationOn_isMMS_and_isEF1On :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBiValuedValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      IsMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v A ∧
      IsEF1On v A := by
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0, 1}; let S₁ : Finset (Fin 3) := {2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  have hmms_le : maximinShare 𝒜 (finWeightVal w) ≤ 2 := maximinShare_fin3_112_le
  refine ⟨v, A, fun _ ↦ ⟨hadd, 1, 2, fun g _ ↦ ?_⟩, hA, ?_, ?_⟩
  · dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · rw [isMMS_iff]; intro i; fin_cases i
    · have h0 : v 0 (A 0) = 2 := by
        dsimp [A, v]; rw [twoVec_zero, finWeightVal_finset]; simp [S₀, w]; norm_num
      change maximinShare 𝒜 (finWeightVal w) ≤ v 0 (A 0); linarith
    · have h1 : v 1 (A 1) = 2 := by
        dsimp [A, v]; rw [twoVec_one, finWeightVal_finset]; simp [S₁, w]
      change maximinShare 𝒜 (finWeightVal w) ≤ v 1 (A 1); linarith
  · refine IsEF1On.of_isAllocationOn_not_enviesOn hA (Set.toFinite Set.univ) (fun _ ↦ hadd)
      (fun _ g _ ↦ by dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> norm_num [w])
      fun i j ↦ ?_
    rw [not_enviesOn_iff]; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; rw [finWeightVal_finset]
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_one]; rw [finWeightVal_finset]

/-- Sharpness of `0 ≤ c i` in `isEF1On_of_shift_const`: on a uniform-cardinality `r = 2`
allocation of `Fin 4`, shifting by `c = -1 < 0` can produce an `IsEF1On` valuation `v'` from a
valuation `v` that is not `IsEF1On`. -/
theorem exists_not_isEF1On_of_neg_shift :
    ∃ (v v' : Fin 2 → Set (Fin 4) → ℝ) (c : Fin 2 → ℝ) (A : Fin 2 → Set (Fin 4)),
      IsAllocationOn Set.univ A ∧
      (∀ k, (A k).Finite ∧ (A k).ncard = 2) ∧
      (∀ i, IsAdditiveOn Set.univ (v i) ∧ IsAdditiveOn Set.univ (v' i)) ∧
      (∀ i g, v' i {g} = v i {g} - c i) ∧
      (∀ i, c i < 0) ∧
      IsEF1On v' A ∧ ¬ IsEF1On v A := by
  let w₀ : Fin 4 → ℝ := fun g ↦ if g = 0 ∨ g = 1 then 0 else 1
  let w₁ : Fin 4 → ℝ := fun _ ↦ 0
  let w₀' : Fin 4 → ℝ := fun g ↦ w₀ g + 1; let w₁' : Fin 4 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 4) → ℝ := twoVec (finWeightVal w₀) (finWeightVal w₁)
  let v' : Fin 2 → Set (Fin 4) → ℝ := twoVec (finWeightVal w₀') (finWeightVal w₁')
  let c : Fin 2 → ℝ := fun _ ↦ -1
  let S₀ : Finset (Fin 4) := {0, 1}; let S₁ : Finset (Fin 4) := {2, 3}
  let A : Fin 2 → Set (Fin 4) := twoVec (S₀ : Set (Fin 4)) (S₁ : Set (Fin 4))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, v', c, A, hA, fun k ↦ ?_, fun i ↦ ?_, fun i g ↦ ?_, fun _ ↦ by norm_num [c], ?_, ?_⟩
  · fin_cases k <;> dsimp [A]
    · rw [twoVec_zero]; exact ⟨Set.toFinite _, by simp [S₀]⟩
    · rw [twoVec_one]; exact ⟨Set.toFinite _, by simp [S₁]⟩
  · fin_cases i <;> dsimp [v, v']
    · simp only [twoVec_zero]; exact ⟨isAdditiveOn_finWeightVal _ _, isAdditiveOn_finWeightVal _ _⟩
    · simp only [twoVec_one]; exact ⟨isAdditiveOn_finWeightVal _ _, isAdditiveOn_finWeightVal _ _⟩
  · fin_cases i <;> dsimp [v, v', c]
    · simp only [twoVec_zero]; rw [finWeightVal_singleton, finWeightVal_singleton]
      dsimp [w₀']; ring
    · simp only [twoVec_one]; rw [finWeightVal_singleton, finWeightVal_singleton]
      dsimp [w₁', w₁]; ring
  · intro i j _; fin_cases i <;> fin_cases j <;> dsimp [A, v']
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, w₀', w₀]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, S₁, w₀', w₀]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, S₁, w₁']
    · simp only [twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₁, w₁']
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨2, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [twoVec_one] at hg; simpa using hg
    dsimp [A, v] at hle; simp only [twoVec_zero, twoVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle <;> norm_num at hle

/-- Sharpness of `IsNonnegOn` in `IsEF1On.of_not_enviesOn`: for negative additive chores on
`Fin 3`, an envy-free allocation can fail `IsEF1On`. -/
theorem exists_not_isEF1On_of_not_isNonnegOn :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsAdditiveOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      (∀ i j, ¬ EnviesOn v A i j) ∧
      ¬ IsEF1On v A := by
  let w₀ : Fin 3 → ℝ := fun g ↦ if g = 0 then -1.5 else -1
  let w₁ : Fin 3 → ℝ := fun g ↦ if g = 0 then -3 else -1
  let v : Fin 2 → Set (Fin 3) → ℝ := twoVec (finWeightVal w₀) (finWeightVal w₁)
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, A, fun i ↦ ?_, hA, ?_, ?_⟩
  · fin_cases i <;> dsimp [v]
    · rw [twoVec_zero]; exact isAdditiveOn_finWeightVal _ _
    · rw [twoVec_one]; exact isAdditiveOn_finWeightVal _ _
  · intro i j; rw [not_enviesOn_iff]; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; rw [finWeightVal_finset]
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w₀]; norm_num
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w₁]; norm_num
    · simp only [twoVec_one]; rw [finWeightVal_finset]
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨1, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [twoVec_one] at hg; simpa using hg
    dsimp [A, v] at hle; simp only [twoVec_zero, twoVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle <;> norm_num at hle

end Witnesses
end FairDivisionCore

/-! ### Ownership Distribution Fairness Bridge -/

section OwnershipFairnessBridge

/-- **Equal ownership uniquely maximises `α`-fair social welfare for every `α > 0`, with sharp
`α = 0` utilitarian boundary:**
1. For every `α > 0`, the equal-ownership profile `![(1 : ℝ), 1]` is the **unique** maximiser of
   `alphaFairnessObj α` on `budgetSimplexTwo`.
2. At `α = 0` (pure utilitarian welfare), two distinct allocations `x ≠ y` in `budgetSimplexTwo`
   both maximise `alphaFairnessObj 0`. -/
theorem equal_ownership_unique_alpha_fair_opt :
    (∀ α : ℝ, 0 < α →
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj α z ≤
          AlphaFairCore.alphaFairnessObj α ![(1 : ℝ), 1]) ∧
      ∀ x ∈ AlphaFairCore.budgetSimplexTwo,
        (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
          AlphaFairCore.alphaFairnessObj α z ≤ AlphaFairCore.alphaFairnessObj α x) →
        x = ![(1 : ℝ), 1]) ∧
    (∃ x y : Fin 2 → ℝ,
      x ∈ AlphaFairCore.budgetSimplexTwo ∧ y ∈ AlphaFairCore.budgetSimplexTwo ∧ x ≠ y ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 x) ∧
      (∀ z ∈ AlphaFairCore.budgetSimplexTwo,
        AlphaFairCore.alphaFairnessObj 0 z ≤ AlphaFairCore.alphaFairnessObj 0 y)) :=
  ⟨fun _ hα => ⟨(AlphaFairCore.isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec hα.le).2,
      fun _ hx hmax => AlphaFairCore.eq_oneVec_of_isMaxOn_budgetSimplexTwo hα hx hmax⟩,
   AlphaFairCore.exists_ne_isMaxOn_alphaFairnessObj_zero_budgetSimplexTwo⟩

/-- **Indivisible ownership lot fairness separation:** EF1 and MMS are strictly incomparable in
general (there exists an EF1 allocation failing MMS on `Fin 2 × Fin 3`, and an MMS allocation
failing EF1 on `Fin 3 × Fin 5`). -/
theorem indivisible_share_ef1_mms_separation :
    (∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      FairDivisionCore.IsAllocationOn (Set.univ : Set (Fin 3)) A ∧
      FairDivisionCore.IsEF1On v A ∧
      ¬ FairDivisionCore.IsMMS
          {B : Fin 2 → Set (Fin 3) | FairDivisionCore.IsAllocationOn Set.univ B} v A) ∧
    (∃ (v : Fin 3 → Set (Fin 5) → ℝ) (A : Fin 3 → Set (Fin 5)),
      FairDivisionCore.IsAllocationOn (Set.univ : Set (Fin 5)) A ∧
      FairDivisionCore.IsMMS
        {B : Fin 3 → Set (Fin 5) | FairDivisionCore.IsAllocationOn Set.univ B} v A ∧
      ¬ FairDivisionCore.IsEF1On v A) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, A, _, halloc, hef1, _, hnotmms⟩ :=
      FairDivisionCore.exists_isAllocationOn_isEF1On_not_isMMS
    exact ⟨v, A, halloc, hef1, hnotmms⟩
  · obtain ⟨v, A, _, halloc, hmms, hnotef1⟩ :=
      FairDivisionCore.exists_isAllocationOn_isMMS_not_isEF1On
    exact ⟨v, A, halloc, hmms, hnotef1⟩

end OwnershipFairnessBridge

end AlphaFairOwnershipDistribution

#print axioms AlphaFairOwnershipDistribution.AlphaFairCore.isMaxOn_alphaFairnessObj_iff_pos_and_forall_sum_le
#print axioms AlphaFairOwnershipDistribution.AlphaFairCore.isMaxOn_alphaFairnessObj_budgetSimplexTwo_oneVec
#print axioms AlphaFairOwnershipDistribution.AlphaFairCore.eq_oneVec_of_isMaxOn_budgetSimplexTwo
#print axioms AlphaFairOwnershipDistribution.FairDivisionCore.exists_isAllocationOn_isEF1On_not_isMMS
#print axioms AlphaFairOwnershipDistribution.FairDivisionCore.exists_isAllocationOn_isMMS_not_isEF1On
#print axioms AlphaFairOwnershipDistribution.equal_ownership_unique_alpha_fair_opt
#print axioms AlphaFairOwnershipDistribution.indivisible_share_ef1_mms_separation
