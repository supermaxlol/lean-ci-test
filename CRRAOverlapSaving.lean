/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EISPlan
import OverlappingPayoffs

/-!
# Overlapping payoffs beyond log utility: CRRA saving in closed form (Stage 1034)

Stage 480 (`OverlappingPayoffs`) solved the log household's portfolio when issue payoffs overlap
across states and left non-log utility with overlap open. Stage 504 (`CrraOverlap`) gave the
equilibrium for relative risk aversion above one. Stage 669 (`EISPlan`) solved consumption and
saving for any homogeneous certainty equivalent `M` with felicity `U ρ c = c^ρ / ρ`. This stage
connects them. It shows that time-additive expected CRRA utility over overlapping payoffs is
Stage 669's problem with `M` the CRRA certainty equivalent, so Stage 669's closed form is the CRRA
household's saving rule. It then states, with proofs, which log results fail.

**Setting.** States `s` with weights `π s > 0`. Issue `j` pays `R s j ≥ 0` per unit in state `s`
and costs `q j`. A household with resources `y > 0` consumes `c` now and holds units `z ≥ 0`, with
`c + Σ q z ≤ y`. Wealth in state `s` is `stateW R z s = Σ_j R s j z_j`, which is Stage 480's `W` at
spending `q z` (`stateW_eq_W`). Utility is `U ρ c + β Σ_s π_s U ρ (stateW R z s)` with
`ρ = 1 - γ` for relative risk aversion `γ > 0`, `γ ≠ 1`.

**Reduction to Stage 669.**

* `U_crraCE`: with `crraCE z = (Σ π (stateW R z)^ρ)^(1/ρ)`, `U ρ (crraCE z) = Σ π U ρ (stateW R z)`.
  Expected CRRA utility of next-period wealth is the felicity of its certainty equivalent.
* `crraCE_homog`: the certainty equivalent is homogeneous of degree one, as Stage 669 needs.
* `crra_plan_optimal`: if `m > 0` bounds the certainty equivalent per unit spent, consuming
  `c₀ = y / (1 + k)`, `k = (β m^ρ)^(1/(1 - ρ))`, gives at least the expected utility of every
  affordable plan with positive wealth in every state (Stage 669's `foc_solution` and
  `plan_optimal`). `crra_plan_attained`: with a portfolio `z*` that costs one and reaches `m`, the
  plan `(c₀, (y - c₀) z*)` is affordable and attains the bound (Stage 669's `attained`).
* `saving_closed`: saving is `y - c₀ = srate ρ β m · y` with `srate = k / (1 + k)`.

**Where the log results fail.**

* `srate_log`: at `ρ = 0` the formula gives the log rate `β / (1 + β)`, the same at every return.
* `srate_strictMono`, `srate_strictAnti`, `srate_injective`: for every `ρ ≠ 0` the saving rate
  depends on the return `m`. It rises with `m` when `0 < ρ < 1` (risk aversion below one) and falls
  with `m` when `ρ < 0` (risk aversion above one). So the log result that saving is a fixed share of
  resources, used throughout the log loops, holds for no other CRRA utility.
* `log_proportional`: with payoffs that do not overlap, the log rule spends `π_j S` on issue `j`
  whatever the prices (Stage 480's `kelly_optimal` with `diagonal_kelly`).
* `crra_diag_optimal`, `proportional_not_crra` (**NEGATIVE**): with two equal states, prices
  `(1, 4)`, savings `3` and risk aversion `2` (`ρ = -1`), the CRRA optimum spends `(1, 2)`, and
  the proportional rule `(3/2, 3/2)` is strictly worse. `crra_not_log`: under log utility the CRRA
  spending is strictly worse than the proportional rule. Spending on each issue depends on prices
  and risk aversion once utility is not log.

Status: **PROVED** for the claims above (the portfolio comparison is **NEGATIVE** for the
log rule beyond log).

**Not claimed here.** The bound `m` and the portfolio `z*` that attains it are taken as given
(their existence is Stage 660's). The equilibrium of the joint issue market with CRRA households
and overlap is Stage 504's for risk aversion above one; risk aversion below one with overlap, and
the saving fixed point of the loop for `ρ < 0` (Stage 696, open), are not settled here. HARA
utility is not covered.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace CRRAOverlapSaving

open EISPlan

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Wealth in state `s` from holding units `z`. -/
def stateW (R : Sx → J → ℝ) (z : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * z j

/-- The CRRA certainty equivalent of next-period wealth. -/
def crraCE (π : Sx → ℝ) (R : Sx → J → ℝ) (ρ : ℝ) (z : J → ℝ) : ℝ :=
  (∑ s, π s * stateW R z s ^ ρ) ^ (1 / ρ)

/-- The ratio of saving to consumption. -/
def kap (ρ β m : ℝ) : ℝ := (β * m ^ ρ) ^ (1 / (1 - ρ))

/-- The saving rate. -/
def srate (ρ β m : ℝ) : ℝ := kap ρ β m / (1 + kap ρ β m)

omit [Fintype Sx] in
theorem stateW_eq_W (R : Sx → J → ℝ) (q z : J → ℝ) (hq : ∀ j, 0 < q j) (s : Sx) :
    stateW R z s = OverlappingPayoffs.W R q (fun j => q j * z j) s := by
  unfold stateW OverlappingPayoffs.W
  exact Finset.sum_congr rfl fun j _ => by rw [mul_div_cancel_left₀ _ (hq j).ne']

theorem sumPow_nonneg (π : Sx → ℝ) (hπ : ∀ s, 0 ≤ π s) (R : Sx → J → ℝ) (ρ : ℝ) (z : J → ℝ)
    (hW : ∀ s, 0 ≤ stateW R z s) : 0 ≤ ∑ s, π s * stateW R z s ^ ρ :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hπ s) (Real.rpow_nonneg (hW s) ρ)

/-- **Expected CRRA utility is the felicity of the certainty equivalent.** -/
theorem U_crraCE (π : Sx → ℝ) (hπ : ∀ s, 0 ≤ π s) (R : Sx → J → ℝ) {ρ : ℝ} (hρ0 : ρ ≠ 0)
    (z : J → ℝ) (hW : ∀ s, 0 ≤ stateW R z s) :
    U ρ (crraCE π R ρ z) = ∑ s, π s * U ρ (stateW R z s) := by
  unfold U crraCE
  rw [← Real.rpow_mul (sumPow_nonneg π hπ R ρ z hW), one_div_mul_cancel hρ0, Real.rpow_one,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem crraCE_pos [Nonempty Sx] (π : Sx → ℝ) (hπ : ∀ s, 0 < π s) (R : Sx → J → ℝ) (ρ : ℝ)
    (z : J → ℝ) (hW : ∀ s, 0 < stateW R z s) : 0 < crraCE π R ρ z := by
  unfold crraCE
  refine Real.rpow_pos_of_pos ?_ _
  exact Finset.sum_pos (fun s _ => mul_pos (hπ s) (Real.rpow_pos_of_pos (hW s) ρ))
    Finset.univ_nonempty

omit [Fintype Sx] in
theorem stateW_smul (R : Sx → J → ℝ) (z : J → ℝ) (t : ℝ) (s : Sx) :
    stateW R (t • z) s = t * stateW R z s := by
  unfold stateW
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype Sx] in
theorem stateW_nonneg (R : Sx → J → ℝ) (hR : ∀ s j, 0 ≤ R s j) (z : J → ℝ) (hz : ∀ j, 0 ≤ z j)
    (s : Sx) : 0 ≤ stateW R z s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hz j)

/-- **The certainty equivalent is homogeneous of degree one.** -/
theorem crraCE_homog (π : Sx → ℝ) (hπ : ∀ s, 0 ≤ π s) (R : Sx → J → ℝ) (hR : ∀ s j, 0 ≤ R s j)
    {ρ : ℝ} (hρ0 : ρ ≠ 0) (z : J → ℝ) (t : ℝ) (hz : ∀ j, 0 ≤ z j) (ht : 0 < t) :
    crraCE π R ρ (t • z) = t * crraCE π R ρ z := by
  unfold crraCE
  have hW := stateW_nonneg R hR z hz
  have h1 : ∑ s, π s * stateW R (t • z) s ^ ρ = t ^ ρ * ∑ s, π s * stateW R z s ^ ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [stateW_smul, Real.mul_rpow ht.le (hW s)]
    ring
  rw [h1, Real.mul_rpow (Real.rpow_nonneg ht.le ρ) (sumPow_nonneg π hπ R ρ z hW),
    ← Real.rpow_mul ht.le, mul_one_div_cancel hρ0, Real.rpow_one]

/-- **The CRRA household's plan.** Consume `c₀ = y / (1 + k)` and save the rest. -/
theorem crra_plan_optimal [Nonempty Sx] {ρ β y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hy : 0 < y) (hm : 0 < m) (π : Sx → ℝ) (hπ : ∀ s, 0 < π s) (R : Sx → J → ℝ) (q : J → ℝ)
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → crraCE π R ρ z ≤ m * ∑ j, q j * z j)
    {c : ℝ} {z : J → ℝ} (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hbud : c + ∑ j, q j * z j ≤ y)
    (hW : ∀ s, 0 < stateW R z s) :
    U ρ c + β * ∑ s, π s * U ρ (stateW R z s) ≤
      U ρ (y / (1 + kap ρ β m)) + β * U ρ (m * (y - y / (1 + kap ρ β m))) := by
  obtain ⟨h0, h1, hfoc⟩ := foc_solution hρ1 hβ hy hm
  rw [← U_crraCE π (fun s => (hπ s).le) R hρ0 z (fun s => (hW s).le)]
  exact plan_optimal hρ1 hρ0 hβ hm hbound h0 h1 hfoc hc hz hbud (crraCE_pos π hπ R ρ z hW)

/-- **The plan is attained.** -/
theorem crra_plan_attained {ρ β y m : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hy : 0 < y)
    (hm : 0 < m) (π : Sx → ℝ) (hπ : ∀ s, 0 ≤ π s) (R : Sx → J → ℝ) (hR : ∀ s j, 0 ≤ R s j)
    (q : J → ℝ) {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : ∑ j, q j * zs j = 1)
    (hMs : crraCE π R ρ zs = m) :
    let c₀ := y / (1 + kap ρ β m)
    c₀ + ∑ j, q j * ((y - c₀) • zs) j = y ∧
      U ρ c₀ + β * ∑ s, π s * U ρ (stateW R ((y - c₀) • zs) s) =
        U ρ c₀ + β * U ρ (m * (y - c₀)) := by
  intro c₀
  obtain ⟨_, h1, _⟩ := foc_solution hρ1 hβ hy hm
  have hat := attained (γ := β) (ρ := ρ) (fun z t hz ht => crraCE_homog π hπ R hR hρ0 z t hz ht)
    hzs hq hMs h1
  refine ⟨hat.1, ?_⟩
  have hnn : ∀ j, 0 ≤ ((y - c₀) • zs) j := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (sub_pos.2 h1).le (hzs j)
  rw [← U_crraCE π hπ R hρ0 _ (stateW_nonneg R hR _ hnn)]
  exact hat.2

theorem kap_pos {ρ β m : ℝ} (hβ : 0 < β) (hm : 0 < m) : 0 < kap ρ β m :=
  Real.rpow_pos_of_pos (mul_pos hβ (Real.rpow_pos_of_pos hm ρ)) _

/-- **Saving in closed form.** -/
theorem saving_closed {ρ β y m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    y - y / (1 + kap ρ β m) = srate ρ β m * y := by
  have hk := kap_pos (ρ := ρ) hβ hm
  unfold srate
  field_simp
  ring

/-- **The log limit.** -/
theorem srate_log (β m : ℝ) : srate 0 β m = β / (1 + β) := by
  unfold srate kap
  simp

theorem frac_lt {k1 k2 : ℝ} (h1 : 0 ≤ k1) (h12 : k1 < k2) : k1 / (1 + k1) < k2 / (1 + k2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Risk aversion below one: saving rises with the return.** -/
theorem srate_strictMono {ρ β m1 m2 : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ : 0 < β) (hm1 : 0 < m1)
    (h12 : m1 < m2) : srate ρ β m1 < srate ρ β m2 := by
  unfold srate
  refine frac_lt (kap_pos hβ hm1).le ?_
  unfold kap
  have hA : β * m1 ^ ρ < β * m2 ^ ρ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hm1.le h12 hρ0) hβ
  exact Real.rpow_lt_rpow (mul_pos hβ (Real.rpow_pos_of_pos hm1 ρ)).le hA
    (one_div_pos.2 (by linarith))

/-- **Risk aversion above one: saving falls with the return.** -/
theorem srate_strictAnti {ρ β m1 m2 : ℝ} (hρ0 : ρ < 0) (hβ : 0 < β) (hm1 : 0 < m1)
    (h12 : m1 < m2) : srate ρ β m2 < srate ρ β m1 := by
  unfold srate
  refine frac_lt (kap_pos hβ (hm1.trans h12)).le ?_
  unfold kap
  have hA : β * m2 ^ ρ < β * m1 ^ ρ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hm1 h12 hρ0) hβ
  exact Real.rpow_lt_rpow (mul_pos hβ (Real.rpow_pos_of_pos (hm1.trans h12) ρ)).le hA
    (one_div_pos.2 (by linarith))

/-- **Beyond log the saving rate depends on the return.** -/
theorem srate_injective {ρ β m1 m2 : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β) (hm1 : 0 < m1)
    (hm2 : 0 < m2) (hne : m1 ≠ m2) : srate ρ β m1 ≠ srate ρ β m2 := by
  rcases hne.lt_or_gt with h | h <;> rcases hρ0.lt_or_gt with hr | hr
  · exact (srate_strictAnti hr hβ hm1 h).ne'
  · exact (srate_strictMono hr hρ1 hβ hm1 h).ne
  · exact (srate_strictAnti hr hβ hm2 h).ne
  · exact (srate_strictMono hr hρ1 hβ hm2 h).ne'

/-! ### The portfolio rule: log against CRRA -/

/-- Payoffs that do not overlap: issue `j` pays one in state `j`. -/
def exR : Fin 2 → Fin 2 → ℝ := fun s j => if s = j then 1 else 0

/-- Equal weights. -/
def exπ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Prices `1` and `4`. -/
def exq : Fin 2 → ℝ := ![1, 4]

/-- Expected CRRA felicity of state wealth at spending `y`. -/
def crraEU (ρ : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (q y : J → ℝ) : ℝ :=
  ∑ s, π s * U ρ (OverlappingPayoffs.W R q y s)

theorem W_ex (y : Fin 2 → ℝ) :
    OverlappingPayoffs.W exR exq y 0 = y 0 ∧ OverlappingPayoffs.W exR exq y 1 = y 1 / 4 := by
  simp [OverlappingPayoffs.W, exR, exq]

theorem crraEU_ex (y : Fin 2 → ℝ) (h0 : 0 < y 0) (h1 : 0 < y 1) :
    crraEU (-1) exπ exR exq y = -(1 / y 0 + 4 / y 1) / 2 := by
  obtain ⟨w0, w1⟩ := W_ex y
  simp only [crraEU, Fin.sum_univ_two, w0, w1, U, Real.rpow_neg_one, exπ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **Log: the proportional rule is optimal** (Stage 480). -/
theorem log_proportional (y' : Fin 2 → ℝ) (hW' : ∀ s, 0 < OverlappingPayoffs.W exR exq y' s)
    (hsum : ∑ j, y' j = ∑ j, exπ j * 3) :
    OverlappingPayoffs.EU exπ exR exq y' ≤ OverlappingPayoffs.EU exπ exR exq (fun j => exπ j * 3) := by
  have hπ : ∀ j, 0 < exπ j := fun j => by fin_cases j <;> norm_num [exπ]
  have hq : ∀ j, 0 < exq j := fun j => by fin_cases j <;> norm_num [exq]
  have hR : exR = fun s k => if s = k then (fun _ : Fin 2 => (1 : ℝ)) k else 0 := rfl
  have hfoc := OverlappingPayoffs.diagonal_kelly exπ (fun _ => (1 : ℝ)) exq (S := 3) hπ
    (fun _ => one_pos) hq (by norm_num)
  rw [← hR] at hfoc
  refine OverlappingPayoffs.kelly_optimal exπ exR exq (fun j => exπ j * 3) y'
    (fun s => (hπ s).le) hq (fun s => ?_) hW' hsum hfoc
  obtain ⟨w0, w1⟩ := W_ex (fun j => exπ j * 3)
  fin_cases s
  · simp only [Fin.zero_eta] at w0 ⊢; rw [w0]; norm_num [exπ]
  · simp only [Fin.mk_one] at w1 ⊢; rw [w1]; norm_num [exπ]

theorem key_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 3) : 3 ≤ 1 / a + 4 / b := by
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (b - 2 * a)]

/-- **CRRA with risk aversion two: spending `(1, 2)` is optimal.** -/
theorem crra_diag_optimal (y' : Fin 2 → ℝ) (h0 : 0 < y' 0) (h1 : 0 < y' 1)
    (hsum : y' 0 + y' 1 = 3) :
    crraEU (-1) exπ exR exq y' ≤ crraEU (-1) exπ exR exq ![1, 2] := by
  rw [crraEU_ex y' h0 h1, crraEU_ex ![1, 2] (by norm_num) (by norm_num)]
  have := key_ineq h0 h1 hsum
  rw [one_div] at this
  norm_num
  linarith

/-- **The proportional rule is strictly worse for CRRA (NEGATIVE).** -/
theorem proportional_not_crra :
    crraEU (-1) exπ exR exq ![3 / 2, 3 / 2] < crraEU (-1) exπ exR exq ![1, 2] := by
  rw [crraEU_ex _ (by norm_num) (by norm_num), crraEU_ex ![1, 2] (by norm_num) (by norm_num)]
  norm_num

/-- **The CRRA spending is strictly worse for log.** -/
theorem crra_not_log :
    OverlappingPayoffs.EU exπ exR exq ![1, 2] < OverlappingPayoffs.EU exπ exR exq ![3 / 2, 3 / 2] := by
  have e1 := W_ex ![1, 2]
  have e2 := W_ex ![3 / 2, 3 / 2]
  simp only [OverlappingPayoffs.EU, Fin.sum_univ_two, e1.1, e1.2, e2.1, e2.2, exπ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Real.log 1 + Real.log (2 / 4) = Real.log (1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (3 / 2) + Real.log (3 / 2 / 4) = Real.log (9 / 16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h3 : Real.log (1 / 2) < Real.log (9 / 16) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end CRRAOverlapSaving

end

#print axioms CRRAOverlapSaving.stateW_eq_W
#print axioms CRRAOverlapSaving.U_crraCE
#print axioms CRRAOverlapSaving.crraCE_pos
#print axioms CRRAOverlapSaving.crraCE_homog
#print axioms CRRAOverlapSaving.crra_plan_optimal
#print axioms CRRAOverlapSaving.crra_plan_attained
#print axioms CRRAOverlapSaving.saving_closed
#print axioms CRRAOverlapSaving.srate_log
#print axioms CRRAOverlapSaving.srate_strictMono
#print axioms CRRAOverlapSaving.srate_strictAnti
#print axioms CRRAOverlapSaving.srate_injective
#print axioms CRRAOverlapSaving.crraEU_ex
#print axioms CRRAOverlapSaving.log_proportional
#print axioms CRRAOverlapSaving.crra_diag_optimal
#print axioms CRRAOverlapSaving.proportional_not_crra
#print axioms CRRAOverlapSaving.crra_not_log
