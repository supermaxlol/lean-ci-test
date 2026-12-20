/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRAVerification
import UncertainChoice

/-!
# Precautionary saving for every CRRA level (Stage 1111)

Setting: the CRRA saver of Stages 768 and 769. Relative risk aversion `γ > 0`, `γ ≠ 1`,
discount factor `β`, sure gross return `R`, and a share return shock `ρ j > 0` with
probabilities `p j`. The saver keeps a fraction `s` of wealth each date.

**Results.**
* `sstar_eq`: the optimal saving rate of Stage 769 is `s* = κ^{1/γ}`, with
  `κ = β R^{1-γ} E[ρ^{1-γ}]`.
* `sstar_strictMono`: the saving rate rises strictly with `κ`.
* `moment_ge`, `moment_le`: for `γ > 1`, `E[ρ^{1-γ}] ≥ (E ρ)^{1-γ}`; for `γ < 1` the reverse.
  The proof is the tangent bound `CRRAValueIteration.key`.
* `precautionary`: for `γ > 1`, the household saves at least as much facing the risky return as
  facing the sure return with the same mean.
* `risk_lowers_saving`: for `γ < 1`, it saves at most as much.
* `log_neutral`: at log utility the saving rate does not depend on risk (Stage 1042).
* `saving_continuous_R`: the saving rate is a continuous function of the sure return `R > 0`,
  through `κ` alone. No function-space fixed point is needed to know how the rate moves with
  the price.
* `precautionary_needs_gamma_NEGATIVE` (NEGATIVE): at `γ = 1 / 2`, risk lowers saving. The
  precautionary inequality for `γ > 1` fails.

**What this closes.** Stage 1042 proved the risk result for log utility only. This stage gives
the sign of the risk effect at every CRRA level.

**Built on.** Stage 768 (`kap`, `Astar`, `key`, `root_pow`, `pow_root`), Stage 769
(`sstar`, `greedy_attains`), Stage 1042 (`risk_irrelevant_log`).

**Not claimed here.** Labour that reacts to future risk. Risk to labour income (only the
return is risky). Strict inequalities. Shock distributions with infinitely many values for
the comparison (Stage 770 has the value, not the comparison).
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology Finset

namespace CRRAPrecaution
open CRRAValueIteration CRRAVerification

variable {J : Type*} [Fintype J]

/-- The optimal saving rate is `κ^{1/γ}`. -/
theorem sstar_eq {γ β R : ℝ} {p ρ : J → ℝ} (H : CRRAValueIteration.Hyp γ β R p ρ) :
    sstar γ β R p ρ = kap γ β R p ρ ^ (1 / γ) := by
  set k := kap γ β R p ρ with hk
  have hk0 : 0 < k := kap_pos H
  have hg := H.hγ
  have ha0 : 0 < k ^ (1 / γ) := Real.rpow_pos_of_pos hk0 _
  have ha1 : k ^ (1 / γ) < 1 := Real.rpow_lt_one hk0.le H.hκ (by positivity)
  have hX : 0 < 1 / (1 - k ^ (1 / γ)) := by
    apply div_pos one_pos; linarith
  have e1 : (k * Astar γ k) ^ (1 / γ) = k ^ (1 / γ) * (1 / (1 - k ^ (1 / γ))) := by
    unfold Astar
    rw [Real.mul_rpow hk0.le (Real.rpow_nonneg hX.le _), pow_root hg hX]
  unfold sstar
  rw [← hk, e1]
  have hne : (1 : ℝ) - k ^ (1 / γ) ≠ 0 := by linarith
  field_simp
  ring

/-- The saving rate rises strictly with `κ`. -/
theorem sstar_strictMono {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (fun k : ℝ => k ^ (1 / γ)) (Ici 0) := fun _ ha _ _ hab =>
  Real.rpow_lt_rpow ha hab (by positivity)

lemma mean_pos {p ρ : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hρ : ∀ j, 0 < ρ j) :
    0 < ∑ j, p j * ρ j := by
  have hnn : ∀ j ∈ (univ : Finset J), 0 ≤ p j * ρ j := fun j _ => mul_nonneg (hp j) (hρ j).le
  rcases (sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp h.symm
    have : ∀ j ∈ (univ : Finset J), p j = 0 := fun j hj => by
      rcases mul_eq_zero.mp (h0 j hj) with h | h
      · exact h
      · exact absurd h (hρ j).ne'
    rw [sum_eq_zero this] at hp1
    exact absurd hp1 zero_ne_one

/-- Each term, against the tangent line at the mean: `(ρ/m)^e` versus `1 + e (ρ/m - 1)`. -/
lemma sum_tangent {e : ℝ} {p ρ : J → ℝ} (hp1 : ∑ j, p j = 1) (hm : 0 < ∑ j, p j * ρ j) :
    ∑ j, p j * (1 + e * (ρ j / ∑ i, p i * ρ i - 1)) = 1 := by
  set m := ∑ i, p i * ρ i
  have : ∑ j, p j * (1 + e * (ρ j / m - 1)) = ∑ j, p j + e / m * ∑ j, p j * ρ j - e * ∑ j, p j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [this, hp1]
  field_simp
  ring

lemma scale_pow {e m x : ℝ} (hm : 0 < m) (hx : 0 < x) : x ^ e = m ^ e * (x / m) ^ e := by
  rw [Real.div_rpow hx.le hm.le]
  field_simp

/-- For `γ > 1`: `E[ρ^{1-γ}] ≥ (E ρ)^{1-γ}`. -/
theorem moment_ge {γ : ℝ} (hγ : 1 < γ) {p ρ : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hρ : ∀ j, 0 < ρ j) :
    (∑ j, p j * ρ j) ^ (1 - γ) ≤ ∑ j, p j * ρ j ^ (1 - γ) := by
  set m := ∑ j, p j * ρ j with hmdef
  have hm := mean_pos hp hp1 hρ
  have he : 1 - γ < 0 := by linarith
  have hterm : ∀ j, (1 + (1 - γ) * (ρ j / m - 1)) ≤ (ρ j / m) ^ (1 - γ) := fun j => by
    have hu : 0 < ρ j / m := div_pos (hρ j) hm
    have k := mul_le_mul_of_nonpos_left (key (by linarith : 1 - γ < 1) he.ne hu) he.le
    rw [mul_div_cancel₀ _ he.ne, mul_add, mul_div_cancel₀ _ he.ne] at k
    linarith
  calc m ^ (1 - γ) = m ^ (1 - γ) * ∑ j, p j * (1 + (1 - γ) * (ρ j / m - 1)) := by
        rw [sum_tangent hp1 hm, mul_one]
    _ ≤ m ^ (1 - γ) * ∑ j, p j * (ρ j / m) ^ (1 - γ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hm.le _)
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hp j)
    _ = ∑ j, p j * ρ j ^ (1 - γ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [scale_pow hm (hρ j)]
        ring

/-- For `γ < 1`: `E[ρ^{1-γ}] ≤ (E ρ)^{1-γ}`. -/
theorem moment_le {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) {p ρ : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (hρ : ∀ j, 0 < ρ j) :
    ∑ j, p j * ρ j ^ (1 - γ) ≤ (∑ j, p j * ρ j) ^ (1 - γ) := by
  set m := ∑ j, p j * ρ j with hmdef
  have hm := mean_pos hp hp1 hρ
  have he : 0 < 1 - γ := by linarith
  have hterm : ∀ j, (ρ j / m) ^ (1 - γ) ≤ 1 + (1 - γ) * (ρ j / m - 1) := fun j => by
    have hu : 0 < ρ j / m := div_pos (hρ j) hm
    have k := key (by linarith : 1 - γ < 1) he.ne' hu
    rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he] at k
    linarith
  calc ∑ j, p j * ρ j ^ (1 - γ) = m ^ (1 - γ) * ∑ j, p j * (ρ j / m) ^ (1 - γ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [scale_pow hm (hρ j)]
        ring
    _ ≤ m ^ (1 - γ) * ∑ j, p j * (1 + (1 - γ) * (ρ j / m - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hm.le _)
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hp j)
    _ = m ^ (1 - γ) := by rw [sum_tangent hp1 hm, mul_one]

/-- The sure return with the same mean. -/
def sure (p ρ : J → ℝ) : J → ℝ := fun _ => ∑ j, p j * ρ j

lemma kap_sure {γ β R : ℝ} {p ρ : J → ℝ} (hp1 : ∑ j, p j = 1) :
    kap γ β R p (sure p ρ) = β * R ^ (1 - γ) * (∑ j, p j * ρ j) ^ (1 - γ) := by
  unfold kap sure
  rw [← sum_mul, hp1, one_mul]

/-- Precautionary saving: for `γ > 1`, risk raises the saving rate (weakly). -/
theorem precautionary {γ β R : ℝ} {p ρ : J → ℝ} (H : CRRAValueIteration.Hyp γ β R p ρ)
    (Hs : CRRAValueIteration.Hyp γ β R p (sure p ρ)) (hγ : 1 < γ) :
    sstar γ β R p (sure p ρ) ≤ sstar γ β R p ρ := by
  rw [sstar_eq H, sstar_eq Hs]
  apply Real.rpow_le_rpow (kap_pos Hs).le _ (by have := H.hγ; positivity)
  rw [kap_sure H.hp1]
  unfold kap
  exact mul_le_mul_of_nonneg_left (moment_ge hγ H.hp H.hp1 H.hρ)
    (mul_nonneg H.hβ.le (Real.rpow_nonneg H.hR.le _))

/-- For `γ < 1`, risk lowers the saving rate (weakly). -/
theorem risk_lowers_saving {γ β R : ℝ} {p ρ : J → ℝ} (H : CRRAValueIteration.Hyp γ β R p ρ)
    (Hs : CRRAValueIteration.Hyp γ β R p (sure p ρ)) (hγ : γ < 1) :
    sstar γ β R p ρ ≤ sstar γ β R p (sure p ρ) := by
  rw [sstar_eq H, sstar_eq Hs]
  apply Real.rpow_le_rpow (kap_pos H).le _ (by have := H.hγ; positivity)
  rw [kap_sure H.hp1]
  unfold kap
  exact mul_le_mul_of_nonneg_left (moment_le H.hγ hγ H.hp H.hp1 H.hρ)
    (mul_nonneg H.hβ.le (Real.rpow_nonneg H.hR.le _))

/-- At log utility the saving rate does not depend on risk (Stage 1042). -/
alias log_neutral := UncertainChoice.risk_irrelevant_log

/-- The saving rate is continuous in the sure return `R > 0`. -/
theorem saving_continuous_R {γ β : ℝ} (hγ : 0 < γ) {p ρ : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hρ : ∀ j, 0 < ρ j) :
    ContinuousOn (fun R => kap γ β R p ρ ^ (1 / γ)) (Ioi 0) := by
  have hM : 0 ≤ ∑ j, p j * ρ j ^ (1 - γ) :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (Real.rpow_nonneg (hρ j).le _)
  unfold kap
  apply ContinuousOn.rpow_const
  · apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ne_of_gt hx)
  · intro x hx
    exact Or.inr (by positivity)

/-- NEGATIVE. Drop `γ > 1` in `precautionary`.
Take `γ = 1 / 2`, `β = 1 / 4` and `R = 1`.
The shock is `1` or `4`, each with probability `1 / 2`.
Both hypotheses hold. Saving under risk is below saving under the sure mean. -/
theorem precautionary_needs_gamma_NEGATIVE :
    CRRAValueIteration.Hyp (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4] ∧
      CRRAValueIteration.Hyp (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
        (sure (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4]) ∧
      ¬ (1 : ℝ) < 1 / 2 ∧
      ¬ sstar (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
          (sure (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4]) ≤
        sstar (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4] := by
  have hp1 : ∑ _j : Fin 2, (1 / 2 : ℝ) = 1 := by
    norm_num [Fin.sum_univ_two]
  have hmean : ∑ j : Fin 2, (1 / 2 : ℝ) * ![1, 4] j = 5 / 2 := by
    norm_num [Fin.sum_univ_two]
  have hsqrt4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hkap : kap (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4] = 3 / 8 := by
    unfold kap
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ]
    norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsqrt4]
  have hkapsure : kap (1 / 2) (1 / 4) 1 (fun _ : Fin 2 => (1 / 2 : ℝ))
      (sure (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4]) =
      (1 / 4) * (5 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [kap_sure hp1, hmean]
    norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hsqrt : (5 / 2 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    norm_num
  have H : CRRAValueIteration.Hyp (1 / 2) (1 / 4) 1
      (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4] :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, hp1,
      fun j => by fin_cases j <;> norm_num, by rw [hkap]; norm_num⟩
  have Hs : CRRAValueIteration.Hyp (1 / 2) (1 / 4) 1
      (fun _ : Fin 2 => (1 / 2 : ℝ))
      (sure (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 4]) :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, hp1,
      fun j => by
        show 0 < ∑ i : Fin 2, (1 / 2 : ℝ) * ![1, 4] i
        rw [hmean]
        norm_num,
      by rw [hkapsure]; linarith⟩
  refine ⟨H, Hs, by norm_num, ?_⟩
  rw [sstar_eq Hs, sstar_eq H, hkap, hkapsure,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
  have hsq : ((1 / 4 : ℝ) * (5 / 2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 5 / 32 := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

end CRRAPrecaution

#print axioms CRRAPrecaution.precautionary_needs_gamma_NEGATIVE
#print axioms CRRAPrecaution.sstar_eq
#print axioms CRRAPrecaution.sstar_strictMono
#print axioms CRRAPrecaution.moment_ge
#print axioms CRRAPrecaution.moment_le
#print axioms CRRAPrecaution.precautionary
#print axioms CRRAPrecaution.risk_lowers_saving
#print axioms CRRAPrecaution.log_neutral
#print axioms CRRAPrecaution.saving_continuous_R
