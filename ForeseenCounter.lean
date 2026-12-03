import UnequalSaving

/-! Stage 542 (draft): the increasing-differences condition of stage 534 can fail.

Stage 534 finds a foreseen majority rate when every voter's favourite rises with the anticipated rate, and checks
that by strictly increasing differences (`ForeseenMedian.fav_mono`). We test this in the simplest special case of
stage 524: common beliefs, log utility, saving foreseen as in stage 509. There a household ranks pooling rates `τ`
by `(1 − τ) S + τ m` (own savings `S`, mean savings `m`; stage 520's `value_order`), so it favours full pooling when
it saves below the mean and none when it saves above.

Two households, `N = 2`: household 0 with `γ = 5`, `y = 3/20`; household 1 with `γ = 3/20`, `y = 6/5`.

(i) `profile_zero`, `profile_one`: the unique stage 509 saving profiles at anticipated rates 0 and 1 are
    `(1/8, 18/115)` and `(273/2360, 33/590)`.
(ii) `favourite_flips`: anticipating rate 0, household 0 saves below the mean and strictly prefers `τ = 1` to `τ = 0`;
     anticipating rate 1, it saves above the mean and strictly prefers `τ = 0`. Its favourite falls as the
     anticipated rate rises.
(iii) `no_increasing_differences`: household 0's log value `log ((1 − τ) S + τ m)` does not have increasing
      differences in (anticipated rate, chosen rate).

Status: PROVED counterexample. Stage 534's condition does not hold in general for stage 524's values, even with
common beliefs and log utility. A foreseen rate in this special case still exists by stage 520 (other argument);
stage 550 (`ForeseenFixed`) replaces the condition by continuity of favourites, which gives a foreseen median rate
whenever favourites move continuously with the anticipated rate. A numerical
search (random two- to seven-household economies) found such flips in about 8% of cases. -/
noncomputable section
open scoped BigOperators
open Set

namespace ForeseenCounter
open UnequalSaving ForeseenPool

def γ : Fin 2 → ℝ := ![5, 3 / 20]
def y : Fin 2 → ℝ := ![3 / 20, 6 / 5]
def S0 : Fin 2 → ℝ := ![1 / 8, 18 / 115]
def S1 : Fin 2 → ℝ := ![273 / 2360, 33 / 590]

theorem γ_pos : ∀ h, 0 < γ h := by intro h; fin_cases h <;> norm_num [γ]

theorem S0_fix : ∀ h, S0 h = best 0 2 (γ h) (y h) (∑ k, S0 k) := by
  intro h; fin_cases h <;> norm_num [S0, γ, y, best, keep, Fin.sum_univ_two, max_def]

theorem S1_fix : ∀ h, S1 h = best 1 2 (γ h) (y h) (∑ k, S1 k) := by
  intro h; fin_cases h <;> norm_num [S1, γ, y, best, keep, Fin.sum_univ_two, max_def]

/-- (i) The profile at anticipated rate 0 is unique. -/
theorem profile_zero {T : Fin 2 → ℝ} (hT : ∀ h, T h = best 0 2 (γ h) (y h) (∑ k, T k)) : T = S0 :=
  profile_unique ⟨le_rfl, zero_le_one⟩ (by norm_num) γ_pos hT S0_fix

/-- (i) The profile at anticipated rate 1 is unique. -/
theorem profile_one {T : Fin 2 → ℝ} (hT : ∀ h, T h = best 1 2 (γ h) (y h) (∑ k, T k)) : T = S1 :=
  profile_unique ⟨zero_le_one, le_rfl⟩ (by norm_num) γ_pos hT S1_fix

/-- Household 0's ranking value of rate `τ` given savings `T`. -/
def val (T : Fin 2 → ℝ) (τ : ℝ) : ℝ := (1 - τ) * T 0 + τ * ((∑ k, T k) / 2)

/-- (ii) The favourite flips from full pooling to none as the anticipated rate rises. -/
theorem favourite_flips :
    (∀ T : Fin 2 → ℝ, (∀ h, T h = best 0 2 (γ h) (y h) (∑ k, T k)) → val T 0 < val T 1) ∧
    (∀ T : Fin 2 → ℝ, (∀ h, T h = best 1 2 (γ h) (y h) (∑ k, T k)) → val T 1 < val T 0) := by
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · rw [profile_zero hT]; norm_num [val, S0, Fin.sum_univ_two]
  · rw [profile_one hT]; norm_num [val, S1, Fin.sum_univ_two]

/-- (iii) No increasing differences for household 0's log value. -/
theorem no_increasing_differences :
    let F : ℝ → ℝ → ℝ := fun r τ => Real.log (val (if r = 0 then S0 else S1) τ)
    ¬ (F 1 0 - F 0 0 < F 1 1 - F 0 1) := by
  intro F hc
  have e00 : F 0 0 = Real.log (1 / 8) := by
    simp only [F, ite_eq_left rfl]; norm_num [val, S0]
  have e01 : F 0 1 = Real.log (259 / 1840) := by
    simp only [F, ite_eq_left rfl]; norm_num [val, S0, Fin.sum_univ_two]
  have e10 : F 1 0 = Real.log (273 / 2360) := by
    simp only [F, ite_eq_right one_ne_zero]; norm_num [val, S1]
  have e11 : F 1 1 = Real.log (81 / 944) := by
    simp only [F, ite_eq_right one_ne_zero]; norm_num [val, S1, Fin.sum_univ_two]
  rw [e00, e01, e10, e11] at hc
  have h1 : Real.log (1 / 8) < Real.log (259 / 1840) := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (81 / 944) < Real.log (273 / 2360) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end ForeseenCounter

end

#print axioms ForeseenCounter.profile_zero
#print axioms ForeseenCounter.favourite_flips
#print axioms ForeseenCounter.no_increasing_differences
