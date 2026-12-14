import ForeseenPool

/-! Stage 509 (draft): saving when the pool is foreseen and incomes differ.

Setting of stage 503: common beliefs, portfolio payoffs pooled at rate `τ ∈ [0, 1]`, each household counting its own
effect on the pool. Incomes `y_h > 0` and weights `γ_h > 0` may differ. Write `k = keep τ N`, `A` for total savings.

(i) `kkt_iff`: the conditions for the saving choice, allowing zero, hold exactly when
    `S = best = max 0 ((k γ y − (τ/N) A)/(k γ + 1 − τ))`.
(ii) `profile_exists`, `profile_unique`: exactly one profile with total `A > 0` in which every household
     saves `best` given that total; all savings are below income.
(iii) `zero_iff`: a household saves nothing exactly when `k γ y ≤ (τ/N) A`.
(iv) `plan_optimal`: in that profile the plan (consume `y − S`, hold `S/A` of every issue) is optimal among
     all affordable plans, also for households that save nothing.

Limits: those of stage 503 except equal incomes: common beliefs, only portfolio payoffs pooled, and the
rate taken as independent of the household's plan. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace UnequalSaving
open OverlapUniqueness InvestmentGrowth ForeseenPool

/-- Saving that answers total savings `A`. -/
def best (τ N γ y A : ℝ) : ℝ :=
  max 0 ((keep τ N * γ * y - τ / N * A) / (keep τ N * γ + (1 - τ)))

theorem den_pos {τ N γ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) (hγ : 0 < γ) :
    0 < keep τ N * γ + (1 - τ) :=
  add_pos_of_pos_of_nonneg (mul_pos (keep_pos hτ hN) hγ) (sub_nonneg.2 hτ.2)

theorem best_nonneg (τ N γ y A : ℝ) : 0 ≤ best τ N γ y A := le_max_left _ _

/-- (i) The saving conditions. -/
theorem kkt_iff {τ N γ y A S : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) (hγ : 0 < γ) :
    (0 ≤ S ∧ keep τ N * γ * (y - S) ≤ (1 - τ) * S + τ / N * A ∧
      (0 < S → keep τ N * γ * (y - S) = (1 - τ) * S + τ / N * A)) ↔ S = best τ N γ y A := by
  have hD := den_pos hτ hN hγ
  set k := keep τ N with hk
  set n := k * γ * y - τ / N * A with hn
  set D := k * γ + (1 - τ) with hDd
  have hdef : best τ N γ y A = max 0 (n / D) := rfl
  rw [hdef]
  constructor
  · rintro ⟨h0, hle, heq⟩
    have hle' : n ≤ S * D := by rw [hn, hDd]; linarith
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h] at hle' ⊢
      rw [zero_mul] at hle'
      exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg hle' hD.le)).symm
    · have h1 : n = S * D := by rw [hn, hDd]; linarith [heq h]
      have h2 : n / D = S := by rw [h1, mul_div_cancel_right₀ _ hD.ne']
      rw [h2, max_eq_right h.le]
  · intro hS
    rcases le_total 0 (n / D) with h | h
    · rw [max_eq_right h] at hS
      have h1 : S * D = n := by rw [hS, div_mul_cancel₀ _ hD.ne']
      have h2 : k * γ * (y - S) = (1 - τ) * S + τ / N * A := by rw [hn, hDd] at h1; linarith
      exact ⟨hS ▸ h, h2.le, fun _ => h2⟩
    · rw [max_eq_left h] at hS
      have h1 : n ≤ 0 := by
        by_contra hc
        exact absurd (div_pos (not_le.1 hc) hD) (not_lt.2 h)
      refine ⟨hS.ge, ?_, fun hp => absurd hp (by rw [hS]; exact lt_irrefl 0)⟩
      rw [hS]
      rw [hn] at h1
      linarith

/-- (iii) When a household saves nothing. -/
theorem zero_iff {τ N γ y A : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) (hγ : 0 < γ) :
    best τ N γ y A = 0 ↔ keep τ N * γ * y ≤ τ / N * A := by
  have hD := den_pos hτ hN hγ
  unfold best
  rw [max_eq_left_iff]
  constructor
  · intro h
    by_contra hc
    exact absurd (div_pos (sub_pos.2 (not_le.1 hc)) hD) (not_lt.2 h)
  · intro h
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hD.le

theorem best_lt {τ N γ y A : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) (hγ : 0 < γ) (hy : 0 < y)
    (hA : 0 < A) : best τ N γ y A < y := by
  have hD := den_pos hτ hN hγ
  refine max_lt hy ?_
  rw [div_lt_iff₀ hD]
  have hN0 : 0 < N := by linarith
  have h2 : 0 ≤ τ / N * A := mul_nonneg (div_nonneg hτ.1 hN0.le) hA.le
  rcases eq_or_lt_of_le hτ.2 with h | h
  · have h1 : 0 < τ / N * A := mul_pos (div_pos (by rw [h]; exact one_pos) hN0) hA
    have h3 : y * (1 - τ) = 0 := by rw [h, sub_self, mul_zero]
    linarith
  · have h1 := mul_pos hy (sub_pos.2 h)
    linarith

theorem best_antitone {τ N γ y : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) (hγ : 0 < γ) {A B : ℝ}
    (hAB : A ≤ B) : best τ N γ y B ≤ best τ N γ y A := by
  have hD := den_pos hτ hN hγ
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ hD.le)
  have := mul_le_mul_of_nonneg_left hAB (div_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ N))
  linarith

variable {Hh : Type*} [Fintype Hh]

/-- (ii) At most one total is consistent with the answers to it. -/
theorem profile_unique {τ N : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) {γ y : Hh → ℝ}
    (hγ : ∀ h, 0 < γ h) {S T : Hh → ℝ} (hS : ∀ h, S h = best τ N (γ h) (y h) (∑ k, S k))
    (hT : ∀ h, T h = best τ N (γ h) (y h) (∑ k, T k)) : S = T := by
  have hle : ∀ S T : Hh → ℝ, (∀ h, S h = best τ N (γ h) (y h) (∑ k, S k)) →
      (∀ h, T h = best τ N (γ h) (y h) (∑ k, T k)) → ∑ k, S k ≤ ∑ k, T k := by
    intro S T hS hT
    by_contra hc
    have hlt := not_le.1 hc
    have h1 : ∑ h, S h ≤ ∑ h, T h := Finset.sum_le_sum fun h _ => by
      rw [hS h, hT h]
      exact best_antitone hτ hN (hγ h) hlt.le
    linarith
  have hA := le_antisymm (hle S T hS hT) (hle T S hT hS)
  funext h
  rw [hS h, hT h, hA]

/-- (ii) The profile exists. -/
theorem profile_exists [Nonempty Hh] {τ N : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N)
    {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h) (hy : ∀ h, 0 < y h) :
    ∃ S : Hh → ℝ, (∀ h, S h = best τ N (γ h) (y h) (∑ k, S k)) ∧ 0 < ∑ k, S k ∧
      ∀ h, 0 ≤ S h ∧ S h < y h := by
  have hN0 : (0 : ℝ) < N := by linarith
  set F : ℝ → ℝ := fun A => ∑ h, best τ N (γ h) (y h) A - A with hF
  have hcont : Continuous F := by
    refine (continuous_finsetSum _ fun h _ => ?_).sub continuous_id
    unfold best
    fun_prop
  have h0 : 0 < F 0 := by
    simp only [hF, sub_zero]
    refine Finset.sum_pos (fun h _ => lt_of_lt_of_le ?_ (le_max_right _ _)) Finset.univ_nonempty
    rw [mul_zero, sub_zero]
    exact div_pos (mul_pos (mul_pos (keep_pos hτ hN) (hγ h)) (hy h)) (den_pos hτ hN (hγ h))
  have hY : 0 < ∑ h, y h := Finset.sum_pos (fun h _ => hy h) Finset.univ_nonempty
  have h1 : F (∑ h, y h) ≤ 0 := by
    simp only [hF, sub_nonpos]
    exact Finset.sum_le_sum fun h _ => (best_lt hτ hN (hγ h) (hy h) hY).le
  obtain ⟨A, hA, hFA⟩ := intermediate_value_Icc' hY.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (F (∑ h, y h)) (F 0) from ⟨h1, h0.le⟩)
  have hA0 : 0 < A := by
    rcases eq_or_lt_of_le hA.1 with h | h
    · rw [← h] at hFA; linarith
    · exact h
  have hsum : ∑ h, best τ N (γ h) (y h) A = A := by
    have : ∑ h, best τ N (γ h) (y h) A - A = 0 := hFA
    linarith
  refine ⟨fun h => best τ N (γ h) (y h) A, fun h => by rw [hsum], by rw [hsum]; exact hA0,
    fun h => ⟨best_nonneg _ _ _ _ _, best_lt hτ hN (hγ h) (hy h) hA0⟩⟩

/-- The scalar problem, allowing zero saving. -/
theorem scalar {γ y k B S : ℝ} (hγ : 0 < γ) (hS0 : 0 ≤ S) (hSy : S < y)
    (hpos : 0 < k * S + B) (hle : k * γ * (y - S) ≤ k * S + B)
    (heq : 0 < S → k * γ * (y - S) = k * S + B) {c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T)
    (hT : 0 < k * T + B) (hb : c + T ≤ y) :
    Real.log c + γ * Real.log (k * T + B) ≤ Real.log (y - S) + γ * Real.log (k * S + B) := by
  have hy : 0 < y - S := sub_pos.2 hSy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hT hpos)
  rw [Real.log_div hc.ne' hy.ne'] at h1
  rw [Real.log_div hT.ne' hpos.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
  set m := γ * k / (k * S + B) with hm
  set n := 1 / (y - S) with hn
  have hmn : m ≤ n := by
    rw [hm, hn, div_le_div_iff₀ hpos hy]
    linarith
  have hSm : S * m = S * n := by
    rcases eq_or_lt_of_le hS0 with h | h
    · rw [← h, zero_mul, zero_mul]
    · have : m = n := by
        rw [hm, hn, div_eq_div_iff hpos.ne' hy.ne']
        linarith [heq h]
      rw [this]
  have e1 : γ * ((k * T + B) / (k * S + B) - 1) = T * m - S * m := by
    rw [hm, div_sub_one hpos.ne']
    ring
  have e2 : c / (y - S) - 1 = c * n + S * n - y * n := by
    have : (y - S) * n = 1 := by rw [hn]; field_simp
    rw [div_eq_mul_one_div, ← hn]
    linarith
  have h4 : T * m ≤ T * n := mul_le_mul_of_nonneg_left hmn hT0
  have hn0 : 0 < n := one_div_pos.2 hy
  have h5 : (c + T - y) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0.le
  rw [e1] at h3
  rw [e2] at h1
  have e3 : (c + T - y) * n = c * n + T * n - y * n := by ring
  have e4 : γ * (Real.log (k * T + B) - Real.log (k * S + B))
      = γ * Real.log (k * T + B) - γ * Real.log (k * S + B) := by ring
  rw [e3] at h5
  rw [e4] at h3
  linarith

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- (iv) The whole plan is optimal. -/
theorem plan_optimal {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ}
    {A : ℝ} (hA : 0 < A) {q X : J → ℝ} (hk : Kelly π R A q X) (hq : ∀ j, 0 ≤ q j) {τ N : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) {γ y S : ℝ} (hγ : 0 < γ) (hy : 0 < y) (_hSA : S ≤ A)
    (hS : S = best τ N γ y A) {c : ℝ} {v : J → ℝ} (hc : 0 < c) (hv : ∀ j, 0 ≤ v j)
    (hb : c + ∑ j, q j * v j ≤ y) (hpos : ∀ s, 0 < foreseen R X A τ N (A - S) v s)
    (hT : 0 < keep τ N * (∑ j, q j * v j) + τ / N * (A - S)) :
    Real.log c + γ * ∑ s, π s * Real.log (foreseen R X A τ N (A - S) v s)
      ≤ Real.log (y - S)
        + γ * ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s) := by
  have hkp := keep_pos hτ hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hS0, hle, heq⟩ := (kkt_iff (y := y) (A := A) (S := S) hτ hN hγ).2 hS
  have hSy : S < y := hS ▸ best_lt hτ hN hγ hy hA
  have eB : keep τ N * S + τ / N * (A - S) = (1 - τ) * S + τ / N * A := by unfold keep; ring
  have hSp' : 0 < keep τ N * S + τ / N * (A - S) := by
    rw [eB]
    exact lt_of_lt_of_le (mul_pos (mul_pos hkp hγ) (sub_pos.2 hSy)) hle
  set T := ∑ j, q j * v j with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (hv j)
  have eT : ∀ x : ℝ, keep τ N * (x / A) + τ / N * (A - S) / A
      = (keep τ N * x + τ / N * (A - S)) / A := fun x => by ring
  have hTp : 0 < keep τ N * (T / A) + τ / N * (A - S) / A := by rw [eT]; exact div_pos hT hA
  have hSp : 0 < keep τ N * (S / A) + τ / N * (A - S) / A := by rw [eT]; exact div_pos hSp' hA
  have h1 : ∑ s, π s * Real.log (foreseen R X A τ N (A - S) v s)
      ≤ Real.log (keep τ N * (T / A) + τ / N * (A - S) / A) + EU π R X :=
    value_le hπ hπ1 hA hk hkp hv hpos le_rfl hTp
  have h2 : ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
      = Real.log (keep τ N * (S / A) + τ / N * (A - S) / A) + EU π R X := by
    have e : ∀ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
        = π s * Real.log (keep τ N * (S / A) + τ / N * (A - S) / A)
          + π s * Real.log (W R X s) := fun s => by
      unfold foreseen
      rw [W_scale, ← mul_add, ← Real.log_mul hSp.ne' (hk.wpos s).ne']
      congr 2
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rfl
  have h3 := scalar hγ hS0 hSy hSp' (by rw [eB]; exact hle) (fun h => by rw [eB]; exact heq h)
    hc hT0 hT hb
  have h4 := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [h2]
  rw [eT, Real.log_div hT.ne' hA.ne'] at h4
  rw [eT, Real.log_div hSp'.ne' hA.ne']
  linarith

end UnequalSaving

end

#print axioms UnequalSaving.kkt_iff
#print axioms UnequalSaving.zero_iff
#print axioms UnequalSaving.profile_unique
#print axioms UnequalSaving.profile_exists
#print axioms UnequalSaving.scalar
#print axioms UnequalSaving.plan_optimal
