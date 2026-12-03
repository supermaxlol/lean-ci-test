import HonestClaims

/-! Stage 518 (draft): when honest claims are optimal, exactly.

A member with loss `l` files `l + d`; others file `O`; the fund is `P`; what is left is refunded equally among `N`.
An audit occurs with probability `a` and costs `F d`. Stage 513 showed `1 ≤ a F` is enough.

(i) `profitable`: if `a F < g` and filing too much is worth `g` per unit up to `D > 0`, some `d ∈ (0, D]` is
    strictly better than honesty.
(ii) `insolvent_iff`: in a state where claims already reach the fund, honesty is optimal exactly when
     `P O / (O + l)² ≤ a F`.
(iii) `slack_necessary`: where the fund has money left, honesty needs `1 − 1/N ≤ a F`.
(iv) `solvent_truthful`: there, `1 − 1/N ≤ a F` and `O / P ≤ a F` are enough.
(v) `solvent_iff`: there, if `O / P ≤ 1 − 1/N`, honesty is optimal exactly when `1 − 1/N ≤ a F`.
(vi) `robust_iff`: honesty is optimal whatever the fund and the others' claims exactly when `1 ≤ a F`.
     So the condition of stage 513 cannot be weakened if it must hold in every state.

Limits: between (iii) and (iv) the exact condition in a solvent state is not found when `O / P > 1 − 1/N`; the
results are for one state known to the member when filing. Audit probability and fine do not depend on the claim. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace ExactClaims
open ClaimsCycle HonestPool HonestClaims

theorem log_conv {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * Real.log x + t * Real.log y ≤ Real.log ((1 - t) * x + t * y) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
    (sub_nonneg.2 h1) h0 (by ring : (1 - t) + t = 1)
  simpa only [smul_eq_mul] using h

theorem U_zero (a F g x : ℝ) : U a F g x 0 = Real.log x := by unfold U; simp; ring

/-- (i) A gain of more than `a F` per unit makes some small exaggeration strictly better. -/
theorem profitable {a F g x D : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hg : 0 ≤ g)
    (hlt : a * F < g) (hD : 0 < D) :
    ∃ d, 0 < d ∧ d ≤ D ∧ 0 < x + g * d - F * d ∧ Real.log x < U a F g x d := by
  have hn : ¬ ∀ d, 0 ≤ d → 0 < x + g * d - F * d → U a F g x d ≤ U a F g x 0 := fun h =>
    absurd ((honest_optimal_iff ha0 ha1 hx hg).1 h) (not_le.2 hlt)
  push Not at hn
  obtain ⟨d', h0, hp, hU⟩ := hn
  rw [U_zero] at hU
  have hd' : 0 < d' := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, U_zero] at hU; exact absurd hU (lt_irrefl _)
    · exact h
  set t := min 1 (D / d') with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos hD hd')
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : t * d' ≤ D := (le_div_iff₀ hd').1 (min_le_right _ _)
  have hp1 : 0 < x + g * d' := add_pos_of_pos_of_nonneg hx (mul_nonneg hg h0)
  have e1 : x + g * (t * d') = (1 - t) * x + t * (x + g * d') := by ring
  have e2 : x + g * (t * d') - F * (t * d') = (1 - t) * x + t * (x + g * d' - F * d') := by ring
  refine ⟨t * d', mul_pos ht0 hd', htD, ?_, ?_⟩
  · rw [e2]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) hx.le) (mul_pos ht0 hp)
  · have c1 := mul_le_mul_of_nonneg_left (log_conv hx hp1 ht0.le ht1) (sub_pos.2 ha1).le
    have c2 := mul_le_mul_of_nonneg_left (log_conv hx hp ht0.le ht1) ha0.le
    have h3 := mul_pos ht0 (sub_pos.2 hU)
    unfold U at h3 ⊢
    rw [e2, e1]
    nlinarith

/-- A lower bound on resources turns into a lower bound on the value. -/
theorem value_ge {a F g P O m N l d x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hp : 0 < x + g * d - F * d) (hr : x + g * d ≤ res P O m N l d) :
    U a F g x d ≤ value a F P O m N l d := by
  have hp1 : 0 < x + g * d := add_pos_of_pos_of_nonneg hx (mul_nonneg hg hd)
  unfold U value
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hp1 hr) (sub_pos.2 ha1).le)
    (mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) ha0.le)

/-- An upper bound on resources turns into an upper bound on the value. -/
theorem value_le {a F g P O m N l d x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (h0 : 0 < res P O m N l d) (hp : 0 < res P O m N l d - F * d)
    (hr : res P O m N l d ≤ x + g * d) : value a F P O m N l d ≤ U a F g x d := by
  unfold U value
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log h0 hr) (sub_pos.2 ha1).le)
    (mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) ha0.le)

/-- Honesty is optimal when resources rise by at most `a F` per unit. -/
theorem truthful_of {a F g P O m N l d : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg : 0 ≤ g)
    (hgF : g ≤ a * F) (hd : 0 ≤ d) (hx : 0 < res P O m N l 0)
    (hp : 0 < res P O m N l d - F * d) (hr : res P O m N l d ≤ res P O m N l 0 + g * d) :
    value a F P O m N l d ≤ value a F P O m N l 0 := by
  have hF : 0 ≤ F := by
    by_contra hc
    have := mul_neg_of_pos_of_neg ha0 (not_le.1 hc)
    linarith
  have hFd := mul_nonneg hF hd
  have h1 := value_le ha0 ha1 (by linarith) hp hr
  have h2 := (honest_optimal_iff ha0 ha1 hx hg).2 hgF d hd (by linarith)
  rw [U_zero] at h2
  rw [value_zero]
  exact le_trans h1 h2

/-- Resources where claims reach the fund. -/
theorem res_insolvent {P O m N l d : ℝ} (hP : 0 ≤ P) (hL : 0 < O + l + d) (h : P ≤ O + l + d) :
    res P O m N l d = m + P * (l + d) / (O + l + d) := by
  have h1 : frac P (O + l + d) * (O + l + d) = P := by rw [frac_mul hP, min_eq_right h]
  have h2 : frac P (O + l + d) = P / (O + l + d) := eq_div_of_mul_eq hL.ne' h1
  unfold res
  rw [h1, h2, sub_self, zero_div, add_zero, div_mul_eq_mul_div]

/-- Resources where the fund covers all claims. -/
theorem res_solvent {P O m N l d : ℝ} (h : O + l + d ≤ P) :
    res P O m N l d = m + (l + d) + (P - (O + l + d)) / N := by
  have h1 : frac P (O + l + d) = 1 := paid_in_full h
  unfold res
  rw [h1, one_mul, one_mul]

/-- The gain from exaggerating in an insolvent state. -/
theorem insolvent_gain {P O m N l d : ℝ} (hP : 0 ≤ P) (hL : 0 < O + l) (h : P ≤ O + l)
    (hd : 0 ≤ d) :
    res P O m N l d = res P O m N l 0 + P * O / ((O + l) * (O + l + d)) * d := by
  have h1 : 0 < O + l + d := by linarith
  have h2 : (0 : ℝ) < O + l + 0 := by linarith
  rw [res_insolvent hP h1 (by linarith), res_insolvent hP h2 (by linarith), add_zero, add_zero]
  have e1 := hL.ne'
  have e2 := h1.ne'
  field_simp
  ring

/-- (ii) The exact condition in an insolvent state. -/
theorem insolvent_iff {a F P O m N l : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hP : 0 ≤ P) (hO : 0 ≤ O)
    (hL : 0 < O + l) (h : P ≤ O + l) (hx : 0 < res P O m N l 0) :
    (∀ d, 0 ≤ d → 0 < res P O m N l d - F * d →
      value a F P O m N l d ≤ value a F P O m N l 0) ↔ P * O / (O + l) ^ 2 ≤ a * F := by
  have hPO := mul_nonneg hP hO
  have hL2 : 0 < (O + l) ^ 2 := pow_pos hL 2
  have hg0 : 0 ≤ P * O / (O + l) ^ 2 := div_nonneg hPO hL2.le
  constructor
  · intro hall
    by_contra hc
    have hlt := not_le.1 hc
    set g0 := P * O / (O + l) ^ 2 with hg0d
    set g := (max (a * F) 0 + g0) / 2 with hgd
    have hm1 := le_max_left (a * F) 0
    have hm2 := le_max_right (a * F) 0
    have hg0p : 0 < g0 := by
      rcases eq_or_lt_of_le hg0 with h1 | h1
      · rcases eq_or_lt_of_le hPO with h2 | h2
        · have hFn : a * F < 0 := by rw [← h1] at hlt; exact hlt
          exfalso
          have hr : ∀ d, 0 ≤ d → res P O m N l d = res P O m N l 0 := fun d hd => by
            rw [insolvent_gain hP hL h hd, ← h2, zero_div, zero_mul, add_zero]
          have hF : F < 0 := by
            by_contra hF
            have := mul_nonneg ha0.le (not_lt.1 hF)
            linarith
          have hp : 0 < res P O m N l 1 - F * 1 := by rw [hr 1 zero_le_one]; linarith
          have h3 := hall 1 zero_le_one hp
          rw [value_zero] at h3
          unfold value at h3
          rw [hr 1 zero_le_one] at h3
          have h4 := Real.log_lt_log hx
            (by linarith : res P O m N l 0 < res P O m N l 0 - F * 1)
          have h5 := mul_lt_mul_of_pos_left h4 ha0
          linarith
        · exact div_pos h2 hL2
      · exact h1
    have hmax : max (a * F) 0 < g0 := max_lt hlt hg0p
    have hgpos : 0 < g := by rw [hgd]; linarith
    have hgg : g < g0 := by rw [hgd]; linarith
    have hgF : a * F < g := by rw [hgd]; linarith
    set D := g0 * (O + l) / g - (O + l) with hDd
    have hD : 0 < D := by
      rw [hDd, sub_pos, lt_div_iff₀ hgpos, mul_comm g0]
      exact mul_lt_mul_of_pos_left hgg hL
    obtain ⟨d, hd, hdD, hp, hU⟩ := profitable ha0 ha1 hx hgpos.le hgF hD
    have hLd : 0 < O + l + d := by linarith
    have hslope : g ≤ P * O / ((O + l) * (O + l + d)) := by
      have h1 : g * (O + l + d) ≤ g0 * (O + l) := by
        have h2 : O + l + d ≤ g0 * (O + l) / g := by linarith
        have h3 := (le_div_iff₀ hgpos).1 h2
        linarith
      have h4 : g0 * (O + l) * (O + l) = P * O := by
        rw [hg0d]; field_simp
      rw [le_div_iff₀ (mul_pos hL hLd)]
      have h5 := mul_le_mul_of_nonneg_right h1 hL.le
      rw [h4] at h5
      linarith
    have hr : res P O m N l 0 + g * d ≤ res P O m N l d := by
      rw [insolvent_gain hP hL h hd.le]
      have := mul_le_mul_of_nonneg_right hslope hd.le
      linarith
    have hv := value_ge ha0 ha1 hx hgpos.le hd.le hp hr
    have h6 := hall d hd.le (by linarith)
    rw [value_zero] at h6
    linarith
  · intro hgF d hd hp
    refine truthful_of ha0 ha1 hg0 hgF hd hx hp ?_
    rw [insolvent_gain hP hL h hd]
    have h1 : P * O / ((O + l) * (O + l + d)) ≤ P * O / (O + l) ^ 2 := by
      refine div_le_div_of_nonneg_left hPO hL2 ?_
      nlinarith [mul_nonneg hL.le hd]
    have := mul_le_mul_of_nonneg_right h1 hd
    linarith

/-- (iii) Where the fund has money left, honesty needs `1 − 1/N ≤ a F`. -/
theorem slack_necessary {a F P O m N l : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hN : 1 ≤ N)
    (h : O + l < P) (hx : 0 < res P O m N l 0)
    (hall : ∀ d, 0 ≤ d → 0 < res P O m N l d - F * d →
      value a F P O m N l d ≤ value a F P O m N l 0) : 1 - 1 / N ≤ a * F := by
  by_contra hc
  have hg : 0 ≤ 1 - 1 / N := sub_nonneg.2 ((div_le_one (by linarith)).2 hN)
  obtain ⟨d, hd, hdD, hp, hU⟩ := profitable ha0 ha1 hx hg (not_le.1 hc) (sub_pos.2 h)
  have hr : res P O m N l d = res P O m N l 0 + (1 - 1 / N) * d := by
    rw [res_solvent (by linarith), res_solvent (by linarith)]
    ring
  have hv := value_ge ha0 ha1 hx hg hd.le hp hr.ge
  have h6 := hall d hd.le (by rw [hr]; exact hp)
  rw [value_zero] at h6
  linarith

/-- The gain from exaggerating in a solvent state. -/
theorem solvent_gain {P O m N l d g : ℝ} (hP : 0 < P) (hO : 0 ≤ O) (h : O + l ≤ P) (hd : 0 ≤ d)
    (h1 : 1 - 1 / N ≤ g) (h2 : O / P ≤ g) :
    res P O m N l d ≤ res P O m N l 0 + g * d := by
  rw [res_solvent (d := 0) (by linarith)]
  rcases le_total (O + l + d) P with hc | hc
  · rw [res_solvent hc]
    have := mul_le_mul_of_nonneg_right h1 hd
    have e : m + (l + d) + (P - (O + l + d)) / N
        = m + (l + 0) + (P - (O + l + 0)) / N + (1 - 1 / N) * d := by ring
    rw [e]
    linarith
  · have hL : 0 < O + l + d := by linarith
    rw [res_insolvent hP.le hL hc]
    set e := P - (O + l) with he
    have he0 : 0 ≤ e := by rw [he]; linarith
    have hde : 0 ≤ d - e := by rw [he]; linarith
    have hOP : 0 ≤ O / P := div_nonneg hO hP.le
    have k1 : P * (l + d) / (O + l + d) ≤ l + e + O / P * (d - e) := by
      rw [div_le_iff₀ hL]
      have hl : l + e = P - O := by rw [he]; ring
      have hLd : O + l + d = P + (d - e) := by rw [he]; ring
      have hld : l + d = P - O + (d - e) := by rw [he]; ring
      rw [hl, hLd, hld]
      have hx : O / P * P = O := div_mul_cancel₀ _ hP.ne'
      nlinarith [mul_nonneg hOP (mul_nonneg hde hde)]
    have k2 := mul_le_mul_of_nonneg_right h1 he0
    have k3 := mul_le_mul_of_nonneg_right h2 hde
    have k4 : (P - (O + l + 0)) / N = 1 / N * e := by rw [he, add_zero]; ring
    rw [k4]
    linarith

/-- (iv) Sufficient condition in a solvent state. -/
theorem solvent_truthful {a F P O m N l d : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hP : 0 < P)
    (hO : 0 ≤ O) (hN : 1 ≤ N) (h : O + l ≤ P) (h1 : 1 - 1 / N ≤ a * F) (h2 : O / P ≤ a * F)
    (hd : 0 ≤ d) (hx : 0 < res P O m N l 0) (hp : 0 < res P O m N l d - F * d) :
    value a F P O m N l d ≤ value a F P O m N l 0 := by
  have hg : 0 ≤ 1 - 1 / N := sub_nonneg.2 ((div_le_one (by linarith)).2 hN)
  exact truthful_of ha0 ha1 (le_trans hg h1) le_rfl hd hx hp (solvent_gain hP hO h hd h1 h2)

/-- (v) The exact condition in a solvent state with few other claims. -/
theorem solvent_iff {a F P O m N l : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hP : 0 < P) (hO : 0 ≤ O)
    (hN : 1 ≤ N) (h : O + l < P) (hfew : O / P ≤ 1 - 1 / N) (hx : 0 < res P O m N l 0) :
    (∀ d, 0 ≤ d → 0 < res P O m N l d - F * d →
      value a F P O m N l d ≤ value a F P O m N l 0) ↔ 1 - 1 / N ≤ a * F :=
  ⟨slack_necessary ha0 ha1 hN h hx, fun h1 _ hd hp =>
    solvent_truthful ha0 ha1 hP hO hN h.le h1 (le_trans hfew h1) hd hx hp⟩

/-- (vi) Honest in every state exactly when `1 ≤ a F`. -/
theorem robust_iff {a F m N : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hm : 0 < m) (hN : 0 ≤ N) :
    (∀ P O d, 0 ≤ P → 0 ≤ O → 0 ≤ d → 0 < res P O m N 0 d - F * d →
      value a F P O m N 0 d ≤ value a F P O m N 0 0) ↔ 1 ≤ a * F := by
  constructor
  · intro hall
    by_contra hc
    have hlt := not_le.1 hc
    set g := (max (a * F) 0 + 1) / 2 with hgd
    have hm1 := le_max_left (a * F) 0
    have hm2 := le_max_right (a * F) 0
    have hmax : max (a * F) 0 < 1 := max_lt hlt one_pos
    have hgpos : 0 < g := by rw [hgd]; linarith
    have hg1 : g < 1 := by rw [hgd]; linarith
    have hgF : a * F < g := by rw [hgd]; linarith
    obtain ⟨d, hd, -, hp, hU⟩ := profitable ha0 ha1 hm hgpos.le hgF one_pos
    have h1g := sub_pos.2 hg1
    set K := g * d / (1 - g) with hK
    have hK0 : 0 < K := div_pos (mul_pos hgpos hd) h1g
    have hKg : K * (1 - g) = g * d := by rw [hK, div_mul_cancel₀ _ h1g.ne']
    have hr0 : res K K m N 0 0 = m := by
      rw [res_insolvent hK0.le (by linarith) (by linarith)]
      simp
    have hr : res K K m N 0 d = m + g * d := by
      rw [res_insolvent hK0.le (by linarith) (by linarith), zero_add, add_zero]
      congr 1
      rw [div_eq_iff (by linarith : K + d ≠ 0)]
      linear_combination d * hKg
    have hv := value_ge ha0 ha1 hm hgpos.le hd.le hp hr.ge
    have h6 := hall K K d hK0.le hK0.le hd.le (by rw [hr]; exact hp)
    rw [value_zero, hr0] at h6
    linarith
  · intro hF P O d hP hO hd hp
    have hx : 0 < res P O m N 0 0 := by
      have h1 : 0 ≤ (P - frac P (O + 0 + 0) * (O + 0 + 0)) / N :=
        div_nonneg (sub_nonneg.2 (pay_le_pool hP)) hN
      unfold res
      linarith
    exact truthful ha0 ha1 hF hP hN le_rfl hd hx hp

end ExactClaims

end

#print axioms ExactClaims.profitable
#print axioms ExactClaims.insolvent_iff
#print axioms ExactClaims.slack_necessary
#print axioms ExactClaims.solvent_truthful
#print axioms ExactClaims.solvent_iff
#print axioms ExactClaims.robust_iff
