import NegishiFace

/-! Stage 748 (draft): the top-face condition of 747 derived from primitives when beliefs are common, so the A3
equilibrium with reserve income exists (D1) for common beliefs, any finite number of households and issues.

Households share beliefs `π₀ > 0` and differ in savings `S_h > 0` and reserve income `y_h > 0`. Top weights
`w̄_h = T·y_h`. Fix one issue `j₀` and put `n` = number of households, `E = Σ_s π₀ R_{s j₀} > 0`. At any planner
maximiser in the box with household `h` at its top weight, with the 742 prices `q`:
- `h`'s reservation price is `T·Σ_s π₀ R_{s j₀}·y_h/(W_h + y_h) ≤ q_{j₀}`;
- if issue `j₀` is below capacity, `q_{j₀} ≤ |c| + K/θ`;
- if it is at capacity, some household `k` holds at least `K/n` of it (pigeonhole) and prices it, so
  `q_{j₀} ≤ T·Σ_s π₀ R·Y/(R·K/n + Y) = T·m` with `Y = Σ_k y_k` and `m < E`.
So `Σ_s π₀ R·W_h/(W_h + y_h) ≥ E − max(E/2, m) > 0`, hence `Φ_h ≥ φ₀ > 0` with `φ₀` independent of `T` and of the
other weights; for `T` large `w̄_h Φ_h ≥ S_h` (747's face condition).
(i)  `big_holder`: pigeonhole.
(ii) `a3_common`: the A3 equilibrium (weights, positive prices, holdings, feasibility, first-order conditions with
     equality on held issues, clearing, every budget `Σ_j q_j u_hj = S_h`) exists under common beliefs.
Not claimed: heterogeneous beliefs (the comparison of `h`'s and the marginal holder's valuations then depends on the
belief ratio, and the bound can fail); uniqueness.
Status: PROVED (REPL-clean 2026-12-02); heterogeneous beliefs OPEN. 
Update 2026-12-02: partly closed by later stages: heterogeneous beliefs (749); uniqueness (752 one issue, 753 any number of issues).
-/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace NegishiCommon
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice NegishiFace

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Pigeonhole: if the holdings sum to at least `K`, someone holds at least `K/n`. -/
lemma big_holder [Nonempty Hh] {x : Hh → ℝ} {K : ℝ} (hK : K ≤ ∑ h, x h) :
    ∃ k, K / (Fintype.card Hh : ℝ) ≤ x k := by
  by_contra hne
  push Not at hne
  have hn : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ h, x h < ∑ _h : Hh, K / (Fintype.card Hh : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h _ => hne h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn] at h1
  linarith

omit [Fintype Sx] in
lemma W_ge {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (s : Sx) (j : J) :
    R s j * v j ≤ W R v s := by
  unfold W
  exact Finset.single_le_sum (f := fun j => R s j * v j) (fun j _ => mul_nonneg (hR s j) (hv j)) (mem_univ j)

lemma frac_mono {y Y b : ℝ} (hy : 0 < y) (hyY : y ≤ Y) (hb : 0 ≤ b) : y / (b + y) ≤ Y / (b + Y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- (ii) The A3 equilibrium with reserve income under common beliefs. -/
theorem a3_common [Nonempty Hh] [Nonempty J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π₀ : Sx → ℝ} (hπ : ∀ s, 0 < π₀ s) (hπ1 : ∑ s, π₀ s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) :
    ∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧ Feas K u ∧ (∀ j, 0 < q j) ∧
      (∀ h j, resvY π₀ R (w h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY π₀ R (w h) (y h) (u h) j = q j) ∧
      (∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)) ∧
      ∀ h, ∑ j, q j * u h j = S h := by
  obtain ⟨j0⟩ := (inferInstance : Nonempty J)
  set E := ∑ s, π₀ s * R s j0 with hEdef
  have hE : 0 < E := by
    obtain ⟨s, hs⟩ := hpay j0
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hπ s).le (hR s j0)) ⟨s, mem_univ _, mul_pos (hπ s) hs⟩
  set n : ℝ := (Fintype.card Hh : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  set Y := ∑ h, y h with hYdef
  have hY : ∀ k, y k ≤ Y := fun k => Finset.single_le_sum (fun h _ => (hy h).le) (mem_univ k)
  have hY0 : 0 < Y := (hy (Classical.arbitrary Hh)).trans_le (hY _)
  have ha : 0 < K j0 / n := div_pos (hK j0) hn
  set m := ∑ s, π₀ s * (R s j0 * (Y / (R s j0 * (K j0 / n) + Y))) with hmdef
  have hm : m < E := by
    obtain ⟨s0, hs0⟩ := hpay j0
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · have : Y / (R s j0 * (K j0 / n) + Y) ≤ 1 :=
        (div_le_one (by nlinarith [hR s j0])).2 (by nlinarith [hR s j0])
      exact mul_le_mul_of_nonneg_left (by nlinarith [hR s j0]) (hπ s).le
    · have : Y / (R s0 j0 * (K j0 / n) + Y) < 1 :=
        (div_lt_one (by nlinarith)).2 (by nlinarith)
      exact mul_lt_mul_of_pos_left (by nlinarith) (hπ s0)
  set M := max (E / 2) m with hMdef
  have hM : M < E := max_lt (by linarith) hm
  set Rm := ∑ s, R s j0 + 1 with hRmdef
  have hRm : ∀ s, R s j0 ≤ Rm := fun s => by
    have := Finset.single_le_sum (fun t _ => hR t j0) (mem_univ s); linarith
  have hRm0 : 0 < Rm := by
    have := Finset.sum_nonneg fun t (_ : t ∈ (univ : Finset Sx)) => hR t j0; linarith
  set φ0 := (E - M) / Rm with hφdef
  have hφ0 : 0 < φ0 := div_pos (by linarith) hRm0
  set Q := |c j0| + K j0 / θ j0 with hQdef
  have hQ : 0 ≤ Q := add_nonneg (abs_nonneg _) (div_pos (hK j0) (hθ j0)).le
  set T := 2 * Q / E + ∑ h, (S h / (y h * φ0) + S h / y h) + 1 with hTdef
  have hsum : ∀ h, S h / (y h * φ0) + S h / y h ≤ ∑ k, (S k / (y k * φ0) + S k / y k) := fun h =>
    Finset.single_le_sum (f := fun k => S k / (y k * φ0) + S k / y k)
      (fun k _ => add_nonneg (div_pos (hS k) (mul_pos (hy k) hφ0)).le (div_pos (hS k) (hy k)).le) (mem_univ h)
  have hT1 : 2 * Q / E ≤ T := by
    have := Finset.sum_nonneg fun k (_ : k ∈ (univ : Finset Hh)) =>
      add_nonneg (div_pos (hS k) (mul_pos (hy k) hφ0)).le (div_pos (hS k) (hy k)).le
    linarith
  have hT2 : ∀ h, S h / (y h * φ0) ≤ T := fun h => by
    have := hsum h; nlinarith [div_pos (hS h) (hy h), hT1, div_nonneg (mul_nonneg zero_le_two hQ) hE.le]
  have hT3 : ∀ h, S h / y h ≤ T := fun h => by
    have := hsum h; nlinarith [div_pos (hS h) (mul_pos (hy h) hφ0), div_nonneg (mul_nonneg zero_le_two hQ) hE.le]
  have hT0 : 0 < T := lt_of_lt_of_le (div_pos (hS (Classical.arbitrary Hh)) (hy _)) (hT3 _)
  have hSw : ∀ h, S h ≤ T * y h := fun h => by
    have := hT3 h; rw [div_le_iff₀ (hy h)] at this; exact this
  have hQT : Q ≤ T * (E / 2) := by
    have := hT1; rw [div_le_iff₀ hE] at this; linarith
  refine a3_face (π := fun _ => π₀) (wb := fun h => T * y h) hθ hK (fun _ s => hπ s) (fun _ => hπ1) hR hpay hy
    hS hSw ?_
  intro w u hu hbox h hwh
  show S h ≤ T * y h * phi π₀ R (y h) (u h)
  obtain ⟨q, -, hqle, hqeq, hqcl⟩ := price_step (π := fun _ => π₀) hθ hK (fun _ s => hπ s) hR hpay hy w hu
  have hf : Feas K u := hu.1
  have hWy : ∀ k s, 0 < W R (u k) s + y k := fun k s => by
    have := wealth_nonneg hR (hf.1 k) s; linarith [hy k]
  -- `T · B ≤ q j0` with `B = Σ π₀ R · y/(W + y)`
  set B := ∑ s, π₀ s * R s j0 * (y h / (W R (u h) s + y h)) with hBdef
  have hres : resvY π₀ R (w.1 h) (y h) (u h) j0 = T * B := by
    unfold resvY
    rw [hwh, hBdef, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have h1 : T * B ≤ q j0 := hres ▸ hqle h j0
  -- `q j0 ≤ T · M`
  have h2 : q j0 ≤ T * M := by
    by_cases hX : ∑ k, u k j0 < K j0
    · have hcl := hqcl j0
      unfold supplyC at hcl
      have hmin : min (θ j0 * max (q j0 - c j0) 0) (K j0) = θ j0 * max (q j0 - c j0) 0 := by
        rcases min_cases (θ j0 * max (q j0 - c j0) 0) (K j0) with ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · rw [e] at hcl; linarith
      rw [hmin] at hcl
      have hq : q j0 ≤ Q := by
        rcases le_or_gt (q j0) (c j0) with hc | hc
        · linarith [le_abs_self (c j0), div_pos (hK j0) (hθ j0)]
        · rw [max_eq_left (by linarith)] at hcl
          have : q j0 - c j0 < K j0 / θ j0 := by
            rw [lt_div_iff₀ (hθ j0)]; linarith
          linarith [le_abs_self (c j0)]
      have : T * (E / 2) ≤ T * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hT0.le
      linarith
    · push Not at hX
      obtain ⟨k, hk⟩ := big_holder hX
      have hkpos : 0 < u k j0 := lt_of_lt_of_le ha hk
      have hq := hqeq k j0 hkpos
      have hwk : w.1 k ≤ T * y k := (hbox k).2
      have hterm : ∀ s, π₀ s * R s j0 / (W R (u k) s + y k) ≤
          π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k) := fun s => by
        have hW := W_ge hR (hf.1 k) s j0
        have : R s j0 * (K j0 / n) ≤ R s j0 * u k j0 := mul_le_mul_of_nonneg_left hk (hR s j0)
        exact div_le_div_of_nonneg_left (mul_nonneg (hπ s).le (hR s j0))
          (by nlinarith [hR s j0, hy k]) (by linarith)
      have hsumk : ∑ s, π₀ s * R s j0 / (W R (u k) s + y k) ≤
          ∑ s, π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k) := Finset.sum_le_sum fun s _ => hterm s
      have hnn : 0 ≤ ∑ s, π₀ s * R s j0 / (W R (u k) s + y k) :=
        Finset.sum_nonneg fun s _ => div_nonneg (mul_nonneg (hπ s).le (hR s j0)) (hWy k s).le
      have hym : y k * ∑ s, π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k) ≤ m := by
        rw [Finset.mul_sum, hmdef]
        refine Finset.sum_le_sum fun s _ => ?_
        have hfm := frac_mono (hy k) (hY k) (mul_nonneg (hR s j0) ha.le)
        have e : y k * (π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k)) =
            π₀ s * (R s j0 * (y k / (R s j0 * (K j0 / n) + y k))) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfm (hR s j0)) (hπ s).le
      have hqk : q j0 ≤ T * m := by
        rw [← hq]
        unfold resvY
        calc w.1 k * ∑ s, π₀ s * R s j0 / (W R (u k) s + y k)
            ≤ T * y k * ∑ s, π₀ s * R s j0 / (W R (u k) s + y k) := mul_le_mul_of_nonneg_right hwk hnn
          _ ≤ T * y k * ∑ s, π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k) :=
            mul_le_mul_of_nonneg_left hsumk (mul_pos hT0 (hy k)).le
          _ = T * (y k * ∑ s, π₀ s * R s j0 / (R s j0 * (K j0 / n) + y k)) := by ring
          _ ≤ T * m := mul_le_mul_of_nonneg_left hym hT0.le
      have : T * m ≤ T * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hT0.le
      linarith
  have hBM : B ≤ M := le_of_mul_le_mul_left (h1.trans h2) hT0
  -- spending share floor
  have hsplit : ∑ s, π₀ s * R s j0 * (W R (u h) s / (W R (u h) s + y h)) = E - B := by
    rw [hEdef, hBdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hne := (hWy h s).ne'
    field_simp
    ring
  have hphi : (E - M) ≤ Rm * phi π₀ R (y h) (u h) := by
    unfold phi
    rw [Finset.mul_sum]
    calc E - M ≤ E - B := by linarith
      _ = ∑ s, π₀ s * R s j0 * (W R (u h) s / (W R (u h) s + y h)) := hsplit.symm
      _ ≤ ∑ s, Rm * (π₀ s * (W R (u h) s / (W R (u h) s + y h))) := Finset.sum_le_sum fun s _ => by
          have hfr : 0 ≤ W R (u h) s / (W R (u h) s + y h) :=
            div_nonneg (wealth_nonneg hR (hf.1 h) s) (hWy h s).le
          have := mul_le_mul_of_nonneg_right (hRm s) (mul_nonneg (hπ s).le hfr)
          nlinarith
  have hphi0 : φ0 ≤ phi π₀ R (y h) (u h) := by
    rw [hφdef, div_le_iff₀ hRm0]; linarith
  have hS1 : S h ≤ T * y h * φ0 := by
    have := hT2 h; rw [div_le_iff₀ (mul_pos (hy h) hφ0)] at this; linarith
  calc S h ≤ T * y h * φ0 := hS1
    _ ≤ T * y h * phi π₀ R (y h) (u h) := mul_le_mul_of_nonneg_left hphi0 (mul_pos hT0 (hy h)).le

end NegishiCommon

end

#print axioms NegishiCommon.a3_common
