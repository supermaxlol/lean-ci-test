import NegishiCommon

/-! Stage 749 (draft): the A3 equilibrium with reserve income for HETEROGENEOUS beliefs (748's open case).

Same model as 748, but each household has its own beliefs `π_h > 0`. Fix one issue `j₀`, put `E_h = Σ_s π_h R_{s j₀}`,
and scale the top weights by the household's own valuation: `w̄_h = T·y_h/E_h`. Then at zero holdings every
household's reservation price for `j₀` is exactly `T`, while a household `k` holding at least `K/n` of `j₀` prices it
at most `T·m_k/E_k`, `m_k = Σ_s π_k R·y_k/(R·K/n + y_k) < E_k`. With `ρ = max_k m_k/E_k < 1`, `M = max(1/2, ρ)`:
- `h` at its top weight has reservation price `T·B_h/E_h ≤ q_{j₀}`, `B_h = Σ_s π_h R·y_h/(W_h + y_h)`;
- below capacity `q_{j₀} ≤ |c| + K/θ ≤ T/2`; at capacity (pigeonhole, 748 `big_holder`) `q_{j₀} ≤ T·ρ`;
so `B_h ≤ M·E_h`, `Σ_s π_h R·W_h/(W_h + y_h) ≥ (1 − M)E_h`, and `Φ_h ≥ φ_h = (1 − M)E_h/R̄ > 0` independently of `T`
and of the other weights. For `T` large, 747's face condition holds.
`a3_hetero`: the A3 equilibrium (weights, positive prices, holdings, feasibility, first-order conditions with
equality on held issues, clearing, every budget `Σ_j q_j u_hj = S_h`) exists for any finite numbers of households,
issues and states, heterogeneous beliefs, and joint failure allowed. Generalises 748.
Not claimed: uniqueness; integration into the 703/711 loops.
Status: PROVED (REPL-clean 2026-12-02). 
Update 2026-12-02: partly closed by later stages: uniqueness for one issue (752) and for any number of issues with reserve income (753); integration into the 703/711 loops (754).
-/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace NegishiHetero
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice NegishiFace NegishiCommon

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

theorem a3_hetero [Nonempty Hh] [Nonempty J] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) :
    ∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧ Feas K u ∧ (∀ j, 0 < q j) ∧
      (∀ h j, resvY (π h) R (w h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w h) (y h) (u h) j = q j) ∧
      (∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)) ∧
      ∀ h, ∑ j, q j * u h j = S h := by
  obtain ⟨j0⟩ := (inferInstance : Nonempty J)
  obtain ⟨s0, hs0⟩ := hpay j0
  set E : Hh → ℝ := fun h => ∑ s, π h s * R s j0 with hEdef
  have hE : ∀ h, 0 < E h := fun h =>
    Finset.sum_pos' (fun s _ => mul_nonneg (hπ h s).le (hR s j0)) ⟨s0, mem_univ _, mul_pos (hπ h s0) hs0⟩
  set n : ℝ := (Fintype.card Hh : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  have ha : 0 < K j0 / n := div_pos (hK j0) hn
  set m : Hh → ℝ := fun k => ∑ s, π k s * (R s j0 * (y k / (R s j0 * (K j0 / n) + y k))) with hmdef
  have hm : ∀ k, m k < E k := fun k => by
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · have : y k / (R s j0 * (K j0 / n) + y k) ≤ 1 :=
        (div_le_one (by nlinarith [hR s j0, hy k])).2 (by nlinarith [hR s j0])
      exact mul_le_mul_of_nonneg_left (by nlinarith [hR s j0]) (hπ k s).le
    · have : y k / (R s0 j0 * (K j0 / n) + y k) < 1 :=
        (div_lt_one (by nlinarith [hy k])).2 (by nlinarith)
      exact mul_lt_mul_of_pos_left (by nlinarith) (hπ k s0)
  set ρ := Finset.univ.sup' Finset.univ_nonempty (fun k => m k / E k) with hρdef
  have hρk : ∀ k, m k / E k ≤ ρ := fun k => Finset.le_sup' (fun k => m k / E k) (mem_univ k)
  have hρ : ρ < 1 := (Finset.sup'_lt_iff _).2 fun k _ => (div_lt_one (hE k)).2 (hm k)
  set M := max (1 / 2) ρ with hMdef
  have hM : M < 1 := max_lt (by norm_num) hρ
  set Rm := ∑ s, R s j0 + 1 with hRmdef
  have hRm : ∀ s, R s j0 ≤ Rm := fun s => by
    have := Finset.single_le_sum (fun t _ => hR t j0) (mem_univ s); linarith
  have hRm0 : 0 < Rm := by
    have := Finset.sum_nonneg fun t (_ : t ∈ (univ : Finset Sx)) => hR t j0; linarith
  set φ : Hh → ℝ := fun h => (1 - M) * E h / Rm with hφdef
  have hφ : ∀ h, 0 < φ h := fun h => div_pos (mul_pos (by linarith) (hE h)) hRm0
  set cw : Hh → ℝ := fun h => y h / E h with hcwdef
  have hcw : ∀ h, 0 < cw h := fun h => div_pos (hy h) (hE h)
  set Q := |c j0| + K j0 / θ j0 with hQdef
  have hQ : 0 ≤ Q := add_nonneg (abs_nonneg _) (div_pos (hK j0) (hθ j0)).le
  set T := 2 * Q + ∑ h, (S h / (cw h * φ h) + S h / cw h) + 1 with hTdef
  have hnn : ∀ k, 0 ≤ S k / (cw k * φ k) + S k / cw k := fun k =>
    add_nonneg (div_pos (hS k) (mul_pos (hcw k) (hφ k))).le (div_pos (hS k) (hcw k)).le
  have hsum : ∀ h, S h / (cw h * φ h) + S h / cw h ≤ ∑ k, (S k / (cw k * φ k) + S k / cw k) := fun h =>
    Finset.single_le_sum (f := fun k => S k / (cw k * φ k) + S k / cw k) (fun k _ => hnn k) (mem_univ h)
  have hsum0 := Finset.sum_nonneg fun k (_ : k ∈ (univ : Finset Hh)) => hnn k
  have hT1 : 2 * Q ≤ T := by linarith
  have hT2 : ∀ h, S h / (cw h * φ h) ≤ T := fun h => by
    have := hsum h; nlinarith [div_pos (hS h) (hcw h)]
  have hT3 : ∀ h, S h / cw h ≤ T := fun h => by
    have := hsum h; nlinarith [div_pos (hS h) (mul_pos (hcw h) (hφ h))]
  have hT0 : 0 < T := by linarith
  have hSw : ∀ h, S h ≤ T * cw h := fun h => by
    have := hT3 h; rw [div_le_iff₀ (hcw h)] at this; exact this
  refine a3_face (π := π) (wb := fun h => T * cw h) hθ hK hπ hπ1 hR hpay hy hS hSw ?_
  intro w u hu hbox h hwh
  show S h ≤ T * cw h * phi (π h) R (y h) (u h)
  obtain ⟨q, -, hqle, hqeq, hqcl⟩ := price_step hθ hK hπ hR hpay hy w hu
  have hf : Feas K u := hu.1
  have hWy : ∀ k s, 0 < W R (u k) s + y k := fun k s => by
    have := wealth_nonneg hR (hf.1 k) s; linarith [hy k]
  set B := ∑ s, π h s * R s j0 * (y h / (W R (u h) s + y h)) with hBdef
  have hyB : y h * ∑ s, π h s * R s j0 / (W R (u h) s + y h) = B := by
    rw [Finset.mul_sum, hBdef]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hres : resvY (π h) R (w.1 h) (y h) (u h) j0 = T * (B / E h) := by
    unfold resvY
    rw [hwh, ← hyB]
    simp only [hcwdef]
    ring
  have h1 : T * (B / E h) ≤ q j0 := hres ▸ hqle h j0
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
      have : T * (1 / 2) ≤ T * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hT0.le
      linarith
    · push_neg at hX
      obtain ⟨k, hk⟩ := big_holder hX
      have hkpos : 0 < u k j0 := lt_of_lt_of_le ha hk
      have hq := hqeq k j0 hkpos
      have hwk : w.1 k ≤ T * cw k := (hbox k).2
      have hsumk : ∑ s, π k s * R s j0 / (W R (u k) s + y k) ≤
          ∑ s, π k s * R s j0 / (R s j0 * (K j0 / n) + y k) := Finset.sum_le_sum fun s _ => by
        have hW := W_ge hR (hf.1 k) s j0
        have : R s j0 * (K j0 / n) ≤ R s j0 * u k j0 := mul_le_mul_of_nonneg_left hk (hR s j0)
        exact div_le_div_of_nonneg_left (mul_nonneg (hπ k s).le (hR s j0))
          (by nlinarith [hR s j0, hy k]) (by linarith)
      have hnn' : 0 ≤ ∑ s, π k s * R s j0 / (W R (u k) s + y k) :=
        Finset.sum_nonneg fun s _ => div_nonneg (mul_nonneg (hπ k s).le (hR s j0)) (hWy k s).le
      have hym : y k * ∑ s, π k s * R s j0 / (R s j0 * (K j0 / n) + y k) = m k := by
        rw [Finset.mul_sum, hmdef]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hqk : q j0 ≤ T * ρ := by
        rw [← hq]
        unfold resvY
        calc w.1 k * ∑ s, π k s * R s j0 / (W R (u k) s + y k)
            ≤ T * cw k * ∑ s, π k s * R s j0 / (W R (u k) s + y k) := mul_le_mul_of_nonneg_right hwk hnn'
          _ ≤ T * cw k * ∑ s, π k s * R s j0 / (R s j0 * (K j0 / n) + y k) :=
            mul_le_mul_of_nonneg_left hsumk (mul_pos hT0 (hcw k)).le
          _ = T * (m k / E k) := by rw [← hym]; simp only [hcwdef]; ring
          _ ≤ T * ρ := mul_le_mul_of_nonneg_left (hρk k) hT0.le
      have : T * ρ ≤ T * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hT0.le
      linarith
  have hBM : B / E h ≤ M := le_of_mul_le_mul_left (h1.trans h2) hT0
  have hBM' : B ≤ M * E h := by rwa [div_le_iff₀ (hE h)] at hBM
  have hsplit : ∑ s, π h s * R s j0 * (W R (u h) s / (W R (u h) s + y h)) = E h - B := by
    rw [hEdef, hBdef]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hne := (hWy h s).ne'
    field_simp
    ring
  have hphi : (1 - M) * E h ≤ Rm * phi (π h) R (y h) (u h) := by
    unfold phi
    calc (1 - M) * E h ≤ E h - B := by linarith
      _ = ∑ s, π h s * R s j0 * (W R (u h) s / (W R (u h) s + y h)) := hsplit.symm
      _ ≤ ∑ s, Rm * (π h s * (W R (u h) s / (W R (u h) s + y h))) := Finset.sum_le_sum fun s _ => by
          have hfr : 0 ≤ W R (u h) s / (W R (u h) s + y h) :=
            div_nonneg (wealth_nonneg hR (hf.1 h) s) (hWy h s).le
          have := mul_le_mul_of_nonneg_right (hRm s) (mul_nonneg (hπ h s).le hfr)
          nlinarith
      _ = Rm * ∑ s, π h s * (W R (u h) s / (W R (u h) s + y h)) := by rw [Finset.mul_sum]
  have hphi0 : φ h ≤ phi (π h) R (y h) (u h) := by
    simp only [hφdef]; rw [div_le_iff₀ hRm0]; linarith
  have hS1 : S h ≤ T * cw h * φ h := by
    have := hT2 h; rw [div_le_iff₀ (mul_pos (hcw h) (hφ h))] at this; linarith
  calc S h ≤ T * cw h * φ h := hS1
    _ ≤ T * cw h * phi (π h) R (y h) (u h) := mul_le_mul_of_nonneg_left hphi0 (mul_pos hT0 (hcw h)).le

end NegishiHetero

end

#print axioms NegishiHetero.a3_hetero
