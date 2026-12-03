import CESExistence

/-! Stage 446 (draft): existence of the multi-issue CES equilibrium for gross complements
(`0 ≤ σ ≤ 1`).

Stage 431 proved existence for `σ ≥ 1`. For `σ ≤ 1` the exponent `1 − σ ≥ 0`, so on the price
box `[ε, hi]` the CES denominator is at most `D = Σ a_k hi_k^(1−σ)`, which does not depend on
`ε`. With `ε ≤ 1`, `ε^(−σ) ≥ 1`, so demand for issue `j` at `q_j = ε` is at least `W a_j / D`.
That exceeds the firm's unconstrained supply `θ_j ε` once `ε ≤ W a_j / (D θ_j)`. Continuity and
the spending bound are as in stage 431, so the stage-414 existence theorem applies.

(i) `ces_exists_complements`: for `0 ≤ σ ≤ 1` a joint equilibrium exists.
(ii) `ces_exists_all`: with stage 431, an equilibrium exists for every `σ ≥ 0`.

Open: UNIQUENESS for `σ < 1`. The gross-substitutes condition used in stage 429 fails for
complements (a higher price of another issue lowers demand), so the stage-429 argument does
not apply. -/
noncomputable section
open scoped BigOperators
open Set

namespace CESComplements
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

variable {J : Type*} [Fintype J] [Nonempty J]

theorem ces_exists_complements (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W σ : ℝ}
    {a : J → ℝ} (hW : 0 < W) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1) (ha : ∀ k, 0 < a k) :
    ∃ q, MultiJoint θ K (cesDemand W σ a) q := by
  set hi : J → ℝ := fun j => 1 + W + W / θ j + W / K j with hhidef
  have hhi1 : ∀ j, 1 ≤ hi j := fun j => by
    have := div_nonneg hW.le (hθ j).le; have := div_nonneg hW.le (hK j).le
    simp only [hhidef]; linarith
  set Dh := ∑ k, a k * hi k ^ (1 - σ) with hDh
  have hDh0 : 0 < Dh := Finset.sum_pos (fun k _ => mul_pos (ha k)
    (Real.rpow_pos_of_pos (by linarith [hhi1 k]) _)) Finset.univ_nonempty
  set c : J → ℝ := fun j => W * a j / (Dh * θ j) with hc
  have hc0 : ∀ j, 0 < c j := fun j => div_pos (mul_pos hW (ha j)) (mul_pos hDh0 (hθ j))
  obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  set ε := min 1 (c jm) with hε
  have hε0 : 0 < ε := lt_min one_pos (hc0 jm)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ∀ j, ε ≤ c j := fun j => (min_le_right _ _).trans (hjm j (Finset.mem_univ j))
  set lo : J → ℝ := fun _ => ε with hlodef
  have hlh : lo ≤ hi := fun j => hε1.trans (hhi1 j)
  have qpos : ∀ q ∈ Icc lo hi, ∀ j, 0 < q j := fun q hq j => lt_of_lt_of_le hε0 (hq.1 j)
  have hσ' : 0 ≤ 1 - σ := by linarith
  obtain ⟨q, _, hm⟩ := multi_issue_exists θ K hθ hK lo hi (fun _ => hε0) hlh W
    (cesDemand W σ a)
    (fun j => by
      simp only [cesDemand, cesDen]
      refine ContinuousOn.div ?_ ?_ fun q hq => (cesDen_pos ha (qpos q hq)).ne'
      · exact continuousOn_const.mul ((continuous_apply j).continuousOn.rpow_const
          fun q hq => Or.inl (qpos q hq j).ne')
      · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
          ((continuous_apply k).continuousOn.rpow_const fun q hq => Or.inl (qpos q hq k).ne'))
    (fun q hq j => by
      have hq0 := qpos q hq
      have hd := cesDen_pos (σ := σ) ha hq0
      have hrs : q j ^ (1 - σ) = q j * q j ^ (-σ) := by
        rw [sub_eq_add_neg, Real.rpow_add (hq0 j), Real.rpow_one]
      have e : q j * cesDemand W σ a q j = W * (a j * q j ^ (1 - σ)) / cesDen σ a q := by
        unfold cesDemand; rw [hrs]; ring
      rw [e, div_le_iff₀ hd]
      refine mul_le_mul_of_nonneg_left ?_ hW.le
      exact Finset.single_le_sum (f := fun k => a k * q k ^ (1 - σ))
        (fun k _ => mul_nonneg (ha k).le (Real.rpow_nonneg (hq0 k).le _)) (Finset.mem_univ j))
    (fun q hq j hj => by
      have hq0 := qpos q hq
      have hqj : q j = ε := hj
      have hd := cesDen_pos (σ := σ) ha hq0
      have hden : cesDen σ a q ≤ Dh := by
        unfold cesDen
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha k).le
        exact Real.rpow_le_rpow (hq0 k).le (hq.2 k) hσ'
      have he1 : 1 ≤ ε ^ (-σ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
      have hWa : 0 ≤ W * a j := mul_nonneg hW.le (ha j).le
      have h1 : W * a j / Dh ≤ cesDemand W σ a q j := by
        unfold cesDemand
        rw [hqj]
        calc W * a j / Dh ≤ W * a j * ε ^ (-σ) / Dh :=
              div_le_div_of_nonneg_right (le_mul_of_one_le_right hWa he1) hDh0.le
          _ ≤ W * a j * ε ^ (-σ) / cesDen σ a q :=
              div_le_div_of_nonneg_left (mul_nonneg hWa (by linarith)) hd hden
      have h2 : supplyAt (θ j) (K j) (lo j) ≤ θ j * ε := supply_le
      have h3 : θ j * ε ≤ W * a j / Dh := by
        rw [le_div_iff₀ hDh0]
        have hcj := hεc j
        simp only [hc] at hcj
        rw [le_div_iff₀ (mul_pos hDh0 (hθ j))] at hcj
        nlinarith
      linarith)
    (fun j => by
      have h1 := hhi1 j
      have hKW : W ≤ K j * hi j := by
        have : W / K j ≤ hi j := by
          have := div_nonneg hW.le (hθ j).le; simp only [hhidef]; linarith
        rwa [div_le_iff₀ (hK j), mul_comm] at this
      have hθW : W ≤ θ j * hi j := by
        have : W / θ j ≤ hi j := by
          have := div_nonneg hW.le (hK j).le; simp only [hhidef]; linarith
        rwa [div_le_iff₀ (hθ j), mul_comm] at this
      unfold supplyAt
      rcases min_choice (θ j * hi j) (K j) with h | h <;> rw [h]
      · nlinarith [mul_pos (hθ j) (by linarith : (0:ℝ) < hi j)]
      · rw [mul_comm]; exact hKW)
  exact ⟨q, hm⟩

/-- (ii) Existence for every `σ ≥ 0`. -/
theorem ces_exists_all (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W σ : ℝ}
    {a : J → ℝ} (hW : 0 < W) (hσ0 : 0 ≤ σ) (ha : ∀ k, 0 < a k) :
    ∃ q, MultiJoint θ K (cesDemand W σ a) q := by
  rcases le_total σ 1 with h | h
  · exact ces_exists_complements θ K hθ hK hW hσ0 h ha
  · exact CESExistence.ces_exists θ K hθ hK hW h ha

end CESComplements

#print axioms CESComplements.ces_exists_complements
#print axioms CESComplements.ces_exists_all
