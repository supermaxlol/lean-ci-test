import CrossPriceUniqueness

/-! Stage 431: existence (and uniqueness) of the multi-issue equilibrium with CES
demand across issues.

Stage 429 proved uniqueness for CES demand `D_j(q) = W a_j q_j^(−σ) / Σ_k a_k q_k^(1−σ)`
(`σ ≥ 1`), where demand for each issue depends on all issue prices. Here the three stage-414
conditions are checked for it:

* continuity on the price box (all prices positive);
* spending bound: `q_j D_j(q) ≤ W` (spending on one issue is a share of wealth);
* low-price condition: at a common low price `ε`, demand for every issue is at least the
  firm's unconstrained supply `θ_j ε`. Since other prices are at least `ε` and `1 − σ ≤ 0`,
  demand at `q_j = ε` is at least `W a_j / (ε Σ a)`, which beats `θ_j ε` once
  `ε² ≤ W a_j / (θ_j Σ a)`.

So (`ces_exists`) a joint equilibrium exists, and with stage 429 (`ces_exists_unique`) it is
unique, for any finite nonempty set of issues, wealth `W > 0`, weights `a > 0`, `σ ≥ 1`,
technology `θ > 0` and capacity `K > 0`.

Limits: one representative CES wealth `W` across issues; gross complements (`σ < 1`) not
covered. -/
noncomputable section
open scoped BigOperators
open Set

namespace CESExistence
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

variable {J : Type*} [Fintype J] [Nonempty J]

theorem ces_exists (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W σ : ℝ}
    {a : J → ℝ} (hW : 0 < W) (hσ : 1 ≤ σ) (ha : ∀ k, 0 < a k) :
    ∃ q, MultiJoint θ K (cesDemand W σ a) q := by
  set A := ∑ k, a k with hA
  have hA0 : 0 < A := Finset.sum_pos (fun k _ => ha k) Finset.univ_nonempty
  set c : J → ℝ := fun j => W * a j / (A * θ j) with hc
  have hc0 : ∀ j, 0 < c j := fun j => div_pos (mul_pos hW (ha j)) (mul_pos hA0 (hθ j))
  obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  set ε := min 1 (c jm) with hε
  have hε0 : 0 < ε := lt_min one_pos (hc0 jm)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ∀ j, ε ≤ c j := fun j => (min_le_right _ _).trans (hjm j (Finset.mem_univ j))
  set lo : J → ℝ := fun _ => ε with hlodef
  set hi : J → ℝ := fun j => 1 + W + W / θ j + W / K j with hhidef
  have hhi1 : ∀ j, 1 ≤ hi j := fun j => by
    have := div_nonneg hW.le (hθ j).le; have := div_nonneg hW.le (hK j).le
    simp only [hhidef]; linarith
  have hlh : lo ≤ hi := fun j => hε1.trans (hhi1 j)
  have qpos : ∀ q ∈ Icc lo hi, ∀ j, 0 < q j := fun q hq j => lt_of_lt_of_le hε0 (hq.1 j)
  have hσ' : 1 - σ ≤ 0 := by linarith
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
      set e := ε ^ (-σ) with he
      have he0 : 0 < e := Real.rpow_pos_of_pos hε0 _
      have hεs : ε ^ (1 - σ) = ε * e := by
        rw [sub_eq_add_neg, Real.rpow_add hε0, Real.rpow_one]
      have hden : cesDen σ a q ≤ ε * e * A := by
        unfold cesDen
        rw [hA, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have := Real.rpow_le_rpow_of_nonpos hε0 (hq.1 k) hσ'
        rw [hεs] at this
        nlinarith [ha k]
      have h1 : W * a j / (ε * A) ≤ cesDemand W σ a q j := by
        unfold cesDemand
        rw [hqj]
        have : W * a j / (ε * A) = W * a j * e / (ε * e * A) := by
          field_simp
        rw [this]
        exact div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hW.le (ha j).le) he0.le) hd hden
      have h2 : supplyAt (θ j) (K j) (lo j) ≤ θ j * ε := supply_le
      have h3 : θ j * ε ≤ W * a j / (ε * A) := by
        rw [le_div_iff₀ (mul_pos hε0 hA0)]
        have hcj := hεc j
        simp only [hc] at hcj
        rw [le_div_iff₀ (mul_pos hA0 (hθ j))] at hcj
        have : ε * ε ≤ ε := by nlinarith
        nlinarith [mul_pos hA0 (hθ j), hθ j]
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

theorem ces_exists_unique (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) {W σ : ℝ}
    {a : J → ℝ} (hW : 0 < W) (hσ : 1 ≤ σ) (ha : ∀ k, 0 < a k) :
    ∃! q, MultiJoint θ K (cesDemand W σ a) q := by
  obtain ⟨q, hq⟩ := ces_exists θ K hθ hK hW hσ ha
  exact ⟨q, hq, fun q' hq' => ces_unique θ K hθ hK hW.le hσ ha hq' hq⟩


/-- Witness (Stage 431): `ces_exists_unique` with two issues,
`θ = ![1, 2]`, `K = ![3, 4]`, CES wealth `12`, elasticity `σ = 2`,
weights `![1, 3]`: a unique joint equilibrium exists. -/
theorem stage431_witness_ces_exists_unique :
    ∃! q : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q := by
  exact ces_exists_unique _ _ (fun j : Fin 2 => by fin_cases j <;> norm_num)
    (fun j : Fin 2 => by fin_cases j <;> norm_num) (by norm_num) (by norm_num)
    (fun k : Fin 2 => by fin_cases k <;> norm_num)

/-- NEGATIVE (Stage 431): dropping the named hypothesis `hW` (`0 < W`) in
the same two-issue CES model, with wealth `W = -12`: demand for issue `0`
is negative at every positive price while supply is positive, so no
equilibrium exists. -/
theorem stage431_negative_drop_wealth_pos :
    ¬ ∃ q : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (-12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q := by
  rintro ⟨q, hq⟩
  have hc := hq.clears 0
  have hneg : cesDemand (-12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ) q 0 < 0 := by
    unfold cesDemand
    apply div_neg_of_neg_of_pos _ (cesDen_pos
      (fun k : Fin 2 => by fin_cases k <;> norm_num) hq.price_pos)
    have hpow : 0 < q 0 ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos (hq.price_pos 0) _
    norm_num only [Matrix.cons_val_zero, Matrix.head_cons]
    nlinarith
  have hsupply : 0 < supplyAt (![(1 : ℝ), 2] 0) (![(3 : ℝ), 4] 0) (q 0) := by
    norm_num only [Matrix.cons_val_zero, Matrix.head_cons]
    exact lt_min (by nlinarith [hq.price_pos 0]) (by norm_num)
  linarith

end CESExistence

#print axioms CESExistence.ces_exists
#print axioms CESExistence.ces_exists_unique
#print axioms CESExistence.stage431_witness_ces_exists_unique
#print axioms CESExistence.stage431_negative_drop_wealth_pos
