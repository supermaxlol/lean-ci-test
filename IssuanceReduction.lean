import PathUniquenessNoIssuance

/-! Stage 568 (draft): the stage-364 equilibrium with issuance in cohort form (open-problems finding 41, link (a)).

Stage 389 (`eq_to_fix`) reduces the stage-364 equilibrium to a fixed-point system when there is no issuance (`g = 0`).
Here the same reduction is done for **any** `g` (with `1 + g ≠ 0`). Write `ρ = rho (rr γ Q)` for the return path,
`P t = ∏_{j<t} B_j` for the product of aggregate savings, `T_h(t) = ∑_{t ≤ k ≤ N} b_h^k ρ_k` for the tails, and

  `v h t = x t h · P t / T_h(t)`,  `a = amp g σ / (1 + g)`,  `e = g σ c / (1 + g)`.

`eq_to_forward`: every equilibrium with positive returns and patience `b_h > 0` satisfies, for `t < N`,
  (i)   `v h 0 = x0 h / T_h(0)`,
  (ii)  `P (t+1) = ∑_h v h t · T_h(t+1)`,
  (iii) `v h (t+1) = a · v h t + e · P (t+1) / T_h(t+1)`,
  (iv)  `ρ t = P t ^ ((γ−1)/γ)` for `t ≤ N`.
This is the forward cohort form of finding 41 (`z = v`, `ρ^p = P`). Before this it was only checked numerically.

`T_step` (the key identity): the savings rate is the ratio of tails, `T_h(t+1) = s_t(h) · T_h(t)`.

Status: PROVED. The remaining algebra (forward form → finding 45 normal form, which is stage 565's `IsFix`) is stage
569. -/
noncomputable section
open Finset PathUniquenessNoIssuance

namespace IssuanceReduction

variable {H : Type*} [Fintype H]

/-- Tails of household `h`. -/
def Tm (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (h : H) (t : ℕ) : ℝ :=
  Tc N (fun k => b h ^ k) (rho (rr γ Q)) t

/-- Product of aggregate savings. -/
def P (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (x : ℕ → H → ℝ) (t : ℕ) : ℝ :=
  ∏ j ∈ range t, Bp γ b N Q x j

/-- Cohort weights. -/
def v (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (x : ℕ → H → ℝ) (h : H) (t : ℕ) : ℝ :=
  x t h * P γ b N Q x t / Tm γ b N Q h t

omit [Fintype H] in
theorem rho_pos {γ : ℝ} {N : ℕ} {Q : ℕ → ℝ} (hQ : ∀ t < N, 0 < Q t) {k : ℕ} (hk : k ≤ N) :
    0 < rho (rr γ Q) k :=
  prod_pos fun j hj => Real.rpow_pos_of_pos (hQ j (by have := mem_range.1 hj; omega)) _

omit [Fintype H] in
theorem Tm_pos {γ : ℝ} {b : H → ℝ} {N : ℕ} {Q : ℕ → ℝ} (hb : ∀ h, 0 < b h)
    (hQ : ∀ t < N, 0 < Q t) (h : H) {t : ℕ} (ht : t ≤ N) : 0 < Tm γ b N Q h t := by
  unfold Tm Tc
  exact lt_of_lt_of_le (mul_pos (pow_pos (hb h) t) (rho_pos hQ ht))
    (single_le_sum (f := fun k => b h ^ k * rho (rr γ Q) k)
      (fun k hk => mul_nonneg (pow_pos (hb h) k).le
        (rho_pos hQ (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)).le)
      (mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le ht⟩))

omit [Fintype H] in
/-- The savings rate is the ratio of tails. -/
theorem T_step {γ : ℝ} {b : H → ℝ} {N : ℕ} {Q : ℕ → ℝ} (hb : ∀ h, 0 < b h)
    (hQ : ∀ t < N, 0 < Q t) (h : H) {t : ℕ} (ht : t < N) :
    Tm γ b N Q h (t + 1) = savN γ b N Q t h * Tm γ b N Q h t := by
  have hr : ∀ j < N, 0 ≤ rr γ Q j := fun j hj => (Real.rpow_pos_of_pos (hQ j hj) _).le
  have hA := (ann_pos (hb h).le (rr γ Q) (t := t) hr).ne'
  have hs := sav_mul γ b N Q h ht hA
  unfold Tm
  rw [← tail (b h) (rr γ Q) N (N - (t + 1)) (t + 1) (by omega),
    ← tail (b h) (rr γ Q) N (N - t) t (by omega)]
  simp only [rho, prod_range_succ, pow_succ]
  linear_combination (-(b h ^ t * ∏ j ∈ range t, rr γ Q j)) * hs

/-- The exact reduction. -/
theorem eq_to_forward (g σ c γ : ℝ) (b x0 : H → ℝ) (hb : ∀ h, 0 < b h) (hg : 1 + g ≠ 0)
    (_hγ0 : 0 < γ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ) (he : IsEqN g σ c γ b x0 N x Q)
    (hQ : ∀ t < N, 0 < Q t) :
    (∀ h, v γ b N Q x h 0 = x0 h / Tm γ b N Q h 0) ∧
    (∀ t < N, P γ b N Q x (t + 1) = ∑ h, v γ b N Q x h t * Tm γ b N Q h (t + 1)) ∧
    (∀ t < N, ∀ h, v γ b N Q x h (t + 1) = amp g σ / (1 + g) * v γ b N Q x h t
        + g * σ * c / (1 + g) * P γ b N Q x (t + 1) / Tm γ b N Q h (t + 1)) ∧
    (∀ t ≤ N, rho (rr γ Q) t = P γ b N Q x t ^ ((γ - 1) / γ)) := by
  have hBpos : ∀ t < N, 0 < Bp γ b N Q x t := by
    intro t ht
    have := (he.2 t ht).2
    have h1 : 0 < 1 / Bp γ b N Q x t := by rw [Bp, ← this]; exact hQ t ht
    exact one_div_pos.mp h1
  have hTpos := fun h {t : ℕ} (ht : t ≤ N) => Tm_pos (γ := γ) hb hQ h ht
  -- savings rate as a ratio
  have hs : ∀ t < N, ∀ h, savN γ b N Q t h = Tm γ b N Q h (t + 1) / Tm γ b N Q h t :=
    fun t ht h => by
      rw [T_step hb hQ h ht, mul_div_assoc, div_self (hTpos h ht.le).ne', mul_one]
  have hP1 : ∀ t, P γ b N Q x (t + 1) = P γ b N Q x t * Bp γ b N Q x t := fun t => by
    simp [P, prod_range_succ]
  refine ⟨fun h => by simp [v, P, he.1], ?_, ?_, ?_⟩
  · intro t ht
    rw [hP1, show Bp γ b N Q x t = ∑ h, savN γ b N Q t h * x t h from rfl, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [hs t ht h, v]
    field_simp [(hTpos h ht.le).ne']
  · intro t ht h
    have hx : x (t + 1) h = (amp g σ * (savN γ b N Q t h * x t h / Bp γ b N Q x t)
        + g * σ * c) / (1 + g) := by
      rw [(he.2 t ht).1]; rfl
    have hB := (hBpos t ht).ne'
    have hT0 := (hTpos h ht.le).ne'
    have hT1 := (hTpos h (show t + 1 ≤ N by omega)).ne'
    simp only [v]
    rw [hx, hP1, hs t ht h]
    field_simp
  · intro t ht
    unfold rho P
    rw [← Real.finsetProd_rpow _ _ (fun j hj => (hBpos j (by
      have := mem_range.1 hj; omega)).le)]
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < N := by have := mem_range.1 hj; omega
    rw [rr, (he.2 j hj').2, one_div]
    change (Bp γ b N Q x j)⁻¹ ^ ex γ = _
    rw [Real.inv_rpow (hBpos j hj').le, ← Real.rpow_neg (hBpos j hj').le]
    congr 1
    unfold ex
    ring

end IssuanceReduction

end

#print axioms IssuanceReduction.T_step
#print axioms IssuanceReduction.eq_to_forward
