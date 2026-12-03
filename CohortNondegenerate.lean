import PathUniquenessGeneral

/-! Stage 566 (draft): the no-issuance system is nondegenerate (open-problems finding 52 (i)).

At `e = 0` the cohort system of stage 565 is `ρ t ^ p = ∑_j π j T_j(t)/T_j(0)` (`t = 1..N`), where
`T_j(t) = ∑_{t ≤ k ≤ N} B_j^k ρ k`, after merging households of equal patience into classes `j < m` with patience
`B_0 < … < B_{m-1}`. A direction `X` (with `X 0 = 0`, the normalisation) solves the *linearised* system if

  `p ρ t^(p-1) X t = ∑_j π j (D_j(t)/T_j(0) − T_j(t) D_j(0)/T_j(0)^2)`,  `D_j(t) = ∑_{t ≤ k ≤ N} B_j^k X k`,

which is the directional derivative of both sides at `ρ` in the direction `X`.

`nondegenerate`: the only solution is `X = 0`. Proof: differencing in `t` gives the secant recursion of stage 397
with `E t = p ρ t^(p-1) X t`, `r t = ρ t`, and forcing `u t = ∑_j −(π_j/T_j(0)^2 · D_j(0)) B_j^t`. The fixed-point
equation gives weights `W t ≤ ρ t^(p-1) < p ρ t^(p-1)`, so the signs of `X` propagate strictly (`RecS`). Stage 397's
`core_general` then gives `X = 0`.

Status: PROVED (linear-algebraic form). That this formula is the Fréchet derivative of the system, and the lower
bound `c ‖X‖ ≤ ‖Φ' X‖` that stage 564 needs, are stage 570 (`FrechetLink`). Gap B for all issuance levels stays
OPEN. -/
noncomputable section
open Finset

namespace CohortNondegenerate

/-- Tail sums. -/
def T (N : ℕ) (b : ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ Ico t (N + 1), b ^ k * ρ k

theorem T_succ (N : ℕ) (b : ℝ) (ρ : ℕ → ℝ) {t : ℕ} (ht : t ≤ N) :
    T N b ρ t = b ^ t * ρ t + T N b ρ (t + 1) := by
  unfold T; rw [sum_eq_sum_Ico_succ_bot (by omega : t < N + 1)]

theorem T_end (N : ℕ) (b : ℝ) (ρ : ℕ → ℝ) : T N b ρ (N + 1) = 0 := by simp [T]

theorem T_nonneg {N : ℕ} {b : ℝ} {ρ : ℕ → ℝ} (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) (t : ℕ) :
    0 ≤ T N b ρ t :=
  sum_nonneg fun k hk => mul_nonneg (pow_pos hb k).le
    (hρ k (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)).le

/-- Linearisation at `e = 0` is injective. -/
theorem nondegenerate {N m : ℕ} {B π : ℕ → ℝ} {ρ X : ℕ → ℝ} {p : ℝ} (hp : 1 < p)
    (hB : ∀ j < m, 0 < B j) (hBm : ∀ i j, i < j → j < m → B i < B j) (hπ : ∀ j < m, 0 ≤ π j)
    (hρ : ∀ k ≤ N, 0 < ρ k)
    (hfix : ∀ t, 1 ≤ t → t ≤ N →
      ρ t ^ p = ∑ j ∈ range m, π j * (T N (B j) ρ t / T N (B j) ρ 0))
    (hX0 : X 0 = 0)
    (hlin : ∀ t, 1 ≤ t → t ≤ N →
      p * ρ t ^ (p - 1) * X t = ∑ j ∈ range m, π j *
        (T N (B j) X t / T N (B j) ρ 0 - T N (B j) ρ t * T N (B j) X 0 / T N (B j) ρ 0 ^ 2)) :
    ∀ t, 1 ≤ t → t ≤ N → X t = 0 := by
  classical
  -- level functions
  set G : ℕ → ℝ := fun t => ∑ j ∈ range m, π j * (T N (B j) ρ t / T N (B j) ρ 0) with hG
  set L : ℕ → ℝ := fun t => ∑ j ∈ range m, π j *
    (T N (B j) X t / T N (B j) ρ 0 - T N (B j) ρ t * T N (B j) X 0 / T N (B j) ρ 0 ^ 2) with hL
  set W : ℕ → ℝ := fun t => ∑ j ∈ range m, π j * B j ^ t / T N (B j) ρ 0 with hW
  set Q : ℕ → ℝ := fun j => π j / T N (B j) ρ 0 ^ 2 with hQ
  set u : ℕ → ℝ := fun t =>
    ∑ j ∈ range m, -(Q j * ∑ k ∈ range (N + 1), B j ^ k * X k) * B j ^ t with hu
  set a : ℕ → ℝ := fun t => p * ρ t ^ (p - 1) with ha
  set E : ℕ → ℝ := fun t => if t ≤ N then a t * X t else 0 with hE
  have hDX0 : ∀ j, T N (B j) X 0 = ∑ k ∈ range (N + 1), B j ^ k * X k := fun j => by
    unfold T; rw [range_eq_Ico]
  -- differencing identities
  have hGd : ∀ t ≤ N, G t - G (t + 1) = W t * ρ t := fun t ht => by
    simp only [hG, hW, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [T_succ N (B j) ρ ht]; ring
  have hLd : ∀ t ≤ N, L t - L (t + 1) = W t * X t + ρ t * u t := fun t ht => by
    simp only [hL, hW, hu, hQ, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [T_succ N (B j) ρ ht, T_succ N (B j) X ht, hDX0 j, ← mul_sum]; ring
  have hGend : G (N + 1) = 0 := by simp [hG, T_end]
  have hLend : L (N + 1) = 0 := by simp [hL, T_end]
  have hGnn : ∀ t, 0 ≤ G t := fun t => sum_nonneg fun j hj => mul_nonneg (hπ j (mem_range.1 hj))
    (div_nonneg (T_nonneg (hB j (mem_range.1 hj)) hρ t) (T_nonneg (hB j (mem_range.1 hj)) hρ 0))
  -- weights below the marginal coefficient
  have hWlt : ∀ t, 1 ≤ t → t ≤ N → W t < a t := fun t h1 hN => by
    have hρt := hρ t hN
    have h1' : W t * ρ t ≤ ρ t ^ p := by
      have := hGd t hN; have := hGnn (t + 1); have := hfix t h1 hN; simp only [hG] at *; linarith
    have h2 : W t ≤ ρ t ^ (p - 1) := by
      rw [Real.rpow_sub_one hρt.ne', le_div_iff₀ hρt]; exact h1'
    have h3 : 0 < ρ t ^ (p - 1) := Real.rpow_pos_of_pos hρt _
    simp only [ha]; nlinarith
  have hapos : ∀ t, t ≤ N → 0 < a t := fun t hN =>
    mul_pos (by linarith) (Real.rpow_pos_of_pos (hρ t hN) _)
  -- the recursion E t = E (t+1) + W t X t + ρ t u t
  have hEL : ∀ t, 1 ≤ t → t ≤ N + 1 → E t = L t := fun t h1 hN => by
    rcases Nat.lt_or_ge t (N + 1) with h | h
    · have htN : t ≤ N := by omega
      simp only [hE, ite_eq_left htN]; exact hlin t h1 htN
    · have : t = N + 1 := by omega
      subst this; simp [hE, hLend]
  have hrec : ∀ t, 1 ≤ t → t ≤ N → E (t + 1) + ρ t * u t = (a t - W t) * X t := fun t h1 hN => by
    have e1 := hEL t h1 (by omega)
    have e2 := hEL (t + 1) (by omega) (by omega)
    have e3 := hLd t hN
    have e4 : E t = a t * X t := by simp [hE, hN]
    linarith [show (a t - W t) * X t = a t * X t - W t * X t by ring]
  have hrs : PathUniquenessGeneral.RecS N X E u ρ := by
    refine ⟨⟨fun t _ hN => hρ t hN, by simp [hE], ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t _ hN
      have : E t = a t * X t := by simp [hE, hN]
      rw [this]; exact ⟨fun h => mul_nonneg (hapos t hN).le h,
        fun h => (mul_nonneg_iff_of_pos_left (hapos t hN)).1 h⟩
    · intro t _ hN
      have : E t = a t * X t := by simp [hE, hN]
      rw [this]; exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (hapos t hN).le h,
        fun h => by nlinarith [hapos t hN]⟩
    · intro t h1 hN h
      rw [hrec t h1 hN] at h
      exact (mul_nonneg_iff_of_pos_left (sub_pos.2 (hWlt t h1 hN))).1 h
    · intro t h1 hN h
      rw [hrec t h1 hN] at h
      nlinarith [sub_pos.2 (hWlt t h1 hN)]
    · intro t h1 hN hx
      rw [hrec t h1 hN, hx, mul_zero]
  have hQnn : ∀ j < m, 0 ≤ Q j := fun j hj => div_nonneg (hπ j hj) (sq_nonneg _)
  exact PathUniquenessGeneral.core_general hrs hX0 hB hBm hQnn (fun t => rfl)

end CohortNondegenerate

end

#print axioms CohortNondegenerate.nondegenerate
