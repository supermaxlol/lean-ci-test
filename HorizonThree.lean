import IssuanceDeriv

/-! Stage 584: Gap B at horizon `N = 3`, for every patience profile and every issuance level.

Stage 583 (`IssuanceDeriv.unique_of_kernel`) reduced Gap B on `[0, ē]` to one statement: at every
positive zero `(x, e)` the linear system `v₀ = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) has only `v = 0`.
This file proves that statement at `N = 3`.

(1) `scal_pos`, `scal`: a 3×3 scalar elimination. The rows, written in the unknowns
    `u_t = v_t / x_t`, have coefficients whose signs are fixed (`α₁, H₁, H₂, K, G, C₂₁, C₃₂ > 0`,
    `PY, PV ≥ 0`, `PV ≤ P₁ ≤ K`, `H₁ + P₁ ≤ α₁`), and those signs force `u = 0`.
(2) `core`: the per-class tail sums are abstract data. Each row is rewritten, class by class,
    into that coefficient form (the identities were also checked symbolically), and the signs
    are proved class by class.
(3) `kernel3`: the bridge from `Φ` and `Lin` at `N = 3` to `core`.
(4) `unique_N3`: **Gap B at N = 3** for all `e ∈ [0, ē]`, any `B_j > 0`, `π ≥ 0` with `∑π > 0`.

No patience restriction (contrast stage 581) and no nondegeneracy hypothesis (contrast 580).
Gap B for general `N` stays OPEN.

Status: DRAFT (unpublished). -/

open Finset

namespace HorizonThree

theorem scal_pos {α1 PY PV H1 H2 K G C21 C32 P1 u1 u2 u3 : ℝ}
    (hα : 0 < α1) (hPY : 0 ≤ PY) (hPV : 0 ≤ PV) (hH1 : 0 < H1) (hH2 : 0 < H2) (hK : 0 < K)
    (hG : 0 < G) (hC21 : 0 < C21) (hC32 : 0 < C32)
    (hP1 : PV ≤ P1) (hKP : P1 ≤ K) (hαH : H1 + P1 ≤ α1)
    (E1 : α1 * u1 - PY * (u2 - u1) - PV * u3 = 0)
    (E2 : H1 * u1 + H2 * (u2 - u1) + K * (u2 - u3) = 0)
    (E3 : G * u1 + C21 * (u2 - u1) + C32 * (u3 - u2) = 0) (hu3 : 0 < u3) : False := by
  have hM : 0 ≤ K * α1 - (H1 + K) * PV := by
    nlinarith [mul_nonneg (sub_nonneg.2 hKP) (by linarith : (0:ℝ) ≤ α1 - PV),
      mul_nonneg (sub_nonneg.2 hP1) (by linarith : (0:ℝ) ≤ α1 - PV),
      mul_nonneg hPV (by linarith : (0:ℝ) ≤ α1 - PV - H1)]
  have hel : (u2 - u1) * (α1 * (H2 + K) + (H1 + K) * PY) = u3 * (K * α1 - (H1 + K) * PV) := by
    linear_combination α1 * E2 - (H1 + K) * E1
  have hc : 0 < α1 * (H2 + K) + (H1 + K) * PY :=
    add_pos_of_pos_of_nonneg (mul_pos hα (by linarith)) (mul_nonneg (by linarith) hPY)
  have hδ : 0 ≤ u2 - u1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hu3.le hM, mul_pos (neg_pos.2 h) hc]
  have hu1 : 0 ≤ u1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hPY hδ, mul_nonneg hPV hu3.le, mul_pos hα (neg_pos.2 h)]
  have hu23 : u2 ≤ u3 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hH1.le hu1, mul_nonneg hH2.le hδ, mul_pos hK (sub_pos.2 h)]
  have t1 := mul_nonneg hG.le hu1
  have t2 := mul_nonneg hC21.le hδ
  have t3 := mul_nonneg hC32.le (sub_nonneg.2 hu23)
  have z1 : G * u1 = 0 := by linarith
  have z2 : C21 * (u2 - u1) = 0 := by linarith
  have z3 : C32 * (u3 - u2) = 0 := by linarith
  have a1 := (mul_eq_zero.1 z1).resolve_left hG.ne'
  have a2 := (mul_eq_zero.1 z2).resolve_left hC21.ne'
  have a3 := (mul_eq_zero.1 z3).resolve_left hC32.ne'
  linarith

theorem scal {α1 PY PV H1 H2 K G C21 C32 P1 u1 u2 u3 : ℝ}
    (hα : 0 < α1) (hPY : 0 ≤ PY) (hPV : 0 ≤ PV) (hH1 : 0 < H1) (hH2 : 0 < H2) (hK : 0 < K)
    (hG : 0 < G) (hC21 : 0 < C21) (hC32 : 0 < C32)
    (hP1 : PV ≤ P1) (hKP : P1 ≤ K) (hαH : H1 + P1 ≤ α1)
    (E1 : α1 * u1 - PY * (u2 - u1) - PV * u3 = 0)
    (E2 : H1 * u1 + H2 * (u2 - u1) + K * (u2 - u3) = 0)
    (E3 : G * u1 + C21 * (u2 - u1) + C32 * (u3 - u2) = 0) : u1 = 0 ∧ u2 = 0 ∧ u3 = 0 := by
  have h3 : u3 = 0 := by
    rcases lt_trichotomy u3 0 with h | h | h
    · exact (scal_pos (u1 := -u1) (u2 := -u2) (u3 := -u3) hα hPY hPV hH1 hH2 hK hG hC21 hC32 hP1 hKP hαH
        (by linear_combination -E1) (by linear_combination -E2) (by linear_combination -E3)
        (by linarith)).elim
    · exact h
    · exact (scal_pos hα hPY hPV hH1 hH2 hK hG hC21 hC32 hP1 hKP hαH E1 E2 E3 h).elim
  subst h3
  have hc : 0 < α1 * (H2 + K) + (H1 + K) * PY :=
    add_pos_of_pos_of_nonneg (mul_pos hα (by linarith)) (mul_nonneg (by linarith) hPY)
  have hel : (u2 - u1) * (α1 * (H2 + K) + (H1 + K) * PY) = 0 := by
    linear_combination α1 * E2 - (H1 + K) * E1
  have hδ := (mul_eq_zero.1 hel).resolve_right hc.ne'
  have hu1 : α1 * u1 = 0 := by rw [sub_eq_zero.1 hδ] at E1; linarith
  have := (mul_eq_zero.1 hu1).resolve_left hα.ne'
  refine ⟨this, ?_, rfl⟩
  linarith

theorem wpos {s : Finset ℕ} {π f : ℕ → ℝ} (hπ : ∀ j ∈ s, 0 ≤ π j) (h0 : ∃ j ∈ s, 0 < π j)
    (hf : ∀ j ∈ s, 0 < f j) : 0 < ∑ j ∈ s, π j * f j :=
  sum_pos' (fun j hj => mul_nonneg (hπ j hj) (hf j hj).le)
    (let ⟨j, hj, h⟩ := h0; ⟨j, hj, mul_pos h (hf j hj)⟩)

theorem wnn {s : Finset ℕ} {π f : ℕ → ℝ} (hπ : ∀ j ∈ s, 0 ≤ π j) (hf : ∀ j ∈ s, 0 ≤ f j) :
    0 ≤ ∑ j ∈ s, π j * f j :=
  sum_nonneg fun j hj => mul_nonneg (hπ j hj) (hf j hj)


set_option maxHeartbeats 1000000 in
/-- The horizon-3 kernel argument with the tail sums as abstract per-class data. -/
theorem core {m : ℕ} {π nr Tx0 Tx1 Tx2 Tx3 Tv0 Tv1 Tv2 Tv3 : ℕ → ℝ}
    {p e q1 q2 q3 r1 r2 r3 y1 y2 y3 u1 u2 u3 : ℝ}
    (hp : 1 < p) (he : 0 ≤ e) (hπ : ∀ j ∈ range m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j ∈ range m, 0 ≤ nr j)
    (hT0 : ∀ j ∈ range m, Tx0 j = 1 + Tx1 j)
    (hX : ∀ j ∈ range m, 0 < Tx1 j - Tx2 j) (hY : ∀ j ∈ range m, 0 < Tx2 j - Tx3 j)
    (hV : ∀ j ∈ range m, 0 < Tx3 j)
    (hv0 : ∀ j ∈ range m, Tv0 j = Tv1 j)
    (hv1 : ∀ j ∈ range m, Tv1 j - Tv2 j = (Tx1 j - Tx2 j) * u1)
    (hv2 : ∀ j ∈ range m, Tv2 j - Tv3 j = (Tx2 j - Tx3 j) * u2)
    (hv3 : ∀ j ∈ range m, Tv3 j = Tx3 j * u3)
    (hr1 : r1 * y1 = q1 * u1) (hr2 : r2 * y2 = q2 * u2) (hr3 : r3 * y3 = q3 * u3)
    (hq1 : q1 - ∑ j ∈ range m, π j * (Tx1 j / Tx0 j) = 0)
    (hq2 : q2 - (∑ j ∈ range m, π j * (Tx2 j / Tx0 j)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx2 j / Tx1 j))) = 0)
    (hq3 : q3 - (∑ j ∈ range m, π j * (Tx3 j / Tx0 j)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx3 j / Tx1 j)
        + q2 * ∑ j ∈ range m, nr j * (Tx3 j / Tx2 j))) = 0)
    (R1 : p * r1 * y1 - ∑ j ∈ range m, π j * ((Tv1 j * Tx0 j - Tx1 j * Tv0 j) / Tx0 j ^ 2) = 0)
    (R2 : p * r2 * y2 - (∑ j ∈ range m, π j * ((Tv2 j * Tx0 j - Tx2 j * Tv0 j) / Tx0 j ^ 2)
      + e * (p * r1 * y1 * ∑ j ∈ range m, nr j * (Tx2 j / Tx1 j)
        + q1 * ∑ j ∈ range m, nr j * ((Tv2 j * Tx1 j - Tx2 j * Tv1 j) / Tx1 j ^ 2))) = 0)
    (R3 : p * r3 * y3 - (∑ j ∈ range m, π j * ((Tv3 j * Tx0 j - Tx3 j * Tv0 j) / Tx0 j ^ 2)
      + e * ((p * r1 * y1 * ∑ j ∈ range m, nr j * (Tx3 j / Tx1 j)
          + q1 * ∑ j ∈ range m, nr j * ((Tv3 j * Tx1 j - Tx3 j * Tv1 j) / Tx1 j ^ 2))
        + (p * r2 * y2 * ∑ j ∈ range m, nr j * (Tx3 j / Tx2 j)
          + q2 * ∑ j ∈ range m, nr j * ((Tv3 j * Tx2 j - Tx3 j * Tv2 j) / Tx2 j ^ 2)))) = 0) :
    u1 = 0 ∧ u2 = 0 ∧ u3 = 0 := by
  obtain ⟨j0, hj0, hπ0⟩ : ∃ j ∈ range m, 0 < π j := by
    by_contra h
    push Not at h
    exact absurd hπp (not_lt.2 (sum_nonpos h))
  have h0 : ∃ j ∈ range m, 0 < π j := ⟨j0, hj0, hπ0⟩
  have hp0 : 0 < p - 1 := sub_pos.2 hp
  have hT1 : ∀ j ∈ range m, 0 < Tx1 j := fun j hj => by linarith [hX j hj, hY j hj, hV j hj]
  have hT2 : ∀ j ∈ range m, 0 < Tx2 j := fun j hj => by linarith [hY j hj, hV j hj]
  have hD : ∀ j ∈ range m, 0 < Tx0 j := fun j hj => by rw [hT0 j hj]; linarith [hT1 j hj]
  have hq1' : q1 = ∑ j ∈ range m, π j * (Tx1 j / Tx0 j) := by linarith
  have hq2' : q2 = ∑ j ∈ range m, π j * (Tx2 j / Tx0 j)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx2 j / Tx1 j)) := by linarith
  have hq3' : q3 = ∑ j ∈ range m, π j * (Tx3 j / Tx0 j)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx3 j / Tx1 j)
        + q2 * ∑ j ∈ range m, nr j * (Tx3 j / Tx2 j)) := by linarith
  have hq1n : 0 ≤ q1 := by
    rw [hq1']; exact wnn hπ fun j hj => (div_pos (hT1 j hj) (hD j hj)).le
  have hq2n : 0 ≤ q2 := by
    rw [hq2']
    exact add_nonneg (wnn hπ fun j hj => (div_pos (hT2 j hj) (hD j hj)).le)
      (mul_nonneg he (mul_nonneg hq1n (wnn hn fun j hj => (div_pos (hT2 j hj) (hT1 j hj)).le)))
  -- the expansion of the kernel tails
  have ev : ∀ j ∈ range m, Tv0 j = (Tx1 j - Tx2 j) * u1 + (Tx2 j - Tx3 j) * u2 + Tx3 j * u3 ∧
      Tv1 j = (Tx1 j - Tx2 j) * u1 + (Tx2 j - Tx3 j) * u2 + Tx3 j * u3 ∧
      Tv2 j = (Tx2 j - Tx3 j) * u2 + Tx3 j * u3 ∧ Tv3 j = Tx3 j * u3 := fun j hj => by
    refine ⟨?_, ?_, ?_, hv3 j hj⟩
    · rw [hv0 j hj]; linarith [hv1 j hj, hv2 j hj, hv3 j hj]
    · linarith [hv1 j hj, hv2 j hj, hv3 j hj]
    · linarith [hv2 j hj, hv3 j hj]
  -- scalar coefficients
  obtain ⟨α1, hα1⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j *
      ((p * Tx1 j * Tx0 j - (Tx1 j - Tx3 j)) / Tx0 j ^ 2) := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j * ((Tx2 j - Tx3 j) / Tx0 j ^ 2) := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j * (Tx3 j / Tx0 j ^ 2) := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j * (Tx2 j * (p * Tx0 j - 1) / Tx0 j ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j *
      (Tx2 j * (p * Tx0 j - 1 - (Tx1 j - Tx2 j)) / Tx0 j ^ 2)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx2 j * (p * Tx1 j - (Tx1 j - Tx2 j)) / Tx1 j ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j *
      (Tx3 j * (1 + (Tx1 j - Tx2 j)) / Tx0 j ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ r : ℝ, r = P1
      + e * (q1 * ∑ j ∈ range m, nr j * ((Tx1 j - Tx2 j) * Tx3 j / Tx1 j ^ 2)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j * (Tx3 j * (p * Tx0 j - 1) / Tx0 j ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨C21, hC21⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j *
      (Tx3 j * (p * Tx0 j - 1 - (Tx1 j - Tx2 j)) / Tx0 j ^ 2)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx3 j * (p * Tx1 j - (Tx1 j - Tx2 j)) / Tx1 j ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨C32, hC32⟩ : ∃ r : ℝ, r = ∑ j ∈ range m, π j *
      (Tx3 j * (p * Tx0 j - 1 - (Tx1 j - Tx3 j)) / Tx0 j ^ 2)
      + e * (q1 * ∑ j ∈ range m, nr j * (Tx3 j * (p * Tx1 j - (Tx1 j - Tx3 j)) / Tx1 j ^ 2)
        + q2 * ∑ j ∈ range m, nr j * (Tx3 j * (p * Tx2 j - (Tx2 j - Tx3 j)) / Tx2 j ^ 2)) :=
    ⟨_, rfl⟩
  -- the three rows in coefficient form
  have E1 : α1 * u1 - PY * (u2 - u1) - PV * u3 = 0 := by
    have h : α1 * u1 - PY * (u2 - u1) - PV * u3 = p * q1 * u1
        - ∑ j ∈ range m, π j * ((Tv1 j * Tx0 j - Tx1 j * Tv0 j) / Tx0 j ^ 2) := by
      rw [hα1, hPY, hPV, hq1']
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a0, a1, -, -⟩ := ev j hj
      have hd : (1 + Tx1 j) ≠ 0 := by linarith [hT1 j hj]
      rw [a0, a1, hT0 j hj]
      field_simp
      ring
    rw [h]; linear_combination R1 - p * hr1
  have E2 : H1 * u1 + H2 * (u2 - u1) + K * (u2 - u3) = 0 := by
    have h : H1 * u1 + H2 * (u2 - u1) + K * (u2 - u3) = p * q2 * u2
        - (∑ j ∈ range m, π j * ((Tv2 j * Tx0 j - Tx2 j * Tv0 j) / Tx0 j ^ 2)
          + e * (p * q1 * u1 * ∑ j ∈ range m, nr j * (Tx2 j / Tx1 j)
            + q1 * ∑ j ∈ range m, nr j * ((Tv2 j * Tx1 j - Tx2 j * Tv1 j) / Tx1 j ^ 2))) := by
      rw [hH1, hH2, hK, hP1, hq2']
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a0, a1, a2, -⟩ := ev j hj
      have hd : (1 + Tx1 j) ≠ 0 := by linarith [hT1 j hj]
      have hd1 : Tx1 j ≠ 0 := (hT1 j hj).ne'
      rw [a0, a1, a2, hT0 j hj]
      field_simp
      ring
    rw [h]; linear_combination R2 - p * hr2 + e * p * (∑ j ∈ range m, nr j * (Tx2 j / Tx1 j)) * hr1
  have E3 : G * u1 + C21 * (u2 - u1) + C32 * (u3 - u2) = 0 := by
    have h : G * u1 + C21 * (u2 - u1) + C32 * (u3 - u2) = p * q3 * u3
        - (∑ j ∈ range m, π j * ((Tv3 j * Tx0 j - Tx3 j * Tv0 j) / Tx0 j ^ 2)
          + e * ((p * q1 * u1 * ∑ j ∈ range m, nr j * (Tx3 j / Tx1 j)
              + q1 * ∑ j ∈ range m, nr j * ((Tv3 j * Tx1 j - Tx3 j * Tv1 j) / Tx1 j ^ 2))
            + (p * q2 * u2 * ∑ j ∈ range m, nr j * (Tx3 j / Tx2 j)
              + q2 * ∑ j ∈ range m, nr j * ((Tv3 j * Tx2 j - Tx3 j * Tv2 j) / Tx2 j ^ 2)))) := by
      rw [hG, hC21, hC32, hq3']
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a0, a1, a2, a3⟩ := ev j hj
      have hd : (1 + Tx1 j) ≠ 0 := by linarith [hT1 j hj]
      have hd1 : Tx1 j ≠ 0 := (hT1 j hj).ne'
      have hd2 : Tx2 j ≠ 0 := (hT2 j hj).ne'
      rw [a0, a1, a2, a3, hT0 j hj]
      field_simp
      ring
    rw [h]
    linear_combination R3 - p * hr3 + e * p * (∑ j ∈ range m, nr j * (Tx3 j / Tx1 j)) * hr1
      + e * p * (∑ j ∈ range m, nr j * (Tx3 j / Tx2 j)) * hr2
  -- signs
  have hα : 0 < α1 := by
    rw [hα1]
    refine wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2)
    rw [hT0 j hj]
    linarith [mul_pos hp0 (hT1 j hj), mul_pos (by linarith : (0:ℝ) < p) (mul_pos (hT1 j hj) (hT1 j hj)),
      hV j hj]
  have hPYn : 0 ≤ PY := by
    rw [hPY]; exact wnn hπ fun j hj => div_nonneg (hY j hj).le (sq_nonneg _)
  have hPVn : 0 ≤ PV := by
    rw [hPV]; exact wnn hπ fun j hj => div_nonneg (hV j hj).le (sq_nonneg _)
  have hH1p : 0 < H1 := by
    rw [hH1]
    refine wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2)
    rw [hT0 j hj]
    linarith [mul_pos (hT2 j hj) hp0, mul_pos (by linarith : (0:ℝ) < p) (mul_pos (hT2 j hj) (hT1 j hj))]
  have hH2p : 0 < H2 := by
    rw [hH2]
    refine add_pos_of_pos_of_nonneg (wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2))
      (mul_nonneg he (mul_nonneg hq1n (wnn hn fun j hj => div_nonneg ?_ (sq_nonneg _))))
    · rw [hT0 j hj]
      linarith [mul_pos (hT2 j hj) hp0, mul_pos (hT2 j hj) (mul_pos hp0 (hT1 j hj)),
        mul_pos (hT2 j hj) (hT2 j hj)]
    · linarith [mul_pos (hT2 j hj) (mul_pos hp0 (hT1 j hj)), mul_pos (hT2 j hj) (hT2 j hj)]
  have hP1p : 0 < P1 := by
    rw [hP1]
    exact wpos hπ h0 fun j hj => div_pos (mul_pos (hV j hj) (by linarith [hX j hj])) (pow_pos (hD j hj) 2)
  have hKP : P1 ≤ K := by
    rw [hK]
    exact le_add_of_nonneg_right (mul_nonneg he (mul_nonneg hq1n (wnn hn fun j hj =>
      div_nonneg (mul_nonneg (hX j hj).le (hV j hj).le) (sq_nonneg _))))
  have hKp : 0 < K := lt_of_lt_of_le hP1p hKP
  have hGp : 0 < G := by
    rw [hG]
    refine wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2)
    rw [hT0 j hj]
    linarith [mul_pos (hV j hj) hp0, mul_pos (by linarith : (0:ℝ) < p) (mul_pos (hV j hj) (hT1 j hj))]
  have hC21p : 0 < C21 := by
    rw [hC21]
    refine add_pos_of_pos_of_nonneg (wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2))
      (mul_nonneg he (mul_nonneg hq1n (wnn hn fun j hj => div_nonneg ?_ (sq_nonneg _))))
    · rw [hT0 j hj]
      linarith [mul_pos (hV j hj) hp0, mul_pos (hV j hj) (mul_pos hp0 (hT1 j hj)),
        mul_pos (hV j hj) (hT2 j hj)]
    · linarith [mul_pos (hV j hj) (mul_pos hp0 (hT1 j hj)), mul_pos (hV j hj) (hT2 j hj)]
  have hC32p : 0 < C32 := by
    rw [hC32]
    refine add_pos_of_pos_of_nonneg (wpos hπ h0 fun j hj => div_pos ?_ (pow_pos (hD j hj) 2))
      (mul_nonneg he (add_nonneg (mul_nonneg hq1n (wnn hn fun j hj => div_nonneg ?_ (sq_nonneg _)))
        (mul_nonneg hq2n (wnn hn fun j hj => div_nonneg ?_ (sq_nonneg _)))))
    · rw [hT0 j hj]
      linarith [mul_pos (hV j hj) hp0, mul_pos (hV j hj) (mul_pos hp0 (hT1 j hj)),
        mul_pos (hV j hj) (hV j hj)]
    · linarith [mul_pos (hV j hj) (mul_pos hp0 (hT1 j hj)), mul_pos (hV j hj) (hV j hj)]
    · linarith [mul_pos (hV j hj) (mul_pos hp0 (hT2 j hj)), mul_pos (hV j hj) (hV j hj)]
  have hPV1 : PV ≤ P1 := by
    rw [hPV, hP1]
    refine Finset.sum_le_sum fun j hj => ?_
    have k : π j * (Tx3 j * (1 + (Tx1 j - Tx2 j)) / Tx0 j ^ 2) - π j * (Tx3 j / Tx0 j ^ 2)
        = π j * (Tx3 j * (Tx1 j - Tx2 j) / Tx0 j ^ 2) := by ring
    have := mul_nonneg (hπ j hj) (div_nonneg (mul_nonneg (hV j hj).le (hX j hj).le) (sq_nonneg (Tx0 j)))
    linarith
  have hαH : H1 + P1 ≤ α1 := by
    rw [hH1, hP1, hα1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have k : π j * ((p * Tx1 j * Tx0 j - (Tx1 j - Tx3 j)) / Tx0 j ^ 2)
        - (π j * (Tx2 j * (p * Tx0 j - 1) / Tx0 j ^ 2) + π j * (Tx3 j * (1 + (Tx1 j - Tx2 j)) / Tx0 j ^ 2))
        = π j * ((Tx1 j - Tx2 j) * (p * Tx0 j - 1 - Tx3 j) / Tx0 j ^ 2) := by ring
    have hk : 0 ≤ p * Tx0 j - 1 - Tx3 j := by
      linarith [mul_pos hp0 (hD j hj), hT0 j hj, hX j hj, hY j hj]
    have := mul_nonneg (hπ j hj) (div_nonneg (mul_nonneg (hX j hj).le hk) (sq_nonneg (Tx0 j)))
    linarith
  exact scal hα hPYn hPVn hH1p hH2p hKp hGp hC21p hC32p hPV1 hKP hαH E1 E2 E3

end HorizonThree


noncomputable section
open Finset CohortNondegenerate FrechetLink IssuanceDeriv

namespace HorizonThree

theorem T3 (b : ℝ) (ρ : ℕ → ℝ) : T 3 b ρ 0 = ρ 0 + b * ρ 1 + b ^ 2 * ρ 2 + b ^ 3 * ρ 3 ∧
    T 3 b ρ 1 = b * ρ 1 + b ^ 2 * ρ 2 + b ^ 3 * ρ 3 ∧ T 3 b ρ 2 = b ^ 2 * ρ 2 + b ^ 3 * ρ 3 ∧
    T 3 b ρ 3 = b ^ 3 * ρ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [T, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem Φ_ne {m : ℕ} {B π w : ℕ → ℝ} {p e : ℝ} (x : Fin 4 → ℝ) {i : Fin 4} (hi : (i : ℕ) ≠ 0) :
    Φ 3 m B π w p (x, e) i = ext x i ^ p - (∑ j ∈ range m, π j * (T 3 (B j) (ext x) i / T 3 (B j) (ext x) 0)
      + e * ∑ l ∈ Ico 1 (i : ℕ), ext x l ^ p *
          ∑ j ∈ range m, w j * (T 3 (B j) (ext x) i / T 3 (B j) (ext x) l)) := by
  simp only [Φ, hi, ite_false]

/-- **The horizon-3 kernel lemma.** -/
theorem kernel3 {m : ℕ} {B π : ℕ → ℝ} {n : ℕ → ℕ} {p e : ℝ} (hp : 1 < p) (he : 0 ≤ e)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 < x i) (hz : Φ 3 m B π (fun j => (n j : ℝ)) p (x, e) = 0)
    (v : Fin 4 → ℝ) (hv : v 0 = 0)
    (hl : ∀ t, 1 ≤ t → t ≤ 3 → Lin 3 m B π (fun j => (n j : ℝ)) p e (ext x) (ext v) t = 0) :
    v = 0 := by
  have h12 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have h13 : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  have hx0 : x 0 = 1 := by
    have h := congrFun hz 0
    simp [Φ] at h
    linarith
  have e0 : ext x 0 = 1 := by rw [ext_lt x (by norm_num)]; exact hx0
  have ea : ∀ k (hk : k < 4), 0 < ext x k := fun k hk => by rw [ext_lt x hk]; exact hx _
  have v0 : ext v 0 = 0 := by rw [ext_lt v (by norm_num)]; exact hv
  have p1 := ea 1 (by norm_num)
  have p2 := ea 2 (by norm_num)
  have p3 := ea 3 (by norm_num)
  have hBr : ∀ j ∈ range m, 0 < B j := fun j hj => hB j (mem_range.1 hj)
  have q1e := congrFun hz ⟨1, by norm_num⟩
  rw [Φ_ne x (by simp)] at q1e
  simp only [Pi.zero_apply, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at q1e
  have q2e := congrFun hz ⟨2, by norm_num⟩
  rw [Φ_ne x (by simp)] at q2e
  simp only [Pi.zero_apply, h12, Finset.sum_singleton] at q2e
  have q3e := congrFun hz ⟨3, by norm_num⟩
  rw [Φ_ne x (by simp)] at q3e
  simp only [Pi.zero_apply, h13, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at q3e
  have R1 := hl 1 le_rfl (by norm_num)
  simp only [Lin, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at R1
  have R2 := hl 2 (by norm_num) (by norm_num)
  simp only [Lin, h12, Finset.sum_singleton] at R2
  have R3 := hl 3 (by norm_num) le_rfl
  simp only [Lin, h13, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at R3
  obtain ⟨u1, u2, u3⟩ := core (m := m) (π := π) (nr := fun j => (n j : ℝ))
    (Tx0 := fun j => T 3 (B j) (ext x) 0) (Tx1 := fun j => T 3 (B j) (ext x) 1)
    (Tx2 := fun j => T 3 (B j) (ext x) 2) (Tx3 := fun j => T 3 (B j) (ext x) 3)
    (Tv0 := fun j => T 3 (B j) (ext v) 0) (Tv1 := fun j => T 3 (B j) (ext v) 1)
    (Tv2 := fun j => T 3 (B j) (ext v) 2) (Tv3 := fun j => T 3 (B j) (ext v) 3)
    (q1 := ext x 1 ^ p) (q2 := ext x 2 ^ p) (q3 := ext x 3 ^ p)
    (r1 := ext x 1 ^ (p - 1)) (r2 := ext x 2 ^ (p - 1)) (r3 := ext x 3 ^ (p - 1))
    (y1 := ext v 1) (y2 := ext v 2) (y3 := ext v 3)
    (u1 := ext v 1 / ext x 1) (u2 := ext v 2 / ext x 2) (u3 := ext v 3 / ext x 3)
    hp he (fun j hj => hπ j (mem_range.1 hj)) hπp (fun j _ => Nat.cast_nonneg _)
    (fun j _ => by rw [(T3 _ _).1, (T3 _ _).2.1, e0]; ring)
    (fun j hj => by
      rw [(T3 _ _).2.1, (T3 _ _).2.2.1]; linarith [mul_pos (hBr j hj) p1])
    (fun j hj => by
      rw [(T3 _ _).2.2.1, (T3 _ _).2.2.2]; linarith [mul_pos (pow_pos (hBr j hj) 2) p2])
    (fun j hj => by rw [(T3 _ _).2.2.2]; exact mul_pos (pow_pos (hBr j hj) 3) p3)
    (fun j _ => by rw [(T3 _ _).1, (T3 _ _).2.1, v0]; ring)
    (fun j _ => by
      rw [(T3 _ _).2.1, (T3 _ _).2.2.1, (T3 _ _).2.1, (T3 _ _).2.2.1]
      field_simp; ring)
    (fun j _ => by
      rw [(T3 _ _).2.2.1, (T3 _ _).2.2.2, (T3 _ _).2.2.1, (T3 _ _).2.2.2]
      field_simp; ring)
    (fun j _ => by rw [(T3 _ _).2.2.2, (T3 _ _).2.2.2]; field_simp)
    (by rw [Real.rpow_sub_one p1.ne']; ring) (by rw [Real.rpow_sub_one p2.ne']; ring)
    (by rw [Real.rpow_sub_one p3.ne']; ring)
    q1e q2e q3e R1 R2 R3
  have w1 := (div_eq_zero_iff.1 u1).resolve_right p1.ne'
  have w2 := (div_eq_zero_iff.1 u2).resolve_right p2.ne'
  have w3 := (div_eq_zero_iff.1 u3).resolve_right p3.ne'
  rw [ext_lt v (by norm_num : 1 < 4)] at w1
  rw [ext_lt v (by norm_num : 2 < 4)] at w2
  rw [ext_lt v (by norm_num : 3 < 4)] at w3
  funext i
  fin_cases i
  · exact hv
  · exact w1
  · exact w2
  · exact w3

/-- **Gap B at horizon 3, any patience.** For every issuance level `e ∈ [0, ē]` the positive
zero of the class map is unique. -/
theorem unique_N3 {m : ℕ} {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē) :
    ∀ e, 0 ≤ e → e ≤ ē → ∀ x y : Fin 4 → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ 3 m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ 3 m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y :=
  unique_of_kernel (N := 3) hp (by norm_num) hB hπ hπp hn hē
    fun _ _ hx he0 _ hz v hv hl => kernel3 hp he0 hB hπ hπp hx hz v hv hl

end HorizonThree
end

#print axioms HorizonThree.unique_N3
