import PathUniquenessNoIssuance

/-!
# Stage 393: path uniqueness, heterogeneous patience, every `γ > 1` with bounded spread

Stage 389 proved uniqueness of the no-issuance (`g = 0`) equilibrium path for heterogeneous
patience only when `1 < γ < 2`, and for every `γ > 1` only with common patience. This file
proves a condition that contains both and reaches into `γ ≥ 2` with heterogeneous patience.

## Main result

`unique_noissuance_spread`: if every patience lies in `[bL, bU]` with `0 < bL`, and with
`ε = (bL / bU) ^ N`

  `(γ - 1) · (1 - ε) < 1 + ε`        (equivalently `(γ - 1) · tanh(Δ / 2) < 1`, `Δ = N log(bU / bL)`),

then any two equilibria with positive returns coincide at every date. For `γ < 2` the condition
always holds; for `bL = bU` (common patience) `ε = 1` and it holds for every `γ`.

## Method (all elementary)

* `two_weight`: if two weight vectors are `ε`-comparable after normalisation (`p ≥ ε p'` and
  `p' ≥ ε p`) and `m ≤ φ ≤ M`, the weighted means satisfy `a (m + ε M) ≤ b (M + ε m)`.
* `klog`: `log ((X + ε) / (1 + ε X)) ≤ ((1 - ε)/(1 + ε)) log X` for `X ≥ 1`, `0 ≤ ε ≤ 1`
  (a derivative check: the gap derivative is `(1 - ε) ε (e^x - 1)^2 / (...) ≥ 0`).
* `unique_fixB`: with `M, m` the extreme ratios `ρ'/ρ` over dates and `a_h = T'_h(0)/T_h(0)`
  the household normalisers, the fixed-point equation gives
  `(1 - κ) log M ≤ -κ log (min a)` and `-κ log (max a) ≤ (1 - κ) log m`, and `two_weight` +
  `klog` give `log (max a) - log (min a) ≤ θ (log M - log m)`, `θ = (1 - ε)/(1 + ε)`.
  So `(1 - κ(1 + θ)) (log M - log m) ≤ 0`, which forces `M = m = 1` when `κ (1 + θ) < 1`.

## Limits (stated honestly)

* `g = 0` only. Issuance with heterogeneous patience remains open.
* The contraction factor here is `tanh(Δ/2)`; the sharp Birkhoff–Hopf factor `tanh(Δ/4)`
  is formalised in stage 394 (`PathUniquenessSharp.lean`) and gives a larger region. Neither closes all of `γ ≥ 2`: numerically the underlying map is not a
  contraction for large `γ` (finding 25), so the remaining region needs a different (degree)
  argument.
* At least one household (`Nonempty H`), positive returns assumed of both equilibria, and
  `0 < bL` (patience bounded away from zero). Uniqueness only; existence is stage 364.
-/

noncomputable section

open Finset PathUniquenessNoIssuance

namespace PathUniquenessSpread

variable {H : Type*} [Fintype H]

/-! ## Elementary inequalities -/

theorem frac_le {x x' T0 T0' M a : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (ha : 0 < a) (hT0 : 0 < T0)
    (hx' : x' ≤ M * x) (hT : a * T0 ≤ T0') : x' / T0' ≤ M / a * (x / T0) := by
  have hT0' : 0 < T0' := lt_of_lt_of_le (mul_pos ha hT0) hT
  calc x' / T0' ≤ M * x / T0' := div_le_div_of_nonneg_right hx' hT0'.le
    _ ≤ M * x / (a * T0) := div_le_div_of_nonneg_left (mul_nonneg hM hx) (mul_pos ha hT0) hT
    _ = M / a * (x / T0) := (div_mul_div_comm M a x T0).symm

theorem le_frac {x x' T0 T0' m A : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (_hA : 0 < A) (_hT0 : 0 < T0)
    (hT0' : 0 < T0') (hx' : m * x ≤ x') (hT : T0' ≤ A * T0) : m / A * (x / T0) ≤ x' / T0' := by
  calc m / A * (x / T0) = m * x / (A * T0) := div_mul_div_comm m A x T0
    _ ≤ m * x / T0' := div_le_div_of_nonneg_left (mul_nonneg hm hx) hT0' hT
    _ ≤ x' / T0' := div_le_div_of_nonneg_right hx' hT0'.le

/-- **Two-weight inequality.** `ε`-comparable weights move weighted means by a bounded factor. -/
theorem two_weight (s : Finset ℕ) (u v y y' : ℕ → ℝ) (ε M m U V A Bv : ℝ)
    (hU : U = ∑ k ∈ s, u k * y k) (hV : V = ∑ k ∈ s, v k * y k)
    (hA : A = ∑ k ∈ s, u k * y' k) (hB : Bv = ∑ k ∈ s, v k * y' k)
    (hy : ∀ k ∈ s, 0 ≤ y k) (hM : ∀ k ∈ s, y' k ≤ M * y k) (hm : ∀ k ∈ s, m * y k ≤ y' k)
    (hM0 : 0 ≤ M) (hm0 : 0 ≤ m)
    (huv : ∀ k ∈ s, ∀ j ∈ s, ε * v k * u j ≤ u k * v j)
    (hvu : ∀ k ∈ s, ∀ j ∈ s, ε * u k * v j ≤ v k * u j) :
    A * V * (m + ε * M) ≤ Bv * U * (M + ε * m) := by
  have w1 : ∀ k ∈ s, 0 ≤ u k * V - ε * v k * U := by
    intro k hk
    rw [hV, hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j hj
    have := mul_le_mul_of_nonneg_right (huv k hk j hj) (hy j hj)
    linarith
  have w2 : ∀ k ∈ s, 0 ≤ v k * U - ε * u k * V := by
    intro k hk
    rw [hV, hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j hj
    have := mul_le_mul_of_nonneg_right (hvu k hk j hj) (hy j hj)
    linarith
  have s1 : ∑ k ∈ s, (u k * V - ε * v k * U) * y' k ≤
      ∑ k ∈ s, (u k * V - ε * v k * U) * (M * y k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hM k hk) (w1 k hk)
  have s2 : ∑ k ∈ s, (v k * U - ε * u k * V) * (m * y k) ≤
      ∑ k ∈ s, (v k * U - ε * u k * V) * y' k :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (w2 k hk)
  have e1 : ∑ k ∈ s, (u k * V - ε * v k * U) * y' k = V * A - ε * U * Bv := by
    rw [hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ s, (v k * U - ε * u k * V) * y' k = U * Bv - ε * V * A := by
    rw [hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ k ∈ s, (u k * V - ε * v k * U) * (M * y k) =
      M * (V * ∑ k ∈ s, u k * y k - ε * U * ∑ k ∈ s, v k * y k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e4 : ∑ k ∈ s, (v k * U - ε * u k * V) * (m * y k) =
      m * (U * ∑ k ∈ s, v k * y k - ε * V * ∑ k ∈ s, u k * y k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← hU, ← hV] at e3 e4
  rw [e1, e3] at s1
  rw [e2, e4] at s2
  nlinarith [mul_le_mul_of_nonneg_left s1 hm0, mul_le_mul_of_nonneg_left s2 hM0]

/-- **Log bound.** `log ((X + ε)/(1 + ε X)) ≤ ((1 - ε)/(1 + ε)) · log X` for `X ≥ 1`. -/
theorem klog (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (X : ℝ) (hX : 1 ≤ X) :
    Real.log ((X + ε) / (1 + ε * X)) ≤ (1 - ε) / (1 + ε) * Real.log X := by
  let f : ℝ → ℝ := fun x =>
    (1 - ε) / (1 + ε) * x - Real.log (Real.exp x + ε) + Real.log (1 + ε * Real.exp x)
  have hd : ∀ x, HasDerivAt f ((1 - ε) / (1 + ε) * 1 - Real.exp x / (Real.exp x + ε) +
      ε * Real.exp x / (1 + ε * Real.exp x)) x := by
    intro x
    have ex := Real.exp_pos x
    have e1 : HasDerivAt (fun x => Real.exp x + ε) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).add_const ε
    have e2 : HasDerivAt (fun x => 1 + ε * Real.exp x) (ε * Real.exp x) x :=
      ((Real.hasDerivAt_exp x).const_mul ε).const_add 1
    have p1 : Real.exp x + ε ≠ 0 := (show (0 : ℝ) < Real.exp x + ε by linarith).ne'
    have p2 : 1 + ε * Real.exp x ≠ 0 :=
      (show (0 : ℝ) < 1 + ε * Real.exp x by nlinarith [mul_nonneg hε0 ex.le]).ne'
    exact (((hasDerivAt_id' x).const_mul ((1 - ε) / (1 + ε))).sub (e1.log p1)).add (e2.log p2)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    have e := Real.exp_pos x
    have q1 : 0 < Real.exp x + ε := by linarith
    have q2 : 0 < 1 + ε * Real.exp x := by nlinarith [mul_nonneg hε0 e.le]
    have q3 : 0 < 1 + ε := by linarith
    have key : Real.exp x / (Real.exp x + ε) - ε * Real.exp x / (1 + ε * Real.exp x) ≤
        (1 - ε) / (1 + ε) := by
      rw [div_sub_div _ _ q1.ne' q2.ne', div_le_div_iff₀ (mul_pos q1 q2) q3]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1) hε0) (sq_nonneg (Real.exp x - 1))]
    linarith
  have hX0 : 0 < X := by linarith
  have h0 : f 0 ≤ f (Real.log X) := hmono (Real.log_nonneg hX)
  simp only [f, Real.exp_zero, Real.exp_log hX0, mul_zero, mul_one] at h0
  rw [Real.log_div (show (0 : ℝ) < X + ε by linarith).ne'
    (show (0 : ℝ) < 1 + ε * X by nlinarith [mul_nonneg hε0 hX0.le]).ne']
  linarith

/-! ## The abstract fixed-point system with heterogeneous weights -/

section abstract

variable {N : ℕ} {π : H → ℝ} {c : H → ℕ → ℝ}

/-- **Uniqueness under bounded spread of the weights.** -/
theorem unique_fixB [Nonempty H] (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k)
    (hc0 : ∀ h, 0 < c h 0) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ∀ h h' k j, k ≤ N → j ≤ N → ε * c h' k * c h j ≤ c h k * c h' j)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ * (1 + (1 - ε) / (1 + ε)) < 1) (ρ ρ' : ℕ → ℝ)
    (hf : IsFix N π c κ ρ) (hf' : IsFix N π c κ ρ') :
    ∀ k ≤ N, ρ' k = ρ k := by
  obtain ⟨h0, hρ, he⟩ := hf
  obtain ⟨h0', hρ', he'⟩ := hf'
  obtain ⟨kM, hkM, km, hkm, hmax, hmin⟩ := extremes (N := N) ρ ρ'
  obtain ⟨M, hMd⟩ : ∃ M, M = ρ' kM / ρ kM := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = ρ' km / ρ km := ⟨_, rfl⟩
  rw [← hMd] at hmax
  rw [← hmd] at hmin
  have hM : ∀ k ≤ N, ρ' k ≤ M * ρ k := fun k hk => (div_le_iff₀ (hρ k hk)).mp (hmax k hk)
  have hm : ∀ k ≤ N, m * ρ k ≤ ρ' k := fun k hk => (le_div_iff₀ (hρ k hk)).mp (hmin k hk)
  have hφ0 : ρ' 0 / ρ 0 = 1 := by rw [h0, h0']; norm_num
  have hM1 : 1 ≤ M := hφ0 ▸ hmax 0 (Nat.zero_le _)
  have hm1 : m ≤ 1 := hφ0 ▸ hmin 0 (Nat.zero_le _)
  have hm0 : 0 < m := hmd ▸ div_pos (hρ' km hkm) (hρ km hkm)
  have hM0 : 0 < M := by linarith
  have hMk : ρ' kM = M * ρ kM := by rw [hMd, div_mul_cancel₀ _ (hρ kM hkM).ne']
  have hmk : ρ' km = m * ρ km := by rw [hmd, div_mul_cancel₀ _ (hρ km hkm).ne']
  -- household normalisers
  have hT : ∀ h, 0 < Tc N (c h) ρ 0 := fun h => Tc_pos (hc h) (hc0 h) ρ hρ
  have hT' : ∀ h, 0 < Tc N (c h) ρ' 0 := fun h => Tc_pos (hc h) (hc0 h) ρ' hρ'
  obtain ⟨a, ha⟩ : ∃ a : H → ℝ, ∀ h, a h = Tc N (c h) ρ' 0 / Tc N (c h) ρ 0 :=
    ⟨_, fun _ => rfl⟩
  have hapos : ∀ h, 0 < a h := fun h => by rw [ha]; exact div_pos (hT' h) (hT h)
  have haT : ∀ h, Tc N (c h) ρ' 0 = a h * Tc N (c h) ρ 0 := fun h => by
    rw [ha, div_mul_cancel₀ _ (hT h).ne']
  obtain ⟨h1, -, hh1⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  obtain ⟨h2, -, hh2⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  have hA1 : ∀ h, a h ≤ a h1 := fun h => hh1 h (Finset.mem_univ h)
  have hA2 : ∀ h, a h2 ≤ a h := fun h => hh2 h (Finset.mem_univ h)
  have haM : ∀ h, a h ≤ M := fun h => by
    have := Tc_le (hc h) ρ ρ' M hM 0 (N := N)
    rw [haT h] at this
    exact le_of_mul_le_mul_right this (hT h)
  have ham : ∀ h, m ≤ a h := fun h => by
    have := le_Tc (hc h) ρ ρ' m hm 0 (N := N)
    rw [haT h] at this
    exact le_of_mul_le_mul_right this (hT h)
  -- bounds on the moved shares
  have hGu : ∀ t, G N π c ρ' t ≤ M / a h2 * G N π c ρ t := by
    intro t
    unfold G
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have := frac_le (T0' := Tc N (c h) ρ' 0) (Tc_nonneg (hc h) ρ hρ t) hM0.le (hapos h2) (hT h)
      (Tc_le (hc h) ρ ρ' M hM t)
      (by rw [haT h]; exact mul_le_mul_of_nonneg_right (hA2 h) (hT h).le)
    calc π h * (Tc N (c h) ρ' t / Tc N (c h) ρ' 0)
        ≤ π h * (M / a h2 * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) :=
          mul_le_mul_of_nonneg_left this (hπ h)
      _ = M / a h2 * (π h * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) := by ring
  have hGl : ∀ t, m / a h1 * G N π c ρ t ≤ G N π c ρ' t := by
    intro t
    unfold G
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have := le_frac (Tc_nonneg (hc h) ρ hρ t) hm0.le (hapos h1) (hT h) (hT' h)
      (le_Tc (hc h) ρ ρ' m hm t)
      (by rw [haT h]; exact mul_le_mul_of_nonneg_right (hA1 h) (hT h).le)
    calc m / a h1 * (π h * (Tc N (c h) ρ t / Tc N (c h) ρ 0))
        = π h * (m / a h1 * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) := by ring
      _ ≤ π h * (Tc N (c h) ρ' t / Tc N (c h) ρ' 0) := mul_le_mul_of_nonneg_left this (hπ h)
  -- the two extreme dates
  have l1 : (1 - κ) * Real.log M ≤ -(κ * Real.log (a h2)) := by
    by_cases hk0 : kM = 0
    · have hM1e : M = 1 := by rw [hMd, hk0, hφ0]
      have hl : Real.log (a h2) ≤ 0 :=
        Real.log_nonpos (hapos h2).le (by rw [← hM1e]; exact haM h2)
      have := mul_le_mul_of_nonneg_left hl hκ0.le
      rw [hM1e, Real.log_one]
      linarith
    · have e := he' kM (by omega) hkM
      have e0 := he kM (by omega) hkM
      have hb : ρ' kM ≤ (M / a h2) ^ κ * ρ kM := by
        calc ρ' kM = G N π c ρ' kM ^ κ := e
          _ ≤ (M / a h2 * G N π c ρ kM) ^ κ :=
            Real.rpow_le_rpow (G_nonneg hπ hc ρ' hρ' kM) (hGu kM) hκ0.le
          _ = (M / a h2) ^ κ * ρ kM := by
            rw [Real.mul_rpow (div_nonneg hM0.le (hapos h2).le) (G_nonneg hπ hc ρ hρ kM), ← e0]
      rw [hMk] at hb
      have key : M ≤ (M / a h2) ^ κ := le_of_mul_le_mul_right hb (hρ kM hkM)
      have := Real.log_le_log hM0 key
      rw [Real.log_rpow (div_pos hM0 (hapos h2)), Real.log_div hM0.ne' (hapos h2).ne',
        mul_sub] at this
      rw [sub_mul, one_mul]
      linarith
  have l2 : -(κ * Real.log (a h1)) ≤ (1 - κ) * Real.log m := by
    by_cases hk0 : km = 0
    · have hm1e : m = 1 := by rw [hmd, hk0, hφ0]
      have hl : 0 ≤ Real.log (a h1) :=
        Real.log_nonneg (by rw [← hm1e]; exact ham h1)
      have := mul_le_mul_of_nonneg_left hl hκ0.le
      rw [hm1e, Real.log_one]
      linarith
    · have e := he' km (by omega) hkm
      have e0 := he km (by omega) hkm
      have hb : (m / a h1) ^ κ * ρ km ≤ ρ' km := by
        calc (m / a h1) ^ κ * ρ km = (m / a h1 * G N π c ρ km) ^ κ := by
              rw [Real.mul_rpow (div_nonneg hm0.le (hapos h1).le) (G_nonneg hπ hc ρ hρ km),
                ← e0]
          _ ≤ G N π c ρ' km ^ κ :=
            Real.rpow_le_rpow
              (mul_nonneg (div_nonneg hm0.le (hapos h1).le) (G_nonneg hπ hc ρ hρ km))
              (hGl km) hκ0.le
          _ = ρ' km := e.symm
      rw [hmk] at hb
      have key : (m / a h1) ^ κ ≤ m := le_of_mul_le_mul_right hb (hρ km hkm)
      have := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hm0 (hapos h1)) κ) key
      rw [Real.log_rpow (div_pos hm0 (hapos h1)), Real.log_div hm0.ne' (hapos h1).ne',
        mul_sub] at this
      rw [sub_mul, one_mul]
      linarith
  -- spread of the household normalisers
  have tw := two_weight (Ico 0 (N + 1)) (c h1) (c h2) ρ ρ' ε M m
    (Tc N (c h1) ρ 0) (Tc N (c h2) ρ 0) (Tc N (c h1) ρ' 0) (Tc N (c h2) ρ' 0) rfl rfl rfl rfl
    (fun k hk => (hρ k (mem_le hk)).le) (fun k hk => hM k (mem_le hk))
    (fun k hk => hm k (mem_le hk)) hM0.le hm0.le
    (fun k hk j hj => hε h1 h2 k j (mem_le hk) (mem_le hj))
    (fun k hk j hj => hε h2 h1 k j (mem_le hk) (mem_le hj))
  rw [haT h1, haT h2] at tw
  have hUV := mul_pos (hT h1) (hT h2)
  have tw2 : a h1 * (m + ε * M) ≤ a h2 * (M + ε * m) := by
    have : a h1 * (m + ε * M) * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0) ≤
        a h2 * (M + ε * m) * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0) := by
      calc a h1 * (m + ε * M) * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0)
          = a h1 * Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0 * (m + ε * M) := by ring
        _ ≤ a h2 * Tc N (c h2) ρ 0 * Tc N (c h1) ρ 0 * (M + ε * m) := tw
        _ = a h2 * (M + ε * m) * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0) := by ring
    exact le_of_mul_le_mul_right this hUV
  have hden : 0 < m + ε * M := by have := mul_nonneg hε0 hM0.le; linarith
  have hmne : m ≠ 0 := hm0.ne'
  have hr : a h1 / a h2 ≤ (M / m + ε) / (1 + ε * (M / m)) := by
    have e1 : M / m + ε = (M + ε * m) / m := by field_simp
    have e2 : 1 + ε * (M / m) = (m + ε * M) / m := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hmne, div_le_div_iff₀ (hapos h2) hden]
    linarith
  have hlr : Real.log (a h1) - Real.log (a h2) ≤
      (1 - ε) / (1 + ε) * (Real.log M - Real.log m) := by
    have := Real.log_le_log (div_pos (hapos h1) (hapos h2)) hr
    rw [Real.log_div (hapos h1).ne' (hapos h2).ne'] at this
    have k := klog ε hε0 hε1 (M / m) ((one_le_div hm0).mpr (by linarith))
    rw [Real.log_div hM0.ne' hm0.ne'] at k
    linarith
  -- conclusion
  have hκθ := mul_le_mul_of_nonneg_left hlr hκ0.le
  have hfin : (1 - κ * (1 + (1 - ε) / (1 + ε))) * (Real.log M - Real.log m) ≤ 0 := by
    nlinarith [l1, l2, hκθ]
  have hD0 : Real.log M - Real.log m ≤ 0 := by
    have hpos : 0 < 1 - κ * (1 + (1 - ε) / (1 + ε)) := by linarith
    by_contra hcon
    push Not at hcon
    have := mul_pos hpos hcon
    linarith
  have hu : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hw : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  have hM1' : M = 1 := Real.eq_one_of_pos_of_log_eq_zero hM0 (by linarith)
  have hm1' : m = 1 := Real.eq_one_of_pos_of_log_eq_zero hm0 (by linarith)
  intro k hk
  have := hM k hk
  have := hm k hk
  rw [hM1'] at *
  rw [hm1'] at *
  linarith

end abstract

/-! ## The model: patience in `[bL, bU]` -/

omit [Fintype H] in
/-- Patience in `[bL, bU]` gives `ε = (bL/bU)^N`-comparable weights `b_h^k`. -/
theorem pow_ratio (bL bU : ℝ) (hL : 0 < bL) (hLU : bL ≤ bU) (b : H → ℝ)
    (hb : ∀ h, bL ≤ b h ∧ b h ≤ bU) (N : ℕ) :
    ∀ h h' k j, k ≤ N → j ≤ N → (bL / bU) ^ N * b h' ^ k * b h ^ j ≤ b h ^ k * b h' ^ j := by
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  have r0 : 0 ≤ bL / bU := (div_pos hL hU).le
  have r1 : bL / bU ≤ 1 := (div_le_one hU).mpr hLU
  have core : ∀ x y : ℝ, bL ≤ x → x ≤ bU → bL ≤ y → ∀ d ≤ N,
      (bL / bU) ^ N * x ^ d ≤ y ^ d := by
    intro x y hx1 hx2 hy1 d hd
    have hx0 : 0 ≤ x := le_trans hL.le hx1
    calc (bL / bU) ^ N * x ^ d ≤ (bL / bU) ^ d * x ^ d :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r0 r1 hd) (pow_nonneg hx0 d)
      _ = (bL / bU * x) ^ d := (mul_pow _ x d).symm
      _ ≤ y ^ d := pow_le_pow_left₀ (mul_nonneg r0 hx0) (by
          calc bL / bU * x ≤ bL / bU * bU := mul_le_mul_of_nonneg_left hx2 r0
            _ = bL := div_mul_cancel₀ _ hU.ne'
            _ ≤ y := hy1) d
  have p : ∀ h, 0 ≤ b h := fun h => le_trans hL.le (hb h).1
  intro h h' k j hk hj
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have := core (b h') (b h) (hb h').1 (hb h').2 (hb h).1 d (by omega)
    have q := mul_nonneg (pow_nonneg (p h') j) (pow_nonneg (p h) j)
    calc (bL / bU) ^ N * b h' ^ (j + d) * b h ^ j
        = ((bL / bU) ^ N * b h' ^ d) * (b h' ^ j * b h ^ j) := by ring
      _ ≤ b h ^ d * (b h' ^ j * b h ^ j) := mul_le_mul_of_nonneg_right this q
      _ = b h ^ (j + d) * b h' ^ j := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have := core (b h) (b h') (hb h).1 (hb h).2 (hb h').1 d (by omega)
    have q := mul_nonneg (pow_nonneg (p h') k) (pow_nonneg (p h) k)
    calc (bL / bU) ^ N * b h' ^ k * b h ^ (k + d)
        = ((bL / bU) ^ N * b h ^ d) * (b h' ^ k * b h ^ k) := by ring
      _ ≤ b h' ^ d * (b h' ^ k * b h ^ k) := mul_le_mul_of_nonneg_right this q
      _ = b h ^ k * b h' ^ (k + d) := by ring

/-- **Stage 393.** No issuance (`g = 0`), heterogeneous patience in `[bL, bU]`,
`0 < bL`, and `(γ - 1)(1 - ε) < 1 + ε` with `ε = (bL/bU)^N`: any two equilibria with positive
returns coincide at every date. Contains stage 389's `γ < 2` case (any spread) and its
common-patience case (`ε = 1`, any `γ > 1`). -/
theorem unique_noissuance_spread [Nonempty H] (σ c γ bL bU : ℝ) (b x0 : H → ℝ)
    (hγ1 : 1 < γ) (hL : 0 < bL) (hLU : bL ≤ bU) (hb : ∀ h, bL ≤ b h ∧ b h ≤ bU)
    (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (hspread : (γ - 1) * (1 - (bL / bU) ^ N) < 1 + (bL / bU) ^ N)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hb0 : ∀ h, 0 ≤ b h := fun h => le_trans hL.le (hb h).1
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  have hε0 : 0 ≤ (bL / bU) ^ N := pow_nonneg (div_pos hL hU).le N
  have hε1 : (bL / bU) ^ N ≤ 1 := pow_le_one₀ (div_pos hL hU).le ((div_le_one hU).mpr hLU)
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ : (γ - 1) / γ * (1 + (1 - (bL / bU) ^ N) / (1 + (bL / bU) ^ N)) < 1 := by
    have h1e : 0 < 1 + (bL / bU) ^ N := by linarith
    have hθ : (1 - (bL / bU) ^ N) / (1 + (bL / bU) ^ N) * (1 + (bL / bU) ^ N) =
        1 - (bL / bU) ^ N := div_mul_cancel₀ _ h1e.ne'
    have hθγ : (γ - 1) * ((1 - (bL / bU) ^ N) / (1 + (bL / bU) ^ N)) * (1 + (bL / bU) ^ N) =
        (γ - 1) * (1 - (bL / bU) ^ N) := by rw [mul_assoc, hθ]
    have h2 : (γ - 1) * ((1 - (bL / bU) ^ N) / (1 + (bL / bU) ^ N)) < 1 := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_right hcon h1e.le
      linarith
    rw [div_mul_eq_mul_div, div_lt_one hγ0]
    linarith
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fixB hx0 (fun h k => pow_nonneg (hb0 h) k) (fun h => by simp) _ hε0 hε1
    (pow_ratio bL bU hL hLU b hb N) _ hκ0 hκ _ _
    (eq_to_fix σ c γ b x0 hb0 N x Q he hQ) (eq_to_fix σ c γ b x0 hb0 N x' Q' he' hQ')

/-- Non-vacuity witness for `unique_noissuance_spread`: `σ = 2`, `c = 6 / 7`, `γ = 3`, patience `![1, 2]` in
`[bL, bU] = [1, 2]`, horizon `N = 1`, so `ε = (1 / 2) ^ 1` and
`(γ - 1) * (1 - ε) = 1 < 3 / 2 = 1 + ε`; starting distribution
`![5 / 16, 3 / 16]` and the explicit equilibrium with return `8`,
saving rates `![1 / 5, 1 / 3]`, aggregate saving `1 / 8` and date-`1`
distribution `![1 / 2, 1 / 2]`.
Every hypothesis is checked, this equilibrium is verified, and the
headline is applied against an arbitrary second equilibrium with
positive returns. -/
theorem witness_unique_noissuance_spread :
    (1 < (3 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 2) ∧
    (∀ h : Fin 2, (1 : ℝ) ≤ (![1, 2] : Fin 2 → ℝ) h ∧ (![1, 2] : Fin 2 → ℝ) h ≤ 2) ∧
    (∀ h : Fin 2, 0 ≤ (![5 / 16, 3 / 16] : Fin 2 → ℝ) h) ∧
    ((3 : ℝ) - 1) * (1 - ((1 : ℝ) / 2) ^ 1) < 1 + ((1 : ℝ) / 2) ^ 1 ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ) (![5 / 16, 3 / 16] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![5 / 16, 3 / 16] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
    ∀ (x' : ℕ → Fin 2 → ℝ) (Q' : ℕ → ℝ),
      IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ) (![5 / 16, 3 / 16] : Fin 2 → ℝ) 1
        x' Q' →
      (∀ t : ℕ, t < 1 → 0 < Q' t) →
      (∀ t : ℕ, t < 1 → (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t = Q' t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![5 / 16, 3 / 16] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) t = x' t := by
  have hex : ex (3 : ℝ) = -2 / 3 := by norm_num [ex]
  have hpow : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (-2 / 3) = -2 by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsav : savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0 =
      (![1 / 5, 1 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 3] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (2 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (2 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 3] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hE : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ)
      (![5 / 16, 3 / 16] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![5 / 16, 3 / 16] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0) (![5 / 16, 3 / 16] : Fin 2 → ℝ)
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (8 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0)
        (![5 / 16, 3 / 16] : Fin 2 → ℝ)
      rw [hsav]
      norm_num [B, Fin.sum_univ_two]
  have hQ : ∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t :=
    fun t ht => by interval_cases t <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, by norm_num, hE, hQ, fun x' Q' hE' hQ' => ?_⟩
  exact unique_noissuance_spread (2 : ℝ) (6 / 7) 3 1 2 (![1, 2] : Fin 2 → ℝ) (![5 / 16, 3 / 16] : Fin 2 → ℝ) (by norm_num) (by norm_num)
    (by norm_num) (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) 1 (by norm_num) _ x' _ Q'
    hE hE' hQ hQ'

/-- NEGATIVE for `unique_noissuance_spread`, dropping the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h`. The same economy with signed starting
distribution `![15 / 2, -33 / 8]` satisfies every other hypothesis,
including the spread condition, and has two equilibria with positive
returns: return `8` with saving rates `![1 / 5, 1 / 3]` and aggregate
saving `1 / 8`, and return `1` with saving rates `![1 / 2, 2 / 3]` and
aggregate saving `1`. So uniqueness of the return fails. -/
theorem unique_noissuance_spread_NEGATIVE :
    (1 < (3 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 2) ∧
    (∀ h : Fin 2, (1 : ℝ) ≤ (![1, 2] : Fin 2 → ℝ) h ∧ (![1, 2] : Fin 2 → ℝ) h ≤ 2) ∧
    ¬ (∀ h : Fin 2, 0 ≤ (![15 / 2, -33 / 8] : Fin 2 → ℝ) h) ∧
    ((3 : ℝ) - 1) * (1 - ((1 : ℝ) / 2) ^ 1) < 1 + ((1 : ℝ) / 2) ^ 1 ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ) (![15 / 2, -33 / 8] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![15 / 4, -11 / 4] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ) (![15 / 2, -33 / 8] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![12, -11] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
    ¬ ((∀ t : ℕ, t < 1 → (fun _ : ℕ => (1 : ℝ)) t = (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![15 / 4, -11 / 4] : Fin 2 → ℝ)) t = (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![12, -11] : Fin 2 → ℝ)) t) := by
  have hex : ex (3 : ℝ) = -2 / 3 := by norm_num [ex]
  have hpow : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (-2 / 3) = -2 by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsavB : savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0 =
      (![1 / 2, 2 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 2, 2 / 3] : Fin 2 → ℝ) 0
      norm_num [hex]
    · show (2 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (2 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 2, 2 / 3] : Fin 2 → ℝ) 1
      norm_num [hex]
  have hEB : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ)
      (![15 / 2, -33 / 8] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![15 / 4, -11 / 4] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![15 / 4, -11 / 4] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0) (![15 / 2, -33 / 8] : Fin 2 → ℝ)
      rw [hsavB]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (1 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0)
        (![15 / 2, -33 / 8] : Fin 2 → ℝ)
      rw [hsavB]
      norm_num [B, Fin.sum_univ_two]
  have hsavA : savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0 =
      (![1 / 5, 1 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 3] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (2 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (2 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 3] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hEA : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 2] : Fin 2 → ℝ)
      (![15 / 2, -33 / 8] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![15 / 2, -33 / 8] : Fin 2 → ℝ) else (![12, -11] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![12, -11] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0) (![15 / 2, -33 / 8] : Fin 2 → ℝ)
      rw [hsavA]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (8 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0)
        (![15 / 2, -33 / 8] : Fin 2 → ℝ)
      rw [hsavA]
      norm_num [B, Fin.sum_univ_two]
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by have h1 := h 1; norm_num at h1, by norm_num, hEB, hEA,
    fun t ht => by interval_cases t <;> norm_num,
    fun t ht => by interval_cases t <;> norm_num, fun h => ?_⟩
  have h0 := h.1 0 (by norm_num)
  norm_num at h0

end PathUniquenessSpread

#print axioms PathUniquenessSpread.two_weight
#print axioms PathUniquenessSpread.klog
#print axioms PathUniquenessSpread.unique_fixB
#print axioms PathUniquenessSpread.pow_ratio
#print axioms PathUniquenessSpread.unique_noissuance_spread
#print axioms PathUniquenessSpread.witness_unique_noissuance_spread
#print axioms PathUniquenessSpread.unique_noissuance_spread_NEGATIVE
