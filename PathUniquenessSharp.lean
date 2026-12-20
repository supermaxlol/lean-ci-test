import PathUniquenessSpread

/-!
# Stage 394: path uniqueness, heterogeneous patience, sharp constant `tanh(Δ/4)`

Stage 393 (`PathUniquenessSpread.lean`) proved uniqueness of the no-issuance (`g = 0`) path
for heterogeneous patience under `(γ - 1) · tanh(Δ/2) < 1`, `Δ = N log(bU/bL)`. This file
formalises the sharp Birkhoff–Hopf constant: the condition becomes

  `(γ - 1) · tanh(Δ/4) < 1`,   equivalently `(γ - 1)(1 - e) < 1 + e` with `e = (bL/bU)^(N/2)`.

## Method (elementary, no Hilbert-metric library)

* `one_d`: the two-point inequality. With `0 < μ ≤ ν`, `0 ≤ e ≤ 1`, `σ, τ ∈ [0,1]` and the
  odds constraint `e² σ (1 - τ) ≤ τ (1 - σ)`,
  `(μ + e ν)² (ν² σ + μ² (1 - σ)) ≤ (ν + e μ)² (ν² τ + μ² (1 - τ))`.
  The certificate is an exact square: with `w = e² + (1 - e²) τ`,
  `(1 - e²) w G = ((ν + e μ) w - e (μ + e ν))² + (1 - e²)(μ + e ν)² (τ - σ w)`.
* `two_weight_sharp`: a weighted mean over dates is a linear-fractional function of the ratio
  path, so its extreme is at a two-valued path; splitting the dates by the sign of each
  coefficient reduces the general case to `one_d` (no extreme-point theory needed).
* With `M = ν²`, `m = μ²`: `a_max / a_min ≤ ((Y + e)/(1 + e Y))²`, `Y = √(M/m)`, and stage 393's
  `klog` at `e` gives `log (a_max / a_min) ≤ ((1 - e)/(1 + e)) · log (M/m)`.

## Limits (stated honestly)

* `g = 0` only; issuance with heterogeneous patience remains open.
* Sufficient condition only. For large `γ` with a large patience spread the fixed-point map is
  numerically not a contraction in this metric (see `docs/stages/394_PathUniquenessSharp.md`),
  so this method cannot reach every `γ`; the remaining region needs a different argument.
* `Nonempty H`, `0 < bL`, positive returns of both equilibria. Uniqueness only.
-/

noncomputable section

open Finset PathUniquenessNoIssuance PathUniquenessSpread

namespace PathUniquenessSharp

variable {H : Type*} [Fintype H]

/-- **Two-point inequality** (the sharp Birkhoff step for two rows). -/
theorem one_d (μ ν e σ τ : ℝ) (hμ : 0 < μ) (hμν : μ ≤ ν) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hc : e ^ 2 * σ * (1 - τ) ≤ τ * (1 - σ)) :
    (μ + e * ν) ^ 2 * (ν ^ 2 * σ + μ ^ 2 * (1 - σ)) ≤
      (ν + e * μ) ^ 2 * (ν ^ 2 * τ + μ ^ 2 * (1 - τ)) := by
  have hD : 0 ≤ ν ^ 2 - μ ^ 2 := by nlinarith
  have hG : 0 ≤ μ ^ 2 * (1 - e ^ 2) + (ν + e * μ) ^ 2 * τ - (μ + e * ν) ^ 2 * σ := by
    rcases eq_or_lt_of_le he1 with h1 | h1
    · subst h1
      have hst : σ ≤ τ := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (ν + μ)) (sub_nonneg.mpr hst)]
    · have he2 : e ^ 2 < 1 := by nlinarith
      have hsw : σ * (e ^ 2 + (1 - e ^ 2) * τ) ≤ τ := by nlinarith
      have hw0 : 0 ≤ e ^ 2 + (1 - e ^ 2) * τ := by nlinarith
      rcases eq_or_lt_of_le hw0 with hw | hw
      · have hee : e ^ 2 = 0 := by nlinarith [sq_nonneg e]
        have ht : τ = 0 := by nlinarith
        have he' : e = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hee
        rw [hee, ht, he']
        nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg μ)]
      · have key : (1 - e ^ 2) * (e ^ 2 + (1 - e ^ 2) * τ) *
            (μ ^ 2 * (1 - e ^ 2) + (ν + e * μ) ^ 2 * τ - (μ + e * ν) ^ 2 * σ) =
            ((ν + e * μ) * (e ^ 2 + (1 - e ^ 2) * τ) - e * (μ + e * ν)) ^ 2 +
            (1 - e ^ 2) * (μ + e * ν) ^ 2 * (τ - σ * (e ^ 2 + (1 - e ^ 2) * τ)) := by ring
        have hr : 0 ≤ ((ν + e * μ) * (e ^ 2 + (1 - e ^ 2) * τ) - e * (μ + e * ν)) ^ 2 +
            (1 - e ^ 2) * (μ + e * ν) ^ 2 * (τ - σ * (e ^ 2 + (1 - e ^ 2) * τ)) := by
          have := mul_nonneg (mul_nonneg (sub_nonneg.mpr he2.le) (sq_nonneg (μ + e * ν)))
            (sub_nonneg.mpr hsw)
          positivity
        rw [← key] at hr
        exact (mul_nonneg_iff_of_pos_left (mul_pos (by linarith) hw)).mp hr
  nlinarith [mul_nonneg hD hG]

/-- `one_d` without normalisation: `s ≤ U`, `t ≤ V`. -/
theorem one_dU (μ ν e s t U V : ℝ) (hμ : 0 < μ) (hμν : μ ≤ ν) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hU : 0 < U) (hV : 0 < V) (hs0 : 0 ≤ s) (hs1 : s ≤ U) (ht0 : 0 ≤ t) (ht1 : t ≤ V)
    (hc : e ^ 2 * s * (V - t) ≤ t * (U - s)) :
    (μ + e * ν) ^ 2 * V * (ν ^ 2 * s + μ ^ 2 * (U - s)) ≤
      (ν + e * μ) ^ 2 * U * (ν ^ 2 * t + μ ^ 2 * (V - t)) := by
  obtain ⟨σ, rfl⟩ : ∃ σ, s = σ * U := ⟨s / U, by field_simp⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ * V := ⟨t / V, by field_simp⟩
  have hσ0 : 0 ≤ σ := nonneg_of_mul_nonneg_left hs0 hU
  have hτ0 : 0 ≤ τ := nonneg_of_mul_nonneg_left ht0 hV
  have hσ1 : σ ≤ 1 := by nlinarith
  have hτ1 : τ ≤ 1 := by nlinarith
  have hUV := mul_pos hU hV
  have hc' : e ^ 2 * σ * (1 - τ) ≤ τ * (1 - σ) := by
    have h2 : U * V * (e ^ 2 * σ * (1 - τ)) ≤ U * V * (τ * (1 - σ)) := by nlinarith
    exact le_of_mul_le_mul_left h2 hUV
  have od := one_d μ ν e σ τ hμ hμν he0 he1 hσ0 hσ1 hτ0 hτ1 hc'
  nlinarith [mul_le_mul_of_nonneg_left od hUV.le]

/-- **Sharp two-weight inequality.** -/
theorem two_weight_sharp (s : Finset ℕ) (u v y y' : ℕ → ℝ) (e μ ν : ℝ)
    (hu : ∀ k ∈ s, 0 ≤ u k) (hv : ∀ k ∈ s, 0 ≤ v k) (hy : ∀ k ∈ s, 0 ≤ y k)
    (hM : ∀ k ∈ s, y' k ≤ ν ^ 2 * y k) (hm : ∀ k ∈ s, μ ^ 2 * y k ≤ y' k)
    (hμ : 0 < μ) (hμν : μ ≤ ν) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hvu : ∀ k ∈ s, ∀ j ∈ s, e ^ 2 * u k * v j ≤ v k * u j)
    (hU : 0 < ∑ k ∈ s, u k * y k) (hV : 0 < ∑ k ∈ s, v k * y k) :
    (μ + e * ν) ^ 2 * (∑ k ∈ s, v k * y k) * (∑ k ∈ s, u k * y' k) ≤
      (ν + e * μ) ^ 2 * (∑ k ∈ s, u k * y k) * (∑ k ∈ s, v k * y' k) := by
  set U := ∑ k ∈ s, u k * y k with hUd
  set V := ∑ k ∈ s, v k * y k with hVd
  clear_value U V
  set K1 := (μ + e * ν) ^ 2
  set K2 := (ν + e * μ) ^ 2
  set d : ℕ → ℝ := fun k => K1 * V * u k - K2 * U * v k with hd
  set S := s.filter (fun k => 0 ≤ d k)
  set Sc := s.filter (fun k => ¬ 0 ≤ d k)
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ s, f k = ∑ k ∈ S, f k + ∑ k ∈ Sc, f k :=
    fun f => (Finset.sum_filter_add_sum_filter_not s _ f).symm
  -- the coefficient sum
  have e0 : K1 * V * (∑ k ∈ s, u k * y' k) - K2 * U * (∑ k ∈ s, v k * y' k) =
      ∑ k ∈ s, d k * y' k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hd]; ring
  have b1 : ∑ k ∈ s, d k * y' k ≤
      ∑ k ∈ S, d k * (ν ^ 2 * y k) + ∑ k ∈ Sc, d k * (μ ^ 2 * y k) := by
    rw [hsplit]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hks, hdk⟩ := Finset.mem_filter.mp hk
      exact mul_le_mul_of_nonneg_left (hM k hks) hdk
    · apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hks, hdk⟩ := Finset.mem_filter.mp hk
      exact mul_le_mul_of_nonpos_left (hm k hks) (le_of_lt (not_le.mp hdk))
  set sS := ∑ k ∈ S, u k * y k with hsSd
  set tS := ∑ k ∈ S, v k * y k with htSd
  have hUs : U = sS + ∑ k ∈ Sc, u k * y k := by rw [hUd]; exact hsplit _
  have hVs : V = tS + ∑ k ∈ Sc, v k * y k := by rw [hVd]; exact hsplit _
  clear_value sS tS
  have r1 : V - tS = ∑ k ∈ Sc, v k * y k := by rw [hVs]; ring
  have r2 : U - sS = ∑ k ∈ Sc, u k * y k := by rw [hUs]; ring
  have e1 : ∑ k ∈ S, d k * (ν ^ 2 * y k) = ν ^ 2 * (K1 * V * sS - K2 * U * tS) := by
    rw [hsSd, htSd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [hd]; ring
  have e2 : ∑ k ∈ Sc, d k * (μ ^ 2 * y k) =
      μ ^ 2 * (K1 * V * (U - sS) - K2 * U * (V - tS)) := by
    rw [r1, r2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [hd]; ring
  have Sc_sub : ∀ k ∈ Sc, k ∈ s := fun k hk => (Finset.mem_filter.mp hk).1
  have S_sub : ∀ k ∈ S, k ∈ s := fun k hk => (Finset.mem_filter.mp hk).1
  have hsS0 : 0 ≤ sS := hsSd ▸ Finset.sum_nonneg fun k hk =>
    mul_nonneg (hu k (S_sub k hk)) (hy k (S_sub k hk))
  have htS0 : 0 ≤ tS := htSd ▸ Finset.sum_nonneg fun k hk =>
    mul_nonneg (hv k (S_sub k hk)) (hy k (S_sub k hk))
  have hsc0 : 0 ≤ ∑ k ∈ Sc, u k * y k := Finset.sum_nonneg fun k hk =>
    mul_nonneg (hu k (Sc_sub k hk)) (hy k (Sc_sub k hk))
  have htc0 : 0 ≤ ∑ k ∈ Sc, v k * y k := Finset.sum_nonneg fun k hk =>
    mul_nonneg (hv k (Sc_sub k hk)) (hy k (Sc_sub k hk))
  -- the odds constraint, from the pairwise comparability
  have hodds : e ^ 2 * sS * (V - tS) ≤ tS * (U - sS) := by
    rw [r1, r2, hsSd, htSd, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have := mul_le_mul_of_nonneg_right (hvu k (S_sub k hk) j (Sc_sub j hj))
      (mul_nonneg (hy k (S_sub k hk)) (hy j (Sc_sub j hj)))
    nlinarith
  have od := one_dU μ ν e sS tS U V hμ hμν he0 he1 hU hV hsS0 (by linarith) htS0 (by linarith)
    hodds
  have : ∑ k ∈ s, d k * y' k ≤ 0 := by nlinarith [b1, e1, e2, od]
  nlinarith [e0, this]

/-! ## The abstract system -/

section abstract

variable {N : ℕ} {π : H → ℝ} {c : H → ℕ → ℝ}

/-- **Uniqueness under bounded spread, sharp constant.** -/
theorem unique_fixS [Nonempty H] (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k)
    (hc0 : ∀ h, 0 < c h 0) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hε : ∀ h h' k j, k ≤ N → j ≤ N → e ^ 2 * c h' k * c h j ≤ c h k * c h' j)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ * (1 + (1 - e) / (1 + e)) < 1) (ρ ρ' : ℕ → ℝ)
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
  -- spread of the household normalisers (sharp)
  set μ := Real.sqrt m with hμd
  set ν := Real.sqrt M with hνd
  have hμ0 : 0 < μ := Real.sqrt_pos.mpr hm0
  have hμν : μ ≤ ν := Real.sqrt_le_sqrt (by linarith)
  have hμ2 : μ ^ 2 = m := Real.sq_sqrt hm0.le
  have hν2 : ν ^ 2 = M := Real.sq_sqrt hM0.le
  have hν0 : 0 < ν := lt_of_lt_of_le hμ0 hμν
  have tw := two_weight_sharp (Ico 0 (N + 1)) (c h1) (c h2) ρ ρ' e μ ν
    (fun k _ => hc h1 k) (fun k _ => hc h2 k) (fun k hk => (hρ k (mem_le hk)).le)
    (fun k hk => by rw [hν2]; exact hM k (mem_le hk))
    (fun k hk => by rw [hμ2]; exact hm k (mem_le hk)) hμ0 hμν he0 he1
    (fun k hk j hj => hε h2 h1 k j (mem_le hk) (mem_le hj)) (hT h1) (hT h2)
  change (μ + e * ν) ^ 2 * Tc N (c h2) ρ 0 * Tc N (c h1) ρ' 0 ≤
    (ν + e * μ) ^ 2 * Tc N (c h1) ρ 0 * Tc N (c h2) ρ' 0 at tw
  rw [haT h1, haT h2] at tw
  have hUV := mul_pos (hT h1) (hT h2)
  have hK1 : 0 < μ + e * ν := by nlinarith
  have hK2 : 0 < ν + e * μ := by nlinarith
  have tw2 : a h1 * (μ + e * ν) ^ 2 ≤ a h2 * (ν + e * μ) ^ 2 := by
    have : a h1 * (μ + e * ν) ^ 2 * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0) ≤
        a h2 * (ν + e * μ) ^ 2 * (Tc N (c h1) ρ 0 * Tc N (c h2) ρ 0) := by
      nlinarith [tw]
    exact le_of_mul_le_mul_right this hUV
  have hr : a h1 / a h2 ≤ ((ν / μ + e) / (1 + e * (ν / μ))) ^ 2 := by
    have eq : (ν / μ + e) / (1 + e * (ν / μ)) = (ν + e * μ) / (μ + e * ν) := by
      field_simp
    rw [eq, div_pow, div_le_div_iff₀ (hapos h2) (pow_pos hK1 2)]
    nlinarith [tw2]
  have hY : 1 ≤ ν / μ := (one_le_div hμ0).mpr hμν
  have hlr : Real.log (a h1) - Real.log (a h2) ≤
      (1 - e) / (1 + e) * (Real.log M - Real.log m) := by
    have l := Real.log_le_log (div_pos (hapos h1) (hapos h2)) hr
    rw [Real.log_div (hapos h1).ne' (hapos h2).ne', Real.log_pow] at l
    have k := klog e he0 he1 (ν / μ) hY
    rw [Real.log_div hν0.ne' hμ0.ne'] at k
    have lν : Real.log ν = Real.log M / 2 := by rw [hνd, Real.log_sqrt hM0.le]
    have lμ : Real.log μ = Real.log m / 2 := by rw [hμd, Real.log_sqrt hm0.le]
    rw [lν, lμ] at k
    push_cast at l
    have k2 : (1 - e) / (1 + e) * (Real.log M / 2 - Real.log m / 2) =
        (1 - e) / (1 + e) * (Real.log M - Real.log m) / 2 := by ring
    linarith [k, l, k2]
  -- conclusion
  have hκθ := mul_le_mul_of_nonneg_left hlr hκ0.le
  have hfin : (1 - κ * (1 + (1 - e) / (1 + e))) * (Real.log M - Real.log m) ≤ 0 := by
    linarith [l1, l2, hκθ]
  have hD0 : Real.log M - Real.log m ≤ 0 := by
    have hpos : 0 < 1 - κ * (1 + (1 - e) / (1 + e)) := by linarith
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

/-! ## The model -/

/-- **Stage 394.** No issuance, patience in `[bL, bU]`, `0 < bL`, and
`(γ - 1)(1 - e) < 1 + e` with `e = √((bL/bU)^N)`, i.e. `(γ - 1) tanh(Δ/4) < 1`: any two
equilibria with positive returns coincide at every date. -/
theorem unique_noissuance_sharp [Nonempty H] (σ c γ bL bU : ℝ) (b x0 : H → ℝ)
    (hγ1 : 1 < γ) (hL : 0 < bL) (hLU : bL ≤ bU) (hb : ∀ h, bL ≤ b h ∧ b h ≤ bU)
    (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (hspread : (γ - 1) * (1 - Real.sqrt ((bL / bU) ^ N)) < 1 + Real.sqrt ((bL / bU) ^ N))
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hb0 : ∀ h, 0 ≤ b h := fun h => le_trans hL.le (hb h).1
  have hU : 0 < bU := lt_of_lt_of_le hL hLU
  have hε0 : 0 ≤ (bL / bU) ^ N := pow_nonneg (div_pos hL hU).le N
  have hε1 : (bL / bU) ^ N ≤ 1 := pow_le_one₀ (div_pos hL hU).le ((div_le_one hU).mpr hLU)
  set e := Real.sqrt ((bL / bU) ^ N) with hed
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : e ≤ 1 := Real.sqrt_le_one.mpr hε1
  have he2 : e ^ 2 = (bL / bU) ^ N := Real.sq_sqrt hε0
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ : (γ - 1) / γ * (1 + (1 - e) / (1 + e)) < 1 := by
    have h1e : 0 < 1 + e := by linarith
    have h2 : (γ - 1) * ((1 - e) / (1 + e)) < 1 := by
      rw [← mul_div_assoc, div_lt_one h1e]; linarith
    rw [div_mul_eq_mul_div, div_lt_one hγ0]
    linarith
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fixS hx0 (fun h k => pow_nonneg (hb0 h) k) (fun h => by simp) e he0 he1
    (by rw [he2]; exact pow_ratio bL bU hL hLU b hb N) _ hκ0 hκ _ _
    (eq_to_fix σ c γ b x0 hb0 N x Q he hQ) (eq_to_fix σ c γ b x0 hb0 N x' Q' he' hQ')

/-- Non-vacuity witness for `unique_noissuance_sharp`: `σ = 2`, `c = 6 / 7`, `γ = 3`, patience `![1, 4]` in
`[bL, bU] = [1, 4]`, horizon `N = 1`, so
`e = Real.sqrt ((1 / 4) ^ 1) = 1 / 2` and
`(γ - 1) * (1 - e) = 1 < 3 / 2 = 1 + e`; starting distribution
`![5 / 16, 1 / 8]` and the explicit equilibrium with return `8`,
saving rates `![1 / 5, 1 / 2]`, aggregate saving `1 / 8` and date-`1`
distribution `![1 / 2, 1 / 2]`.
Every hypothesis is checked, this equilibrium is verified, and the
headline is applied against an arbitrary second equilibrium with
positive returns. -/
theorem witness_unique_noissuance_sharp :
    (1 < (3 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 4) ∧
    (∀ h : Fin 2, (1 : ℝ) ≤ (![1, 4] : Fin 2 → ℝ) h ∧ (![1, 4] : Fin 2 → ℝ) h ≤ 4) ∧
    (∀ h : Fin 2, 0 ≤ (![5 / 16, 1 / 8] : Fin 2 → ℝ) h) ∧
    ((3 : ℝ) - 1) * (1 - Real.sqrt (((1 : ℝ) / 4) ^ 1)) <
      1 + Real.sqrt (((1 : ℝ) / 4) ^ 1) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ) (![5 / 16, 1 / 8] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![5 / 16, 1 / 8] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
    ∀ (x' : ℕ → Fin 2 → ℝ) (Q' : ℕ → ℝ),
      IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ) (![5 / 16, 1 / 8] : Fin 2 → ℝ) 1
        x' Q' →
      (∀ t : ℕ, t < 1 → 0 < Q' t) →
      (∀ t : ℕ, t < 1 → (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t = Q' t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![5 / 16, 1 / 8] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) t = x' t := by
  have hex : ex (3 : ℝ) = -2 / 3 := by norm_num [ex]
  have hpow : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (-2 / 3) = -2 by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsqrt : Real.sqrt (((1 : ℝ) / 4) ^ 1) = 1 / 2 := by
    rw [pow_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hspread : ((3 : ℝ) - 1) * (1 - Real.sqrt (((1 : ℝ) / 4) ^ 1)) <
      1 + Real.sqrt (((1 : ℝ) / 4) ^ 1) := by
    rw [hsqrt]
    norm_num
  have hsav : savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0 =
      (![1 / 5, 1 / 2] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 2] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (4 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (4 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 2] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hE : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ)
      (![5 / 16, 1 / 8] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![5 / 16, 1 / 8] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0) (![5 / 16, 1 / 8] : Fin 2 → ℝ)
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (8 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0)
        (![5 / 16, 1 / 8] : Fin 2 → ℝ)
      rw [hsav]
      norm_num [B, Fin.sum_univ_two]
  have hQ : ∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t :=
    fun t ht => by interval_cases t <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, hspread, hE, hQ, fun x' Q' hE' hQ' => ?_⟩
  exact unique_noissuance_sharp (2 : ℝ) (6 / 7) 3 1 4 (![1, 4] : Fin 2 → ℝ) (![5 / 16, 1 / 8] : Fin 2 → ℝ) (by norm_num) (by norm_num)
    (by norm_num) (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) 1 hspread _ x' _ Q'
    hE hE' hQ hQ'

/-- NEGATIVE for `unique_noissuance_sharp`, dropping the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h`. The same economy with signed starting
distribution `![40 / 9, -55 / 36]` satisfies every other hypothesis,
including the sharp spread condition, and has two equilibria with
positive returns: return `8` with saving rates `![1 / 5, 1 / 2]` and
aggregate saving `1 / 8`, and return `1` with saving rates
`![1 / 2, 4 / 5]` and aggregate saving `1`. So uniqueness of the return fails. -/
theorem unique_noissuance_sharp_NEGATIVE :
    (1 < (3 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ((1 : ℝ) ≤ 4) ∧
    (∀ h : Fin 2, (1 : ℝ) ≤ (![1, 4] : Fin 2 → ℝ) h ∧ (![1, 4] : Fin 2 → ℝ) h ≤ 4) ∧
    ¬ (∀ h : Fin 2, 0 ≤ (![40 / 9, -55 / 36] : Fin 2 → ℝ) h) ∧
    ((3 : ℝ) - 1) * (1 - Real.sqrt (((1 : ℝ) / 4) ^ 1)) <
      1 + Real.sqrt (((1 : ℝ) / 4) ^ 1) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ) (![40 / 9, -55 / 36] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![20 / 9, -11 / 9] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ) (![40 / 9, -55 / 36] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![64 / 9, -55 / 9] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
    ¬ ((∀ t : ℕ, t < 1 → (fun _ : ℕ => (1 : ℝ)) t = (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![20 / 9, -11 / 9] : Fin 2 → ℝ)) t = (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![64 / 9, -55 / 9] : Fin 2 → ℝ)) t) := by
  have hex : ex (3 : ℝ) = -2 / 3 := by norm_num [ex]
  have hpow : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (-2 / 3) = -2 by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsqrt : Real.sqrt (((1 : ℝ) / 4) ^ 1) = 1 / 2 := by
    rw [pow_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hspread : ((3 : ℝ) - 1) * (1 - Real.sqrt (((1 : ℝ) / 4) ^ 1)) <
      1 + Real.sqrt (((1 : ℝ) / 4) ^ 1) := by
    rw [hsqrt]
    norm_num
  have hsavB : savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0 =
      (![1 / 2, 4 / 5] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 2, 4 / 5] : Fin 2 → ℝ) 0
      norm_num [hex]
    · show (4 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (4 : ℝ) * (1 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 2, 4 / 5] : Fin 2 → ℝ) 1
      norm_num [hex]
  have hEB : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ)
      (![40 / 9, -55 / 36] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![20 / 9, -11 / 9] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![20 / 9, -11 / 9] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0) (![40 / 9, -55 / 36] : Fin 2 → ℝ)
      rw [hsavB]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (1 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0)
        (![40 / 9, -55 / 36] : Fin 2 → ℝ)
      rw [hsavB]
      norm_num [B, Fin.sum_univ_two]
  have hsavA : savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0 =
      (![1 / 5, 1 / 2] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (1 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 2] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (4 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0) /
          (1 + (4 : ℝ) * (8 : ℝ) ^ ex (3) * (1 + 0)) =
        (![1 / 5, 1 / 2] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hEA : IsEqN (0 : ℝ) 2 (6 / 7) (3) (![1, 4] : Fin 2 → ℝ)
      (![40 / 9, -55 / 36] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![40 / 9, -55 / 36] : Fin 2 → ℝ) else (![64 / 9, -55 / 9] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![64 / 9, -55 / 9] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0) (![40 / 9, -55 / 36] : Fin 2 → ℝ)
      rw [hsavA]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (8 : ℝ) = 1 / B (savN (3 : ℝ) (![1, 4] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (8 : ℝ) else 1) 0)
        (![40 / 9, -55 / 36] : Fin 2 → ℝ)
      rw [hsavA]
      norm_num [B, Fin.sum_univ_two]
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by have h1 := h 1; norm_num at h1, hspread, hEB, hEA,
    fun t ht => by interval_cases t <;> norm_num,
    fun t ht => by interval_cases t <;> norm_num, fun h => ?_⟩
  have h0 := h.1 0 (by norm_num)
  norm_num at h0

end PathUniquenessSharp

#print axioms PathUniquenessSharp.one_d
#print axioms PathUniquenessSharp.one_dU
#print axioms PathUniquenessSharp.two_weight_sharp
#print axioms PathUniquenessSharp.unique_fixS
#print axioms PathUniquenessSharp.unique_noissuance_sharp
#print axioms PathUniquenessSharp.witness_unique_noissuance_sharp
#print axioms PathUniquenessSharp.unique_noissuance_sharp_NEGATIVE
