import Mathlib

/-!
# Stage 389: path uniqueness at every horizon without issuance (one patience level, or γ < 2)

Stage 387 (`PathUniquenessH2.lean`) proved uniqueness of the equilibrium path of the stage 364
model at horizon two for every `γ > 0`. Longer horizons with `γ > 1` were open. This file settles
two cases of that problem **at every finite horizon `N`**, for the model **without issuance**
(`g = 0`).

## What is proved

* `eq_to_fix` (exact reduction). With `g = 0`, write `ρ t = r 0 ⋯ r (t-1)` for the product of the
  returns `r = Q ^ ((1-γ)/γ)`. Every equilibrium with positive returns satisfies, for
  `1 ≤ t ≤ N`,
  `ρ t = G t (ρ) ^ ((γ-1)/γ)`, where `G t (ρ) = Σ_h x0_h · (Σ_{k=t}^{N} b_h^k ρ k) / (Σ_{k=0}^{N} b_h^k ρ k)`.
  The proof is a telescoping identity: the product of aggregate savings up to date `t` equals
  `G t`.
* `unique_fix` (abstract): the system `ρ t = G t (ρ) ^ κ`, `ρ 0 = 1`, has at most one positive
  solution when `0 < κ < 1/2`, for any number of households and any nonnegative weights
  `c h k` (with `c h 0 > 0`).
* `unique_fix_common` (abstract): the same system has at most one positive solution for every
  `0 < κ < 1` when all households share the same weights `c h = c₀`.
* `unique_noissuance`: in the stage 364 model with `g = 0`, `1 < γ < 2`, any number of
  households, `b ≥ 0`, `x0 ≥ 0`, any two equilibria with positive returns have the same
  returns at every date `t < N` and the same wealth distributions at every date `t ≤ N`.
* `unique_noissuance_common`: the same conclusion for **every `γ > 1`** when all households
  have the same patience `b h = β` (in particular for one household).

## How

Take two solutions and the ratio `φ k = ρ' k / ρ k` (`φ 0 = 1`). Let `M`, `m` be its largest
and smallest values on `0..N`. Each share `S_h(t)` moves by a factor in `[m/M, M/m]` (common
weights: in `[m/E, M/E]` with `E` the common mean ratio). Reading the equation at the date where
`φ` is largest and where it is smallest, then taking logarithms, gives two linear inequalities in
`log M ≥ 0 ≥ log m` which force `M = m = 1` when `κ < 1/2` (common weights: `κ < 1`).

## Limits (stated honestly)

* Only `g = 0` (no issuance). With issuance the closed form above does not hold.
* With heterogeneous patience, only `1 < γ < 2` (`κ < 1/2`). Heterogeneous patience with `γ ≥ 2`
  remains open; numerically the Jacobian `I - κN` is a P-matrix in every sampled case, but
  that is not proved here.
* Uniqueness only; existence is stage 364.
* Positive returns are assumed of both equilibria (`Q t > 0` for `t < N`), as in stages 383 and 387.
* Same one-good model as stage 364. Classical-style argument (sup/inf of the ratio of two
  solutions); the reduction to the `G` system was found by hand and checked numerically before
  being formalised; the Lean proof does not depend on that check.
-/

noncomputable section

open Finset

namespace PathUniquenessNoIssuance

variable {H : Type*} [Fintype H]

/-! ## Part I: the abstract system `ρ t = G t (ρ) ^ κ` -/

/-- Tail sum `Σ_{k=t}^{N} c₀ k · ρ k`. -/
def Tc (N : ℕ) (c₀ : ℕ → ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Ico t (N + 1), c₀ k * ρ k

/-- `G t (ρ) = Σ_h π_h · S_h(t)`, with `S_h(t)` the share of household `h`'s tail from date `t`. -/
def G (N : ℕ) (π : H → ℝ) (c : H → ℕ → ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ h, π h * (Tc N (c h) ρ t / Tc N (c h) ρ 0)

def IsFix (N : ℕ) (π : H → ℝ) (c : H → ℕ → ℝ) (κ : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ρ 0 = 1 ∧ (∀ k ≤ N, 0 < ρ k) ∧ ∀ t, 1 ≤ t → t ≤ N → ρ t = G N π c ρ t ^ κ

section abstract

variable {N : ℕ} {c₀ : ℕ → ℝ}

theorem mem_le {t k : ℕ} (hk : k ∈ Ico t (N + 1)) : k ≤ N :=
  Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2

theorem Tc_le (hc : ∀ k, 0 ≤ c₀ k) (ρ ρ' : ℕ → ℝ) (M : ℝ)
    (hM : ∀ k ≤ N, ρ' k ≤ M * ρ k) (t : ℕ) : Tc N c₀ ρ' t ≤ M * Tc N c₀ ρ t := by
  unfold Tc
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc c₀ k * ρ' k ≤ c₀ k * (M * ρ k) := mul_le_mul_of_nonneg_left (hM k (mem_le hk)) (hc k)
    _ = M * (c₀ k * ρ k) := by ring

theorem le_Tc (hc : ∀ k, 0 ≤ c₀ k) (ρ ρ' : ℕ → ℝ) (m : ℝ)
    (hm : ∀ k ≤ N, m * ρ k ≤ ρ' k) (t : ℕ) : m * Tc N c₀ ρ t ≤ Tc N c₀ ρ' t := by
  unfold Tc
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc m * (c₀ k * ρ k) = c₀ k * (m * ρ k) := by ring
    _ ≤ c₀ k * ρ' k := mul_le_mul_of_nonneg_left (hm k (mem_le hk)) (hc k)

theorem Tc_nonneg (hc : ∀ k, 0 ≤ c₀ k) (ρ : ℕ → ℝ) (hρ : ∀ k ≤ N, 0 < ρ k) (t : ℕ) :
    0 ≤ Tc N c₀ ρ t :=
  Finset.sum_nonneg fun k hk => mul_nonneg (hc k) (hρ k (mem_le hk)).le

theorem Tc_pos (hc : ∀ k, 0 ≤ c₀ k) (hc0 : 0 < c₀ 0) (ρ : ℕ → ℝ) (hρ : ∀ k ≤ N, 0 < ρ k) :
    0 < Tc N c₀ ρ 0 := by
  unfold Tc
  calc (0 : ℝ) < c₀ 0 * ρ 0 := mul_pos hc0 (hρ 0 (Nat.zero_le _))
    _ ≤ ∑ k ∈ Ico 0 (N + 1), c₀ k * ρ k :=
      Finset.single_le_sum (f := fun k => c₀ k * ρ k)
        (fun k hk => mul_nonneg (hc k) (hρ k (mem_le hk)).le) (by simp)

variable {π : H → ℝ} {c : H → ℕ → ℝ}

theorem G_nonneg (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k) (ρ : ℕ → ℝ)
    (hρ : ∀ k ≤ N, 0 < ρ k) (t : ℕ) : 0 ≤ G N π c ρ t :=
  Finset.sum_nonneg fun h _ => mul_nonneg (hπ h)
    (div_nonneg (Tc_nonneg (hc h) ρ hρ t) (Tc_nonneg (hc h) ρ hρ 0))

/-- Upper bound on the moved shares, heterogeneous weights. -/
theorem G_le (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k) (hc0 : ∀ h, 0 < c h 0)
    (ρ ρ' : ℕ → ℝ) (hρ : ∀ k ≤ N, 0 < ρ k) (hρ' : ∀ k ≤ N, 0 < ρ' k) (M m : ℝ)
    (hM0 : 0 ≤ M) (hm0 : 0 < m)
    (hM : ∀ k ≤ N, ρ' k ≤ M * ρ k) (hm : ∀ k ≤ N, m * ρ k ≤ ρ' k) (t : ℕ) :
    G N π c ρ' t ≤ M / m * G N π c ρ t := by
  unfold G
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have h0 := Tc_pos (hc h) (hc0 h) ρ hρ (N := N)
  have h0' := Tc_pos (hc h) (hc0 h) ρ' hρ' (N := N)
  have ht := Tc_nonneg (hc h) ρ hρ t (N := N)
  have key : Tc N (c h) ρ' t / Tc N (c h) ρ' 0 ≤
      M / m * (Tc N (c h) ρ t / Tc N (c h) ρ 0) := by
    rw [div_le_iff₀ h0']
    calc Tc N (c h) ρ' t ≤ M * Tc N (c h) ρ t := Tc_le (hc h) ρ ρ' M hM t
      _ = M / m * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * (m * Tc N (c h) ρ 0) := by
          rw [show M / m * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * (m * Tc N (c h) ρ 0)
              = M * Tc N (c h) ρ t * (m / m) * (Tc N (c h) ρ 0 / Tc N (c h) ρ 0) by ring,
            div_self hm0.ne', div_self h0.ne']
          ring
      _ ≤ M / m * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * Tc N (c h) ρ' 0 :=
          mul_le_mul_of_nonneg_left (le_Tc (hc h) ρ ρ' m hm 0)
            (mul_nonneg (div_nonneg hM0 hm0.le) (div_nonneg ht h0.le))
  calc π h * (Tc N (c h) ρ' t / Tc N (c h) ρ' 0)
      ≤ π h * (M / m * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) :=
        mul_le_mul_of_nonneg_left key (hπ h)
    _ = M / m * (π h * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) := by ring

/-- Lower bound on the moved shares, heterogeneous weights. -/
theorem le_G (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k) (hc0 : ∀ h, 0 < c h 0)
    (ρ ρ' : ℕ → ℝ) (hρ : ∀ k ≤ N, 0 < ρ k) (hρ' : ∀ k ≤ N, 0 < ρ' k) (M m : ℝ)
    (hM0 : 0 < M) (hm0 : 0 ≤ m)
    (hM : ∀ k ≤ N, ρ' k ≤ M * ρ k) (hm : ∀ k ≤ N, m * ρ k ≤ ρ' k) (t : ℕ) :
    m / M * G N π c ρ t ≤ G N π c ρ' t := by
  unfold G
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have h0 := Tc_pos (hc h) (hc0 h) ρ hρ (N := N)
  have h0' := Tc_pos (hc h) (hc0 h) ρ' hρ' (N := N)
  have ht := Tc_nonneg (hc h) ρ hρ t (N := N)
  have key : m / M * (Tc N (c h) ρ t / Tc N (c h) ρ 0) ≤
      Tc N (c h) ρ' t / Tc N (c h) ρ' 0 := by
    rw [le_div_iff₀ h0']
    calc m / M * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * Tc N (c h) ρ' 0
        ≤ m / M * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * (M * Tc N (c h) ρ 0) :=
          mul_le_mul_of_nonneg_left (Tc_le (hc h) ρ ρ' M hM 0)
            (mul_nonneg (div_nonneg hm0 hM0.le) (div_nonneg ht h0.le))
      _ = m * Tc N (c h) ρ t := by
          rw [show m / M * (Tc N (c h) ρ t / Tc N (c h) ρ 0) * (M * Tc N (c h) ρ 0)
              = m * Tc N (c h) ρ t * (M / M) * (Tc N (c h) ρ 0 / Tc N (c h) ρ 0) by ring,
            div_self hM0.ne', div_self h0.ne']
          ring
      _ ≤ Tc N (c h) ρ' t := le_Tc (hc h) ρ ρ' m hm t
  calc m / M * (π h * (Tc N (c h) ρ t / Tc N (c h) ρ 0))
      = π h * (m / M * (Tc N (c h) ρ t / Tc N (c h) ρ 0)) := by ring
    _ ≤ π h * (Tc N (c h) ρ' t / Tc N (c h) ρ' 0) := mul_le_mul_of_nonneg_left key (hπ h)

/-- The largest and smallest ratio `ρ' k / ρ k` on `0..N`. -/
theorem extremes (ρ ρ' : ℕ → ℝ) :
    ∃ kM ≤ N, ∃ km ≤ N, (∀ k ≤ N, ρ' k / ρ k ≤ ρ' kM / ρ kM) ∧
      (∀ k ≤ N, ρ' km / ρ km ≤ ρ' k / ρ k) := by
  have hne : (range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨kM, hkM, hmax⟩ := (range (N + 1)).exists_max_image (fun k => ρ' k / ρ k) hne
  obtain ⟨km, hkm, hmin⟩ := (range (N + 1)).exists_min_image (fun k => ρ' k / ρ k) hne
  refine ⟨kM, Nat.lt_succ_iff.mp (mem_range.mp hkM), km, Nat.lt_succ_iff.mp (mem_range.mp hkm),
    fun k hk => hmax k (mem_range.mpr (Nat.lt_succ_of_le hk)),
    fun k hk => hmin k (mem_range.mpr (Nat.lt_succ_of_le hk))⟩

/-- **Uniqueness for `0 < κ < 1/2`, any number of households, any weights.** -/
theorem unique_fix (hπ : ∀ h, 0 ≤ π h) (hc : ∀ h k, 0 ≤ c h k) (hc0 : ∀ h, 0 < c h 0)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ < 1 / 2) (ρ ρ' : ℕ → ℝ)
    (hf : IsFix N π c κ ρ) (hf' : IsFix N π c κ ρ') : ∀ k ≤ N, ρ' k = ρ k := by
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
  -- the equation at the date of the largest ratio
  have keyM : M ≤ (M / m) ^ κ := by
    by_cases hk0 : kM = 0
    · have : M = 1 := by rw [hMd, hk0, hφ0]
      rw [this]
      exact Real.one_le_rpow ((le_div_iff₀ hm0).mpr (by linarith)) hκ0.le
    · have e := he' kM (by omega) hkM
      have e0 := he kM (by omega) hkM
      have hb : ρ' kM ≤ (M / m) ^ κ * ρ kM := by
        calc ρ' kM = G N π c ρ' kM ^ κ := e
          _ ≤ (M / m * G N π c ρ kM) ^ κ :=
            Real.rpow_le_rpow (G_nonneg hπ hc ρ' hρ' kM)
              (G_le hπ hc hc0 ρ ρ' hρ hρ' M m hM0.le hm0 hM hm kM) hκ0.le
          _ = (M / m) ^ κ * ρ kM := by
            rw [Real.mul_rpow (div_nonneg hM0.le hm0.le) (G_nonneg hπ hc ρ hρ kM), ← e0]
      rw [hMk] at hb
      exact le_of_mul_le_mul_right hb (hρ kM hkM)
  -- the equation at the date of the smallest ratio
  have keym : (m / M) ^ κ ≤ m := by
    by_cases hk0 : km = 0
    · have : m = 1 := by rw [hmd, hk0, hφ0]
      rw [this]
      exact Real.rpow_le_one (div_nonneg zero_le_one hM0.le)
        ((div_le_one hM0).mpr hM1) hκ0.le
    · have e := he' km (by omega) hkm
      have e0 := he km (by omega) hkm
      have hb : (m / M) ^ κ * ρ km ≤ ρ' km := by
        calc (m / M) ^ κ * ρ km = (m / M * G N π c ρ km) ^ κ := by
              rw [Real.mul_rpow (div_nonneg hm0.le hM0.le) (G_nonneg hπ hc ρ hρ km), ← e0]
          _ ≤ G N π c ρ' km ^ κ :=
            Real.rpow_le_rpow (mul_nonneg (div_nonneg hm0.le hM0.le) (G_nonneg hπ hc ρ hρ km))
              (le_G hπ hc hc0 ρ ρ' hρ hρ' M m hM0 hm0.le hM hm km) hκ0.le
          _ = ρ' km := e.symm
      rw [hmk] at hb
      exact le_of_mul_le_mul_right hb (hρ km hkm)
  -- logarithms
  have l1 : Real.log M ≤ κ * (Real.log M - Real.log m) := by
    have := Real.log_le_log hM0 keyM
    rwa [Real.log_rpow (div_pos hM0 hm0), Real.log_div hM0.ne' hm0.ne'] at this
  have l2 : κ * (Real.log m - Real.log M) ≤ Real.log m := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hm0 hM0) κ) keym
    rwa [Real.log_rpow (div_pos hm0 hM0), Real.log_div hm0.ne' hM0.ne'] at this
  have hu : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hw : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  set u := Real.log M
  set w := Real.log m
  have a := mul_le_mul_of_nonneg_left l1 (by linarith : (0 : ℝ) ≤ 1 - κ)
  have b := mul_le_mul_of_nonneg_left l2 hκ0.le
  have hc2 : (1 - 2 * κ) * u ≤ 0 := by nlinarith [a, b]
  have hu0 : u = 0 := by
    by_contra hne
    have : 0 < u := lt_of_le_of_ne hu (Ne.symm hne)
    have : 0 < (1 - 2 * κ) * u := mul_pos (by linarith) this
    linarith
  have hw0 : w = 0 := by
    rw [hu0] at l2
    have : 0 ≤ (1 - κ) * w := by nlinarith [l2]
    have : 0 ≤ w := by
      by_contra hne
      push Not at hne
      have : (1 - κ) * w < 0 := mul_neg_of_pos_of_neg (by linarith) hne
      linarith
    linarith
  have hM1' : M = 1 := Real.eq_one_of_pos_of_log_eq_zero hM0 hu0
  have hm1' : m = 1 := Real.eq_one_of_pos_of_log_eq_zero hm0 hw0
  intro k hk
  have := hM k hk
  have := hm k hk
  rw [hM1'] at *
  rw [hm1'] at *
  linarith

/-- Upper bound on the moved shares, common weights: the factor is `M / E` with `E` the
common ratio of totals. -/
theorem Gc_le (hπ : ∀ h, 0 ≤ π h) (hc : ∀ k, 0 ≤ c₀ k)
    (ρ ρ' : ℕ → ℝ) (M E : ℝ) (hE0 : 0 < E)
    (hE : Tc N c₀ ρ' 0 = E * Tc N c₀ ρ 0) (h0 : 0 < Tc N c₀ ρ 0)
    (hM : ∀ k ≤ N, ρ' k ≤ M * ρ k) (t : ℕ) :
    G N π (fun _ => c₀) ρ' t ≤ M / E * G N π (fun _ => c₀) ρ t := by
  unfold G
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have key : Tc N c₀ ρ' t / Tc N c₀ ρ' 0 ≤ M / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) := by
    rw [hE]
    calc Tc N c₀ ρ' t / (E * Tc N c₀ ρ 0) ≤ M * Tc N c₀ ρ t / (E * Tc N c₀ ρ 0) :=
          div_le_div_of_nonneg_right (Tc_le hc ρ ρ' M hM t) (mul_pos hE0 h0).le
      _ = M / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) := by ring
  calc π h * (Tc N c₀ ρ' t / Tc N c₀ ρ' 0) ≤ π h * (M / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0)) :=
        mul_le_mul_of_nonneg_left key (hπ h)
    _ = M / E * (π h * (Tc N c₀ ρ t / Tc N c₀ ρ 0)) := by ring

theorem le_Gc (hπ : ∀ h, 0 ≤ π h) (hc : ∀ k, 0 ≤ c₀ k)
    (ρ ρ' : ℕ → ℝ) (m E : ℝ) (hE0 : 0 < E)
    (hE : Tc N c₀ ρ' 0 = E * Tc N c₀ ρ 0) (h0 : 0 < Tc N c₀ ρ 0)
    (hm : ∀ k ≤ N, m * ρ k ≤ ρ' k) (t : ℕ) :
    m / E * G N π (fun _ => c₀) ρ t ≤ G N π (fun _ => c₀) ρ' t := by
  unfold G
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have key : m / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) ≤ Tc N c₀ ρ' t / Tc N c₀ ρ' 0 := by
    rw [hE]
    calc m / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) = m * Tc N c₀ ρ t / (E * Tc N c₀ ρ 0) := by ring
      _ ≤ Tc N c₀ ρ' t / (E * Tc N c₀ ρ 0) :=
          div_le_div_of_nonneg_right (le_Tc hc ρ ρ' m hm t) (mul_pos hE0 h0).le
  calc m / E * (π h * (Tc N c₀ ρ t / Tc N c₀ ρ 0))
      = π h * (m / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0)) := by ring
    _ ≤ π h * (Tc N c₀ ρ' t / Tc N c₀ ρ' 0) := mul_le_mul_of_nonneg_left key (hπ h)

/-- **Uniqueness for every `0 < κ < 1` when all households share the same weights.** -/
theorem unique_fix_common (hπ : ∀ h, 0 ≤ π h) (hc : ∀ k, 0 ≤ c₀ k) (hc0 : 0 < c₀ 0)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ < 1) (ρ ρ' : ℕ → ℝ)
    (hf : IsFix N π (fun _ => c₀) κ ρ) (hf' : IsFix N π (fun _ => c₀) κ ρ') :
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
  have hT0 : 0 < Tc N c₀ ρ 0 := Tc_pos hc hc0 ρ hρ
  have hT0' : 0 < Tc N c₀ ρ' 0 := Tc_pos hc hc0 ρ' hρ'
  obtain ⟨E, hEd⟩ : ∃ E, E = Tc N c₀ ρ' 0 / Tc N c₀ ρ 0 := ⟨_, rfl⟩
  have hE0 : 0 < E := hEd ▸ div_pos hT0' hT0
  have hE : Tc N c₀ ρ' 0 = E * Tc N c₀ ρ 0 := by rw [hEd, div_mul_cancel₀ _ hT0.ne']
  have hEM : E ≤ M := by
    have := Tc_le hc ρ ρ' M hM 0 (N := N)
    rw [hE] at this
    exact le_of_mul_le_mul_right this hT0
  have hmE : m ≤ E := by
    have := le_Tc hc ρ ρ' m hm 0 (N := N)
    rw [hE] at this
    exact le_of_mul_le_mul_right this hT0
  have hGn := fun ρ hρ t => G_nonneg (N := N) (π := π) (c := fun _ => c₀) hπ (fun _ => hc) ρ hρ t
  have keyM : M ≤ (M / E) ^ κ := by
    by_cases hk0 : kM = 0
    · have : M = 1 := by rw [hMd, hk0, hφ0]
      rw [this] at hEM ⊢
      exact Real.one_le_rpow ((le_div_iff₀ hE0).mpr (by linarith)) hκ0.le
    · have e := he' kM (by omega) hkM
      have e0 := he kM (by omega) hkM
      have hb : ρ' kM ≤ (M / E) ^ κ * ρ kM := by
        calc ρ' kM = G N π (fun _ => c₀) ρ' kM ^ κ := e
          _ ≤ (M / E * G N π (fun _ => c₀) ρ kM) ^ κ :=
            Real.rpow_le_rpow (hGn ρ' hρ' kM)
              (Gc_le hπ hc ρ ρ' M E hE0 hE hT0 hM kM) hκ0.le
          _ = (M / E) ^ κ * ρ kM := by
            rw [Real.mul_rpow (div_nonneg hM0.le hE0.le) (hGn ρ hρ kM), ← e0]
      rw [hMk] at hb
      exact le_of_mul_le_mul_right hb (hρ kM hkM)
  have keym : (m / E) ^ κ ≤ m := by
    by_cases hk0 : km = 0
    · have : m = 1 := by rw [hmd, hk0, hφ0]
      rw [this] at hmE ⊢
      exact Real.rpow_le_one (div_nonneg zero_le_one hE0.le) ((div_le_one hE0).mpr hmE) hκ0.le
    · have e := he' km (by omega) hkm
      have e0 := he km (by omega) hkm
      have hb : (m / E) ^ κ * ρ km ≤ ρ' km := by
        calc (m / E) ^ κ * ρ km = (m / E * G N π (fun _ => c₀) ρ km) ^ κ := by
              rw [Real.mul_rpow (div_nonneg hm0.le hE0.le) (hGn ρ hρ km), ← e0]
          _ ≤ G N π (fun _ => c₀) ρ' km ^ κ :=
            Real.rpow_le_rpow (mul_nonneg (div_nonneg hm0.le hE0.le) (hGn ρ hρ km))
              (le_Gc hπ hc ρ ρ' m E hE0 hE hT0 hm km) hκ0.le
          _ = ρ' km := e.symm
      rw [hmk] at hb
      exact le_of_mul_le_mul_right hb (hρ km hkm)
  have l1 : Real.log M ≤ κ * (Real.log M - Real.log E) := by
    have := Real.log_le_log hM0 keyM
    rwa [Real.log_rpow (div_pos hM0 hE0), Real.log_div hM0.ne' hE0.ne'] at this
  have l2 : κ * (Real.log m - Real.log E) ≤ Real.log m := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hm0 hE0) κ) keym
    rwa [Real.log_rpow (div_pos hm0 hE0), Real.log_div hm0.ne' hE0.ne'] at this
  have hu : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hw : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  -- (1-κ) log M ≤ -κ log E ≤ (1-κ) log m
  have huw : (1 - κ) * Real.log M ≤ (1 - κ) * Real.log m := by nlinarith [l1, l2]
  have huw' : Real.log M ≤ Real.log m := le_of_mul_le_mul_left huw (by linarith)
  have hu0 : Real.log M = 0 := by linarith
  have hw0 : Real.log m = 0 := by linarith
  have hM1' : M = 1 := Real.eq_one_of_pos_of_log_eq_zero hM0 hu0
  have hm1' : m = 1 := Real.eq_one_of_pos_of_log_eq_zero hm0 hw0
  intro k hk
  have := hM k hk
  have := hm k hk
  rw [hM1'] at *
  rw [hm1'] at *
  linarith

end abstract

/-! ## Part II: the stage 364 model, definitions restated unchanged -/

def B (s x : H → ℝ) : ℝ := ∑ k, s k * x k

def amp (g σ : ℝ) : ℝ := 1 + g * (1 - σ)

def T (g σ c : ℝ) (s x : H → ℝ) (h : H) : ℝ :=
  (amp g σ * (s h * x h / B s x) + g * σ * c) / (1 + g)

def F (b : ℝ) (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => b * r t * (1 + F b r k (t + 1))

def ex (γ : ℝ) : ℝ := (1 - γ) / γ

def rr (γ : ℝ) (Q : ℕ → ℝ) (t : ℕ) : ℝ := Q t ^ ex γ

def savN (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (t : ℕ) (h : H) : ℝ :=
  F (b h) (rr γ Q) (N - t) t / (1 + F (b h) (rr γ Q) (N - t) t)

def IsEqN (g σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ) : Prop :=
  x 0 = x0 ∧ ∀ t < N, x (t + 1) = T g σ c (savN γ b N Q t) (x t) ∧
    Q t = 1 / B (savN γ b N Q t) (x t)

/-! ## Part III: the reduction -/

/-- Product of returns before date `t`. -/
def rho (r : ℕ → ℝ) (t : ℕ) : ℝ := ∏ j ∈ range t, r j

/-- Annuity factor `A_t = 1 + F`. -/
def ann (b : ℝ) (r : ℕ → ℝ) (N t : ℕ) : ℝ := 1 + F b r (N - t) t

theorem F_nonneg {b : ℝ} (hb : 0 ≤ b) (r : ℕ → ℝ) :
    ∀ k t, (∀ j, t ≤ j → j < t + k → 0 ≤ r j) → 0 ≤ F b r k t
  | 0, t, _ => by simp [F]
  | k + 1, t, hr => by
    have h1 := F_nonneg hb r k (t + 1) (fun j h1 h2 => hr j (by omega) (by omega))
    have h2 := hr t le_rfl (by omega)
    simp only [F]
    exact mul_nonneg (mul_nonneg hb h2) (by linarith)

theorem F_congr (b : ℝ) (r r' : ℕ → ℝ) :
    ∀ k t, (∀ j, t ≤ j → j < t + k → r j = r' j) → F b r k t = F b r' k t
  | 0, t, _ => by simp [F]
  | k + 1, t, hr => by
    simp only [F]
    rw [hr t le_rfl (by omega), F_congr b r r' k (t + 1) (fun j h1 h2 => hr j (by omega) (by omega))]

theorem ann_succ (b : ℝ) (r : ℕ → ℝ) {N t : ℕ} (ht : t < N) :
    ann b r N t = 1 + b * r t * ann b r N (t + 1) := by
  unfold ann
  obtain ⟨k, hk⟩ : ∃ k, N - t = k + 1 := ⟨N - t - 1, by omega⟩
  rw [hk, show N - (t + 1) = k by omega]
  simp only [F]

theorem ann_self (b : ℝ) (r : ℕ → ℝ) (N : ℕ) : ann b r N N = 1 := by
  simp [ann, F]

theorem ann_pos {b : ℝ} (hb : 0 ≤ b) (r : ℕ → ℝ) {N t : ℕ} (hr : ∀ j < N, 0 ≤ r j) :
    0 < ann b r N t := by
  have := F_nonneg hb r (N - t) t (fun j _ h2 => hr j (by omega))
  unfold ann
  linarith

/-- Tail identity: `b^t ρ_t A_t = Σ_{k=t}^{N} b^k ρ_k`. -/
theorem tail (b : ℝ) (r : ℕ → ℝ) (N : ℕ) :
    ∀ m t, t + m = N → b ^ t * rho r t * ann b r N t = Tc N (fun k => b ^ k) (rho r) t := by
  intro m
  induction m with
  | zero =>
    intro t ht
    obtain rfl : t = N := by omega
    rw [Tc, Nat.Ico_succ_singleton, Finset.sum_singleton, ann_self, mul_one]
  | succ m ih =>
    intro t ht
    have hs : Tc N (fun k => b ^ k) (rho r) t =
        b ^ t * rho r t + Tc N (fun k => b ^ k) (rho r) (t + 1) := by
      unfold Tc
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < N + 1)]
    rw [hs, ← ih (t + 1) (by omega), ann_succ b r (by omega : t < N)]
    simp only [rho, Finset.prod_range_succ, pow_succ]
    ring

omit [Fintype H] in
theorem sav_mul (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (h : H) {t : ℕ} (ht : t < N)
    (hne : ann (b h) (rr γ Q) N t ≠ 0) :
    savN γ b N Q t h * ann (b h) (rr γ Q) N t =
      b h * rr γ Q t * ann (b h) (rr γ Q) N (t + 1) := by
  have h1 := ann_succ (b h) (rr γ Q) ht
  simp only [savN]
  rw [show ann (b h) (rr γ Q) N t = 1 + F (b h) (rr γ Q) (N - t) t from rfl] at h1 hne ⊢
  rw [div_mul_cancel₀ _ hne]
  linarith

omit [Fintype H] in
theorem prod_sav (γ : ℝ) (b : H → ℝ) (hb : ∀ h, 0 ≤ b h) (N : ℕ) (Q : ℕ → ℝ)
    (hr : ∀ j < N, 0 ≤ rr γ Q j) (h : H) :
    ∀ t ≤ N, (∏ j ∈ range t, savN γ b N Q j h) * ann (b h) (rr γ Q) N 0 =
      b h ^ t * rho (rr γ Q) t * ann (b h) (rr γ Q) N t := by
  intro t
  induction t with
  | zero => intro _; simp [rho]
  | succ t ih =>
    intro ht
    have hA := (ann_pos (hb h) (rr γ Q) (t := t) hr).ne'
    calc (∏ j ∈ range (t + 1), savN γ b N Q j h) * ann (b h) (rr γ Q) N 0
        = ((∏ j ∈ range t, savN γ b N Q j h) * ann (b h) (rr γ Q) N 0) * savN γ b N Q t h := by
          rw [Finset.prod_range_succ]; ring
      _ = b h ^ t * rho (rr γ Q) t * (savN γ b N Q t h * ann (b h) (rr γ Q) N t) := by
          rw [ih (by omega)]; ring
      _ = b h ^ t * rho (rr γ Q) t * (b h * rr γ Q t * ann (b h) (rr γ Q) N (t + 1)) := by
          rw [sav_mul γ b N Q h (by omega) hA]
      _ = b h ^ (t + 1) * rho (rr γ Q) (t + 1) * ann (b h) (rr γ Q) N (t + 1) := by
          simp only [rho, Finset.prod_range_succ, pow_succ]; ring

/-- Aggregate savings at date `t` in an equilibrium. -/
def Bp (γ : ℝ) (b : H → ℝ) (N : ℕ) (Q : ℕ → ℝ) (x : ℕ → H → ℝ) (t : ℕ) : ℝ :=
  B (savN γ b N Q t) (x t)

theorem wealth (σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (hB : ∀ t < N, Bp γ b N Q x t ≠ 0) :
    ∀ t ≤ N, ∀ h, x t h * ∏ j ∈ range t, Bp γ b N Q x j =
      x0 h * ∏ j ∈ range t, savN γ b N Q j h := by
  intro t
  induction t with
  | zero => intro _ h; simp [he.1]
  | succ t ih =>
    intro ht h
    have hBt := hB t (by omega)
    have hT : x (t + 1) h = savN γ b N Q t h * x t h / Bp γ b N Q x t := by
      rw [(he.2 t (by omega)).1]
      simp [T, amp, Bp]
    rw [hT, Finset.prod_range_succ, Finset.prod_range_succ]
    calc savN γ b N Q t h * x t h / Bp γ b N Q x t *
          ((∏ j ∈ range t, Bp γ b N Q x j) * Bp γ b N Q x t)
        = savN γ b N Q t h * (x t h * ∏ j ∈ range t, Bp γ b N Q x j) *
            (Bp γ b N Q x t / Bp γ b N Q x t) := by ring
      _ = savN γ b N Q t h * (x0 h * ∏ j ∈ range t, savN γ b N Q j h) := by
          rw [div_self hBt, mul_one, ih (by omega) h]
      _ = x0 h * ((∏ j ∈ range t, savN γ b N Q j h) * savN γ b N Q t h) := by ring

theorem aggregate (σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (hB : ∀ t < N, Bp γ b N Q x t ≠ 0) (t : ℕ) (ht : t < N) :
    ∏ j ∈ range (t + 1), Bp γ b N Q x j =
      ∑ h, x0 h * ∏ j ∈ range (t + 1), savN γ b N Q j h := by
  rw [Finset.prod_range_succ]
  conv_lhs => rw [show Bp γ b N Q x t = ∑ h, savN γ b N Q t h * x t h from rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have := wealth σ c γ b x0 N x Q he hB t ht.le h
  rw [Finset.prod_range_succ]
  calc (∏ j ∈ range t, Bp γ b N Q x j) * (savN γ b N Q t h * x t h)
      = savN γ b N Q t h * (x t h * ∏ j ∈ range t, Bp γ b N Q x j) := by ring
    _ = x0 h * ((∏ j ∈ range t, savN γ b N Q j h) * savN γ b N Q t h) := by rw [this]; ring

/-- **Exact reduction.** With `g = 0`, every equilibrium with positive returns satisfies
`ρ t = G t (ρ) ^ ((γ-1)/γ)` for `1 ≤ t ≤ N`, with weights `c h k = b_h ^ k` and `π = x0`. -/
theorem eq_to_fix (σ c γ : ℝ) (b x0 : H → ℝ) (hb : ∀ h, 0 ≤ b h) (N : ℕ)
    (x : ℕ → H → ℝ) (Q : ℕ → ℝ) (he : IsEqN 0 σ c γ b x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    IsFix N x0 (fun h k => b h ^ k) ((γ - 1) / γ) (rho (rr γ Q)) := by
  have hr : ∀ j < N, 0 < rr γ Q j := fun j hj => Real.rpow_pos_of_pos (hQ j hj) _
  have hBpos : ∀ t < N, 0 < Bp γ b N Q x t := by
    intro t ht
    have := (he.2 t ht).2
    have h1 : 0 < 1 / Bp γ b N Q x t := by rw [Bp, ← this]; exact hQ t ht
    exact one_div_pos.mp h1
  have hB : ∀ t < N, Bp γ b N Q x t ≠ 0 := fun t ht => (hBpos t ht).ne'
  refine ⟨by simp [rho], fun k hk => Finset.prod_pos fun j hj => hr j (by
    have := Finset.mem_range.mp hj; omega), ?_⟩
  intro t ht1 htN
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  -- the product of aggregate savings equals `G`
  have hP : ∏ j ∈ range (t' + 1), Bp γ b N Q x j =
      G N x0 (fun h k => b h ^ k) (rho (rr γ Q)) (t' + 1) := by
    rw [aggregate σ c γ b x0 N x Q he hB t' (by omega)]
    unfold G
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    have hA0 := (ann_pos (hb h) (rr γ Q) (t := 0) fun j hj => (hr j hj).le).ne'
    rw [← tail (b h) (rr γ Q) N (N - (t' + 1)) (t' + 1) (by omega),
      ← tail (b h) (rr γ Q) N N 0 (by omega), eq_div_iff (by simpa [rho] using hA0)]
    rw [← prod_sav γ b hb N Q (fun j hj => (hr j hj).le) h (t' + 1) htN]
    simp [rho]
  -- returns are powers of aggregate savings
  have hρ : rho (rr γ Q) (t' + 1) = (∏ j ∈ range (t' + 1), Bp γ b N Q x j) ^ ((γ - 1) / γ) := by
    rw [← Real.finsetProd_rpow _ _ (fun j hj => (hBpos j (by
      have := Finset.mem_range.mp hj; omega)).le)]
    unfold rho
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < N := by have := Finset.mem_range.mp hj; omega
    rw [rr, (he.2 j hj').2, one_div]
    change (Bp γ b N Q x j)⁻¹ ^ ex γ = _
    rw [Real.inv_rpow (hBpos j hj').le, ← Real.rpow_neg (hBpos j hj').le]
    congr 1
    unfold ex
    ring
  rw [hρ, hP]

/-! ## Part IV: uniqueness in the model -/

theorem from_rho (σ c γ : ℝ) (b x0 : H → ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t)
    (hρ : ∀ k ≤ N, rho (rr γ Q') k = rho (rr γ Q) k) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hE : ex γ ≠ 0 := by
    unfold ex
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hγ1)) hγ0.ne'
  have hpos : ∀ k ≤ N, 0 < rho (rr γ Q) k := fun k hk =>
    Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hQ j (by
      have := Finset.mem_range.mp hj; omega)) _
  have hQQ : ∀ t < N, Q t = Q' t := by
    intro t ht
    have h1 := hρ (t + 1) ht
    have h0 := hρ t ht.le
    simp only [rho, Finset.prod_range_succ] at h1 h0
    rw [h0] at h1
    have hr : rr γ Q' t = rr γ Q t :=
      mul_left_cancel₀ (hpos t ht.le).ne' h1
    unfold rr at hr
    rw [← Real.rpow_rpow_inv (hQ t ht).le hE, ← Real.rpow_rpow_inv (hQ' t ht).le hE, hr]
  refine ⟨hQQ, ?_⟩
  intro t
  induction t with
  | zero => intro _; rw [he.1, he'.1]
  | succ t ih =>
    intro ht
    have hs : savN γ b N Q t = savN γ b N Q' t := by
      funext h
      unfold savN
      rw [F_congr (b h) (rr γ Q) (rr γ Q') (N - t) t (fun j h1 h2 => by
        simp only [rr]; rw [hQQ j (by omega)])]
    rw [(he.2 t (by omega)).1, (he'.2 t (by omega)).1, hs, ih (by omega)]

/-- **Stage 389, heterogeneous patience.** No issuance (`g = 0`), `1 < γ < 2`, any number of
households: any two equilibria with positive returns coincide at every horizon `N`. -/
theorem unique_noissuance (σ c γ : ℝ) (b x0 : H → ℝ) (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hb : ∀ h, 0 ≤ b h) (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ) (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ : (γ - 1) / γ < 1 / 2 := by
    rw [div_lt_iff₀ hγ0]; linarith
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fix hx0 (fun h k => pow_nonneg (hb h) k) (fun h => by simp) _ hκ0 hκ _ _
    (eq_to_fix σ c γ b x0 hb N x Q he hQ) (eq_to_fix σ c γ b x0 hb N x' Q' he' hQ')

/-- **Stage 389, common patience.** No issuance (`g = 0`), every `γ > 1`, all households with
the same patience `b h = β` (in particular one household): any two equilibria with positive
returns coincide at every horizon `N`. -/
theorem unique_noissuance_common (σ c γ β : ℝ) (b x0 : H → ℝ) (hγ1 : 1 < γ)
    (hβ : 0 ≤ β) (hbβ : ∀ h, b h = β) (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN 0 σ c γ b x0 N x Q) (he' : IsEqN 0 σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  have hγ0 : 0 < γ := by linarith
  have hb : ∀ h, 0 ≤ b h := fun h => hbβ h ▸ hβ
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ : (γ - 1) / γ < 1 := by
    rw [div_lt_iff₀ hγ0]; linarith
  have hc : (fun h k => b h ^ k) = fun (_ : H) (k : ℕ) => β ^ k := by
    funext h k; rw [hbβ h]
  have f1 := eq_to_fix σ c γ b x0 hb N x Q he hQ
  have f2 := eq_to_fix σ c γ b x0 hb N x' Q' he' hQ'
  rw [hc] at f1 f2
  apply from_rho σ c γ b x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fix_common hx0 (fun k => pow_nonneg hβ k) (by simp) _ hκ0 hκ _ _ f1 f2

/-- Non-vacuity witness for `unique_noissuance`: `σ = 2`, `c = 6 / 7`, `γ = 5 / 4` (so `1 < γ < 2`), patience
`![1, 2]`, starting distribution `![3 / 64, 1 / 32]`, horizon `N = 1`
and the explicit equilibrium with return `32`, saving rates
`![1 / 3, 1 / 2]`, aggregate saving `1 / 32` and date-`1` distribution
`![1 / 2, 1 / 2]`.
Every hypothesis is checked, this equilibrium is verified, and the
headline is applied against an arbitrary second equilibrium with
positive returns. -/
theorem witness_unique_noissuance :
    (1 < (5 / 4 : ℝ)) ∧ ((5 / 4 : ℝ) < 2) ∧
    (∀ h : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) h) ∧ (∀ h : Fin 2, 0 ≤ (![3 / 64, 1 / 32] : Fin 2 → ℝ) h) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![3 / 64, 1 / 32] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![3 / 64, 1 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
    ∀ (x' : ℕ → Fin 2 → ℝ) (Q' : ℕ → ℝ),
      IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![3 / 64, 1 / 32] : Fin 2 → ℝ) 1
        x' Q' →
      (∀ t : ℕ, t < 1 → 0 < Q' t) →
      (∀ t : ℕ, t < 1 → (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t = Q' t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![3 / 64, 1 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) t = x' t := by
  have hex : ex (5 / 4 : ℝ) = -1 / 5 := by norm_num [ex]
  have hpow : (32 : ℝ) ^ (-1 / 5 : ℝ) = 1 / 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (-1 / 5) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hsav : savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0 =
      (![1 / 3, 1 / 2] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 2] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (2 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (2 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 2] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hE : IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ)
      (![3 / 64, 1 / 32] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![3 / 64, 1 / 32] : Fin 2 → ℝ) else (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0) (![3 / 64, 1 / 32] : Fin 2 → ℝ)
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (32 : ℝ) = 1 / B (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0)
        (![3 / 64, 1 / 32] : Fin 2 → ℝ)
      rw [hsav]
      norm_num [B, Fin.sum_univ_two]
  have hQ : ∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t :=
    fun t ht => by interval_cases t <;> norm_num
  refine ⟨by norm_num, by norm_num, fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, hE, hQ, fun x' Q' hE' hQ' => ?_⟩
  exact unique_noissuance (2 : ℝ) (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![3 / 64, 1 / 32] : Fin 2 → ℝ) (by norm_num) (by norm_num)
    (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) 1 _ x' _ Q' hE hE' hQ hQ'

/-- NEGATIVE for `unique_noissuance`, dropping the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h`. The same economy with signed starting
distribution `![69 / 4, -183 / 16]` satisfies every other hypothesis
and has two equilibria with positive returns: return `32` with saving
rates `![1 / 3, 1 / 2]` and aggregate saving `1 / 32`, and return `1`
with saving rates `![1 / 2, 2 / 3]` and aggregate saving `1`. So uniqueness of the return fails. -/
theorem unique_noissuance_NEGATIVE :
    (1 < (5 / 4 : ℝ)) ∧ ((5 / 4 : ℝ) < 2) ∧
    (∀ h : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) h) ∧ ¬ (∀ h : Fin 2, 0 ≤ (![69 / 4, -183 / 16] : Fin 2 → ℝ) h) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![69 / 8, -61 / 8] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) ∧
    IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![184, -183] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
    ¬ ((∀ t : ℕ, t < 1 → (fun _ : ℕ => (1 : ℝ)) t = (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![69 / 8, -61 / 8] : Fin 2 → ℝ)) t = (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![184, -183] : Fin 2 → ℝ)) t) := by
  have hex : ex (5 / 4 : ℝ) = -1 / 5 := by norm_num [ex]
  have hpow : (32 : ℝ) ^ (-1 / 5 : ℝ) = 1 / 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (-1 / 5) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hsavB : savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0 =
      (![1 / 2, 2 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (1 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (1 : ℝ) * (1 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 2, 2 / 3] : Fin 2 → ℝ) 0
      norm_num [hex]
    · show (2 : ℝ) * (1 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (2 : ℝ) * (1 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 2, 2 / 3] : Fin 2 → ℝ) 1
      norm_num [hex]
  have hEB : IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ)
      (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![69 / 8, -61 / 8] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![69 / 8, -61 / 8] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0) (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavB]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (1 : ℝ) = 1 / B (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun _ : ℕ => (1 : ℝ)) 0)
        (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavB]
      norm_num [B, Fin.sum_univ_two]
  have hsavA : savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0 =
      (![1 / 3, 1 / 2] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 2] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (2 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (2 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 2] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hEA : IsEqN (0 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ)
      (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![184, -183] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![184, -183] : Fin 2 → ℝ) = T (0 : ℝ) 2 (6 / 7)
        (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0) (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavA]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (32 : ℝ) = 1 / B (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0)
        (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavA]
      norm_num [B, Fin.sum_univ_two]
  refine ⟨by norm_num, by norm_num, fun h => by fin_cases h <;> norm_num,
    fun h => by have h1 := h 1; norm_num at h1, hEB, hEA,
    fun t ht => by interval_cases t <;> norm_num,
    fun t ht => by interval_cases t <;> norm_num, fun h => ?_⟩
  have h0 := h.1 0 (by norm_num)
  norm_num at h0

end PathUniquenessNoIssuance

#print axioms PathUniquenessNoIssuance.unique_fix
#print axioms PathUniquenessNoIssuance.unique_fix_common
#print axioms PathUniquenessNoIssuance.tail
#print axioms PathUniquenessNoIssuance.prod_sav
#print axioms PathUniquenessNoIssuance.aggregate
#print axioms PathUniquenessNoIssuance.eq_to_fix
#print axioms PathUniquenessNoIssuance.from_rho
#print axioms PathUniquenessNoIssuance.unique_noissuance
#print axioms PathUniquenessNoIssuance.witness_unique_noissuance
#print axioms PathUniquenessNoIssuance.unique_noissuance_NEGATIVE
#print axioms PathUniquenessNoIssuance.unique_noissuance_common
