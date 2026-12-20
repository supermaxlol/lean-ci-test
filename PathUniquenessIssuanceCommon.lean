import PathUniquenessNoIssuance

/-!
# Stage 392: path uniqueness with issuance, common patience, every `γ > 1`

Stage 389 (`PathUniquenessNoIssuance.lean`) proved uniqueness of the equilibrium path of the
stage 364 model at every horizon for `g = 0` (no issuance), either with common patience (every
`γ > 1`) or with heterogeneous patience and `1 < γ < 2`. With issuance (`g > 0`) every case was
open. This file settles the **common-patience** case with issuance.

## What is proved

* `sum_T`: whatever the savings rates, aggregate wealth after the transition is the constant
  `X̄ = (amp g σ + |H| g σ c) / (1 + g)`. Issuance adds `g σ c` to every household, and the
  savings shares `s_h x_h / B` sum to one.
* `eq_to_fixC` (exact reduction). With common patience `b h = β`, every household has the same
  savings rate `s_t`, so aggregate savings is `B_t = s_t · X_t`, where `X_0 = Σ x0` and
  `X_t = X̄` for `t ≥ 1` do not depend on prices. Hence, for `1 ≤ t ≤ N`,
  `ρ t = (C t · S(t))^((γ-1)/γ)`, with `C t = X_0 ⋯ X_{t-1}` fixed by the data and
  `S(t) = (Σ_{k≥t} β^k ρ_k) / (Σ_{k≥0} β^k ρ_k)`.
* `unique_fixC` (abstract): the system `ρ t = (C t · S(t))^κ`, `ρ 0 = 1`, with `C t > 0`, has at
  most one positive solution for every `0 < κ < 1`. The constants `C t` cancel in the ratio of
  two solutions, so the stage 389 sup/inf argument goes through unchanged.
* `unique_issuance_common`: in the stage 364 model with **any** `g, σ, c` (issuance allowed),
  every `γ > 1`, any number of households sharing one patience `β ≥ 0`, any two equilibria
  with positive returns have the same returns at every date `t < N` and the same wealth
  distributions at every date `t ≤ N`.

## Limits (stated honestly)

* Common patience only (this includes one household). Heterogeneous patience with `g > 0` stays
  open for every `γ > 1`. Numerically the stage 389 bound used for `1 < γ < 2` fails once
  `g > 0`: the price ratio can exceed `max φ / min φ` by about 5% (numerical check, not part of the proof).
* Uniqueness only; existence is stage 364.
* Positive returns are assumed of both equilibria (`Q t > 0` for `t < N`), as in stages 383,
  387 and 389. No sign conditions on `g`, `σ`, `c` or `x0` are needed beyond that.
* Classical-style argument. The reduction was found by hand and checked numerically before being
  formalised. The Lean proof does not depend on that check.
-/

noncomputable section

open Finset PathUniquenessNoIssuance

namespace PathUniquenessIssuanceCommon

variable {H : Type*} [Fintype H]

/-! ## Part I: the abstract system `ρ t = (C t · S(t)) ^ κ` -/

/-- Share of the common tail from date `t`. -/
def Sh (N : ℕ) (c₀ : ℕ → ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ := Tc N c₀ ρ t / Tc N c₀ ρ 0

def IsFixC (N : ℕ) (C : ℕ → ℝ) (c₀ : ℕ → ℝ) (κ : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ρ 0 = 1 ∧ (∀ k ≤ N, 0 < ρ k) ∧ ∀ t, 1 ≤ t → t ≤ N → ρ t = (C t * Sh N c₀ ρ t) ^ κ

section abstract

variable {N : ℕ} {c₀ : ℕ → ℝ}

theorem Sh_nonneg (hc : ∀ k, 0 ≤ c₀ k) (ρ : ℕ → ℝ) (hρ : ∀ k ≤ N, 0 < ρ k) (t : ℕ) :
    0 ≤ Sh N c₀ ρ t :=
  div_nonneg (Tc_nonneg hc ρ hρ t) (Tc_nonneg hc ρ hρ 0)

theorem Sh_le (hc : ∀ k, 0 ≤ c₀ k) (ρ ρ' : ℕ → ℝ) (M E : ℝ) (hE0 : 0 < E)
    (hE : Tc N c₀ ρ' 0 = E * Tc N c₀ ρ 0) (h0 : 0 < Tc N c₀ ρ 0)
    (hM : ∀ k ≤ N, ρ' k ≤ M * ρ k) (t : ℕ) :
    Sh N c₀ ρ' t ≤ M / E * Sh N c₀ ρ t := by
  unfold Sh
  rw [hE]
  calc Tc N c₀ ρ' t / (E * Tc N c₀ ρ 0) ≤ M * Tc N c₀ ρ t / (E * Tc N c₀ ρ 0) :=
        div_le_div_of_nonneg_right (Tc_le hc ρ ρ' M hM t) (mul_pos hE0 h0).le
    _ = M / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) := by ring

theorem le_Sh (hc : ∀ k, 0 ≤ c₀ k) (ρ ρ' : ℕ → ℝ) (m E : ℝ) (hE0 : 0 < E)
    (hE : Tc N c₀ ρ' 0 = E * Tc N c₀ ρ 0) (h0 : 0 < Tc N c₀ ρ 0)
    (hm : ∀ k ≤ N, m * ρ k ≤ ρ' k) (t : ℕ) :
    m / E * Sh N c₀ ρ t ≤ Sh N c₀ ρ' t := by
  unfold Sh
  rw [hE]
  calc m / E * (Tc N c₀ ρ t / Tc N c₀ ρ 0) = m * Tc N c₀ ρ t / (E * Tc N c₀ ρ 0) := by ring
    _ ≤ Tc N c₀ ρ' t / (E * Tc N c₀ ρ 0) :=
        div_le_div_of_nonneg_right (le_Tc hc ρ ρ' m hm t) (mul_pos hE0 h0).le

/-- **Uniqueness for every `0 < κ < 1`, common weights, any positive date constants `C t`.** -/
theorem unique_fixC (hc : ∀ k, 0 ≤ c₀ k) (hc0 : 0 < c₀ 0) {C : ℕ → ℝ}
    (hC : ∀ t, 1 ≤ t → t ≤ N → 0 < C t)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ < 1) (ρ ρ' : ℕ → ℝ)
    (hf : IsFixC N C c₀ κ ρ) (hf' : IsFixC N C c₀ κ ρ') :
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
  have keyM : M ≤ (M / E) ^ κ := by
    by_cases hk0 : kM = 0
    · have : M = 1 := by rw [hMd, hk0, hφ0]
      rw [this] at hEM ⊢
      exact Real.one_le_rpow ((le_div_iff₀ hE0).mpr (by linarith)) hκ0.le
    · have e := he' kM (by omega) hkM
      have e0 := he kM (by omega) hkM
      have hCk := hC kM (by omega) hkM
      have hb : ρ' kM ≤ (M / E) ^ κ * ρ kM := by
        calc ρ' kM = (C kM * Sh N c₀ ρ' kM) ^ κ := e
          _ ≤ (C kM * (M / E * Sh N c₀ ρ kM)) ^ κ :=
            Real.rpow_le_rpow (mul_nonneg hCk.le (Sh_nonneg hc ρ' hρ' kM))
              (mul_le_mul_of_nonneg_left (Sh_le hc ρ ρ' M E hE0 hE hT0 hM kM) hCk.le) hκ0.le
          _ = (M / E) ^ κ * ρ kM := by
            rw [show C kM * (M / E * Sh N c₀ ρ kM) = M / E * (C kM * Sh N c₀ ρ kM) by ring,
              Real.mul_rpow (div_nonneg hM0.le hE0.le)
                (mul_nonneg hCk.le (Sh_nonneg hc ρ hρ kM)), ← e0]
      rw [hMk] at hb
      exact le_of_mul_le_mul_right hb (hρ kM hkM)
  have keym : (m / E) ^ κ ≤ m := by
    by_cases hk0 : km = 0
    · have : m = 1 := by rw [hmd, hk0, hφ0]
      rw [this] at hmE ⊢
      exact Real.rpow_le_one (div_nonneg zero_le_one hE0.le) ((div_le_one hE0).mpr hmE) hκ0.le
    · have e := he' km (by omega) hkm
      have e0 := he km (by omega) hkm
      have hCk := hC km (by omega) hkm
      have hb : (m / E) ^ κ * ρ km ≤ ρ' km := by
        calc (m / E) ^ κ * ρ km = (C km * (m / E * Sh N c₀ ρ km)) ^ κ := by
              rw [show C km * (m / E * Sh N c₀ ρ km) = m / E * (C km * Sh N c₀ ρ km) by ring,
                Real.mul_rpow (div_nonneg hm0.le hE0.le)
                  (mul_nonneg hCk.le (Sh_nonneg hc ρ hρ km)), ← e0]
          _ ≤ (C km * Sh N c₀ ρ' km) ^ κ :=
            Real.rpow_le_rpow
              (mul_nonneg hCk.le (mul_nonneg (div_nonneg hm0.le hE0.le) (Sh_nonneg hc ρ hρ km)))
              (mul_le_mul_of_nonneg_left (le_Sh hc ρ ρ' m E hE0 hE hT0 hm km) hCk.le) hκ0.le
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

/-! ## Part II: the stage 364 model with issuance -/

/-- Aggregate wealth after any transition. -/
theorem sum_T (g σ c : ℝ) (s x : H → ℝ) (hB : B s x ≠ 0) :
    ∑ h, T g σ c s x h = (amp g σ + Fintype.card H * (g * σ * c)) / (1 + g) := by
  have h1 : ∑ h, s h * x h / B s x = 1 := by
    rw [← Finset.sum_div]; exact div_self hB
  unfold T
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp

/-- Aggregate wealth at date `t`, fixed by the data. -/
def Xf (g σ c : ℝ) (x0 : H → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then ∑ h, x0 h else (amp g σ + Fintype.card H * (g * σ * c)) / (1 + g)

/-- The common savings rate when every household has patience `β`. -/
def sv (γ β : ℝ) (N : ℕ) (Q : ℕ → ℝ) (t : ℕ) : ℝ :=
  F β (rr γ Q) (N - t) t / (1 + F β (rr γ Q) (N - t) t)

theorem Bp_pos (g σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    ∀ t < N, 0 < Bp γ b N Q x t := by
  intro t ht
  have := (he.2 t ht).2
  have h1 : 0 < 1 / Bp γ b N Q x t := by rw [Bp, ← this]; exact hQ t ht
  exact one_div_pos.mp h1

theorem total (g σ c γ : ℝ) (b x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    ∀ t ≤ N, ∑ h, x t h = Xf g σ c x0 t := by
  intro t ht
  cases t with
  | zero => simp [Xf, he.1]
  | succ t =>
    rw [(he.2 t (by omega)).1, sum_T g σ c _ _ (Bp_pos g σ c γ b x0 N x Q he hQ t (by omega)).ne']
    simp [Xf]

theorem Bp_common (g σ c γ β : ℝ) (x0 : H → ℝ) (N : ℕ) (x : ℕ → H → ℝ) (Q : ℕ → ℝ)
    (he : IsEqN g σ c γ (fun _ => β) x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    ∀ t < N, Bp γ (fun _ => β) N Q x t = sv γ β N Q t * Xf g σ c x0 t := by
  intro t ht
  rw [← total g σ c γ _ x0 N x Q he hQ t ht.le]
  unfold Bp B
  rw [Finset.mul_sum]
  rfl

theorem Xf_pos (g σ c γ β : ℝ) (x0 : H → ℝ) (hβ : 0 ≤ β) (N : ℕ) (x : ℕ → H → ℝ)
    (Q : ℕ → ℝ) (he : IsEqN g σ c γ (fun _ => β) x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    ∀ t < N, 0 < Xf g σ c x0 t := by
  intro t ht
  have hr : ∀ j < N, 0 < rr γ Q j := fun j hj => Real.rpow_pos_of_pos (hQ j hj) _
  have hF := F_nonneg hβ (rr γ Q) (N - t) t (fun j _ h2 => (hr j (by omega)).le)
  have hs : 0 ≤ sv γ β N Q t := div_nonneg hF (by linarith)
  have hp := Bp_pos g σ c γ _ x0 N x Q he hQ t ht
  rw [Bp_common g σ c γ β x0 N x Q he hQ t ht] at hp
  exact pos_of_mul_pos_right hp hs

/-- **Exact reduction with issuance, common patience.** -/
theorem eq_to_fixC (g σ c γ β : ℝ) (x0 : H → ℝ) (hβ : 0 ≤ β) (N : ℕ) (x : ℕ → H → ℝ)
    (Q : ℕ → ℝ) (he : IsEqN g σ c γ (fun _ => β) x0 N x Q) (hQ : ∀ t < N, 0 < Q t) :
    IsFixC N (fun t => ∏ j ∈ range t, Xf g σ c x0 j) (fun k => β ^ k) ((γ - 1) / γ)
      (rho (rr γ Q)) := by
  have hr : ∀ j < N, 0 < rr γ Q j := fun j hj => Real.rpow_pos_of_pos (hQ j hj) _
  have hBpos := Bp_pos g σ c γ _ x0 N x Q he hQ
  refine ⟨by simp [rho], fun k hk => Finset.prod_pos fun j hj => hr j (by
    have := Finset.mem_range.mp hj; omega), ?_⟩
  intro t _ htN
  -- product of the common savings rates is the tail share
  have hA0 := (ann_pos hβ (rr γ Q) (N := N) (t := 0) fun j hj => (hr j hj).le).ne'
  have hsv : ∏ j ∈ range t, sv γ β N Q j = Sh N (fun k => β ^ k) (rho (rr γ Q)) t := by
    unfold Sh
    rw [← tail β (rr γ Q) N (N - t) t (by omega), ← tail β (rr γ Q) N N 0 (by omega),
      eq_div_iff (by simpa [rho] using hA0)]
    rw [← prod_sav (H := Unit) γ (fun _ => β) (fun _ => hβ) N Q (fun j hj => (hr j hj).le) ()
      t htN]
    simp [rho, sv, savN]
  have hP : ∏ j ∈ range t, Bp γ (fun _ => β) N Q x j =
      (∏ j ∈ range t, Xf g σ c x0 j) * Sh N (fun k => β ^ k) (rho (rr γ Q)) t := by
    rw [Finset.prod_congr rfl (fun j hj => Bp_common g σ c γ β x0 N x Q he hQ j (by
      have := Finset.mem_range.mp hj; omega)), Finset.prod_mul_distrib, hsv, mul_comm]
  have hρ : rho (rr γ Q) t = (∏ j ∈ range t, Bp γ (fun _ => β) N Q x j) ^ ((γ - 1) / γ) := by
    rw [← Real.finsetProd_rpow _ _ (fun j hj => (hBpos j (by
      have := Finset.mem_range.mp hj; omega)).le)]
    unfold rho
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < N := by have := Finset.mem_range.mp hj; omega
    rw [rr, (he.2 j hj').2, one_div]
    change (Bp γ (fun _ => β) N Q x j)⁻¹ ^ ex γ = _
    rw [Real.inv_rpow (hBpos j hj').le, ← Real.rpow_neg (hBpos j hj').le]
    congr 1
    unfold ex
    ring
  rw [hρ, hP]

/-! ## Part III: uniqueness in the model -/

theorem from_rhoG (g σ c γ : ℝ) (b x0 : H → ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (he' : IsEqN g σ c γ b x0 N x' Q')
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

/-- **Stage 392.** Issuance allowed (any `g`, `σ`, `c`), every `γ > 1`, any number of
households sharing one patience level `β ≥ 0` (in particular one household): any two equilibria
with positive returns coincide at every horizon `N`. -/
theorem unique_issuance_common (g σ c γ β : ℝ) (b x0 : H → ℝ) (hγ1 : 1 < γ)
    (hβ : 0 ≤ β) (hbβ : ∀ h, b h = β) (N : ℕ)
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : IsEqN g σ c γ b x0 N x Q) (he' : IsEqN g σ c γ b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t) :
    (∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t := by
  obtain rfl : b = fun _ => β := funext hbβ
  have hγ0 : 0 < γ := by linarith
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ : (γ - 1) / γ < 1 := by
    rw [div_lt_iff₀ hγ0]; linarith
  have hXp := Xf_pos g σ c γ β x0 hβ N x Q he hQ
  have hC : ∀ t, 1 ≤ t → t ≤ N → 0 < ∏ j ∈ range t, Xf g σ c x0 j := fun t _ ht =>
    Finset.prod_pos fun j hj => hXp j (by have := Finset.mem_range.mp hj; omega)
  apply from_rhoG g σ c γ _ x0 hγ0 (by linarith : γ ≠ 1) N x x' Q Q' he he' hQ hQ'
  exact unique_fixC (fun k => pow_nonneg hβ k) (by simp) hC _ hκ0 hκ _ _
    (eq_to_fixC g σ c γ β x0 hβ N x Q he hQ) (eq_to_fixC g σ c γ β x0 hβ N x' Q' he' hQ')

/-- Non-vacuity witness for `unique_issuance_common`: issuance `g = 1`, `σ = 2`, `c = 6 / 7`, `γ = 5 / 4`, common
patience `![1, 1]` with `β = 1`, starting distribution
`![3 / 64, 3 / 64]`, horizon `N = 1` and the explicit equilibrium with
return `32`, saving rates `![1 / 3, 1 / 3]`, aggregate saving `1 / 32`
and date-`1` distribution `![6 / 7, 6 / 7]`.
Every hypothesis is checked, this equilibrium is verified, and the
headline is applied against an arbitrary second equilibrium with
positive returns. -/
theorem witness_unique_issuance_common :
    (1 < (5 / 4 : ℝ)) ∧ (0 ≤ (1 : ℝ)) ∧
    (∀ h : Fin 2, (![1, 1] : Fin 2 → ℝ) h = 1) ∧
    IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 1] : Fin 2 → ℝ) (![3 / 64, 3 / 64] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![3 / 64, 3 / 64] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
    ∀ (x' : ℕ → Fin 2 → ℝ) (Q' : ℕ → ℝ),
      IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 1] : Fin 2 → ℝ) (![3 / 64, 3 / 64] : Fin 2 → ℝ) 1
        x' Q' →
      (∀ t : ℕ, t < 1 → 0 < Q' t) →
      (∀ t : ℕ, t < 1 → (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t = Q' t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![3 / 64, 3 / 64] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) t = x' t := by
  have hex : ex (5 / 4 : ℝ) = -1 / 5 := by norm_num [ex]
  have hpow : (32 : ℝ) ^ (-1 / 5 : ℝ) = 1 / 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (-1 / 5) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hsav : savN (5 / 4 : ℝ) (![1, 1] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0 =
      (![1 / 3, 1 / 3] : Fin 2 → ℝ) := by
    funext h
    fin_cases h
    · show (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 3] : Fin 2 → ℝ) 0
      norm_num [hex, hpow]
    · show (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0) /
          (1 + (1 : ℝ) * (32 : ℝ) ^ ex (5 / 4) * (1 + 0)) =
        (![1 / 3, 1 / 3] : Fin 2 → ℝ) 1
      norm_num [hex, hpow]
  have hE : IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 1] : Fin 2 → ℝ)
      (![3 / 64, 3 / 64] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![3 / 64, 3 / 64] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![6 / 7, 6 / 7] : Fin 2 → ℝ) = T (1 : ℝ) 2 (6 / 7)
        (savN (5 / 4 : ℝ) (![1, 1] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0) (![3 / 64, 3 / 64] : Fin 2 → ℝ)
      rw [hsav]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (32 : ℝ) = 1 / B (savN (5 / 4 : ℝ) (![1, 1] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0)
        (![3 / 64, 3 / 64] : Fin 2 → ℝ)
      rw [hsav]
      norm_num [B, Fin.sum_univ_two]
  have hQ : ∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t :=
    fun t ht => by interval_cases t <;> norm_num
  refine ⟨by norm_num, by norm_num, fun h => by fin_cases h <;> norm_num, hE, hQ, fun x' Q' hE' hQ' => ?_⟩
  exact unique_issuance_common (1 : ℝ) 2 (6 / 7) (5 / 4) 1 (![1, 1] : Fin 2 → ℝ) (![3 / 64, 3 / 64] : Fin 2 → ℝ) (by norm_num)
    (by norm_num) (fun h => by fin_cases h <;> norm_num) 1 _ x' _ Q'
    hE hE' hQ hQ'

/-- NEGATIVE for `unique_issuance_common`, dropping the named hypothesis
`hbβ : ∀ h, b h = β`. The same economy with heterogeneous
patience `![1, 2]` (so `b 1 ≠ β = 1`) and signed starting distribution
`![69 / 4, -183 / 16]` satisfies every other hypothesis and has two
equilibria with positive returns and the same date-`1` distribution
`![6 / 7, 6 / 7]`: return `32` with saving rates `![1 / 3, 1 / 2]` and
aggregate saving `1 / 32`, and return `1` with saving rates
`![1 / 2, 2 / 3]` and aggregate saving `1`. So uniqueness of the return fails. -/
theorem unique_issuance_common_NEGATIVE :
    (1 < (5 / 4 : ℝ)) ∧ (0 ≤ (1 : ℝ)) ∧
    ¬ (∀ h : Fin 2, (![1, 2] : Fin 2 → ℝ) h = 1) ∧
    IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) ∧
    IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ) (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1
      (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
    (∀ t : ℕ, t < 1 → 0 < (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
    ¬ ((∀ t : ℕ, t < 1 → (fun _ : ℕ => (1 : ℝ)) t = (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) t) ∧
      ∀ t : ℕ, t ≤ 1 → (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) t = (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) t) := by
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
  have hEB : IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ)
      (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun _ : ℕ => (1 : ℝ)) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![6 / 7, 6 / 7] : Fin 2 → ℝ) = T (1 : ℝ) 2 (6 / 7)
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
  have hEA : IsEqN (1 : ℝ) 2 (6 / 7) (5 / 4) (![1, 2] : Fin 2 → ℝ)
      (![69 / 4, -183 / 16] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (![69 / 4, -183 / 16] : Fin 2 → ℝ) else (![6 / 7, 6 / 7] : Fin 2 → ℝ)) (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) := by
    refine ⟨rfl, fun t ht => ?_⟩
    interval_cases t
    refine ⟨?_, ?_⟩
    · show (![6 / 7, 6 / 7] : Fin 2 → ℝ) = T (1 : ℝ) 2 (6 / 7)
        (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0) (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavA]
      funext h
      fin_cases h <;> norm_num [T, amp, B, Fin.sum_univ_two]
    · show (32 : ℝ) = 1 / B (savN (5 / 4 : ℝ) (![1, 2] : Fin 2 → ℝ) 1 (fun t : ℕ => if t = 0 then (32 : ℝ) else 1) 0)
        (![69 / 4, -183 / 16] : Fin 2 → ℝ)
      rw [hsavA]
      norm_num [B, Fin.sum_univ_two]
  refine ⟨by norm_num, by norm_num,
    fun h => by have h1 := h 1; norm_num at h1, hEB, hEA,
    fun t ht => by interval_cases t <;> norm_num,
    fun t ht => by interval_cases t <;> norm_num, fun h => ?_⟩
  have h0 := h.1 0 (by norm_num)
  norm_num at h0

end PathUniquenessIssuanceCommon

#print axioms PathUniquenessIssuanceCommon.unique_fixC
#print axioms PathUniquenessIssuanceCommon.sum_T
#print axioms PathUniquenessIssuanceCommon.total
#print axioms PathUniquenessIssuanceCommon.Xf_pos
#print axioms PathUniquenessIssuanceCommon.eq_to_fixC
#print axioms PathUniquenessIssuanceCommon.from_rhoG
#print axioms PathUniquenessIssuanceCommon.unique_issuance_common
#print axioms PathUniquenessIssuanceCommon.witness_unique_issuance_common
#print axioms PathUniquenessIssuanceCommon.unique_issuance_common_NEGATIVE
