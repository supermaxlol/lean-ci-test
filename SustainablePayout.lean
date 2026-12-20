import Mathlib

/-! Stage 801: the payout share chosen, not supplied.

Stages 787–800 run the fund on a SUPPLIED payout share `ρ`. Here `ρ` is chosen by the fund's own members. The fund
keeps the share `(1 − ρ)(1 − κ)` of its balance each date (787: payout `ρ`, claims cap `κ`) and receives an inflow
`I > 0` (contributions plus dividends; 788). Write `q(ρ) = κ + ρ(1 − κ) = 1 − (1 − ρ)(1 − κ)`.

(i)   `fund_fixed`, `fund_unique`: the recursion `B' = (1 − ρ)(1 − κ) B + I` has exactly one fixed point,
      the steady fund `B*(ρ) = I / q(ρ)`.
(ii)  `path_gap`, `path_tendsto`: from any starting balance the fund converges to `B*(ρ)`, with the exact gap
      `B_t − B* = ((1 − ρ)(1 − κ))^t (B₀ − B*)`.
(iii) `fund_anti`, `pay_mono`: a higher payout share lowers the steady fund strictly, and raises the steady payout
      flow `P(ρ) = ρ B*(ρ) = ρ I / q(ρ)` strictly (when `κ > 0`).
(iv)  `feasible_iff`: with a reserve target `T > 0` (the balance the fund must hold for claims) attainable at all
      (`T κ ≤ I`), the payout shares that keep the steady fund at or above `T` are exactly `[0, ρ*]`, with
      `ρ* = min(1, (I − T κ) / (T (1 − κ)))`.
(v)   `best_payout`: `ρ*` gives the largest steady payout among the shares that meet the target, and is the ONLY
      share that does.
(vi)  `unanimous`: every member's reserve income is `ω_h P(ρ)`, so every member with `ω_h > 0` ranks the
      target-meeting shares the same way and puts `ρ*` strictly first. No vote can split: the payout rule is
      chosen unanimously by the members.

Sharp: the target `T` is supplied (it is the claims coverage the members require; it is not derived here), and the
inflow `I` is held fixed (in the full model it depends on contributions and on production, Stages 788 and 796).
The choice criterion is "largest steady payout subject to the reserve target"; it is not a welfare optimum. -/
noncomputable section

namespace SustainablePayout

/-- The steady fund under payout share `ρ`, claims share `κ`, and inflow `I`. -/
def fund (κ I ρ : ℝ) : ℝ := I / (κ + ρ * (1 - κ))

/-- The steady payout flow. -/
def pay (κ I ρ : ℝ) : ℝ := ρ * fund κ I ρ

/-- The fund path from `B₀`. -/
def path (κ I ρ B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | n + 1 => (1 - ρ) * (1 - κ) * path κ I ρ B₀ n + I

/-- The best target-meeting payout share. -/
def best (κ I T : ℝ) : ℝ := min 1 ((I - T * κ) / (T * (1 - κ)))

variable {κ I ρ : ℝ}

theorem den_pos (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) : 0 < κ + ρ * (1 - κ) := by
  have : 0 ≤ ρ * (1 - κ) := mul_nonneg hρ (by linarith)
  linarith

theorem keep_eq (κ ρ : ℝ) : (1 - ρ) * (1 - κ) = 1 - (κ + ρ * (1 - κ)) := by ring

theorem den_mul_fund (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) :
    (κ + ρ * (1 - κ)) * fund κ I ρ = I :=
  mul_div_cancel₀ I (den_pos hκ0 hκ1 hρ).ne'

/-- (i) The steady fund is a fixed point. -/
theorem fund_fixed (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) :
    (1 - ρ) * (1 - κ) * fund κ I ρ + I = fund κ I ρ := by
  have h := den_mul_fund (I := I) hκ0 hκ1 hρ
  rw [keep_eq]
  have e : (1 - (κ + ρ * (1 - κ))) * fund κ I ρ + I
      = fund κ I ρ - (κ + ρ * (1 - κ)) * fund κ I ρ + I := by ring
  rw [e, h]
  ring

/-- (i) and it is the only one. -/
theorem fund_unique (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) {B : ℝ}
    (hB : (1 - ρ) * (1 - κ) * B + I = B) : B = fund κ I ρ := by
  have hq := den_pos hκ0 hκ1 hρ
  unfold fund
  rw [eq_div_iff hq.ne']
  rw [keep_eq] at hB
  linarith [show (1 - (κ + ρ * (1 - κ))) * B = B - B * (κ + ρ * (1 - κ)) by ring]

/-- (ii) The exact gap to the steady fund. -/
theorem path_gap (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (B₀ : ℝ) (n : ℕ) :
    path κ I ρ B₀ n - fund κ I ρ = ((1 - ρ) * (1 - κ)) ^ n * (B₀ - fund κ I ρ) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
      have hf := fund_fixed (I := I) hκ0 hκ1 hρ
      calc path κ I ρ B₀ (n + 1) - fund κ I ρ
          = (1 - ρ) * (1 - κ) * (path κ I ρ B₀ n - fund κ I ρ) := by
            simp only [path]; linarith
        _ = ((1 - ρ) * (1 - κ)) ^ (n + 1) * (B₀ - fund κ I ρ) := by rw [ih]; ring

/-- (ii) Convergence from any starting balance. -/
theorem path_tendsto (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (B₀ : ℝ) :
    Filter.Tendsto (path κ I ρ B₀) Filter.atTop (nhds (fund κ I ρ)) := by
  have hc0 : 0 ≤ (1 - ρ) * (1 - κ) := mul_nonneg (by linarith) (by linarith)
  have hc1 : (1 - ρ) * (1 - κ) < 1 := by
    rw [keep_eq]; linarith [den_pos hκ0 hκ1 hρ0]
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
    (B₀ - fund κ I ρ)).const_add (fund κ I ρ)
  rw [zero_mul, add_zero] at h
  refine h.congr (fun n => ?_)
  have := path_gap (I := I) hκ0 hκ1 hρ0 B₀ n
  linarith

/-- (iii) A higher payout share lowers the steady fund. -/
theorem fund_anti (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁)
    (h12 : ρ₁ < ρ₂) : fund κ I ρ₂ < fund κ I ρ₁ := by
  have hq1 := den_pos hκ0 hκ1 h1
  have hq2 := den_pos hκ0 hκ1 (h1.trans h12.le)
  unfold fund
  rw [div_lt_div_iff₀ hq2 hq1]
  have := mul_pos (mul_pos hI (sub_pos.2 h12)) (sub_pos.2 hκ1)
  nlinarith [this]

/-- (iii) and raises the steady payout flow. -/
theorem pay_mono (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁)
    (h12 : ρ₁ < ρ₂) : pay κ I ρ₁ < pay κ I ρ₂ := by
  have hq1 := den_pos hκ0 hκ1 h1
  have hq2 := den_pos hκ0 hκ1 (h1.trans h12.le)
  unfold pay fund
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hq1 hq2]
  have := mul_pos (mul_pos hI hκ0) (sub_pos.2 h12)
  nlinarith [this]

theorem pay_le (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁)
    (h12 : ρ₁ ≤ ρ₂) : pay κ I ρ₁ ≤ pay κ I ρ₂ := by
  rcases eq_or_lt_of_le h12 with h | h
  · rw [h]
  · exact (pay_mono hκ0 hκ1 hI h1 h).le

theorem target_iff (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (T : ℝ) :
    T ≤ fund κ I ρ ↔ T * (κ + ρ * (1 - κ)) ≤ I :=
  le_div_iff₀ (den_pos hκ0 hκ1 hρ)

/-- (iv) The target-meeting shares are exactly `[0, ρ*]`. -/
theorem feasible_iff (hκ0 : 0 < κ) (hκ1 : κ < 1) {T : ℝ} (hT : 0 < T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    T ≤ fund κ I ρ ↔ ρ ≤ best κ I T := by
  have hTa : 0 < T * (1 - κ) := mul_pos hT (by linarith)
  rw [target_iff hκ0 hκ1 hρ0, best, le_min_iff, le_div_iff₀ hTa]
  constructor
  · intro h
    exact ⟨hρ1, by linarith [show T * (κ + ρ * (1 - κ)) = T * κ + ρ * (T * (1 - κ)) by ring]⟩
  · rintro ⟨-, h⟩
    linarith [show T * (κ + ρ * (1 - κ)) = T * κ + ρ * (T * (1 - κ)) by ring]

theorem best_mem (hκ1 : κ < 1) {T : ℝ} (hT : 0 < T) (hTI : T * κ ≤ I) :
    0 ≤ best κ I T ∧ best κ I T ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (by linarith) (mul_pos hT (by linarith)).le), min_le_left _ _⟩

/-- (v) `ρ*` meets the target, gives the largest steady payout among the shares that do, and is the only
share that attains it; every share above `ρ*` misses the target. -/
theorem best_payout (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) {T : ℝ} (hT : 0 < T) (hTI : T * κ ≤ I) :
    T ≤ fund κ I (best κ I T) ∧
    (∀ ρ, 0 ≤ ρ → ρ ≤ 1 → T ≤ fund κ I ρ → pay κ I ρ ≤ pay κ I (best κ I T)) ∧
    (∀ ρ, 0 ≤ ρ → ρ ≤ 1 → T ≤ fund κ I ρ → pay κ I ρ = pay κ I (best κ I T) → ρ = best κ I T) ∧
    (∀ ρ, best κ I T < ρ → ρ ≤ 1 → fund κ I ρ < T) := by
  obtain ⟨hb0, hb1⟩ := best_mem hκ1 hT hTI
  refine ⟨(feasible_iff hκ0 hκ1 hT hb0 hb1).2 le_rfl, ?_, ?_, ?_⟩
  · intro ρ h0 h1 hf
    exact pay_le hκ0 hκ1 hI h0 ((feasible_iff hκ0 hκ1 hT h0 h1).1 hf)
  · intro ρ h0 h1 hf he
    rcases eq_or_lt_of_le ((feasible_iff hκ0 hκ1 hT h0 h1).1 hf) with h | h
    · exact h
    · exact absurd he (pay_mono hκ0 hκ1 hI h0 h).ne
  · intro ρ hlt h1
    have h0 : 0 ≤ ρ := hb0.trans hlt.le
    exact lt_of_not_ge (fun hf => absurd ((feasible_iff hκ0 hκ1 hT h0 h1).1 hf) (not_le.2 hlt))

/-- (vi) Unanimity: every member with a positive fund share ranks the target-meeting shares by its own reserve
income `ω_h P(ρ)` exactly as by `P`, so all of them put `ρ*` strictly first. -/
theorem unanimous {Hh : Type*} (ω : Hh → ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hI : 0 < I) {T : ℝ} (hT : 0 < T)
    (hTI : T * κ ≤ I) (h : Hh) (hω : 0 < ω h) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hf : T ≤ fund κ I ρ) (hne : ρ ≠ best κ I T) :
    ω h * pay κ I ρ < ω h * pay κ I (best κ I T) := by
  obtain ⟨-, hle, huniq, -⟩ := best_payout hκ0 hκ1 hI hT hTI
  have hlt : pay κ I ρ < pay κ I (best κ I T) :=
    lt_of_le_of_ne (hle ρ h0 h1 hf) (fun he => hne (huniq ρ h0 h1 hf he))
  exact mul_lt_mul_of_pos_left hlt hω

#print axioms SustainablePayout.fund_fixed
#print axioms SustainablePayout.fund_unique
#print axioms SustainablePayout.path_gap
#print axioms SustainablePayout.path_tendsto
#print axioms SustainablePayout.fund_anti
#print axioms SustainablePayout.pay_mono
#print axioms SustainablePayout.feasible_iff
#print axioms SustainablePayout.best_payout
#print axioms SustainablePayout.unanimous


/-- Batch H witness and composition: claims share `κ = 1 / 4`, inflow
`3` and reserve target `4`. `best_payout` is applied at these numbers,
and `unanimous` compares a member with unit share at payout share `0`
against the best share. Kappa remains a supplied rule parameter here.
Its level is not pinned by this witness. -/
theorem best_payout_witness_composition :
    (4 : ℝ) ≤ fund (1 / 4) 3 (best (1 / 4) 3 4) ∧
      (fun _ : Unit => (1 : ℝ)) () * pay (1 / 4) 3 0 <
        (fun _ : Unit => (1 : ℝ)) () * pay (1 / 4) 3 (best (1 / 4) 3 4) := by
  have hbest := best_payout (κ := 1 / 4) (I := 3) (T := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hbest.1, ?_⟩
  have hne : (0 : ℝ) ≠ best (1 / 4) 3 4 := by
    unfold best
    norm_num
  exact unanimous (fun _ : Unit => 1) (κ := 1 / 4) (I := 3) (T := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    () one_pos 0 le_rfl (by norm_num) (by
      unfold fund
      norm_num) hne

/-- Batch H NEGATIVE: dropping target attainability `T * κ <= I` in
the same fund model, target `16` with `κ = 1 / 4` and inflow `3` is
met by no payout share in `[0, 1]`. Kappa is still supplied, not pinned. -/
theorem unattainable_target_NEGATIVE :
    ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ (16 : ℝ) ≤ fund (1 / 4) 3 ρ := by
  rintro ⟨ρ, hρ0, hρ1, hfund⟩
  have hle := (feasible_iff (κ := 1 / 4) (I := 3) (ρ := ρ) (T := 16)
    (by norm_num) (by norm_num) (by norm_num) hρ0 hρ1).1 hfund
  unfold best at hle
  norm_num at hle
  linarith

#print axioms SustainablePayout.best_payout_witness_composition
#print axioms SustainablePayout.unattainable_target_NEGATIVE

end SustainablePayout
