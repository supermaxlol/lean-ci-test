import EZHorizonHist

/-! Stage 692 (draft): the infinite-horizon limit of 676's value coefficients (676/677 open item).

676: with `n` periods left the Epstein–Zin household's value is `A n · U W`, `A 0 = 1`,
`A (n+1) = (1 + kap (β A n) ρ m)^(1−ρ)`, and it consumes the fraction `1/(1 + kap (β A n) ρ m)` of wealth.
The recursion is nonlinear in `A`, but in `B = A^(1/(1−ρ)) = A^ψ` it is LINEAR:

  `B (n+1) = 1 + k · B n`,   `k = (β m^ρ)^(1/(1−ρ)) = (β m^ρ)^ψ`.

(i)   `B_succ`, `B_geom`: `B n = 1 + k + … + kⁿ`, so `A n = (1 + k + … + kⁿ)^(1−ρ)`.
(ii)  `rate_eq`: with `n+1` periods left the consumption fraction is exactly `1 / (1 + k + … + k^(n+1))`.
      For log-like `k = β` this is 670's `1/(1 + β a n)`.
(iii) `A_limit`, `rate_limit`: if `k < 1` then `A n → (1 − k)^(−(1−ρ))` and the consumption fraction → `1 − k`.
(iv)  `rate_vanish`: if `k ≥ 1` the value diverges and the consumption fraction is at most `1/(n+2)` → 0: no
      infinite-horizon value (the household postpones consumption indefinitely). So `k < 1`, i.e.
      `β m^ρ < 1`, is exactly the condition, settling 676's "small enough".
(v)   `BT_bound`, `rateT_floor`: with date-varying `m n` (677), if every `k n ≤ k̄ < 1` the coefficients stay bounded
      and the consumption fraction stays ≥ `1 − k̄` at every horizon: the infinite-horizon problem is well posed
      under time-varying prices too.

Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset Filter Topology

namespace EZLimit
open EISBox EZHorizon EZHorizonHist

/-- The growth factor of the linearised recursion. -/
def kk (ρ β m : ℝ) : ℝ := (β * m ^ ρ) ^ (1 / (1 - ρ))

/-- The linearised value coefficients. -/
def Bseq (ρ β m : ℝ) (n : ℕ) : ℝ := Aseq ρ β m n ^ (1 / (1 - ρ))

lemma kk_nonneg {ρ β m : ℝ} (hβ : 0 < β) (hm : 0 < m) : 0 ≤ kk ρ β m :=
  Real.rpow_nonneg (mul_pos hβ (Real.rpow_pos_of_pos hm ρ)).le _

lemma kap_split {ρ β m A : ℝ} (hβ : 0 < β) (hm : 0 < m) (hA : 0 < A) :
    kap (β * A) ρ m = kk ρ β m * A ^ (1 / (1 - ρ)) := by
  unfold kap kk
  rw [show β * A * m ^ ρ = (β * m ^ ρ) * A by ring,
    Real.mul_rpow (mul_pos hβ (Real.rpow_pos_of_pos hm ρ)).le hA.le]

lemma B_zero (ρ β m : ℝ) : Bseq ρ β m 0 = 1 := by
  unfold Bseq; show (1 : ℝ) ^ (1 / (1 - ρ)) = 1; exact Real.one_rpow _

/-- (i) The recursion is linear in `B`. -/
theorem B_succ {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    Bseq ρ β m (n + 1) = 1 + kk ρ β m * Bseq ρ β m n := by
  have hA := Aseq_pos (ρ := ρ) hβ hm n
  have hk := kap_pos (ρ := ρ) (mul_pos hβ hA) hm
  unfold Bseq
  show (nextA ρ β m (Aseq ρ β m n)) ^ (1 / (1 - ρ)) = _
  unfold nextA
  rw [← Real.rpow_mul (by linarith), show (1 - ρ) * (1 / (1 - ρ)) = 1 by
    field_simp [show (1 : ℝ) - ρ ≠ 0 by linarith], Real.rpow_one, kap_split hβ hm hA]

/-- (i) `B n` is the geometric sum. -/
theorem B_geom {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    Bseq ρ β m n = ∑ i ∈ range (n + 1), kk ρ β m ^ i := by
  induction n with
  | zero => rw [B_zero]; simp
  | succ n ih =>
    rw [B_succ hρ1 hβ hm, ih, sum_range_succ' (fun i => kk ρ β m ^ i) (n + 1), mul_sum]
    have : ∑ i ∈ range (n + 1), kk ρ β m * kk ρ β m ^ i =
        ∑ i ∈ range (n + 1), kk ρ β m ^ (i + 1) :=
      sum_congr rfl fun i _ => by ring
    rw [this, pow_zero]
    ring

lemma B_pos {ρ β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (n : ℕ) : 0 < Bseq ρ β m n :=
  Real.rpow_pos_of_pos (Aseq_pos hβ hm n) _

/-- (i) `A` from `B`. -/
lemma A_eq {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    Aseq ρ β m n = Bseq ρ β m n ^ (1 - ρ) := by
  unfold Bseq
  rw [← Real.rpow_mul (Aseq_pos hβ hm n).le, show 1 / (1 - ρ) * (1 - ρ) = 1 by
    field_simp [show (1 : ℝ) - ρ ≠ 0 by linarith], Real.rpow_one]

/-- The consumption fraction with `n + 1` periods left (676). -/
def rate (ρ β m : ℝ) (n : ℕ) : ℝ := 1 / (1 + kap (β * Aseq ρ β m n) ρ m)

/-- (ii) The consumption fraction is the reciprocal geometric sum. -/
theorem rate_eq {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    rate ρ β m n = 1 / Bseq ρ β m (n + 1) := by
  unfold rate
  rw [B_succ hρ1 hβ hm, kap_split hβ hm (Aseq_pos hβ hm n)]
  rfl

/-- (iii) The value coefficients converge when `k < 1`. -/
theorem B_limit {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (hk : kk ρ β m < 1) :
    Tendsto (Bseq ρ β m) atTop (𝓝 (1 - kk ρ β m)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one (kk_nonneg hβ hm) hk).tendsto_sum_nat
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h
  have he : Bseq ρ β m = fun n => ∑ i ∈ range (n + 1), kk ρ β m ^ i :=
    funext (B_geom hρ1 hβ hm)
  rw [he]
  exact h1

theorem A_limit {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (hk : kk ρ β m < 1) :
    Tendsto (Aseq ρ β m) atTop (𝓝 ((1 - kk ρ β m)⁻¹ ^ (1 - ρ))) := by
  have he : Aseq ρ β m = fun n => Bseq ρ β m n ^ (1 - ρ) := funext (A_eq hρ1 hβ hm)
  rw [he]
  exact (B_limit hρ1 hβ hm hk).rpow_const (Or.inr (by linarith))

/-- (iii) The consumption fraction tends to `1 − k`. -/
theorem rate_limit {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (hk : kk ρ β m < 1) :
    Tendsto (rate ρ β m) atTop (𝓝 (1 - kk ρ β m)) := by
  have he : rate ρ β m = fun n => (Bseq ρ β m (n + 1))⁻¹ := by
    funext n; rw [rate_eq hρ1 hβ hm, one_div]
  rw [he]
  have hB := (tendsto_add_atTop_iff_nat 1).2 (B_limit hρ1 hβ hm hk)
  have hne : (1 - kk ρ β m)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have := hB.inv₀ hne
  rwa [inv_inv] at this

/-- (iv) With `k ≥ 1` the coefficients grow at least linearly and the consumption fraction vanishes. -/
theorem B_ge {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (hk : 1 ≤ kk ρ β m) (n : ℕ) :
    (n : ℝ) + 1 ≤ Bseq ρ β m n := by
  rw [B_geom hρ1 hβ hm]
  have : ∑ i ∈ range (n + 1), (1 : ℝ) ≤ ∑ i ∈ range (n + 1), kk ρ β m ^ i :=
    sum_le_sum fun i _ => one_le_pow₀ hk
  simpa using this

theorem rate_vanish {ρ β m : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : 0 < m) (hk : 1 ≤ kk ρ β m)
    (n : ℕ) : rate ρ β m n ≤ 1 / ((n : ℝ) + 2) := by
  rw [rate_eq hρ1 hβ hm]
  have h := B_ge hρ1 hβ hm hk (n + 1)
  push_cast at h
  apply one_div_le_one_div_of_le (by positivity)
  linarith

/-! (v) Date-varying prices (677). -/

/-- Linearised coefficients with date-varying `m`. -/
def BT (ρ β : ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ := AseqT ρ β m n ^ (1 / (1 - ρ))

theorem BT_succ {ρ β : ℝ} {m : ℕ → ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : ∀ n, 0 < m n) (n : ℕ) :
    BT ρ β m (n + 1) = 1 + kk ρ β (m n) * BT ρ β m n := by
  have hA := AseqT_pos (ρ := ρ) hβ hm n
  have hk := kap_pos (ρ := ρ) (mul_pos hβ hA) (hm n)
  unfold BT
  show (nextA ρ β (m n) (AseqT ρ β m n)) ^ (1 / (1 - ρ)) = _
  unfold nextA
  rw [← Real.rpow_mul (by linarith), show (1 - ρ) * (1 / (1 - ρ)) = 1 by
    field_simp [show (1 : ℝ) - ρ ≠ 0 by linarith], Real.rpow_one, kap_split hβ (hm n) hA]

/-- (v) Bounded coefficients under a uniform bound `k n ≤ k̄ < 1`. -/
theorem BT_bound {ρ β kb : ℝ} {m : ℕ → ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : ∀ n, 0 < m n)
    (hkb0 : 0 ≤ kb) (hkb : kb < 1) (hk : ∀ n, kk ρ β (m n) ≤ kb) (n : ℕ) :
    0 < BT ρ β m n ∧ BT ρ β m n ≤ 1 / (1 - kb) := by
  have h1 : 0 < 1 - kb := by linarith
  induction n with
  | zero =>
    refine ⟨by unfold BT; exact Real.rpow_pos_of_pos (AseqT_pos hβ hm 0) _, ?_⟩
    unfold BT
    show (1 : ℝ) ^ (1 / (1 - ρ)) ≤ _
    rw [Real.one_rpow, le_div_iff₀ h1]; linarith
  | succ n ih =>
    refine ⟨by unfold BT; exact Real.rpow_pos_of_pos (AseqT_pos hβ hm _) _, ?_⟩
    rw [BT_succ hρ1 hβ hm]
    have hkn := kk_nonneg (ρ := ρ) hβ (hm n)
    have : kk ρ β (m n) * BT ρ β m n ≤ kb * (1 / (1 - kb)) :=
      mul_le_mul (hk n) ih.2 ih.1.le hkb0
    have e : 1 + kb * (1 / (1 - kb)) = 1 / (1 - kb) := by field_simp; ring
    linarith

/-- (v) The consumption fraction stays at least `1 − k̄` at every horizon. -/
theorem rateT_floor {ρ β kb : ℝ} {m : ℕ → ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) (hm : ∀ n, 0 < m n)
    (hkb0 : 0 ≤ kb) (hkb : kb < 1) (hk : ∀ n, kk ρ β (m n) ≤ kb) (n : ℕ) :
    1 - kb ≤ 1 / (1 + kap (β * AseqT ρ β m n) ρ (m n)) := by
  have hA := AseqT_pos (ρ := ρ) hβ hm n
  rw [kap_split hβ (hm n) hA]
  have hb := BT_bound hρ1 hβ hm hkb0 hkb hk (n + 1)
  rw [BT_succ hρ1 hβ hm] at hb
  unfold BT at hb
  have h1 : 0 < 1 - kb := by linarith
  rw [le_div_iff₀ hb.1, ← le_div_iff₀' h1]
  exact hb.2

end EZLimit

end

#print axioms EZLimit.rate_limit
#print axioms EZLimit.rate_vanish
#print axioms EZLimit.rateT_floor
