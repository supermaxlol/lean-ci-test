import Mathlib

/-! Stage 565 (draft): equilibria with issuance lie in a fixed box (open-problems finding 52 (ii)).

The stage-364 path with issuance, in the normal form of finding 45 (derived from stage 364 in Lean by stages 568–569;
this stage takes the normal form as its definition), reads for `t = 1..N`, with `ρ 0 = 1`, `p > 1`, `e ≥ 0`:

  `ρ t ^ p = ∑_h π h T_h(t)/T_h(0) + e ∑_{1 ≤ j < t} ρ j ^ p ∑_h T_h(t)/T_h(j)`,  `T_h(t) = ∑_{t ≤ k ≤ N} b_h^k ρ k`.

(i) `upper`: with `∑ π ≤ W`, every solution has `ρ t ^ p ≤ W (1 + e |H|)^(t-1)` (discrete Gronwall), so
    `ρ t ≤ M = max 1 W · (1 + e |H|)^N`.
(ii) `lower`, `lower_box`: every solution has `c ≤ ρ N ^ (p − 1)` and `c ρ N ≤ ρ t ^ p` for all `1 ≤ t ≤ N`, with a constant
     `c > 0` built from `π`, `b`, `N` and the upper bound only (not from the solution); hence
     `m ≤ ρ t` for all `1 ≤ t ≤ N` with `m = (c · c^(1/(p−1)))^(1/p) > 0`.

So for `e` in a bounded range all solutions lie in one compact box inside `(0, ∞)^N`: the compactness input of stage
564 (ii). Status: PROVED for the normal form. Stage 569 (`CohortNormalForm.box`) transfers the box to stage 364's
equilibria; the derivative step is stages 566 and 570. -/
noncomputable section
open scoped BigOperators
open Finset

namespace CohortBox

variable {H : Type*} [Fintype H]

/-- Tail value. -/
def T (N : ℕ) (b : ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ Ico t (N + 1), b ^ k * ρ k

/-- Right-hand side of the cohort system. -/
def RHS (N : ℕ) (π b : H → ℝ) (p e : ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ h, π h * (T N (b h) ρ t / T N (b h) ρ 0)
    + e * ∑ j ∈ Ico 1 t, ρ j ^ p * ∑ h, T N (b h) ρ t / T N (b h) ρ j

def IsFix (N : ℕ) (π b : H → ℝ) (p e : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ρ 0 = 1 ∧ (∀ k ≤ N, 0 < ρ k) ∧ ∀ t, 1 ≤ t → t ≤ N → ρ t ^ p = RHS N π b p e ρ t

variable {N : ℕ} {b : ℝ} {ρ : ℕ → ℝ}

theorem T_nonneg (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) (t : ℕ) : 0 ≤ T N b ρ t :=
  sum_nonneg fun k hk => mul_nonneg (pow_pos hb k).le
    (hρ k (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)).le

theorem T_ge (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) {t : ℕ} (ht : t ≤ N) :
    b ^ N * ρ N ≤ T N b ρ t :=
  single_le_sum (f := fun k => b ^ k * ρ k)
    (fun k hk => mul_nonneg (pow_pos hb k).le (hρ k (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)).le)
    (mem_Ico.2 ⟨ht, Nat.lt_succ_self N⟩)

theorem T_pos (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) {t : ℕ} (ht : t ≤ N) : 0 < T N b ρ t :=
  lt_of_lt_of_le (mul_pos (pow_pos hb N) (hρ N le_rfl)) (T_ge hb hρ ht)

theorem T_anti (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) {j t : ℕ} (hjt : j ≤ t) :
    T N b ρ t ≤ T N b ρ j :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hjt) fun k hk _ =>
    mul_nonneg (pow_pos hb k).le (hρ k (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)).le

theorem ratio_le (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) {j t : ℕ} (hjt : j ≤ t) (htN : t ≤ N) :
    T N b ρ t / T N b ρ j ≤ 1 :=
  (div_le_one (T_pos hb hρ (hjt.trans htN))).2 (T_anti hb hρ hjt)

theorem ratio_nonneg (hb : 0 < b) (hρ : ∀ k ≤ N, 0 < ρ k) (j t : ℕ) :
    0 ≤ T N b ρ t / T N b ρ j :=
  div_nonneg (T_nonneg hb hρ t) (T_nonneg hb hρ j)

variable {π bh : H → ℝ} {p e : ℝ}

/-- One-step bound. -/
theorem step (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) {W : ℝ} (hπ1 : ∑ h, π h ≤ W) (he : 0 ≤ e)
    (hρ : ∀ k ≤ N, 0 < ρ k) {t : ℕ} (htN : t ≤ N) :
    RHS N π bh p e ρ t ≤ W + e * Fintype.card H * ∑ j ∈ Ico 1 t, ρ j ^ p := by
  unfold RHS
  have h1 : ∑ h, π h * (T N (bh h) ρ t / T N (bh h) ρ 0) ≤ W := by
    calc _ ≤ ∑ h, π h * 1 := sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (ratio_le (hb h) hρ (Nat.zero_le t) htN) (hπ h)
      _ ≤ W := by simpa using hπ1
  have h2 : ∀ j ∈ Ico 1 t, ρ j ^ p * ∑ h, T N (bh h) ρ t / T N (bh h) ρ j
      ≤ Fintype.card H * ρ j ^ p := fun j hj => by
    have hjt : j ≤ t := (mem_Ico.1 hj).2.le
    have hs : ∑ h, T N (bh h) ρ t / T N (bh h) ρ j ≤ Fintype.card H := by
      calc _ ≤ ∑ _h : H, (1 : ℝ) := sum_le_sum fun h _ => ratio_le (hb h) hρ hjt htN
        _ = Fintype.card H := by simp
    have hp : 0 ≤ ρ j ^ p := Real.rpow_nonneg (hρ j (hjt.trans htN)).le p
    nlinarith
  have h3 := sum_le_sum h2
  rw [← mul_sum] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 he]

/-- (i) Upper bound. -/
theorem upper (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) {W : ℝ} (hπ1 : ∑ h, π h ≤ W) (he : 0 ≤ e)
    (hf : IsFix N π bh p e ρ) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ρ t ^ p ≤ W * (1 + e * Fintype.card H) ^ (t - 1) := by
  obtain ⟨_, hρ, hfix⟩ := hf
  set A := e * (Fintype.card H : ℝ) with hAdef
  have hA : 0 ≤ A := mul_nonneg he (Nat.cast_nonneg _)
  have key : ∀ n, n + 1 ≤ N + 1 → W + A * ∑ j ∈ Ico 1 (n + 1), ρ j ^ p ≤ W * (1 + A) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_Ico_succ_top (by omega : 1 ≤ n + 1), pow_succ]
      have hy : ρ (n + 1) ^ p ≤ W + A * ∑ j ∈ Ico 1 (n + 1), ρ j ^ p := by
        rw [hfix (n + 1) (by omega) (by omega)]
        exact step hb hπ hπ1 he hρ (by omega)
      have ih' := ih (by omega)
      have h3 := mul_le_mul_of_nonneg_left hy hA
      have h4 := mul_le_mul_of_nonneg_left ih' hA
      nlinarith
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [hfix (n + 1) ht1 htN]
  calc _ ≤ W + A * ∑ j ∈ Ico 1 (n + 1), ρ j ^ p := step hb hπ hπ1 he hρ htN
    _ ≤ W * (1 + A) ^ n := key n (by omega)
    _ = W * (1 + A) ^ (n + 1 - 1) := by simp

/-- Values are bounded by `M = max 1 W · (1 + e |H|)^N`. -/
theorem le_M (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) {W : ℝ} (hπ1 : ∑ h, π h ≤ W) (he : 0 ≤ e)
    (hp : 1 < p) (hf : IsFix N π bh p e ρ) {k : ℕ} (hk : k ≤ N) :
    ρ k ≤ max 1 W * (1 + e * Fintype.card H) ^ N := by
  have hA1 : 1 ≤ 1 + e * (Fintype.card H : ℝ) := by
    have := mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card H)); linarith
  have hP1 : 1 ≤ (1 + e * (Fintype.card H : ℝ)) ^ N := one_le_pow₀ hA1
  have hM1 : 1 ≤ max 1 W * (1 + e * (Fintype.card H : ℝ)) ^ N :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hP1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [hf.1]; exact hM1
  · have hu := upper hb hπ hπ1 he hf hk1 hk
    have hmono : W * (1 + e * (Fintype.card H : ℝ)) ^ (k - 1)
        ≤ max 1 W * (1 + e * Fintype.card H) ^ N :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hA1 (by omega))
        (pow_nonneg (by linarith) _) (le_trans zero_le_one (le_max_left _ _))
    rcases le_or_gt (ρ k) 1 with h | h
    · exact h.trans hM1
    · have : ρ k ≤ ρ k ^ p := by
        calc ρ k = ρ k ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ρ k ^ p := Real.rpow_le_rpow_of_exponent_le h.le hp.le
      linarith

/-- The lower constant. -/
def cl (N : ℕ) (π bh : H → ℝ) (M : ℝ) : ℝ :=
  ∑ h, π h * (bh h ^ N / (M * ∑ k ∈ range (N + 1), bh h ^ k))

theorem cl_pos (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) (hπ1 : 0 < ∑ h, π h)
    {M : ℝ} (hM : 0 < M) : 0 < cl N π bh M := by
  obtain ⟨h0, -, hpos⟩ : ∃ h ∈ (univ : Finset H), 0 < π h := by
    by_contra hc
    push Not at hc
    have : ∑ h, π h ≤ 0 := sum_nonpos fun h _ => hc h (mem_univ _)
    linarith
  have hsum : ∀ h, 0 < ∑ k ∈ range (N + 1), bh h ^ k := fun h =>
    sum_pos (fun k _ => pow_pos (hb h) k) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  exact lt_of_lt_of_le (mul_pos hpos (div_pos (pow_pos (hb h0) N) (mul_pos hM (hsum h0))))
    (single_le_sum (f := fun h => π h * (bh h ^ N / (M * ∑ k ∈ range (N + 1), bh h ^ k)))
      (fun h _ => mul_nonneg (hπ h) (div_nonneg (pow_pos (hb h) N).le
        (mul_pos hM (hsum h)).le)) (mem_univ h0))

/-- (ii) Lower bounds. -/
theorem lower (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) {W : ℝ} (hπ1 : ∑ h, π h ≤ W) (he : 0 ≤ e)
    (hp : 1 < p) (hf : IsFix N π bh p e ρ) (hN : 1 ≤ N) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    cl N π bh (max 1 W * (1 + e * Fintype.card H) ^ N) * ρ N ≤ ρ t ^ p ∧
      cl N π bh (max 1 W * (1 + e * Fintype.card H) ^ N) ≤ ρ N ^ (p - 1) := by
  obtain ⟨h0, hρ, hfix⟩ := hf
  set M := max 1 W * (1 + e * (Fintype.card H : ℝ)) ^ N with hMdef
  have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (pow_pos (by
    have := mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card H)); linarith) N)
  have hρM : ∀ k ≤ N, ρ k ≤ M := fun k hk => le_M hb hπ hπ1 he hp ⟨h0, hρ, hfix⟩ hk
  have hT0 : ∀ h, T N (bh h) ρ 0 ≤ M * ∑ k ∈ range (N + 1), bh h ^ k := fun h => by
    unfold T
    rw [mul_sum, ← range_eq_Ico]
    exact sum_le_sum fun k hk => by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hρM k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
        (pow_pos (hb h) k).le
  have hsum : ∀ h, 0 < ∑ k ∈ range (N + 1), bh h ^ k := fun h =>
    sum_pos (fun k _ => pow_pos (hb h) k) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  have hfirst : ∀ s, 1 ≤ s → s ≤ N → cl N π bh M * ρ N ≤ ρ s ^ p := fun s hs1 hsN => by
    rw [hfix s hs1 hsN]
    unfold RHS
    have hsec : 0 ≤ e * ∑ j ∈ Ico 1 s, ρ j ^ p * ∑ h, T N (bh h) ρ s / T N (bh h) ρ j :=
      mul_nonneg he (sum_nonneg fun j hj => mul_nonneg (Real.rpow_nonneg
        (hρ j ((mem_Ico.1 hj).2.le.trans hsN)).le p)
        (sum_nonneg fun h _ => ratio_nonneg (hb h) hρ j s))
    have hm : cl N π bh M * ρ N ≤ ∑ h, π h * (T N (bh h) ρ s / T N (bh h) ρ 0) := by
      unfold cl
      rw [sum_mul]
      refine sum_le_sum fun h _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hπ h)
      have hT0p := T_pos (hb h) hρ (Nat.zero_le N)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hM (hsum h)) hT0p]
      calc bh h ^ N * ρ N * T N (bh h) ρ 0
          ≤ bh h ^ N * ρ N * (M * ∑ k ∈ range (N + 1), bh h ^ k) :=
            mul_le_mul_of_nonneg_left (hT0 h)
              (mul_nonneg (pow_pos (hb h) N).le (hρ N le_rfl).le)
        _ ≤ T N (bh h) ρ s * (M * ∑ k ∈ range (N + 1), bh h ^ k) :=
            mul_le_mul_of_nonneg_right (T_ge (hb h) hρ hsN) (mul_pos hM (hsum h)).le
    linarith
  refine ⟨hfirst t ht1 htN, ?_⟩
  have hN' := hfirst N hN le_rfl
  have hρN := hρ N le_rfl
  rw [Real.rpow_sub_one hρN.ne', le_div_iff₀ hρN]
  exact hN'

/-- (iii) Lower box bound for every date: `m ≤ ρ t` with `m > 0` independent of the solution. -/
theorem lower_box (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ π h) {W : ℝ} (hπ1 : ∑ h, π h ≤ W)
    (hπp : 0 < ∑ h, π h)
    (he : 0 ≤ e) (hp : 1 < p) (hf : IsFix N π bh p e ρ) (hN : 1 ≤ N) {t : ℕ} (ht1 : 1 ≤ t)
    (htN : t ≤ N) :
    let c := cl N π bh (max 1 W * (1 + e * Fintype.card H) ^ N)
    0 < (c * c ^ (p - 1)⁻¹) ^ p⁻¹ ∧ (c * c ^ (p - 1)⁻¹) ^ p⁻¹ ≤ ρ t := by
  intro c
  obtain ⟨h1, h2⟩ := lower hb hπ hπ1 he hp hf hN ht1 htN
  have hM : 0 < max 1 W * (1 + e * (Fintype.card H : ℝ)) ^ N :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (pow_pos (by
      have := mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card H)); linarith) N)
  have hc : 0 < c := cl_pos hb hπ hπp hM
  have hρN := hf.2.1 N le_rfl
  have hNlow : c ^ (p - 1)⁻¹ ≤ ρ N := by
    have := Real.rpow_le_rpow hc.le h2 (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p - 1))
    rwa [Real.rpow_rpow_inv hρN.le (sub_pos.2 hp).ne'] at this
  have hL : c * c ^ (p - 1)⁻¹ ≤ ρ t ^ p := le_trans (mul_le_mul_of_nonneg_left hNlow hc.le) h1
  have hLpos : 0 < c * c ^ (p - 1)⁻¹ := mul_pos hc (Real.rpow_pos_of_pos hc _)
  have := Real.rpow_le_rpow hLpos.le hL (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p))
  rw [Real.rpow_rpow_inv (hf.2.1 t htN).le (by linarith : (0 : ℝ) < p).ne'] at this
  exact ⟨Real.rpow_pos_of_pos hLpos _, this⟩

end CohortBox

end

#print axioms CohortBox.upper
#print axioms CohortBox.le_M
#print axioms CohortBox.cl_pos
#print axioms CohortBox.lower
#print axioms CohortBox.lower_box
