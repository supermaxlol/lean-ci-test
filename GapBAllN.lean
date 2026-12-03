import IssuanceDeriv

/-! Stage 586: Gap B at every horizon `N`, for every patience profile and every issuance level.

Stage 583 (`IssuanceDeriv.unique_of_kernel`) reduced Gap B on `[0, ē]` to a kernel statement: at
every positive zero `(x, e)` of `Φ`, the system `v₀ = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) has only
`v = 0`. Stage 584 proved it at `N = 3` by explicit elimination. This file proves it for every `N`.

(1) `zmat_kernel`: a square system whose matrix has nonpositive off-diagonal entries and
    strictly positive column sums has only the zero solution (sign-vector argument, no
    determinants).
(2) `bc`: the coefficient of `δ_s` in the `(l, j)` term of row `i`, where `u_t = v_t / x_t` and
    `δ_s = u_s − u_{s−1}`. `bc_step` (consecutive row differences have nonpositive off-diagonal
    entries), `bc_diag` (`bc l l = 0`), `bc_last`, `bc_last0` (the last row is nonnegative, and
    positive for `l = 0`).
(3) `u_repr`, `V_repr`, `bracket`: the tail sums of `v` written in the `δ`-basis, and each
    `(l, j)` term of `Lin` written as `∑_s bc · δ_s`.
(4) `lin_repr`: using the equilibrium equation `Φ_i = 0`, row `i` of `Lin` equals
    `∑_s R i s · δ_s` with `R i s = ∑_j π_j bc_j(0,i,s) + e ∑_{1≤l<i} x_l^p ∑_j w_j bc_j(l,i,s)`.
(5) `kernel_all`: the row differences `R_{k+1} − R_k` satisfy (1), so `δ = 0`, so `v = 0`.
(6) `unique_all_N`: **Gap B at every horizon N** for all `e ∈ [0, ē]`, any `B_j > 0`,
    `π ≥ 0` with `∑π > 0`.

No patience restriction, no nondegeneracy hypothesis, no bound on `N`.

Status: DRAFT (unpublished). -/

noncomputable section

open Finset CohortNondegenerate FrechetLink IssuanceDeriv

namespace GapBAllN

/-! ### (1) The kernel lemma -/

/-- (1) **Kernel lemma for column-dominant Z-matrices.** -/
theorem zmat_kernel {N : ℕ} (Q : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hoff : ∀ i < N, ∀ s < N, i ≠ s → Q i s ≤ 0)
    (hcol : ∀ s < N, 0 < ∑ i ∈ range N, Q i s)
    (hker : ∀ i < N, ∑ s ∈ range N, Q i s * d s = 0) :
    ∀ s < N, d s = 0 := by
  set σ : ℕ → ℝ := fun i => if 0 ≤ d i then 1 else -1 with hσ
  have hσd : ∀ i, σ i * d i = |d i| := by
    intro i; simp only [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hσle : ∀ i s, σ i * d s ≤ |d s| := by
    intro i s; simp only [hσ]; split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h0 : ∑ i ∈ range N, σ i * ∑ s ∈ range N, Q i s * d s = 0 :=
    sum_eq_zero fun i hi => by rw [hker i (mem_range.1 hi), mul_zero]
  have hswap : ∑ i ∈ range N, σ i * ∑ s ∈ range N, Q i s * d s
      = ∑ s ∈ range N, ∑ i ∈ range N, σ i * d s * Q i s := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring
  have hterm : ∀ s ∈ range N, |d s| * ∑ i ∈ range N, Q i s
      ≤ ∑ i ∈ range N, σ i * d s * Q i s := by
    intro s hs
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases his : i = s
    · subst his; rw [hσd]
    · have hq := hoff i (mem_range.1 hi) s (mem_range.1 hs) his
      have := mul_le_mul_of_nonpos_right (hσle i s) hq
      linarith [this]
  have hle : ∑ s ∈ range N, |d s| * ∑ i ∈ range N, Q i s ≤ 0 := by
    rw [← h0, hswap]; exact sum_le_sum hterm
  have hnn : ∀ s ∈ range N, 0 ≤ |d s| * ∑ i ∈ range N, Q i s :=
    fun s hs => mul_nonneg (abs_nonneg _) (hcol s (mem_range.1 hs)).le
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hle (sum_nonneg hnn))
  intro s hs
  have h := hz s (mem_range.2 hs)
  rcases mul_eq_zero.1 h with h | h
  · exact abs_eq_zero.1 h
  · exact absurd h (hcol s hs).ne'

/-! ### (2) The coefficients and their signs -/

/-- The coefficient of `δ_s` in the `(l, j)` term of row `i` (tail sequence `X`). -/
def bc (X : ℕ → ℝ) (p : ℝ) (l i s : ℕ) : ℝ :=
  (if l < s ∧ s ≤ i then p * (X i / X l) else 0) - (X (max i s) * X l - X i * X (max l s)) / X l ^ 2

theorem bc_diag (X : ℕ → ℝ) (p : ℝ) (k s : ℕ) : bc X p k k s = 0 := by
  unfold bc
  rw [ite_eq_right (by omega)]
  ring

/-- Consecutive row differences have nonpositive off-diagonal entries. -/
theorem bc_step {X : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) {l k s : ℕ} (hlk : l ≤ k)
    (hX : 0 < X l) (hXs : 0 ≤ X s) (hmono : X (k + 1) ≤ X k) (hsk : s ≠ k + 1) :
    bc X p l (k + 1) s - bc X p l k s ≤ 0 := by
  unfold bc
  have hX2 : 0 < X l ^ 2 := by positivity
  rcases le_or_gt s l with h1 | h1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_left (show s ≤ k + 1 by omega),
      max_eq_left (show s ≤ k by omega), max_eq_left h1]
    have : (X (k + 1) * X l - X (k + 1) * X l) = 0 := by ring
    have : (X k * X l - X k * X l) = 0 := by ring
    simp [*]
  rcases le_or_gt s k with h2 | h2
  · rw [ite_eq_left ⟨h1, by omega⟩, ite_eq_left ⟨h1, h2⟩, max_eq_left (show s ≤ k + 1 by omega), max_eq_left h2,
      max_eq_right h1.le]
    have e : p * (X (k + 1) / X l) - (X (k + 1) * X l - X (k + 1) * X s) / X l ^ 2 -
        (p * (X k / X l) - (X k * X l - X k * X s) / X l ^ 2)
        = (X (k + 1) - X k) * ((p - 1) * X l + X s) / X l ^ 2 := by
      field_simp; ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hX2.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (add_nonneg (mul_nonneg (by linarith) hX.le) hXs)
  · have h3 : k + 1 < s := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_right h3.le, max_eq_right h2.le,
      max_eq_right h1.le]
    have e : (0 : ℝ) - (X s * X l - X (k + 1) * X s) / X l ^ 2 -
        (0 - (X s * X l - X k * X s) / X l ^ 2) = (X (k + 1) - X k) * X s / X l ^ 2 := by
      field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hXs) hX2.le

/-- The last row is nonnegative. -/
theorem bc_last {X : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) {l N s : ℕ} (hsN : s ≤ N)
    (hX : 0 < X l) (hXs : 0 ≤ X s) (hXN : 0 ≤ X N) : 0 ≤ bc X p l N s := by
  unfold bc
  rw [max_eq_left hsN]
  rcases le_or_gt s l with h1 | h1
  · rw [ite_eq_right (by omega), max_eq_left h1]
    simp
  · rw [ite_eq_left ⟨h1, hsN⟩, max_eq_right h1.le]
    have e : p * (X N / X l) - (X N * X l - X N * X s) / X l ^ 2
        = X N * ((p - 1) * X l + X s) / X l ^ 2 := by
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg hXN (add_nonneg (mul_nonneg (by linarith) hX.le) hXs))
      (by positivity)

/-- The last row of the `l = 0` term is positive. -/
theorem bc_last0 {X : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N)
    (hX : 0 < X 0) (hXs : 0 < X s) (hXN : 0 < X N) : 0 < bc X p 0 N s := by
  unfold bc
  rw [max_eq_left hsN, ite_eq_left ⟨by omega, hsN⟩, max_eq_right (Nat.zero_le s)]
  have e : p * (X N / X 0) - (X N * X 0 - X N * X s) / X 0 ^ 2
      = X N * ((p - 1) * X 0 + X s) / X 0 ^ 2 := by
    field_simp; ring
  rw [e]
  exact div_pos (mul_pos hXN (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hX.le) hXs))
    (by positivity)

/-! ### (3) The `δ`-basis -/

/-- `u_t = Σ_{s < N} [s + 1 ≤ t] d_s` when `d_s = u_{s+1} − u_s`, `u_0 = 0`, `t ≤ N`. -/
theorem u_repr {N : ℕ} (u : ℕ → ℝ) (hu0 : u 0 = 0) {t : ℕ} (ht : t ≤ N) :
    u t = ∑ s ∈ range N, if s + 1 ≤ t then u (s + 1) - u s else 0 := by
  rw [← sum_range_add_sum_Ico _ ht]
  have h1 : ∑ s ∈ range t, (if s + 1 ≤ t then u (s + 1) - u s else 0)
      = ∑ s ∈ range t, (u (s + 1) - u s) :=
    sum_congr rfl fun s hs => ite_eq_left (by have := mem_range.1 hs; omega)
  have h2 : ∑ s ∈ Ico t N, (if s + 1 ≤ t then u (s + 1) - u s else 0) = 0 :=
    sum_eq_zero fun s hs => ite_eq_right (by have := (mem_Ico.1 hs).1; omega)
  rw [h1, h2, sum_range_sub, hu0]; ring

/-- The tail sums of `v` in the `δ`-basis. -/
theorem V_repr {N : ℕ} (b : ℝ) (x v u : ℕ → ℝ) (hu0 : u 0 = 0)
    (hvu : ∀ k ≤ N, v k = x k * u k) {t : ℕ} (ht : t ≤ N + 1) :
    T N b v t = ∑ s ∈ range N, (u (s + 1) - u s) * T N b x (max t (s + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = N + 1 - d := ⟨N + 1 - t, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.sub_zero, T_end]
    symm; refine sum_eq_zero fun s hs => ?_
    rw [max_eq_left (by have := mem_range.1 hs; omega), T_end, mul_zero]
  | succ d ih =>
    by_cases hd : d + 1 ≤ N + 1
    · have htN : N + 1 - (d + 1) ≤ N := by omega
      have ht1 : N + 1 - d = N + 1 - (d + 1) + 1 := by omega
      have ih' := ih (by omega)
      rw [ht1] at ih'
      set t := N + 1 - (d + 1) with htdef
      rw [T_succ N b v htN, ih']
      have key : ∀ s ∈ range N, (u (s + 1) - u s) * T N b x (max t (s + 1))
          = (if s + 1 ≤ t then u (s + 1) - u s else 0) * (b ^ t * x t)
            + (u (s + 1) - u s) * T N b x (max (t + 1) (s + 1)) := by
        intro s hs
        by_cases h : s + 1 ≤ t
        · rw [ite_eq_left h, max_eq_left h, max_eq_left (by omega), T_succ N b x htN]; ring
        · rw [ite_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; ring
      rw [sum_congr rfl key, sum_add_distrib, ← sum_mul, ← u_repr u hu0 htN, hvu t htN]
      ring
    · have e : N + 1 - (d + 1) = N + 1 - d := by omega
      rw [e]; exact ih (by omega)

/-- Each `(l, j)` term of `Lin`, in the `δ`-basis. -/
theorem bracket {N : ℕ} (b p : ℝ) (x v u : ℕ → ℝ) (hu0 : u 0 = 0)
    (hvu : ∀ k ≤ N, v k = x k * u k) {l i : ℕ} (hli : l ≤ i) (hiN : i ≤ N) :
    T N b x i / T N b x l * p * (u i - u l)
      - (T N b v i * T N b x l - T N b x i * T N b v l) / T N b x l ^ 2
      = ∑ s ∈ range N, bc (T N b x) p l i (s + 1) * (u (s + 1) - u s) := by
  have hU : u i - u l = ∑ s ∈ range N,
      ((if s + 1 ≤ i then u (s + 1) - u s else 0) - if s + 1 ≤ l then u (s + 1) - u s else 0) := by
    rw [sum_sub_distrib, ← u_repr u hu0 hiN, ← u_repr u hu0 (hli.trans hiN)]
  have hV : T N b v i * T N b x l - T N b x i * T N b v l = ∑ s ∈ range N,
      (u (s + 1) - u s) * (T N b x (max i (s + 1)) * T N b x l - T N b x i * T N b x (max l (s + 1))) := by
    rw [V_repr b x v u hu0 hvu (t := i) (by omega), V_repr b x v u hu0 hvu (t := l) (by omega),
      sum_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [hU, hV, mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold bc
  by_cases h1 : s + 1 ≤ l
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega)]; ring
  · by_cases h2 : s + 1 ≤ i
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨by omega, h2⟩]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; ring

/-! ### (4) Row `i` of `Lin` -/

/-- The kernel matrix in the `δ`-basis. -/
def R (N m : ℕ) (B π w : ℕ → ℝ) (p e : ℝ) (x : ℕ → ℝ) (i s : ℕ) : ℝ :=
  ∑ j ∈ range m, π j * bc (T N (B j) x) p 0 i s
    + e * ∑ l ∈ Ico 1 i, x l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) x) p l i s

theorem lin_repr {N m : ℕ} (B π w : ℕ → ℝ) (p e : ℝ) (x v u : ℕ → ℝ) (hu0 : u 0 = 0)
    (hvu : ∀ k ≤ N, v k = x k * u k) (hx : ∀ k ≤ N, 0 < x k) {i : ℕ} (hiN : i ≤ N)
    (hΦ : x i ^ p = ∑ j ∈ range m, π j * (T N (B j) x i / T N (B j) x 0)
      + e * ∑ l ∈ Ico 1 i, x l ^ p * ∑ j ∈ range m, w j * (T N (B j) x i / T N (B j) x l)) :
    Lin N m B π w p e x v i = ∑ s ∈ range N, R N m B π w p e x i (s + 1) * (u (s + 1) - u s) := by
  have hrp : ∀ k ≤ N, p * x k ^ (p - 1) * v k = p * x k ^ p * u k := by
    intro k hk
    rw [hvu k hk, Real.rpow_sub_one (hx k hk).ne']
    field_simp [(hx k hk).ne']
  -- the right side, regrouped by terms
  have hA : ∑ s ∈ range N, R N m B π w p e x i (s + 1) * (u (s + 1) - u s)
      = ∑ j ∈ range m, π j * ∑ s ∈ range N, bc (T N (B j) x) p 0 i (s + 1) * (u (s + 1) - u s)
        + e * ∑ l ∈ Ico 1 i, x l ^ p * ∑ j ∈ range m, w j *
          ∑ s ∈ range N, bc (T N (B j) x) p l i (s + 1) * (u (s + 1) - u s) := by
    unfold R
    simp only [add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
    · rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
  set S0 := ∑ j ∈ range m, π j * (T N (B j) x i / T N (B j) x 0)
  have e1 : ∑ j ∈ range m, π j * ∑ s ∈ range N, bc (T N (B j) x) p 0 i (s + 1) * (u (s + 1) - u s)
      = p * u i * S0 - ∑ j ∈ range m, π j * ((T N (B j) v i * T N (B j) x 0
          - T N (B j) x i * T N (B j) v 0) / T N (B j) x 0 ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← bracket (B j) p x v u hu0 hvu (Nat.zero_le i) hiN, hu0]; ring
  have e2 : ∑ l ∈ Ico 1 i, x l ^ p * ∑ j ∈ range m, w j *
          ∑ s ∈ range N, bc (T N (B j) x) p l i (s + 1) * (u (s + 1) - u s)
      = p * u i * ∑ l ∈ Ico 1 i, x l ^ p * ∑ j ∈ range m, w j * (T N (B j) x i / T N (B j) x l)
        - ∑ l ∈ Ico 1 i, (p * x l ^ (p - 1) * v l * ∑ j ∈ range m, w j * (T N (B j) x i / T N (B j) x l)
          + x l ^ p * ∑ j ∈ range m, w j * ((T N (B j) v i * T N (B j) x l
            - T N (B j) x i * T N (B j) v l) / T N (B j) x l ^ 2)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hli := (mem_Ico.1 hl).2.le
    rw [hrp l (hli.trans hiN)]
    have hin : ∀ j, w j * ∑ s ∈ range N, bc (T N (B j) x) p l i (s + 1) * (u (s + 1) - u s)
        = w j * (T N (B j) x i / T N (B j) x l * p * (u i - u l)
          - (T N (B j) v i * T N (B j) x l - T N (B j) x i * T N (B j) v l) / T N (B j) x l ^ 2) :=
      fun j => by rw [bracket (B j) p x v u hu0 hvu hli hiN]
    rw [sum_congr rfl fun j _ => hin j]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold Lin
  rw [hA, e1, e2, hrp i hiN]
  linear_combination (p * u i) * hΦ

/-! ### (5) The kernel statement at every horizon -/

theorem kernel_all {N m : ℕ} {B π : ℕ → ℝ} {n : ℕ → ℕ} {p e : ℝ} (hp : 1 < p) (he : 0 ≤ e)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    {x : Fin (N + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (hz : Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0)
    (v : Fin (N + 1) → ℝ) (hv : v 0 = 0)
    (hl : ∀ t, 1 ≤ t → t ≤ N → Lin N m B π (fun j => (n j : ℝ)) p e (ext x) (ext v) t = 0) :
    v = 0 := by
  set w : ℕ → ℝ := fun j => (n j : ℝ) with hw
  set X := ext x
  set u : ℕ → ℝ := fun k => ext v k / X k with hu
  have hxk : ∀ k ≤ N, 0 < X k := fun k hk => by
    show 0 < ext x k
    rw [ext_lt x (Nat.lt_succ_of_le hk)]; exact hx _
  have hu0 : u 0 = 0 := by
    simp only [hu]; rw [ext_lt v (Nat.succ_pos N)]
    have : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    rw [this, hv, zero_div]
  have hvu : ∀ k ≤ N, ext v k = X k * u k := fun k hk => by
    simp only [hu]; field_simp [(hxk k hk).ne']
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hw0 : ∀ j, 0 ≤ w j := fun j => Nat.cast_nonneg _
  -- tail sums: positive, antitone
  have hT : ∀ j < m, ∀ t ≤ N, 0 < T N (B j) X t := fun j hj t ht => T_pos' (hB j hj) hx ht
  have hTmono : ∀ j < m, ∀ k < N, T N (B j) X (k + 1) ≤ T N (B j) X k := by
    intro j hj k hk
    rw [T_succ N (B j) X (by omega : k ≤ N)]
    have : 0 < B j ^ k * X k := mul_pos (pow_pos (hB j hj) k) (hxk k (by omega))
    linarith
  -- rows are zero in the δ-basis
  have hrow : ∀ i, 1 ≤ i → i ≤ N →
      ∑ s ∈ range N, R N m B π w p e X i (s + 1) * (u (s + 1) - u s) = 0 := by
    intro i hi1 hiN
    have hΦ := congrFun hz ⟨i, Nat.lt_succ_of_le hiN⟩
    have hi0 : ((⟨i, Nat.lt_succ_of_le hiN⟩ : Fin (N + 1)) : ℕ) ≠ 0 := by
      show i ≠ 0; omega
    simp only [Φ, hi0, ite_false, Pi.zero_apply] at hΦ
    have hΦ' : X i ^ p = ∑ j ∈ range m, π j * (T N (B j) X i / T N (B j) X 0)
        + e * ∑ l ∈ Ico 1 i, X l ^ p * ∑ j ∈ range m, w j * (T N (B j) X i / T N (B j) X l) := by
      exact (sub_eq_zero.1 hΦ)
    rw [← lin_repr B π w p e X (ext v) u hu0 hvu hxk hiN hΦ']
    exact hl i hi1 hiN
  have hR0 : ∀ s, R N m B π w p e X 0 s = 0 := by
    intro s; unfold R; simp [bc_diag]
  -- the row-difference matrix
  set Q : ℕ → ℕ → ℝ := fun k s => R N m B π w p e X (k + 1) (s + 1) - R N m B π w p e X k (s + 1)
    with hQ
  have hsumIco : ∀ k s, ∑ l ∈ Ico 1 k, X l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) X) p l k s
      = ∑ l ∈ Ico 1 (k + 1), X l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) X) p l k s := by
    intro k s
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [sum_Ico_succ_top hk]; simp [bc_diag]
  have hoff : ∀ k < N, ∀ s < N, k ≠ s → Q k s ≤ 0 := by
    intro k hk s hs hks
    simp only [hQ, R]
    rw [hsumIco k (s + 1)]
    have hπpart : ∑ j ∈ range m, π j * bc (T N (B j) X) p 0 (k + 1) (s + 1)
        - ∑ j ∈ range m, π j * bc (T N (B j) X) p 0 k (s + 1) ≤ 0 := by
      rw [← sum_sub_distrib]
      refine sum_nonpos fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hπ j hj')
        (bc_step hp1 (Nat.zero_le k) (hT j hj' 0 (Nat.zero_le N)) (hT j hj' (s + 1) (by omega)).le
          (hTmono j hj' k hk) (by omega))
    have hepart : ∑ l ∈ Ico 1 (k + 1), X l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) X) p l (k + 1) (s + 1)
        - ∑ l ∈ Ico 1 (k + 1), X l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) X) p l k (s + 1) ≤ 0 := by
      rw [← sum_sub_distrib]
      refine sum_nonpos fun l hl => ?_
      have hl' := mem_Ico.1 hl
      rw [← mul_sub, ← sum_sub_distrib]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hxk l (by omega)).le p) ?_
      refine sum_nonpos fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hw0 j)
        (bc_step hp1 (by omega) (hT j hj' l (by omega)) (hT j hj' (s + 1) (by omega)).le
          (hTmono j hj' k hk) (by omega))
    have := mul_nonpos_of_nonneg_of_nonpos he hepart
    nlinarith [this, hπpart]
  have hcol : ∀ s < N, 0 < ∑ k ∈ range N, Q k s := by
    intro s hs
    simp only [hQ]
    rw [sum_range_sub (fun k => R N m B π w p e X k (s + 1)), hR0, sub_zero]
    unfold R
    have hpos : 0 < ∑ j ∈ range m, π j * bc (T N (B j) X) p 0 N (s + 1) := by
      obtain ⟨j, hj, hjπ⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hπp)
      refine sum_pos' (fun j hj => mul_nonneg (hπ j (mem_range.1 hj)) ?_) ⟨j, hj, mul_pos hjπ ?_⟩
      · have hj' := mem_range.1 hj
        exact (bc_last0 hp1 (by omega) (by omega) (hT j hj' 0 (Nat.zero_le N))
          (hT j hj' (s + 1) (by omega)) (hT j hj' N le_rfl)).le
      · have hj' := mem_range.1 hj
        exact bc_last0 hp1 (by omega) (by omega) (hT j hj' 0 (Nat.zero_le N))
          (hT j hj' (s + 1) (by omega)) (hT j hj' N le_rfl)
    have hnn : 0 ≤ ∑ l ∈ Ico 1 N, X l ^ p * ∑ j ∈ range m, w j * bc (T N (B j) X) p l N (s + 1) := by
      refine sum_nonneg fun l hl => ?_
      have hl' := mem_Ico.1 hl
      refine mul_nonneg (Real.rpow_nonneg (hxk l (by omega)).le p) (sum_nonneg fun j hj => ?_)
      have hj' := mem_range.1 hj
      exact mul_nonneg (hw0 j) (bc_last hp1 (by omega) (hT j hj' l (by omega))
        (hT j hj' (s + 1) (by omega)).le (hT j hj' N le_rfl).le)
    nlinarith [mul_nonneg he hnn]
  have hker : ∀ k < N, ∑ s ∈ range N, Q k s * (u (s + 1) - u s) = 0 := by
    intro k hk
    simp only [hQ, sub_mul, sum_sub_distrib]
    rw [hrow (k + 1) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [hR0]
    · rw [hrow k h0 (by omega)]; ring
  have hd := zmat_kernel Q (fun s => u (s + 1) - u s) hoff hcol hker
  funext ⟨t, ht⟩
  have hut : u t = 0 := by
    rw [u_repr u hu0 (Nat.lt_succ_iff.1 ht)]
    exact sum_eq_zero fun s hs => by
      split_ifs
      · exact hd s (mem_range.1 hs)
      · rfl
  have := hvu t (Nat.lt_succ_iff.1 ht)
  rw [hut, mul_zero, ext_lt v ht] at this
  simpa using this

/-! ### (6) Gap B at every horizon -/

/-- (6) **Gap B at every horizon `N`**, every issuance level `e ∈ [0, ē]`, any patience. -/
theorem unique_all_N {N m : ℕ} {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē) :
    ∀ e, 0 ≤ e → e ≤ ē → ∀ x y : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y :=
  unique_of_kernel hp hN hB hπ hπp hn hē
    fun _ _ hx he0 _ hz v hv hl => kernel_all hp he0 hB hπ hπp hx hz v hv hl

end GapBAllN

end

#print axioms GapBAllN.unique_all_N
