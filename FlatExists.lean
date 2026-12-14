import StrictRevealed

/-! Stage 648 (draft): a compatible flattening exists for every CONTINUOUS weight. This closes Gap D.

Stage 647 reduced strict convexity to a flattening `h` (continuous, strictly convex, `h 0 = 0`, `h > 0` off `0`,
slope below one) compatible with the trades: `∑_s q_s h(x_s(p) − x_s(q)) ≤ ε²(1 − q · p)` on `P`.
A quadratic works only for Lipschitz weights. Here `h` is built from the modulus of continuity.

Building block: `H(u) = u − log(1 + u)` on `u ≥ 0` (strictly convex, strictly increasing, slope `< 1`, `H ≤ u`),
`K(u) = H(max(u, 0))`, and the bump `T_ρ(σ) = K(σ − ρ) + K(−σ − ρ)`, which is zero on `[−ρ, ρ]`, convex, at most
`|σ|`, 1-Lipschitz, and STRICTLY convex across any pair reaching beyond `ρ` (`T_strict`).

  `h(σ) = ∑_n a_n T_{2^{−n}}(σ)`,  `0 < a_n ≤ 2^{−(n+2)}`.

(i)   `flat_props`: any such `h` is continuous (½-Lipschitz), has slope `< 1`, `h 0 = 0`, `h > 0` off `0`, and is
      strictly convex (some bump reaches beyond any pair).
(ii)  `compat`: by Heine–Cantor `x = trade w k` is uniformly continuous on the compact `P`: `dist p q < δ_n` forces
      `|x_s(p) − x_s(q)| < 2^{−n}`. With `δ'` the running minimum and `a_n = 2^{−(n+2)} min(1, c δ'_n² / (B + 1))`,
      `c = ε² / |S|`, `B` a bound on `|x_s(p) − x_s(q)|`, every term with `2^{−n} ≥ |d|` vanishes and the rest sum
      to at most `c δ'_N² / 2 ≤ c (1 − q · p)` (`1 − q · p ≥ dist(p, q)² / 2`).
(iii) `flat_exists`, `strict_debreu`: hence every Walras excess demand that is CONTINUOUS and bounded on the
      `ε`-interior is the sum of `n` budget-exhausting trades, each the UNIQUE choice of a consumer with a
      continuous, strictly monotone, strictly quasi-concave utility. No Lipschitz or Hölder bound is used.

This is the strict Sonnenschein–Mantel–Debreu decomposition asked for in Gap D (finding 76's uniform Afriat bound is
not needed; the multiplier is the fixed kink `ψ`). Concave (as opposed to strictly quasi-concave) utilities are not
claimed; finding 89 notes the concave Afriat route can fail for infinite data.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open Finset Set

namespace FlatExists
open ContinuousMantel StrictRevealed ContinuousRevealed

/-! ### The building block `H(u) = u − log(1 + u)`. -/

def H (u : ℝ) : ℝ := u - Real.log (1 + u)

lemma H_zero : H 0 = 0 := by simp [H]

lemma H_le {u : ℝ} (hu : 0 ≤ u) : H u ≤ u := by
  unfold H; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + u)]

lemma H_pos {u : ℝ} (hu : 0 < u) : 0 < H u := by
  unfold H
  have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u) (by linarith)
  linarith

/-- Monotone with slope at most one. -/
lemma H_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : 0 ≤ H y - H x ∧ H y - H x ≤ y - x := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 + y := by linarith
  have hl : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log h1 (by linarith)
  have hd : Real.log (1 + y) - Real.log (1 + x) ≤ (y - x) / (1 + x) := by
    rw [← Real.log_div h2.ne' h1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have e : (1 + y) / (1 + x) - 1 = (y - x) / (1 + x) := by field_simp; ring
    linarith
  have hq : (y - x) / (1 + x) ≤ y - x := div_le_self (by linarith) (by linarith)
  unfold H
  constructor <;> linarith

lemma H_strictMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : H x < H y := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 + y := by linarith
  have hd : Real.log (1 + y) - Real.log (1 + x) < (y - x) / (1 + x) := by
    rw [← Real.log_div h2.ne' h1.ne']
    have hne : (1 + y) / (1 + x) ≠ 1 := by
      intro e; rw [div_eq_one_iff_eq h1.ne'] at e; linarith
    have := Real.log_lt_sub_one_of_pos (div_pos h2 h1) hne
    have e : (1 + y) / (1 + x) - 1 = (y - x) / (1 + x) := by field_simp; ring
    linarith
  have hq : (y - x) / (1 + x) ≤ y - x := div_le_self (by linarith) (by linarith)
  unfold H; linarith

lemma H_strictConv {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v) (ht0 : 0 < t) (ht1 : t < 1) :
    H (t * u + (1 - t) * v) < t * H u + (1 - t) * H v := by
  have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (by linarith : (0 : ℝ) < 1 + u))
    (mem_Ioi.2 (by linarith : (0 : ℝ) < 1 + v)) (by intro e; exact huv (by linarith)) ht0
    (by linarith : (0 : ℝ) < 1 - t) (by ring)
  simp only [smul_eq_mul] at hlog
  have e : t * (1 + u) + (1 - t) * (1 + v) = 1 + (t * u + (1 - t) * v) := by ring
  rw [e] at hlog
  unfold H; linarith

lemma H_conv {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht0 : 0 < t) (ht1 : t < 1) :
    H (t * u + (1 - t) * v) ≤ t * H u + (1 - t) * H v := by
  rcases eq_or_ne u v with e | e
  · subst e; rw [show t * u + (1 - t) * u = u by ring]; linarith
  · exact (H_strictConv hu hv e ht0 ht1).le

/-! ### `K(u) = H(max(u, 0))`. -/

def K (u : ℝ) : ℝ := H (max u 0)

lemma K_nonpos {u : ℝ} (hu : u ≤ 0) : K u = 0 := by unfold K; rw [max_eq_right hu, H_zero]

lemma K_le (u : ℝ) : K u ≤ max u 0 := H_le (le_max_right _ _)

lemma K_nonneg (u : ℝ) : 0 ≤ K u := by
  rcases le_or_gt u 0 with h | h
  · rw [K_nonpos h]
  · unfold K; rw [max_eq_left h.le]; exact (H_pos h).le

lemma K_pos {u : ℝ} (hu : 0 < u) : 0 < K u := by unfold K; rw [max_eq_left hu.le]; exact H_pos hu

lemma K_lip {x y : ℝ} (hxy : x ≤ y) : 0 ≤ K y - K x ∧ K y - K x ≤ y - x := by
  have hm : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
  have hd : max y 0 - max x 0 ≤ y - x := by
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, max_eq_right (hxy.trans hy)]; linarith
    · rw [max_eq_left hy]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx]; linarith
      · rw [max_eq_left hx]
  have := H_lip (le_max_right x 0) hm
  unfold K
  constructor <;> linarith [this.1, this.2]

lemma K_conv {u v t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    K (t * u + (1 - t) * v) ≤ t * K u + (1 - t) * K v := by
  have hm : max (t * u + (1 - t) * v) 0 ≤ t * max u 0 + (1 - t) * max v 0 := by
    refine max_le ?_ (by positivity)
    nlinarith [le_max_left u 0, le_max_left v 0]
  have h1 := (H_lip (le_max_right _ 0) hm).1
  have h2 := H_conv (le_max_right u 0) (le_max_right v 0) ht0 ht1
  unfold K; linarith

/-- Strictness of `K` across a pair reaching beyond `0`. -/
lemma K_strict {u v t : ℝ} (huv : u ≠ v) (hmax : 0 < max u v) (ht0 : 0 < t) (ht1 : t < 1) :
    K (t * u + (1 - t) * v) < t * K u + (1 - t) * K v := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · unfold K
    rw [max_eq_left hu, max_eq_left hv, max_eq_left (by positivity)]
    exact H_strictConv hu hv huv ht0 ht1
  · -- `v < 0 ≤ u`, so `u > 0`
    have hu' : 0 < u := by
      rcases lt_or_eq_of_le hu with h | h
      · exact h
      · exfalso; rw [← h] at hmax; simp [max_eq_left hv.le] at hmax
    rw [K_nonpos hv.le, mul_zero, add_zero]
    have hlt : max (t * u + (1 - t) * v) 0 < t * u := by
      refine max_lt (by nlinarith) (by positivity)
    have h1 := H_strictMono (le_max_right _ 0) hlt
    have h2 := H_conv (le_refl (0 : ℝ)) hu ht0 ht1  -- unused shape helper
    have h3 : H (t * u) ≤ t * H u := by
      have := H_conv (u := u) (v := 0) hu le_rfl ht0 ht1
      rw [mul_zero, add_zero, H_zero, mul_zero, add_zero] at this; exact this
    unfold K; rw [max_eq_left hu]; linarith
  · have hv' : 0 < v := by
      rcases lt_or_eq_of_le hv with h | h
      · exact h
      · exfalso; rw [← h] at hmax; simp [max_eq_right hu.le] at hmax
    rw [K_nonpos hu.le, mul_zero, zero_add]
    have hlt : max (t * u + (1 - t) * v) 0 < (1 - t) * v := by
      refine max_lt (by nlinarith) (by nlinarith)
    have h1 := H_strictMono (le_max_right _ 0) hlt
    have h3 : H ((1 - t) * v) ≤ (1 - t) * H v := by
      have := H_conv (u := 0) (v := v) le_rfl hv ht0 ht1
      rw [mul_zero, zero_add, H_zero, mul_zero, zero_add] at this; exact this
    unfold K; rw [max_eq_left hv]; linarith
  · exfalso; exact absurd hmax (not_lt.2 (max_le hu.le hv.le))

/-! ### The bump `T_ρ(σ) = K(σ − ρ) + K(−σ − ρ)`. -/

def T (ρ σ : ℝ) : ℝ := K (σ - ρ) + K (-σ - ρ)

lemma T_nonneg (ρ σ : ℝ) : 0 ≤ T ρ σ := add_nonneg (K_nonneg _) (K_nonneg _)

lemma T_zero_of {ρ σ : ℝ} (h : |σ| ≤ ρ) : T ρ σ = 0 := by
  unfold T
  rw [K_nonpos (by linarith [le_abs_self σ]), K_nonpos (by linarith [neg_abs_le σ]), add_zero]

lemma T_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : T ρ 0 = 0 := T_zero_of (by simpa using hρ)

lemma T_pos {ρ σ : ℝ} (_hρ : 0 ≤ ρ) (h : ρ < |σ|) : 0 < T ρ σ := by
  unfold T
  rcases le_total 0 σ with hs | hs
  · rw [abs_of_nonneg hs] at h
    exact add_pos_of_pos_of_nonneg (K_pos (by linarith)) (K_nonneg _)
  · rw [abs_of_nonpos hs] at h
    exact add_pos_of_nonneg_of_pos (K_nonneg _) (K_pos (by linarith))

lemma T_le {ρ σ : ℝ} (hρ : 0 ≤ ρ) : T ρ σ ≤ |σ| := by
  have h1 := K_le (σ - ρ)
  have h2 := K_le (-σ - ρ)
  unfold T
  rcases le_total 0 σ with hs | hs
  · rw [abs_of_nonneg hs, max_eq_right (by linarith : -σ - ρ ≤ 0)] at *
    have : max (σ - ρ) 0 ≤ σ := max_le (by linarith) hs
    linarith
  · rw [abs_of_nonpos hs, max_eq_right (by linarith : σ - ρ ≤ 0)] at *
    have : max (-σ - ρ) 0 ≤ -σ := max_le (by linarith) (by linarith)
    linarith

lemma T_lip (ρ : ℝ) {a b : ℝ} (hab : a ≤ b) : |T ρ b - T ρ a| ≤ b - a := by
  have h1 := K_lip (by linarith : a - ρ ≤ b - ρ)
  have h2 := K_lip (by linarith : -b - ρ ≤ -a - ρ)
  unfold T
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma T_lip' (ρ a b : ℝ) : |T ρ b - T ρ a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]; exact T_lip ρ h
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : b - a ≤ 0)]
    have := T_lip ρ h; linarith

lemma T_conv (ρ : ℝ) {u v t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    T ρ (t * u + (1 - t) * v) ≤ t * T ρ u + (1 - t) * T ρ v := by
  have h1 := K_conv (u := u - ρ) (v := v - ρ) ht0 ht1
  have h2 := K_conv (u := -u - ρ) (v := -v - ρ) ht0 ht1
  have e1 : t * u + (1 - t) * v - ρ = t * (u - ρ) + (1 - t) * (v - ρ) := by ring
  have e2 : -(t * u + (1 - t) * v) - ρ = t * (-u - ρ) + (1 - t) * (-v - ρ) := by ring
  unfold T; rw [e1, e2]; linarith

lemma T_strict {ρ u v t : ℝ} (huv : u ≠ v) (hreach : ρ < max |u| |v|) (ht0 : 0 < t) (ht1 : t < 1) :
    T ρ (t * u + (1 - t) * v) < t * T ρ u + (1 - t) * T ρ v := by
  have h1 := K_conv (u := u - ρ) (v := v - ρ) ht0 ht1
  have h2 := K_conv (u := -u - ρ) (v := -v - ρ) ht0 ht1
  have e1 : t * u + (1 - t) * v - ρ = t * (u - ρ) + (1 - t) * (v - ρ) := by ring
  have e2 : -(t * u + (1 - t) * v) - ρ = t * (-u - ρ) + (1 - t) * (-v - ρ) := by ring
  unfold T; rw [e1, e2]
  by_cases hA : 0 < max (u - ρ) (v - ρ)
  · have := K_strict (u := u - ρ) (v := v - ρ) (by intro e; exact huv (by linarith)) hA ht0 ht1
    linarith
  · have hB : 0 < max (-u - ρ) (-v - ρ) := by
      push Not at hA
      have hu := (le_max_left _ _).trans hA
      have hv := (le_max_right _ _).trans hA
      rcases lt_max_iff.1 hreach with h | h
      · rcases le_total 0 u with hs | hs
        · rw [abs_of_nonneg hs] at h; linarith
        · rw [abs_of_nonpos hs] at h; exact lt_max_iff.2 (Or.inl (by linarith))
      · rcases le_total 0 v with hs | hs
        · rw [abs_of_nonneg hs] at h; linarith
        · rw [abs_of_nonpos hs] at h; exact lt_max_iff.2 (Or.inr (by linarith))
    have := K_strict (u := -u - ρ) (v := -v - ρ) (by intro e; exact huv (by linarith)) hB ht0 ht1
    linarith

/-! ### The flattening `h = ∑ a_n T_{2^{−n}}`. -/

def ρ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma ρ_pos (n : ℕ) : 0 < ρ n := by unfold ρ; positivity

def flat (a : ℕ → ℝ) (σ : ℝ) : ℝ := ∑' n, a n * T (ρ n) σ

variable {a : ℕ → ℝ}

structure Coef (a : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < a n
  le : ∀ n, a n ≤ (1 / 2 : ℝ) ^ (n + 2)

lemma geom_sum : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) (1 / 2) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 4)
  convert h using 1
  · funext n; rw [pow_add]; ring
  · norm_num

lemma summ (ha : Coef a) (σ : ℝ) : Summable fun n => a n * T (ρ n) σ := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha.pos n).le (T_nonneg _ _)) (fun n => ?_)
    (geom_sum.summable.mul_right |σ|)
  exact mul_le_mul (ha.le n) (T_le (ρ_pos n).le) (T_nonneg _ _) (by positivity)

lemma summ_a (ha : Coef a) : Summable a :=
  Summable.of_nonneg_of_le (fun n => (ha.pos n).le) ha.le geom_sum.summable

lemma tsum_a_le (ha : Coef a) : ∑' n, a n ≤ 1 / 2 :=
  (Summable.tsum_le_tsum ha.le (summ_a ha) geom_sum.summable).trans_eq geom_sum.tsum_eq

lemma flat_zero (_ha : Coef a) : flat a 0 = 0 := by
  unfold flat; simp [T_zero (ρ_pos _).le]

lemma flat_pos (ha : Coef a) {σ : ℝ} (hσ : σ ≠ 0) : 0 < flat a σ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.2 hσ) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Summable.tsum_pos (summ ha σ) (fun m => mul_nonneg (ha.pos m).le (T_nonneg _ _)) n
    (mul_pos (ha.pos n) (T_pos (ρ_pos n).le hn))

lemma flat_lip (ha : Coef a) (x y : ℝ) : |flat a y - flat a x| ≤ 1 / 2 * |y - x| := by
  unfold flat
  rw [← Summable.tsum_sub (summ ha y) (summ ha x)]
  have hs : Summable fun n => a n * T (ρ n) y - a n * T (ρ n) x := (summ ha y).sub (summ ha x)
  have hb : Summable fun n => a n * |y - x| := (summ_a ha).mul_right _
  have hterm : ∀ n, |a n * T (ρ n) y - a n * T (ρ n) x| ≤ a n * |y - x| := fun n => by
    rw [← mul_sub, abs_mul, abs_of_pos (ha.pos n)]
    exact mul_le_mul_of_nonneg_left (T_lip' _ x y) (ha.pos n).le
  have hsum : ∑' n, a n * |y - x| ≤ 1 / 2 * |y - x| := by
    rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (tsum_a_le ha) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := Summable.tsum_le_tsum (fun n => (neg_abs_le _).trans' (neg_le_neg (hterm n)) |>.trans le_rfl)
      (hb.neg) hs
    rw [tsum_neg] at this
    linarith
  · exact (Summable.tsum_le_tsum (fun n => (le_abs_self _).trans (hterm n)) hs hb).trans hsum

lemma flat_cont (ha : Coef a) : Continuous (flat a) :=
  (LipschitzWith.of_dist_le' (K := 1 / 2) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    have := flat_lip ha x y
    have e1 := abs_sub_comm (flat a x) (flat a y)
    have e2 := abs_sub_comm x y
    linarith).continuous

lemma flat_slope (ha : Coef a) {x y : ℝ} (hxy : x < y) : flat a y - flat a x < y - x := by
  have := flat_lip ha x y
  rw [abs_of_pos (by linarith : 0 < y - x)] at this
  linarith [le_abs_self (flat a y - flat a x)]

lemma flat_strict (ha : Coef a) : StrictConvexOn ℝ univ (flat a) := by
  refine ⟨convex_univ, fun u _ v _ huv s r hs hr hsr => ?_⟩
  have hr' : r = 1 - s := by linarith
  subst hr'
  simp only [smul_eq_mul]
  have hm : 0 < max |u| |v| := by
    rcases eq_or_ne u 0 with h | h
    · exact lt_max_iff.2 (Or.inr (abs_pos.2 (by rw [h] at huv; exact huv.symm)))
    · exact lt_max_iff.2 (Or.inl (abs_pos.2 h))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
  unfold flat
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((summ ha u).mul_left s) ((summ ha v).mul_left _)]
  refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (summ ha _)
    (((summ ha u).mul_left s).add ((summ ha v).mul_left _))
  · have := T_conv (ρ m) (u := u) (v := v) hs (by linarith)
    nlinarith [ha.pos m]
  · have := T_strict (ρ := ρ n) huv hn hs (by linarith)
    nlinarith [ha.pos n]

/-! ### Compatibility from uniform continuity. -/

/-- Running minimum. -/
def dmin (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => δ 0
  | n + 1 => min (dmin δ n) (δ (n + 1))

lemma dmin_pos {δ : ℕ → ℝ} (h : ∀ n, 0 < δ n) : ∀ n, 0 < dmin δ n
  | 0 => h 0
  | n + 1 => lt_min (dmin_pos h n) (h (n + 1))

lemma dmin_le (δ : ℕ → ℝ) : ∀ n, dmin δ n ≤ δ n
  | 0 => le_rfl
  | _n + 1 => min_le_right _ _

lemma dmin_anti (δ : ℕ → ℝ) : Antitone (dmin δ) :=
  antitone_nat_of_succ_le fun _n => min_le_left _ _

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
lemma dist_sq_le {p q : S → ℝ} (hp : dot p p = 1) (hq : dot q q = 1) :
    dist p q ^ 2 ≤ 2 - 2 * dot p q := by
  have hs := sq_dist p q hp hq
  have hd : dist p q ≤ Real.sqrt (2 - 2 * dot p q) :=
    (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun s => by
      rw [Real.dist_eq]
      refine Real.abs_le_sqrt ?_
      rw [← hs]
      exact single_le_sum (f := fun s => (p s - q s) ^ 2) (fun s _ => sq_nonneg _) (mem_univ s)
  have h0 : 0 ≤ 2 - 2 * dot p q := by rw [← hs]; exact sum_nonneg fun s _ => sq_nonneg _
  calc dist p q ^ 2 ≤ Real.sqrt (2 - 2 * dot p q) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = 2 - 2 * dot p q := Real.sq_sqrt h0

omit [DecidableEq S] in
lemma coord_le_one {q : S → ℝ} (hq : q ∈ (Cap : Set (S → ℝ))) (s : S) : q s ≤ 1 := by
  have h := single_le_sum (f := fun s => q s * q s) (fun s _ => mul_self_nonneg _) (mem_univ s)
  have h1 : q s * q s ≤ 1 := by have := hq.1; unfold dot at this; linarith
  nlinarith [hq.2 s]

/-- (ii)–(iii) A compatible flattening exists for every continuous weight. -/
theorem flat_exists {P : Set (S → ℝ)} {ε W : ℝ} {w : (S → ℝ) → ℝ} (k : S) (hε : 0 < ε) (hW : 0 < W)
    (hP : P ⊆ Cap) (hPε : ∀ p ∈ P, ∀ s, ε ≤ p s) (hPc : IsCompact P) (hne : P.Nonempty)
    (hw : ContinuousOn w P) (hwε : ∀ p ∈ P, ε ≤ w p) (hwW : ∀ p ∈ P, w p ≤ W) :
    ∃ h : ℝ → ℝ, Flat P ε W h k w := by
  set X : (S → ℝ) → S → ℝ := trade w k
  have hXc : ContinuousOn X P := continuousOn_pi.2 fun s => by
    show ContinuousOn (fun p => w p * dirk k p s) P
    unfold dirk
    exact hw.mul (continuous_const.sub ((continuous_apply k).mul (continuous_apply s))).continuousOn
  have hUC := Metric.uniformContinuousOn_iff.1 (hPc.uniformContinuousOn_of_continuous hXc)
  choose δ hδpos hδ using fun n : ℕ => hUC (ρ n) (ρ_pos n)
  obtain ⟨C, hC⟩ := hPc.exists_bound_of_continuousOn hXc
  set B : ℝ := 2 * max C 0
  have hB0 : 0 ≤ B := by positivity
  have hdB : ∀ p ∈ P, ∀ q ∈ P, ∀ s, |X p s - X q s| ≤ B := fun p hp q hq s => by
    have h1 : |X p s| ≤ max C 0 := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (X p) s : |X p s| ≤ ‖X p‖).trans
      ((hC p hp).trans (le_max_left _ _))
    have h2 : |X q s| ≤ max C 0 := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (X q) s : |X q s| ≤ ‖X q‖).trans
      ((hC q hq).trans (le_max_left _ _))
    calc |X p s - X q s| ≤ |X p s| + |X q s| := abs_sub _ _
      _ ≤ B := by linarith
  set d' := dmin δ
  have hd'pos := dmin_pos hδpos
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  set c : ℝ := ε ^ 2 / Fintype.card S
  have hc : 0 < c := by positivity
  set a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2) * min 1 (c * d' n ^ 2 / (B + 1))
  have ha : Coef a := ⟨fun n => mul_pos (by positivity) (lt_min one_pos (by have := hd'pos n; positivity)),
    fun n => mul_le_of_le_one_right (by positivity) (min_le_left _ _)⟩
  refine ⟨flat a, ⟨hε, hW, hP, hPε, hPc, hne, hw, hwε, hwW, flat_cont ha, flat_zero ha,
    fun t ht => flat_pos ha ht, flat_strict ha, fun x y hxy => flat_slope ha hxy, ?_⟩⟩
  intro p hp q hq
  have hqp : dot q p ≤ 1 := ContinuousMantel.dot_le_one q p (hP hq).1 (hP hp).1
  -- one coordinate at a time
  have hone : ∀ s, flat a (X p s - X q s) ≤ c * (1 - dot q p) := by
    intro s
    set σ := X p s - X q s
    by_cases hσ : σ = 0
    · rw [hσ, flat_zero ha]; exact mul_nonneg hc.le (by linarith)
    have hex : ∃ n, ρ n < |σ| := exists_pow_lt_of_lt_one (abs_pos.2 hσ) (by norm_num)
    classical
    set N := Nat.find hex
    have hN : ρ N < |σ| := Nat.find_spec hex
    have hlow : ∀ n, n < N → |σ| ≤ ρ n := fun n hn => not_lt.1 (Nat.find_min hex hn)
    -- far apart in prices
    have hfar : δ N ≤ dist p q := by
      by_contra hcon
      have := hδ N p hp q hq (not_le.1 hcon)
      have h2 : |σ| ≤ dist (X p) (X q) := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist (X p) (X q) s
      linarith
    have hgap : d' N ^ 2 / 2 ≤ 1 - dot q p := by
      have h1 : d' N ≤ dist p q := (dmin_le δ N).trans hfar
      have h2 := dist_sq_le (hP hp).1 (hP hq).1
      rw [dot_comm] at h2
      nlinarith [hd'pos N, sq_nonneg (dist p q - d' N)]
    -- termwise bound
    have hterm : ∀ n, a n * T (ρ n) σ ≤ (1 / 2 : ℝ) ^ (n + 2) * (c * d' N ^ 2) := by
      intro n
      rcases lt_or_ge n N with hn | hn
      · rw [T_zero_of (hlow n hn), mul_zero]; positivity
      · have hT : T (ρ n) σ ≤ B := (T_le (ρ_pos n).le).trans (hdB p hp q hq s)
        have hmin : min 1 (c * d' n ^ 2 / (B + 1)) * B ≤ c * d' N ^ 2 := by
          have h1 : min 1 (c * d' n ^ 2 / (B + 1)) * B ≤ c * d' n ^ 2 / (B + 1) * B :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hB0
          have h2 : c * d' n ^ 2 / (B + 1) * B ≤ c * d' n ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith [hd'pos n, hc]
          have h3 : d' n ≤ d' N := dmin_anti δ hn
          have h4 : c * d' n ^ 2 ≤ c * d' N ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd'pos n).le h3 2) hc.le
          linarith
        calc a n * T (ρ n) σ ≤ a n * B := mul_le_mul_of_nonneg_left hT (ha.pos n).le
          _ = (1 / 2 : ℝ) ^ (n + 2) * (min 1 (c * d' n ^ 2 / (B + 1)) * B) := by simp only [a]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)
    have hsum : flat a σ ≤ c * d' N ^ 2 / 2 := by
      unfold flat
      calc ∑' n, a n * T (ρ n) σ ≤ ∑' n, (1 / 2 : ℝ) ^ (n + 2) * (c * d' N ^ 2) :=
            Summable.tsum_le_tsum hterm (summ ha σ) (geom_sum.summable.mul_right _)
        _ = c * d' N ^ 2 / 2 := by rw [tsum_mul_right, geom_sum.tsum_eq]; ring
    calc flat a σ ≤ c * d' N ^ 2 / 2 := hsum
      _ = c * (d' N ^ 2 / 2) := by ring
      _ ≤ c * (1 - dot q p) := mul_le_mul_of_nonneg_left hgap hc.le
  calc ∑ s, q s * flat a (X p s - X q s) ≤ ∑ _s : S, c * (1 - dot q p) :=
        sum_le_sum fun s _ => by
          have h1 := hone s
          have h2 := coord_le_one (hP hq) s
          have h3 := (hP hq).2 s
          have h4 : 0 ≤ flat a (X p s - X q s) := by
            by_cases e : X p s - X q s = 0
            · rw [e, flat_zero ha]
            · exact (flat_pos ha e).le
          nlinarith
    _ = ε ^ 2 * (1 - dot q p) := by
      rw [sum_const, card_univ, nsmul_eq_mul]; simp only [c]; field_simp

/-- The `ε`-interior of the unit price set. -/
def E (ε : ℝ) : Set (S → ℝ) := {p | p ∈ (Cap : Set (S → ℝ)) ∧ ∀ s, ε ≤ p s}

omit [DecidableEq S] in
/-- The `ε`-interior is compact. -/
lemma E_compact {ε : ℝ} (hε : 0 < ε) : IsCompact (E (S := S) ε) := by
  have he : E (S := S) ε = {p | dot p p = 1} ∩ ⋂ s, {p : S → ℝ | ε ≤ p s} := by
    ext p
    simp only [E, Cap, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun s => hε.trans_le (h2 s)⟩, h2⟩
  have hdot : Continuous fun p : S → ℝ => dot p p := by unfold dot; fun_prop
  have hcl : IsClosed (E (S := S) ε) := by
    rw [he]
    exact (isClosed_eq hdot continuous_const).inter
      (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : S → ℝ)) (r := 1)).subset fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
  rw [Real.norm_eq_abs, abs_of_pos (hp.1.2 s)]
  exact coord_le_one hp.1 s

/-- (iii) The STRICT Sonnenschein–Mantel–Debreu decomposition for continuous excess demand. -/
theorem strict_debreu (z : (S → ℝ) → S → ℝ) (ε M : ℝ) (hε : 0 < ε) (hM : 0 ≤ M)
    (hne : (E (S := S) ε).Nonempty) (hW : ∀ p ∈ E ε, dot p (z p) = 0)
    (hz : ∀ k, ∀ q ∈ E ε, |z q k| ≤ M) (hzc : ∀ k, ContinuousOn (fun q => z q k) (E ε)) :
    let w : S → (S → ℝ) → ℝ := fun k q => (M / ε + 1) * q k + z q k
    let x : S → (S → ℝ) → S → ℝ := fun k => trade (w k) k
    ∃ h : S → ℝ → ℝ, ∀ k, Flat (E ε) ε (M / ε + 1 + M) (h k) k (w k) ∧
      (∀ p ∈ E ε, ∀ s, z p s = ∑ k, x k p s) ∧
      (∀ p ∈ E ε, dot p (x k p) = 0) ∧
      (∀ p ∈ E ε, ∀ y, dot p y ≤ 0 → y ≠ x k p →
        U (E ε) ε (M / ε + 1 + M) (h k) k (w k) y < U (E ε) ε (M / ε + 1 + M) (h k) k (w k) (x k p)) ∧
      Continuous (U (E ε) ε (M / ε + 1 + M) (h k) k (w k)) := by
  intro w x
  have hP : E (S := S) ε ⊆ Cap := fun p hp => hp.1
  have hWpos : 0 < M / ε + 1 + M := by positivity
  have hwε : ∀ k, ∀ q ∈ E (S := S) ε, ε ≤ w k q := fun k q hq =>
    weight_ge z k hε hM (hz k q hq) (hq.2 k)
  have hwW : ∀ k, ∀ q ∈ E (S := S) ε, w k q ≤ M / ε + 1 + M := fun k q hq => by
    have h1 := coord_le_one hq.1 k
    have h2 := (abs_le.1 (hz k q hq)).2
    have h3 : 0 ≤ M / ε + 1 := by positivity
    show (M / ε + 1) * q k + z q k ≤ M / ε + 1 + M
    nlinarith
  have hwc : ∀ k, ContinuousOn (w k) (E (S := S) ε) := fun k =>
    ((continuous_const.mul (continuous_apply k)).continuousOn).add (hzc k)
  choose h hF using fun k => flat_exists k hε hWpos hP (fun p hp => hp.2) (E_compact hε) hne
    (hwc k) (hwε k) (hwW k)
  refine ⟨h, fun k => ⟨hF k, fun p hp s => decomp (M / ε + 1) z p hp.1.1 (hW p hp) s,
    fun p hp => budget _ k p hp.1.1, fun p hp y hy hne' => rational_strict (hF k) hp hy hne',
    StrictRevealed.continuous (hF k)⟩⟩

end FlatExists

end

#print axioms FlatExists.flat_strict
#print axioms FlatExists.flat_exists
#print axioms FlatExists.E_compact
#print axioms FlatExists.strict_debreu
