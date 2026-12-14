import SingleIssueUnique

/-! Stage 753 (draft): uniqueness of the A3 equilibrium with reserve income for ANY number of issues, and uniqueness
of the 751 path (the open item of 749, 751 and 752).

Key inequality (`two_eq_ineq`). For weights `p > 0`, state wealths `a, b ≥ 0` (not all zero) and income `y > 0`,
  `Σ p b/(a+y) / Σ p a/(a+y) + Σ p a/(b+y) / Σ p b/(b+y) ≥ 2`, with equality only if `a = b`.
Proof: along the segment `x_t = a + t (b − a)` put `g(t) = Σ p d/(x_t+y) / Σ p x_t/(x_t+y)`, `d = b − a`. Then the left
side minus 2 is `g(0) − g(1)`. Writing `z = d/(x+y)`, `ρ = x/(x+y) ∈ [0,1)`, the numerator of `g'` is
`−(A B + M (M − C))` with `A = Σ p ρ`, `B = Σ p z²`, `M = Σ p z`, `C = Σ p z ρ`. Cauchy–Schwarz and `ρ² ≤ ρ` give
`C² ≤ A B`, and `4(AB + M² − MC) = 4(AB − C²) + (2M − C)² + 3C² ≥ 3AB > 0` when `d ≠ 0`. So `g` is strictly
decreasing on `[0,1]` (mean value theorem).
Uniqueness (`multi_unique`): the first-order conditions give `q · u' ≥ S · X/Y` and `q' · u ≥ S · U/V` (`spend_ge`),
so each household's `Σ_j (u_j − u'_j)(q_j − q'_j) ≤ S (2 − X/Y − U/V) ≤ 0`, while the aggregate is `≥ 0` because
supply is nondecreasing. Hence every household's state wealth is the same in both equilibria, so are the weights,
the price of every issue that is held in either equilibrium, and the aggregate volume of every issue.
Path (`path_unique_multi`): the 751 savings rule uses only state wealth, so the whole savings path is unique.
Not claimed: uniqueness of individual holdings when issues are redundant (666: a fact, not a gap); prices of issues
held in neither equilibrium (any price at or below cost clears with zero supply).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace MultiIssueUnique
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice NegishiFace NegishiCommon NegishiHetero ReserveLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-! ### The key inequality -/

/-- The segment from `a` to `b`. -/
def seg (a b : Sx → ℝ) (t : ℝ) (s : Sx) : ℝ := a s + t * (b s - a s)

def Nf (p a b : Sx → ℝ) (y t : ℝ) : ℝ := ∑ s, p s * ((b s - a s) / (seg a b t s + y))

def Mf (p a b : Sx → ℝ) (y t : ℝ) : ℝ := ∑ s, p s * (seg a b t s / (seg a b t s + y))

omit [Fintype Sx] in
lemma seg_nonneg {a b : Sx → ℝ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (s : Sx) : 0 ≤ seg a b t s := by
  have e : seg a b t s = (1 - t) * a s + t * b s := by unfold seg; ring
  rw [e]
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  exact add_nonneg (mul_nonneg h1 (ha s)) (mul_nonneg ht.1 (hb s))

omit [Fintype Sx] in
lemma seg_pos_some {a b : Sx → ℝ} (hb : ∀ s, 0 ≤ b s) (hpa : ∃ s, 0 < a s) (hpb : ∃ s, 0 < b s)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∃ s, 0 < seg a b t s := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · obtain ⟨s0, hs0⟩ := hpa
    refine ⟨s0, ?_⟩
    have e : seg a b t s0 = (1 - t) * a s0 + t * b s0 := by unfold seg; ring
    rw [e]
    have := mul_pos (sub_pos.2 h) hs0
    nlinarith [mul_nonneg ht.1 (hb s0)]
  · obtain ⟨s1, hs1⟩ := hpb
    refine ⟨s1, ?_⟩
    subst h
    unfold seg
    linarith

omit [Fintype Sx] in
lemma hd_segN (a b : Sx → ℝ) (t : ℝ) (s : Sx) :
    HasDerivAt (fun t => seg a b t s) (b s - a s) t := by
  have h := ((hasDerivAt_id t).mul_const (b s - a s)).const_add (a s)
  unfold seg
  simpa using h

omit [Fintype Sx] in
lemma hd_seg (a b : Sx → ℝ) (y t : ℝ) (s : Sx) :
    HasDerivAt (fun t => seg a b t s + y) (b s - a s) t :=
  (hd_segN a b t s).add_const y

lemma hd_N (p a b : Sx → ℝ) (y t : ℝ) (he : ∀ s, seg a b t s + y ≠ 0) :
    HasDerivAt (fun t => Nf p a b y t)
      (∑ s, p s * ((0 * (seg a b t s + y) - (b s - a s) * (b s - a s)) / (seg a b t s + y) ^ 2)) t := by
  unfold Nf
  exact HasDerivAt.fun_sum fun s _ =>
    ((hasDerivAt_const t (b s - a s)).fun_div (hd_seg a b y t s) (he s)).const_mul (p s)

lemma hd_M (p a b : Sx → ℝ) (y t : ℝ) (he : ∀ s, seg a b t s + y ≠ 0) :
    HasDerivAt (fun t => Mf p a b y t)
      (∑ s, p s * (((b s - a s) * (seg a b t s + y) - seg a b t s * (b s - a s)) / (seg a b t s + y) ^ 2)) t := by
  unfold Mf
  exact HasDerivAt.fun_sum fun s _ =>
    ((hd_segN a b t s).fun_div (hd_seg a b y t s) (he s)).const_mul (p s)

/-- The sign of the derivative numerator (Cauchy–Schwarz plus `ρ² ≤ ρ`). -/
lemma key_neg (p x d : Sx → ℝ) (y : ℝ) (hp : ∀ s, 0 < p s) (hy : 0 < y) (hx : ∀ s, 0 ≤ x s)
    (hxpos : ∃ s, 0 < x s) (hd : ∃ s, d s ≠ 0) :
    (∑ s, p s * ((0 * (x s + y) - d s * d s) / (x s + y) ^ 2)) * (∑ s, p s * (x s / (x s + y)))
      - (∑ s, p s * (d s / (x s + y))) *
        (∑ s, p s * ((d s * (x s + y) - x s * d s) / (x s + y) ^ 2)) < 0 := by
  have hD : ∀ s, 0 < x s + y := fun s => by linarith [hx s]
  set z : Sx → ℝ := fun s => d s / (x s + y) with hz
  set ρ : Sx → ℝ := fun s => x s / (x s + y) with hρ
  have e1 : ∀ s, p s * ((0 * (x s + y) - d s * d s) / (x s + y) ^ 2) = -(p s * z s ^ 2) := fun s => by
    simp only [hz]; field_simp; ring
  have e2 : ∀ s, p s * ((d s * (x s + y) - x s * d s) / (x s + y) ^ 2) = p s * z s - p s * (z s * ρ s) :=
    fun s => by simp only [hz, hρ]; field_simp
  rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_congr rfl fun s _ => e2 s, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  change -(∑ s, p s * z s ^ 2) * (∑ s, p s * ρ s) - (∑ s, p s * z s) *
    ((∑ s, p s * z s) - ∑ s, p s * (z s * ρ s)) < 0
  set A := ∑ s, p s * ρ s
  set B := ∑ s, p s * z s ^ 2
  set M := ∑ s, p s * z s
  set C := ∑ s, p s * (z s * ρ s)
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => div_nonneg (hx s) (hD s).le
  have hρ1 : ∀ s, ρ s ≤ 1 := fun s => (div_le_one (hD s)).2 (by linarith)
  have hCS : C ^ 2 ≤ A * B := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => mul_nonneg (hp s).le (hρ0 s))
      (fun s _ => mul_nonneg (hp s).le (sq_nonneg _)) fun s _ => ?_
    have hq : ρ s ^ 2 ≤ ρ s := by nlinarith [hρ0 s, hρ1 s]
    calc (p s * (z s * ρ s)) ^ 2 = (p s * z s) ^ 2 * ρ s ^ 2 := by ring
      _ ≤ (p s * z s) ^ 2 * ρ s := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = p s * ρ s * (p s * z s ^ 2) := by ring
  have hA : 0 < A := by
    obtain ⟨s0, hs0⟩ := hxpos
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hp s).le (hρ0 s))
      ⟨s0, mem_univ _, mul_pos (hp s0) (div_pos hs0 (hD s0))⟩
  have hB : 0 < B := by
    obtain ⟨s1, hs1⟩ := hd
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hp s).le (sq_nonneg _))
      ⟨s1, mem_univ _, mul_pos (hp s1) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (div_ne_zero hs1 (hD s1).ne'))))⟩
  have hAB := mul_pos hA hB
  nlinarith [sq_nonneg (2 * M - C)]

lemma Mf_pos {p a b : Sx → ℝ} (hp : ∀ s, 0 < p s) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hpa : ∃ s, 0 < a s) (hpb : ∃ s, 0 < b s) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < Mf p a b y t := by
  obtain ⟨s0, hs0⟩ := seg_pos_some hb hpa hpb ht
  have hD : ∀ s, 0 < seg a b t s + y := fun s => by linarith [seg_nonneg ha hb ht s]
  exact Finset.sum_pos' (fun s _ => mul_nonneg (hp s).le (div_nonneg (seg_nonneg ha hb ht s) (hD s).le))
    ⟨s0, mem_univ _, mul_pos (hp s0) (div_pos hs0 (hD s0))⟩

/-- `g` is strictly decreasing from `0` to `1` when `a ≠ b`. -/
theorem g_strict {p a b : Sx → ℝ} (hp : ∀ s, 0 < p s) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hpa : ∃ s, 0 < a s) (hpb : ∃ s, 0 < b s) {y : ℝ} (hy : 0 < y) (hd : ∃ s, a s ≠ b s) :
    Nf p a b y 1 / Mf p a b y 1 < Nf p a b y 0 / Mf p a b y 0 := by
  have he : ∀ t ∈ Icc (0:ℝ) 1, ∀ s, seg a b t s + y ≠ 0 := fun t ht s => by
    linarith [seg_nonneg ha hb ht s]
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => Nf p a b y t / Mf p a b y t)
      (((∑ s, p s * ((0 * (seg a b t s + y) - (b s - a s) * (b s - a s)) / (seg a b t s + y) ^ 2)) *
          Mf p a b y t - Nf p a b y t *
          (∑ s, p s * (((b s - a s) * (seg a b t s + y) - seg a b t s * (b s - a s)) /
            (seg a b t s + y) ^ 2))) / Mf p a b y t ^ 2) t := fun t ht =>
    (hd_N p a b y t (he t ht)).fun_div (hd_M p a b y t (he t ht)) (Mf_pos hp ha hb hpa hpb hy ht).ne'
  have hanti : StrictAntiOn (fun t => Nf p a b y t / Mf p a b y t) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      rw [(hderiv t ht').deriv]
      refine div_neg_of_neg_of_pos ?_ (pow_pos (Mf_pos hp ha hb hpa hpb hy ht') 2)
      obtain ⟨s1, hs1⟩ := hd
      exact key_neg p (fun s => seg a b t s) (fun s => b s - a s) y hp hy (seg_nonneg ha hb ht')
        (seg_pos_some hb hpa hpb ht') ⟨s1, sub_ne_zero.2 (Ne.symm hs1)⟩
  exact hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

lemma pos_of_phi {p a : Sx → ℝ} (ha : ∀ s, 0 ≤ a s) {y : ℝ} (hY : 0 < ∑ s, p s * (a s / (a s + y))) :
    ∃ s, 0 < a s := by
  by_contra hc
  push Not at hc
  have : ∑ s, p s * (a s / (a s + y)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [le_antisymm (hc s) (ha s)]; simp
  linarith

/-- The key inequality: `X/Y + U/V ≥ 2`, strictly unless `a = b`. -/
theorem two_eq_ineq {p a b : Sx → ℝ} (hp : ∀ s, 0 < p s) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    {y : ℝ} (hy : 0 < y) (hY : 0 < ∑ s, p s * (a s / (a s + y))) (hV : 0 < ∑ s, p s * (b s / (b s + y))) :
    2 ≤ (∑ s, p s * (b s / (a s + y))) / (∑ s, p s * (a s / (a s + y))) +
        (∑ s, p s * (a s / (b s + y))) / (∑ s, p s * (b s / (b s + y))) ∧
    (a ≠ b → 2 < (∑ s, p s * (b s / (a s + y))) / (∑ s, p s * (a s / (a s + y))) +
        (∑ s, p s * (a s / (b s + y))) / (∑ s, p s * (b s / (b s + y)))) := by
  set X := ∑ s, p s * (b s / (a s + y))
  set Y := ∑ s, p s * (a s / (a s + y))
  set U := ∑ s, p s * (a s / (b s + y))
  set V := ∑ s, p s * (b s / (b s + y))
  have strict : a ≠ b → 2 < X / Y + U / V := fun hne => by
    have hd : ∃ s, a s ≠ b s := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hg := g_strict hp ha hb (pos_of_phi ha hY) (pos_of_phi hb hV) hy hd
    have s0 : ∀ s, seg a b 0 s = a s := fun s => by unfold seg; ring
    have s1 : ∀ s, seg a b 1 s = b s := fun s => by unfold seg; ring
    have N0 : Nf p a b y 0 = X - Y := by
      unfold Nf; simp only [s0, X, Y]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [sub_div, mul_sub]
    have M0 : Mf p a b y 0 = Y := by unfold Mf; simp only [s0, Y]
    have N1 : Nf p a b y 1 = V - U := by
      unfold Nf; simp only [s1, U, V]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [sub_div, mul_sub]
    have M1 : Mf p a b y 1 = V := by unfold Mf; simp only [s1, V]
    rw [N0, M0, N1, M1] at hg
    rw [sub_div, div_self hV.ne', sub_div, div_self hY.ne'] at hg
    linarith
  refine ⟨?_, strict⟩
  by_cases hab : a = b
  · have hXY : X = Y := by simp only [X, Y, hab]
    have hUV : U = V := by simp only [U, V, hab]
    rw [hXY, hUV, div_self hY.ne', div_self hV.ne']; norm_num
  · exact (strict hab).le

/-! ### The economy -/

/-- Spending on any bundle `v` at the reservation prices of a household that holds `u`. -/
theorem spend_cross (π : Sx → ℝ) (R : Sx → J → ℝ) (w y : ℝ) (u v : J → ℝ) :
    ∑ j, v j * resvY π R w y u j = w * ∑ s, π s * (W R v s / (W R u s + y)) := by
  unfold resvY
  calc ∑ j, v j * (w * ∑ s, π s * R s j / (W R u s + y))
      = ∑ j, ∑ s, w * (π s * (R s j * v j / (W R u s + y))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun s _ => by ring
    _ = ∑ s, ∑ j, w * (π s * (R s j * v j / (W R u s + y))) := sum_comm
    _ = w * ∑ s, π s * (W R v s / (W R u s + y)) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum, ← mul_sum, ← sum_div]
        rfl

/-- The budget with the first-order conditions: `w · φ(u) = S`. -/
theorem budget_phi {π : Sx → ℝ} {R : Sx → J → ℝ} {w y S : ℝ} {q u : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    (heq : ∀ j, 0 < u j → resvY π R w y u j = q j) (hb : ∑ j, q j * u j = S) :
    w * phi π R y u = S := by
  rw [← spend_resvY, ← hb]
  refine sum_congr rfl fun j _ => ?_
  rcases (hu j).lt_or_eq with h | h
  · rw [heq j h]; ring
  · rw [← h]; ring

/-- Spending bound: the cost of any `v ≥ 0` is at least its value at reservation prices. -/
theorem spend_ge {π : Sx → ℝ} {R : Sx → J → ℝ} {w y : ℝ} {q u v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hle : ∀ j, resvY π R w y u j ≤ q j) :
    w * ∑ s, π s * (W R v s / (W R u s + y)) ≤ ∑ j, q j * v j := by
  rw [← spend_cross]
  exact sum_le_sum fun j _ => by rw [mul_comm (q j)]; exact mul_le_mul_of_nonneg_left (hle j) (hv j)

omit [Fintype Sx] in
lemma W_nonneg {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) (s : Sx) :
    0 ≤ W R u s := sum_nonneg fun j _ => mul_nonneg (hR s j) (hu j)

/-- One household's term: `Σ_j (u_j − u'_j)(q_j − q'_j) ≤ S (2 − X/Y − U/V)`, with `Y = φ(u)`, `V = φ(u')`. -/
theorem house_Y {π : Sx → ℝ} {R : Sx → J → ℝ} {y S : ℝ} (hS : 0 < S)
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') {q q' u u' : J → ℝ} (hu : ∀ j, 0 ≤ u j) (hu' : ∀ j, 0 ≤ u' j)
    (hle : ∀ j, resvY π R w y u j ≤ q j) (heq : ∀ j, 0 < u j → resvY π R w y u j = q j)
    (hb : ∑ j, q j * u j = S)
    (hle' : ∀ j, resvY π R w' y u' j ≤ q' j) (heq' : ∀ j, 0 < u' j → resvY π R w' y u' j = q' j)
    (hb' : ∑ j, q' j * u' j = S) :
    0 < phi π R y u ∧ 0 < phi π R y u' ∧ w * phi π R y u = S ∧ w' * phi π R y u' = S ∧
    ∑ j, (u j - u' j) * (q j - q' j) ≤
      S * (2 - ((∑ s, π s * (W R u' s / (W R u s + y))) / phi π R y u +
        (∑ s, π s * (W R u s / (W R u' s + y))) / phi π R y u')) := by
  have e1 := budget_phi hu heq hb
  have e2 := budget_phi hu' heq' hb'
  have g1 := spend_ge (v := u') hu' hle
  have g2 := spend_ge (v := u) hu hle'
  have hY : 0 < phi π R y u := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hw.le, h⟩)]
  have hV : 0 < phi π R y u' := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hw'.le, h⟩)]
  refine ⟨hY, hV, e1, e2, ?_⟩
  set X := ∑ s, π s * (W R u' s / (W R u s + y))
  set U := ∑ s, π s * (W R u s / (W R u' s + y))
  have hw1 : w = S / phi π R y u := by rw [← e1]; field_simp
  have hw2 : w' = S / phi π R y u' := by rw [← e2]; field_simp
  have split : ∑ j, (u j - u' j) * (q j - q' j) =
      ∑ j, q j * u j - ∑ j, q j * u' j - ∑ j, q' j * u j + ∑ j, q' j * u' j := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [split, hb, hb']
  have k1 : S * (X / phi π R y u) = w * X := by rw [hw1]; ring
  have k2 : S * (U / phi π R y u') = w' * U := by rw [hw2]; ring
  have : S * (2 - (X / phi π R y u + U / phi π R y u')) = 2 * S - w * X - w' * U := by
    rw [← k1, ← k2]; ring
  rw [this]
  linarith

lemma holder {f : Hh → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.2 (sum_nonpos fun i _ => hc i))

/-- Uniqueness of the A3 equilibrium with reserve income for any number of issues: state wealth of every household,
the weights, the price of every issue held in either equilibrium, and every aggregate volume. -/
theorem multi_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {x x' : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (hx : IsEq θ K c π R y S x) (hx' : IsEq θ K c π R y S x') :
    (∀ h, W R (x.2.2 h) = W R (x'.2.2 h)) ∧ x.1 = x'.1 ∧
    (∀ j, (0 < ∑ h, x.2.2 h j ∨ 0 < ∑ h, x'.2.2 h j) → x.2.1 j = x'.2.1 j) ∧
    (∀ j, ∑ h, x.2.2 h j = ∑ h, x'.2.2 h j) := by
  obtain ⟨hw, ⟨hu, -⟩, -, hle, heq, hcl, hbud⟩ := hx
  obtain ⟨hw', ⟨hu', -⟩, -, hle', heq', hcl', hbud'⟩ := hx'
  have HH := fun h => house_Y (π := π h) (R := R) (y := y h) (hS h) (hw h) (hw' h) (hu h) (hu' h)
    (hle h) (heq h) (hbud h) (hle' h) (heq' h) (hbud' h)
  set r : Hh → ℝ := fun h => (∑ s, π h s * (W R (x'.2.2 h) s / (W R (x.2.2 h) s + y h))) / phi (π h) R (y h) (x.2.2 h) +
    (∑ s, π h s * (W R (x.2.2 h) s / (W R (x'.2.2 h) s + y h))) / phi (π h) R (y h) (x'.2.2 h) with hr
  have TE := fun h => two_eq_ineq (hπ h) (W_nonneg hR (hu h)) (W_nonneg hR (hu' h)) (hy h) (HH h).1 (HH h).2.1
  have hagg : 0 ≤ ∑ h, ∑ j, (x.2.2 h j - x'.2.2 h j) * (x.2.1 j - x'.2.1 j) := by
    rw [sum_comm]
    refine sum_nonneg fun j _ => ?_
    rw [← sum_mul, sum_sub_distrib, hcl j, hcl' j]
    exact OverlapHeteroExistence.supplyC_mono (hθ j)
  have hz : ∑ h, S h * (2 - r h) = 0 := le_antisymm
    (sum_nonpos fun h _ => mul_nonpos_of_nonneg_of_nonpos (hS h).le (by linarith [show 2 ≤ r h from (TE h).1]))
    (hagg.trans (sum_le_sum fun h _ => (HH h).2.2.2.2))
  have hW : ∀ h, W R (x.2.2 h) = W R (x'.2.2 h) := fun h => by
    have z := (Finset.sum_eq_zero_iff_of_nonpos (fun h _ => mul_nonpos_of_nonneg_of_nonpos (hS h).le
      (by linarith [show 2 ≤ r h from (TE h).1]))).1 hz h (mem_univ _)
    have : r h = 2 := by
      rcases mul_eq_zero.1 z with h1 | h1
      · exact absurd h1 (hS h).ne'
      · linarith
    by_contra hne
    have := (show W R (x.2.2 h) ≠ W R (x'.2.2 h) → 2 < r h from (TE h).2) hne
    linarith
  have hphi : ∀ h, phi (π h) R (y h) (x.2.2 h) = phi (π h) R (y h) (x'.2.2 h) := fun h => by
    unfold phi; rw [hW h]
  have hww : x.1 = x'.1 := funext fun h => by
    have e1 := (HH h).2.2.1; have e2 := (HH h).2.2.2.1
    rw [hphi h] at e1
    exact mul_right_cancel₀ (HH h).2.1.ne' (e1.trans e2.symm)
  have hres : ∀ h j, resvY (π h) R (x.1 h) (y h) (x.2.2 h) j = resvY (π h) R (x'.1 h) (y h) (x'.2.2 h) j :=
    fun h j => by unfold resvY; rw [hW h, hww]
  have le1 : ∀ j, 0 < ∑ h, x.2.2 h j → x.2.1 j ≤ x'.2.1 j := fun j hp => by
    obtain ⟨h0, h0p⟩ := holder hp
    rw [← heq h0 j h0p, hres]; exact hle' h0 j
  have le2 : ∀ j, 0 < ∑ h, x'.2.2 h j → x'.2.1 j ≤ x.2.1 j := fun j hp => by
    obtain ⟨h0, h0p⟩ := holder hp
    rw [← heq' h0 j h0p, ← hres]; exact hle h0 j
  have tr1 : ∀ j, 0 < ∑ h, x.2.2 h j → 0 < ∑ h, x'.2.2 h j := fun j hp => by
    rw [hcl' j]; rw [hcl j] at hp
    exact lt_of_lt_of_le hp (SingleIssueUnique.supplyC_mono (hθ j).le (le1 j (by rw [hcl j]; exact hp)))
  have tr2 : ∀ j, 0 < ∑ h, x'.2.2 h j → 0 < ∑ h, x.2.2 h j := fun j hp => by
    rw [hcl j]; rw [hcl' j] at hp
    exact lt_of_lt_of_le hp (SingleIssueUnique.supplyC_mono (hθ j).le (le2 j (by rw [hcl' j]; exact hp)))
  have hq : ∀ j, (0 < ∑ h, x.2.2 h j ∨ 0 < ∑ h, x'.2.2 h j) → x.2.1 j = x'.2.1 j := fun j hj => by
    rcases hj with h1 | h1
    · exact le_antisymm (le1 j h1) (le2 j (tr1 j h1))
    · exact le_antisymm (le1 j (tr2 j h1)) (le2 j h1)
  refine ⟨hW, hww, hq, fun j => ?_⟩
  by_cases h1 : 0 < ∑ h, x.2.2 h j
  · rw [hcl j, hcl' j, hq j (Or.inl h1)]
  · have a0 : ∑ h, x.2.2 h j = 0 := le_antisymm (not_lt.1 h1) (sum_nonneg fun h _ => hu h j)
    have b0 : ∑ h, x'.2.2 h j = 0 := le_antisymm (not_lt.1 fun h2 => h1 (tr2 j h2))
      (sum_nonneg fun h _ => hu' h j)
    rw [a0, b0]

/-- Uniqueness of the 751 savings path for any number of issues. -/
theorem path_unique_multi {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {β : ℝ} (σ : ℕ → Sx) {S S' : ℕ → Hh → ℝ} {x x' : ℕ → (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)}
    (h0 : S 0 = S' 0)
    (hp : ∀ t, (∀ h, 0 < S t h) ∧ IsEq θ K c π R y (S t) (x t) ∧
      ∀ h, S (t + 1) h = β * (W R ((x t).2.2 h) (σ t) + y h))
    (hp' : ∀ t, (∀ h, 0 < S' t h) ∧ IsEq θ K c π R y (S' t) (x' t) ∧
      ∀ h, S' (t + 1) h = β * (W R ((x' t).2.2 h) (σ t) + y h)) :
    ∀ t, S t = S' t ∧ (∀ h, W R ((x t).2.2 h) = W R ((x' t).2.2 h)) ∧ (x t).1 = (x' t).1 := by
  intro t
  induction t with
  | zero =>
    have e : IsEq θ K c π R y (S 0) (x' 0) := by rw [h0]; exact (hp' 0).2.1
    have m := multi_unique hθ hπ hR hy (hp 0).1 (hp 0).2.1 e
    exact ⟨h0, m.1, m.2.1⟩
  | succ n ih =>
    have hS : S (n + 1) = S' (n + 1) := funext fun h => by
      rw [(hp n).2.2 h, (hp' n).2.2 h, ih.2.1 h]
    have e : IsEq θ K c π R y (S (n + 1)) (x' (n + 1)) := by rw [hS]; exact (hp' (n + 1)).2.1
    have m := multi_unique hθ hπ hR hy (hp (n + 1)).1 (hp (n + 1)).2.1 e
    exact ⟨hS, m.1, m.2.1⟩

end MultiIssueUnique

end

#print axioms MultiIssueUnique.two_eq_ineq
#print axioms MultiIssueUnique.multi_unique
#print axioms MultiIssueUnique.path_unique_multi
