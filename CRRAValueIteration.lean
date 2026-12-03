import Mathlib

/-! Stage 768 (draft): value iteration for CRRA `γ ≠ 1` on the continuum `W ∈ (0, ∞)` (the open item of Stage 757).

A saver with wealth `W > 0` consumes `(1 − s) W` and saves the fraction `s ∈ (0, 1)`. Next wealth is
`ρ_j R s W` with probability `p_j` (finitely many shocks `ρ_j > 0`). Utility is `c^{1−γ}/(1−γ)` with `γ > 0`, `γ ≠ 1`.
For `γ > 1` this is unbounded below, and for `γ < 1` unbounded above, so 258/739 do not apply. The Bellman operator is
`T v W = sup_{s ∈ (0,1)} [((1−s)W)^{1−γ}/(1−γ) + β Σ_j p_j v(ρ_j R s W)]`.
Let `κ = β R^{1−γ} Σ_j p_j ρ_j^{1−γ}` and assume `κ < 1`.
(i)   `bound`, `attain`: `((1−s)^{1−γ} + K s^{1−γ})/(1−γ) ≤ (1 + K^{1/γ})^γ/(1−γ)`, with equality at `s = a/(1+a)`, where
      `a = K^{1/γ}`. Proved for both `γ < 1` and `γ > 1` from the tangent-line bound for the concave function
      `x ↦ x^{1−γ}/(1−γ)` (`tangent`).
(ii)  `T_hom`: `T` maps `A W^{1−γ}/(1−γ)` to `A' W^{1−γ}/(1−γ)`, where `A' = (1 + (κA)^{1/γ})^γ`, and the supremum is
      attained.
(iii) `coef_tendsto`: `x = A^{1/γ}` obeys `x' = 1 + κ^{1/γ} x`, so the coefficients converge to `A* = (1 − κ^{1/γ})^{−γ}`.
      `bellman`: the value `v* = A* W^{1−γ}/(1−γ)` solves the Bellman equation.
(iv)  `value_iteration`: from EVERY start `v₀` lying between two such functions (`A_lo, A_hi > 0`), the iterates `Tⁿ v₀`
      converge to `v*` at every `W > 0`. `unique`: `v*` is the only fixed point in this band.
(v)   `hom_concave`: `v*` and every homogeneous iterate are concave. So 757 `value_concave` applies to the CRRA saver.
Not claimed: that `v*` equals the supremum over all saving plans (a verification theorem with a transversality
condition); starts outside the band; infinitely many shock values. Status: draft. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace CRRAValueIteration

/-- `(u^e − 1)/e ≤ u − 1` for `e < 1`, `e ≠ 0`. -/
lemma key {e u : ℝ} (he1 : e < 1) (he0 : e ≠ 0) (hu : 0 < u) : u ^ e / e ≤ 1 / e + (u - 1) := by
  have hid : 1 / e + (u - 1) - u ^ e / e = (1 + e * (u - 1) - u ^ e) / e := by
    rw [sub_div, add_div, mul_div_cancel_left₀ _ he0]
  rcases lt_or_gt_of_ne he0 with h | h
  · have h1 : 1 + e * Real.log u ≤ u ^ e := by
      rw [Real.rpow_def_of_pos hu]
      have := Real.add_one_le_exp (Real.log u * e)
      linarith [mul_comm e (Real.log u)]
    have h2 : e * (u - 1) ≤ e * Real.log u :=
      mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hu) h.le
    have : 0 ≤ (1 + e * (u - 1) - u ^ e) / e := div_nonneg_of_nonpos (by linarith) h.le
    linarith
  · have h1 := Real.geom_mean_le_arith_mean2_weighted h.le (by linarith : (0 : ℝ) ≤ 1 - e) hu.le
      zero_le_one (by ring : e + (1 - e) = 1)
    rw [Real.one_rpow, mul_one] at h1
    have : 0 ≤ (1 + e * (u - 1) - u ^ e) / e := div_nonneg (by linarith) h.le
    linarith

/-- The tangent-line bound for the concave function `x ↦ x^e/e` (`e < 1`, `e ≠ 0`). -/
lemma tangent {e x y : ℝ} (he1 : e < 1) (he0 : e ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    x ^ e / e ≤ y ^ e / e + y ^ (e - 1) * (x - y) := by
  have hu : 0 < x / y := div_pos hx hy
  have hye := Real.rpow_pos_of_pos hy e
  have k := mul_le_mul_of_nonneg_left (key he1 he0 hu) hye.le
  have hx' : x ^ e = y ^ e * (x / y) ^ e := by
    rw [← Real.mul_rpow hy.le hu.le, mul_div_cancel₀ x hy.ne']
  have hyy : y ^ (e - 1) * y = y ^ e := by
    rw [Real.rpow_sub_one hy.ne', div_mul_cancel₀ _ hy.ne']
  have h3 : y ^ e * (x / y - 1) = y ^ (e - 1) * (x - y) := by
    rw [← hyy]; field_simp
  have h4 : y ^ e * (x / y) ^ e / e = y ^ e * ((x / y) ^ e / e) := by ring
  have h5 : y ^ e * (1 / e + (x / y - 1)) = y ^ e / e + y ^ e * (x / y - 1) := by ring
  rw [hx', h4]
  linarith

/-- Concavity of `x ↦ x^e/e` on `(0, ∞)`, from the tangent-line bound. -/
theorem psi_concave {e : ℝ} (he1 : e < 1) (he0 : e ≠ 0) : ConcaveOn ℝ (Ioi 0) fun x : ℝ => x ^ e / e := by
  refine ⟨convex_Ioi 0, fun x hx z hz a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have hx0 : (0 : ℝ) < x := hx
  have hz0 : (0 : ℝ) < z := hz
  have hy : 0 < a * x + (1 - a) * z := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h]; simpa using hz0
    · nlinarith [mul_pos h hx0, mul_nonneg hb hz0.le]
  have t1 := mul_le_mul_of_nonneg_left (tangent he1 he0 hx0 hy) ha
  have t2 := mul_le_mul_of_nonneg_left (tangent he1 he0 hz0 hy) hb
  have hlin : a * (x - (a * x + (1 - a) * z)) + (1 - a) * (z - (a * x + (1 - a) * z)) = 0 := by ring
  have hlin' : (a * x + (1 - a) * z) ^ (e - 1) *
      (a * (x - (a * x + (1 - a) * z)) + (1 - a) * (z - (a * x + (1 - a) * z))) = 0 := by
    rw [hlin, mul_zero]
  nlinarith

lemma pow_div_pow {a γ : ℝ} (ha : 0 < a) : a / a ^ (1 - γ) = a ^ γ := by
  rw [Real.rpow_sub ha, Real.rpow_one]; field_simp

lemma root_pow {γ X : ℝ} (hγ : 0 < γ) (hX : 0 < X) : (X ^ (1 / γ)) ^ γ = X := by
  rw [← Real.rpow_mul hX.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

lemma pow_root {γ X : ℝ} (hγ : 0 < γ) (hX : 0 < X) : (X ^ γ) ^ (1 / γ) = X := by
  rw [← Real.rpow_mul hX.le, mul_one_div_cancel hγ.ne', Real.rpow_one]

lemma scale {γ K s : ℝ} (hγ : 0 < γ) (hK : 0 < K) (hs : 0 < s) :
    K ^ (1 / γ) * (s / K ^ (1 / γ)) ^ (1 - γ) = K * s ^ (1 - γ) := by
  have ha := Real.rpow_pos_of_pos hK (1 / γ)
  have h1 : K ^ (1 / γ) / (K ^ (1 / γ)) ^ (1 - γ) = K := by
    rw [pow_div_pow ha, root_pow hγ hK]
  calc K ^ (1 / γ) * (s / K ^ (1 / γ)) ^ (1 - γ)
      = K ^ (1 / γ) / (K ^ (1 / γ)) ^ (1 - γ) * s ^ (1 - γ) := by
        rw [Real.div_rpow hs.le ha.le]; ring
    _ = K * s ^ (1 - γ) := by rw [h1]

lemma scaleS {γ S : ℝ} (hS : 0 < S) : S * (S⁻¹ ^ (1 - γ) / (1 - γ)) = S ^ γ / (1 - γ) := by
  rw [Real.inv_rpow hS.le, ← pow_div_pow (γ := γ) hS]; ring

/-- (i) The scaled one-step bound. -/
theorem bound {γ K s : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hK : 0 < K) (hs0 : 0 < s) (hs1 : s < 1) :
    ((1 - s) ^ (1 - γ) + K * s ^ (1 - γ)) / (1 - γ) ≤ (1 + K ^ (1 / γ)) ^ γ / (1 - γ) := by
  have he1 : 1 - γ < 1 := by linarith
  have he0 : 1 - γ ≠ 0 := fun h => hγ1 (by linarith)
  have ha0 : 0 < K ^ (1 / γ) := Real.rpow_pos_of_pos hK _
  have hS : 0 < 1 + K ^ (1 / γ) := by linarith
  have hy := inv_pos.2 hS
  have t1 := tangent he1 he0 (sub_pos.2 hs1) hy
  have t2 := mul_le_mul_of_nonneg_left (tangent he1 he0 (div_pos hs0 ha0) hy) ha0.le
  have hK' : K ^ (1 / γ) * ((s / K ^ (1 / γ)) ^ (1 - γ) / (1 - γ)) = K * s ^ (1 - γ) / (1 - γ) := by
    rw [← scale hγ hK hs0]; ring
  have hS' := scaleS (γ := γ) hS
  have h1 : (1 + K ^ (1 / γ)) * (1 + K ^ (1 / γ))⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
  have h2 : K ^ (1 / γ) * (s / K ^ (1 / γ)) = s := mul_div_cancel₀ s ha0.ne'
  have hlin : (1 + K ^ (1 / γ))⁻¹ ^ (1 - γ - 1) * ((1 - s - (1 + K ^ (1 / γ))⁻¹) +
      K ^ (1 / γ) * (s / K ^ (1 / γ) - (1 + K ^ (1 / γ))⁻¹)) = 0 := by
    have : (1 - s - (1 + K ^ (1 / γ))⁻¹) +
        K ^ (1 / γ) * (s / K ^ (1 / γ) - (1 + K ^ (1 / γ))⁻¹) = 0 := by linarith
    rw [this, mul_zero]
  have e2 : ((1 - s) ^ (1 - γ) + K * s ^ (1 - γ)) / (1 - γ) =
      (1 - s) ^ (1 - γ) / (1 - γ) + K * s ^ (1 - γ) / (1 - γ) := add_div _ _ _
  rw [e2]
  linarith

/-- (i) The bound is attained at `s = a/(1+a)`. -/
theorem attain {γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) :
    0 < K ^ (1 / γ) / (1 + K ^ (1 / γ)) ∧ K ^ (1 / γ) / (1 + K ^ (1 / γ)) < 1 ∧
    ((1 - K ^ (1 / γ) / (1 + K ^ (1 / γ))) ^ (1 - γ) +
        K * (K ^ (1 / γ) / (1 + K ^ (1 / γ))) ^ (1 - γ)) / (1 - γ) =
      (1 + K ^ (1 / γ)) ^ γ / (1 - γ) := by
  have ha0 : 0 < K ^ (1 / γ) := Real.rpow_pos_of_pos hK _
  have hS : 0 < 1 + K ^ (1 / γ) := by linarith
  refine ⟨div_pos ha0 hS, (div_lt_one hS).2 (by linarith), ?_⟩
  have e1 : 1 - K ^ (1 / γ) / (1 + K ^ (1 / γ)) = (1 + K ^ (1 / γ))⁻¹ := by
    rw [one_sub_div hS.ne', add_sub_cancel_right, one_div]
  have e2 : K ^ (1 / γ) / (1 + K ^ (1 / γ)) / K ^ (1 / γ) = (1 + K ^ (1 / γ))⁻¹ := by
    rw [div_right_comm, div_self ha0.ne', one_div]
  have hK' := scale hγ hK (div_pos ha0 hS)
  rw [e2] at hK'
  rw [e1, ← hK', ← scaleS (γ := γ) hS]; ring

variable {J : Type*} [Fintype J]

/-- Homogeneous value `A W^{1−γ}/(1−γ)`. -/
def hom (γ A W : ℝ) : ℝ := A * W ^ (1 - γ) / (1 - γ)

/-- Bellman objective at wealth `W` and saving fraction `s`. -/
def obj (γ β R : ℝ) (p ρ : J → ℝ) (v : ℝ → ℝ) (W s : ℝ) : ℝ :=
  ((1 - s) * W) ^ (1 - γ) / (1 - γ) + β * ∑ j, p j * v (ρ j * R * s * W)

/-- The Bellman operator on the continuum. -/
def T (γ β R : ℝ) (p ρ : J → ℝ) (v : ℝ → ℝ) (W : ℝ) : ℝ := sSup (obj γ β R p ρ v W '' Ioo 0 1)

/-- `κ = β R^{1−γ} E ρ^{1−γ}`. -/
def kap (γ β R : ℝ) (p ρ : J → ℝ) : ℝ := β * R ^ (1 - γ) * ∑ j, p j * ρ j ^ (1 - γ)

/-- The coefficient map `A ↦ (1 + (κA)^{1/γ})^γ`. -/
def next (γ k A : ℝ) : ℝ := (1 + (k * A) ^ (1 / γ)) ^ γ

def coef (γ k A0 : ℝ) : ℕ → ℝ
  | 0 => A0
  | n + 1 => next γ k (coef γ k A0 n)

/-- The limit coefficient `A* = (1/(1 − κ^{1/γ}))^γ`. -/
def Astar (γ k : ℝ) : ℝ := (1 / (1 - k ^ (1 / γ))) ^ γ

structure Hyp (γ β R : ℝ) (p ρ : J → ℝ) : Prop where
  hγ : 0 < γ
  hγ1 : γ ≠ 1
  hβ : 0 < β
  hR : 0 < R
  hp : ∀ j, 0 ≤ p j
  hp1 : ∑ j, p j = 1
  hρ : ∀ j, 0 < ρ j
  hκ : kap γ β R p ρ < 1

variable {γ β R : ℝ} {p ρ : J → ℝ}

lemma kap_pos (H : Hyp γ β R p ρ) : 0 < kap γ β R p ρ := by
  have hs : 0 < ∑ j, p j * ρ j ^ (1 - γ) := by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < p j := by
      by_contra h
      simp only [not_exists, not_and, not_lt] at h
      have := Finset.sum_nonpos h
      rw [H.hp1] at this
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (H.hp i) (Real.rpow_pos_of_pos (H.hρ i) _).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (Real.rpow_pos_of_pos (H.hρ j) _)⟩
  unfold kap
  exact mul_pos (mul_pos H.hβ (Real.rpow_pos_of_pos H.hR _)) hs

lemma next_pos {k A : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) : 0 < next γ k A := by
  have := Real.rpow_nonneg (mul_nonneg hk hA) (1 / γ)
  exact Real.rpow_pos_of_pos (by linarith) _

lemma coef_pos {k A0 : ℝ} (hk : 0 ≤ k) (hA0 : 0 < A0) (n : ℕ) : 0 < coef γ k A0 n := by
  cases n with
  | zero => exact hA0
  | succ n => exact next_pos hk (coef_pos hk hA0 n).le

lemma obj_hom (H : Hyp γ β R p ρ) (A : ℝ) {W s : ℝ} (hW : 0 < W) (hs0 : 0 < s) (hs1 : s < 1) :
    obj γ β R p ρ (hom γ A) W s =
      W ^ (1 - γ) * (((1 - s) ^ (1 - γ) + kap γ β R p ρ * A * s ^ (1 - γ)) / (1 - γ)) := by
  have hterm : ∀ j, p j * hom γ A (ρ j * R * s * W) =
      p j * ρ j ^ (1 - γ) * (A * R ^ (1 - γ) * s ^ (1 - γ) * W ^ (1 - γ) / (1 - γ)) := fun j => by
    unfold hom
    rw [Real.mul_rpow (mul_pos (mul_pos (H.hρ j) H.hR) hs0).le hW.le,
      Real.mul_rpow (mul_pos (H.hρ j) H.hR).le hs0.le, Real.mul_rpow (H.hρ j).le H.hR.le]
    ring
  unfold obj kap
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul,
    Real.mul_rpow (sub_pos.2 hs1).le hW.le]
  ring

/-- (ii) `T` maps homogeneous values to homogeneous values, and the supremum is attained. -/
theorem T_hom (H : Hyp γ β R p ρ) {A : ℝ} (hA : 0 < A) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj γ β R p ρ (hom γ A) W '' Ioo 0 1) (hom γ (next γ (kap γ β R p ρ) A) W) := by
  have hK := mul_pos (kap_pos H) hA
  have hWe := Real.rpow_pos_of_pos hW (1 - γ)
  obtain ⟨h0, h1, heq⟩ := attain H.hγ hK
  refine ⟨⟨_, ⟨h0, h1⟩, ?_⟩, ?_⟩
  · rw [obj_hom H A hW h0 h1, heq]; unfold hom next; ring
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [obj_hom H A hW hs0 hs1]
    have := mul_le_mul_of_nonneg_left (bound H.hγ H.hγ1 hK hs0 hs1) hWe.le
    refine this.trans (le_of_eq ?_)
    unfold hom next
    ring

lemma root_rec {k A : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hA : 0 ≤ A) :
    next γ k A ^ (1 / γ) = 1 + k ^ (1 / γ) * A ^ (1 / γ) := by
  have := Real.rpow_nonneg (mul_nonneg hk.le hA) (1 / γ)
  unfold next
  rw [pow_root hγ (by linarith), Real.mul_rpow hk.le hA]

/-- (iii) The coefficients converge to `A*`. -/
theorem coef_tendsto {k A0 : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hk1 : k < 1) (hA0 : 0 < A0) :
    Tendsto (coef γ (k) A0) atTop (𝓝 (Astar γ (k))) := by
  have hc0 : 0 < k ^ (1 / γ) := Real.rpow_pos_of_pos (hk) _
  have hc1 : k ^ (1 / γ) < 1 :=
    Real.rpow_lt_one (hk).le hk1 (one_div_pos.2 hγ)
  have hxs : (1 - k ^ (1 / γ)) * (1 / (1 - k ^ (1 / γ))) = 1 :=
    mul_one_div_cancel (by linarith)
  have hrec : ∀ n : ℕ, coef γ (k) A0 n ^ (1 / γ) - 1 / (1 - k ^ (1 / γ)) =
      (k ^ (1 / γ)) ^ n * (A0 ^ (1 / γ) - 1 / (1 - k ^ (1 / γ))) := by
    intro n
    induction n with
    | zero => simp only [coef, pow_zero, one_mul]
    | succ n ih =>
      rw [show coef γ (k) A0 (n + 1) = next γ (k) (coef γ (k) A0 n)
        from rfl, root_rec hγ hk (coef_pos hk.le hA0 n).le, pow_succ, mul_comm _ (k ^ (1 / γ)),
        mul_assoc, ← ih]
      linarith
  have hx : Tendsto (fun n => coef γ (k) A0 n ^ (1 / γ)) atTop
      (𝓝 (1 / (1 - k ^ (1 / γ)))) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const
      (A0 ^ (1 / γ) - 1 / (1 - k ^ (1 / γ)))).const_add (1 / (1 - k ^ (1 / γ)))
    simp only [zero_mul, add_zero] at h
    refine h.congr fun n => ?_
    linarith [hrec n]
  have h2 := hx.rpow_const (p := γ) (Or.inl (one_div_pos.2 (by linarith)).ne')
  refine h2.congr fun n => ?_
  exact root_pow hγ (coef_pos hk.le hA0 n)

lemma Astar_pos {k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hk1 : k < 1) : 0 < Astar γ (k) := by
  have hc1 : k ^ (1 / γ) < 1 :=
    Real.rpow_lt_one (hk).le hk1 (one_div_pos.2 hγ)
  exact Real.rpow_pos_of_pos (one_div_pos.2 (by linarith)) _

theorem next_Astar {k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hk1 : k < 1) :
    next γ (k) (Astar γ (k)) = Astar γ (k) := by
  have hc1 : k ^ (1 / γ) < 1 :=
    Real.rpow_lt_one (hk).le hk1 (one_div_pos.2 hγ)
  have hxs : (1 - k ^ (1 / γ)) * (1 / (1 - k ^ (1 / γ))) = 1 :=
    mul_one_div_cancel (by linarith)
  have hr := root_rec hγ hk (Astar_pos hγ hk hk1).le
  have h1 : Astar γ (k) ^ (1 / γ) = 1 / (1 - k ^ (1 / γ)) :=
    pow_root hγ (one_div_pos.2 (by linarith))
  have h2 : 1 + k ^ (1 / γ) * (1 / (1 - k ^ (1 / γ))) =
      1 / (1 - k ^ (1 / γ)) := by linarith
  rw [h1, h2] at hr
  have h3 := congrArg (fun X => X ^ γ) hr
  rw [root_pow hγ (next_pos hk.le (Astar_pos hγ hk hk1).le)] at h3
  exact h3

/-- (iii) `v* = A* W^{1−γ}/(1−γ)` solves the Bellman equation. -/
theorem bellman (H : Hyp γ β R p ρ) {W : ℝ} (hW : 0 < W) :
    T γ β R p ρ (hom γ (Astar γ (kap γ β R p ρ))) W = hom γ (Astar γ (kap γ β R p ρ)) W := by
  have h := T_hom H (Astar_pos H.hγ (kap_pos H) H.hκ) hW
  rw [next_Astar H.hγ (kap_pos H) H.hκ] at h
  exact h.csSup_eq

lemma obj_mono (H : Hyp γ β R p ρ) {v w : ℝ → ℝ} (hvw : ∀ x, 0 < x → v x ≤ w x) {W s : ℝ}
    (hW : 0 < W) (hs0 : 0 < s) : obj γ β R p ρ v W s ≤ obj γ β R p ρ w W s := by
  unfold obj
  have h : ∑ j, p j * v (ρ j * R * s * W) ≤ ∑ j, p j * w (ρ j * R * s * W) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hvw _ (mul_pos (mul_pos (mul_pos (H.hρ j) H.hR) hs0) hW)) (H.hp j)
  have := mul_le_mul_of_nonneg_left h H.hβ.le
  linarith

lemma step (H : Hyp γ β R p ρ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {v : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → hom γ lo x ≤ v x) (h2 : ∀ x, 0 < x → v x ≤ hom γ hi x) {W : ℝ} (hW : 0 < W) :
    hom γ (next γ (kap γ β R p ρ) lo) W ≤ T γ β R p ρ v W ∧
      T γ β R p ρ v W ≤ hom γ (next γ (kap γ β R p ρ) hi) W := by
  obtain ⟨⟨s, hs, hseq⟩, -⟩ := T_hom H hlo hW
  have hhiG := (T_hom H hhi hW).2
  have hub : ∀ t ∈ Ioo (0 : ℝ) 1, obj γ β R p ρ v W t ≤ hom γ (next γ (kap γ β R p ρ) hi) W :=
    fun t ht => (obj_mono H h2 hW ht.1).trans (hhiG ⟨t, ht, rfl⟩)
  have hbdd : BddAbove (obj γ β R p ρ v W '' Ioo 0 1) := ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩
  constructor
  · rw [← hseq]
    exact (obj_mono H h1 hW hs.1).trans (le_csSup hbdd ⟨s, hs, rfl⟩)
  · exact csSup_le ((nonempty_Ioo.2 one_pos).image _) (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht)

theorem band (H : Hyp γ β R p ρ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {v0 : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → hom γ lo x ≤ v0 x) (h2 : ∀ x, 0 < x → v0 x ≤ hom γ hi x) (n : ℕ) :
    ∀ W, 0 < W → hom γ (coef γ (kap γ β R p ρ) lo n) W ≤ (T γ β R p ρ)^[n] v0 W ∧
      (T γ β R p ρ)^[n] v0 W ≤ hom γ (coef γ (kap γ β R p ρ) hi n) W := by
  induction n with
  | zero => intro W hW; exact ⟨h1 W hW, h2 W hW⟩
  | succ n ih =>
    intro W hW
    rw [Function.iterate_succ_apply']
    exact step H (coef_pos (kap_pos H).le hlo n) (coef_pos (kap_pos H).le hhi n) (fun x hx => (ih x hx).1)
      (fun x hx => (ih x hx).2) hW

lemma hom_tendsto (H : Hyp γ β R p ρ) {A0 : ℝ} (hA0 : 0 < A0) (W : ℝ) :
    Tendsto (fun n => hom γ (coef γ (kap γ β R p ρ) A0 n) W) atTop
      (𝓝 (hom γ (Astar γ (kap γ β R p ρ)) W)) := by
  unfold hom
  exact ((coef_tendsto H.hγ (kap_pos H) H.hκ hA0).mul_const (W ^ (1 - γ))).div_const (1 - γ)

/-- (iv) Value iteration converges from every start in the band. -/
theorem value_iteration (H : Hyp γ β R p ρ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {v0 : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → hom γ lo x ≤ v0 x) (h2 : ∀ x, 0 < x → v0 x ≤ hom γ hi x) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun n => (T γ β R p ρ)^[n] v0 W) atTop (𝓝 (hom γ (Astar γ (kap γ β R p ρ)) W)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (hom_tendsto H hlo W) (hom_tendsto H hhi W)
    (fun n => (band H hlo hhi h1 h2 n W hW).1) (fun n => (band H hlo hhi h1 h2 n W hW).2)

/-- (iv) `v*` is the only fixed point of `T` in the band. -/
theorem unique (H : Hyp γ β R p ρ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {v : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → hom γ lo x ≤ v x) (h2 : ∀ x, 0 < x → v x ≤ hom γ hi x)
    (hfix : T γ β R p ρ v = v) : ∀ W, 0 < W → v W = hom γ (Astar γ (kap γ β R p ρ)) W := by
  intro W hW
  have h := value_iteration H hlo hhi h1 h2 hW
  simp only [Function.iterate_fixed hfix] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- (v) Homogeneous values with `A ≥ 0` (in particular `v*` and the iterates from a homogeneous start) are concave. -/
theorem hom_concave {γ A : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hA : 0 ≤ A) : ConcaveOn ℝ (Ioi 0) (hom γ A) := by
  have he1 : 1 - γ < 1 := by linarith
  have he0 : 1 - γ ≠ 0 := fun h => hγ1 (by linarith)
  refine ((psi_concave he1 he0).smul hA).congr fun x _ => ?_
  simp only [hom, smul_eq_mul]; ring

end CRRAValueIteration

end

#print axioms CRRAValueIteration.bound
#print axioms CRRAValueIteration.T_hom
#print axioms CRRAValueIteration.bellman
#print axioms CRRAValueIteration.value_iteration
#print axioms CRRAValueIteration.unique
#print axioms CRRAValueIteration.hom_concave
