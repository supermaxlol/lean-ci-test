import Mathlib

/-!
Stage 329 (extends stage 326): endowments.  Consumer `i` has endowment `e_i` (every
coordinate at least `λ M`) and consumption utility `c ↦ u_i((c − e_i)/λ)`, still continuous,
concave and strictly monotone; demand `e_i + λ x_i` is unique on `p·c ≤ p·e_i`, consumption is
nonnegative, and aggregate excess demand is `λ Z` (`mantel_finite_endow`).

Stage 326: stage 296 with unique demand.

Copy of stage 296 (`MantelFinite`) extended so that each consumer's assigned net trade is the
unique maximiser of a continuous, concave, strictly monotone utility on its budget set
(`afriat_unique`, `mantel_finite_unique`). The Afriat utility is built from strict
Afriat inequalities and perturbed by a small strictly concave Bregman-type penalty
`ε ∑ₛ bg (y s) (x k s)`, which vanishes exactly at the observed bundle.

Original stage-296 description:

Given finitely many distinct, strictly positive, normalised price vectors and any excess
demands satisfying Walras' law at them, there are as many consumers as goods, each with a
continuous, concave, strictly monotone utility over net trades, whose optimal net trades at
those prices add up to the given excess demands.

* `afriat_*` — Afriat utilities `min_k (-T k + L * T k * p_k · y)`: continuous, concave,
  strictly monotone; they rationalise any data with a strict potential.
* `afriat_potential` — data whose revealed preference is ordered by a strict potential can
  be rationalised by such a utility.
* `mantel_finite` — the decomposition (Debreu's directions `e_i - p_i p`) plus a potential
  `p ↦ p_i` for each consumer.
-/

noncomputable section

open Finset Filter Topology

namespace MantelFiniteEndow

variable {S O : Type*} [Fintype S] [Fintype O]

def dot (p y : S → ℝ) : ℝ := ∑ s, p s * y s

/-- Afriat utility. -/
def afriat [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L : ℝ) (y : S → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun k => -T k + L * T k * dot (p k) y)

theorem dot_affine (p y z : S → ℝ) (a b : ℝ) :
    dot p (a • y + b • z) = a * dot p y + b * dot p z := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem afriat_continuous [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L : ℝ) :
    Continuous (afriat p T L) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  unfold afriat
  refine ContinuousAt.finset_inf'_apply univ_nonempty fun k _ => ?_
  have : Continuous fun y : S → ℝ => -T k + L * T k * dot (p k) y := by
    unfold dot
    fun_prop
  exact this.continuousAt

theorem afriat_concave [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L : ℝ) :
    ConcaveOn ℝ Set.univ (afriat p T L) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := O))
    (fun k => -T k + L * T k * dot (p k) (a • y + b • z))
  have h1 : afriat p T L y ≤ -T k + L * T k * dot (p k) y :=
    Finset.inf'_le (fun k => -T k + L * T k * dot (p k) y) (mem_univ k)
  have h2 : afriat p T L z ≤ -T k + L * T k * dot (p k) z :=
    Finset.inf'_le (fun k => -T k + L * T k * dot (p k) z) (mem_univ k)
  have e : afriat p T L (a • y + b • z) = -T k + L * T k * (a * dot (p k) y + b * dot (p k) z) := by
    unfold afriat
    rw [hk, dot_affine]
  rw [e, smul_eq_mul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have e2 : a * (-T k + L * T k * dot (p k) y) + b * (-T k + L * T k * dot (p k) z) =
      -T k + L * T k * (a * dot (p k) y + b * dot (p k) z) := by
    linear_combination (-T k) * hab
  linarith

theorem afriat_strictMono [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L : ℝ)
    (hp : ∀ k s, 0 < p k s) (hTL : ∀ k, 0 < L * T k) (y z : S → ℝ)
    (hyz : ∀ s, y s ≤ z s) (hlt : ∃ s, y s < z s) : afriat p T L y < afriat p T L z := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := O))
    (fun k => -T k + L * T k * dot (p k) z)
  have h1 : afriat p T L y ≤ -T k + L * T k * dot (p k) y :=
    Finset.inf'_le (fun k => -T k + L * T k * dot (p k) y) (mem_univ k)
  have hd : dot (p k) y < dot (p k) z := by
    unfold dot
    obtain ⟨s0, hs0⟩ := hlt
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hyz s) (hp k s).le)
      ⟨s0, mem_univ _, mul_lt_mul_of_pos_left hs0 (hp k s0)⟩
  have h2 := mul_lt_mul_of_pos_left hd (hTL k)
  have e : afriat p T L z = -T k + L * T k * dot (p k) z := by unfold afriat; rw [hk]
  rw [e]
  linarith

/-- **Afriat's construction with a strict potential.** -/
theorem afriat_potential [Nonempty O] (p : O → S → ℝ) (x : O → S → ℝ) (h : O → ℝ)
    (hp : ∀ k s, 0 < p k s) (hx : ∀ k, dot (p k) (x k) = 0)
    (hpot : ∀ k l, k ≠ l → dot (p k) (x l) ≤ 0 → h k < h l) :
    ∃ u : (S → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ y z : S → ℝ, (∀ s, y s ≤ z s) → (∃ s, y s < z s) → u y < u z) ∧
      ∀ k y, dot (p k) y ≤ 0 → u y ≤ u (x k) := by
  set a : O → O → ℝ := fun k l => dot (p k) (x l) with ha
  set g : O → O → ℝ := fun k l => if 0 < a k l then 1 / a k l else 0 with hg
  have hg0 : ∀ k l, 0 ≤ g k l := by
    intro k l
    simp only [hg]
    split_ifs with hh
    · exact (one_div_pos.2 hh).le
    · exact le_rfl
  set L : ℝ := 1 + ∑ k, ∑ l, g k l with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ ∑ k, ∑ l, g k l :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hg0 k l
    linarith
  have hLa : ∀ k l, 0 < a k l → 1 ≤ L * a k l := by
    intro k l hpos
    have h1 : g k l ≤ ∑ l', g k l' :=
      Finset.single_le_sum (f := fun l' => g k l') (fun l' _ => hg0 k l') (mem_univ l)
    have h2 : ∑ l', g k l' ≤ ∑ k', ∑ l', g k' l' :=
      Finset.single_le_sum (f := fun k' => ∑ l', g k' l')
        (fun k' _ => Finset.sum_nonneg fun l' _ => hg0 k' l') (mem_univ k)
    have h3 : g k l = 1 / a k l := by simp only [hg]; rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
    have h4 : 1 / a k l ≤ L := by linarith
    have := mul_le_mul_of_nonneg_right h4 hpos.le
    rwa [one_div_mul_cancel hpos.ne'] at this
  have hev : ∀ k l, ∀ᶠ θ in atTop,
      (k ≠ l → a k l ≤ 0 → 1 + L * (-a k l) ≤ Real.exp (θ * (h l - h k))) := by
    intro k l
    by_cases hc : k ≠ l ∧ a k l ≤ 0
    · have hlt : 0 < h l - h k := sub_pos.2 (hpot k l hc.1 hc.2)
      have ht : Tendsto (fun θ : ℝ => Real.exp (θ * (h l - h k))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hlt)
      exact (ht.eventually_ge_atTop _).mono fun θ hθ _ _ => hθ
    · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ hc
  obtain ⟨θ, hθ⟩ := (Filter.eventually_all.2 fun k => Filter.eventually_all.2 (hev k)).exists
  set T : O → ℝ := fun k => Real.exp (θ * h k) with hT
  have hTpos : ∀ k, 0 < T k := fun k => Real.exp_pos _
  have hA : ∀ k l, -T l ≤ -T k + L * T k * a k l := by
    intro k l
    by_cases hpos : 0 < a k l
    · have h1 := hLa k l hpos
      have h2 : T k ≤ L * T k * a k l := by nlinarith [hTpos k]
      linarith [hTpos l]
    · replace hpos := not_lt.1 hpos
      by_cases hkl : k = l
      · subst hkl
        have : a k k = 0 := hx k
        rw [this, mul_zero, add_zero]
      · have h1 := hθ k l hkl hpos
        have h2 : T l = T k * Real.exp (θ * (h l - h k)) := by
          simp only [hT]
          rw [← Real.exp_add]
          congr 1
          ring
        have h3 := mul_le_mul_of_nonneg_left h1 (hTpos k).le
        rw [← h2] at h3
        have h4 : T k * (1 + L * -a k l) = T k - L * T k * a k l := by ring
        linarith
  refine ⟨afriat p T L, afriat_continuous p T L, afriat_concave p T L,
    afriat_strictMono p T L hp (fun k => mul_pos (by linarith) (hTpos k)), fun k y hy => ?_⟩
  have hxk : afriat p T L (x k) = -T k := by
    apply le_antisymm
    · have := Finset.inf'_le (fun j => -T j + L * T j * dot (p j) (x k)) (mem_univ k)
      rw [hx k, mul_zero, add_zero] at this
      exact this
    · exact Finset.le_inf' _ _ fun j _ => hA j k
  rw [hxk]
  have h1 : afriat p T L y ≤ -T k + L * T k * dot (p k) y :=
    Finset.inf'_le (fun j => -T j + L * T j * dot (p j) y) (mem_univ k)
  have h2 : L * T k * dot (p k) y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (by linarith) (hTpos k)).le hy
  linarith

/-! ### Unique demand: strict Afriat inequalities plus a Bregman penalty -/

/-- Bregman-type penalty: `0` at `t = a`, strictly negative elsewhere, concave in `t`. -/
def bg (t a : ℝ) : ℝ := Real.exp (-a) - Real.exp (-t) - Real.exp (-a) * (t - a)

theorem bg_self (a : ℝ) : bg a a = 0 := by unfold bg; ring

theorem bg_nonpos (t a : ℝ) : bg t a ≤ 0 := by
  have h1 := Real.add_one_le_exp (a - t)
  have h2 : Real.exp (-t) = Real.exp (-a) * Real.exp (a - t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
  unfold bg
  nlinarith [h2, h3]

theorem bg_neg (t a : ℝ) (h : t ≠ a) : bg t a < 0 := by
  have h1 := Real.add_one_lt_exp (sub_ne_zero.2 h.symm)
  have h2 : Real.exp (-t) = Real.exp (-a) * Real.exp (a - t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-a))
  unfold bg
  nlinarith [h2, h3]

theorem bg_concave (t t' c a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * bg t c + b * bg t' c ≤ bg (a * t + b * t') c := by
  have h := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ (-t')) ha hb hab
  simp only [smul_eq_mul] at h
  have e : a * -t + b * -t' = -(a * t + b * t') := by ring
  rw [e] at h
  obtain rfl : b = 1 - a := by linarith
  unfold bg
  nlinarith [h]

theorem step_le (q a ε t t' : ℝ) (hε : 0 ≤ ε) (hq : ε * Real.exp (-a) ≤ q) (htt : t ≤ t') :
    q * t + ε * bg t a ≤ q * t' + ε * bg t' a := by
  have he : Real.exp (-t') ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have h1 := mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 htt)
  have h2 := mul_nonneg hε (sub_nonneg.2 he)
  unfold bg
  nlinarith [h1, h2]

theorem step_lt (q a ε t t' : ℝ) (hε : 0 ≤ ε) (hq : ε * Real.exp (-a) < q) (htt : t < t') :
    q * t + ε * bg t a < q * t' + ε * bg t' a := by
  have he : Real.exp (-t') ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have h1 := mul_pos (sub_pos.2 hq) (sub_pos.2 htt)
  have h2 := mul_nonneg hε (sub_nonneg.2 he)
  unfold bg
  nlinarith [h1, h2]

/-- Perturbed Afriat piece for observation `k`. -/
def pc (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (x : O → S → ℝ) (k : O) (y : S → ℝ) : ℝ :=
  -T k + L * T k * dot (p k) y + ε * ∑ s, bg (y s) (x k s)

omit [Fintype O] in
theorem pc_sum (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (x : O → S → ℝ) (k : O) (y : S → ℝ) :
    pc p T L ε x k y = -T k + ∑ s, (L * T k * p k s * y s + ε * bg (y s) (x k s)) := by
  unfold pc dot
  rw [Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

omit [Fintype O] in
theorem pc_continuous (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (x : O → S → ℝ) (k : O) :
    Continuous fun y => pc p T L ε x k y := by
  unfold pc dot bg
  fun_prop

omit [Fintype O] in
theorem pc_concave (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (hε : 0 ≤ ε) (x : O → S → ℝ)
    (k : O) (y z : S → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * pc p T L ε x k y + b * pc p T L ε x k z ≤ pc p T L ε x k (a • y + b • z) := by
  have hs : a * ∑ s, bg (y s) (x k s) + b * ∑ s, bg (z s) (x k s) ≤
      ∑ s, bg ((a • y + b • z) s) (x k s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact bg_concave _ _ _ a b ha hb hab
  have hε' := mul_le_mul_of_nonneg_left hs hε
  unfold pc
  rw [dot_affine]
  have e2 : a * (-T k + L * T k * dot (p k) y) + b * (-T k + L * T k * dot (p k) z) =
      -T k + L * T k * (a * dot (p k) y + b * dot (p k) z) := by
    linear_combination (-T k) * hab
  nlinarith [hε', e2]

omit [Fintype O] in
theorem pc_strictMono (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (hε : 0 ≤ ε)
    (x : O → S → ℝ) (k : O) (hsmall : ∀ s, ε * Real.exp (-x k s) < L * T k * p k s)
    (y z : S → ℝ) (hyz : ∀ s, y s ≤ z s) (hlt : ∃ s, y s < z s) :
    pc p T L ε x k y < pc p T L ε x k z := by
  rw [pc_sum, pc_sum]
  obtain ⟨s0, hs0⟩ := hlt
  have := Finset.sum_lt_sum (s := univ)
    (f := fun s => L * T k * p k s * y s + ε * bg (y s) (x k s))
    (g := fun s => L * T k * p k s * z s + ε * bg (z s) (x k s))
    (fun s _ => step_le (L * T k * p k s) (x k s) ε (y s) (z s) hε (hsmall s).le (hyz s))
    ⟨s0, mem_univ _, step_lt _ _ ε _ _ hε (hsmall s0) hs0⟩
  linarith

/-- Perturbed Afriat utility. -/
def au [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (x : O → S → ℝ) (y : S → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun k => pc p T L ε x k y)

theorem au_continuous [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (x : O → S → ℝ) :
    Continuous (au p T L ε x) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  unfold au
  refine ContinuousAt.finset_inf'_apply univ_nonempty fun k _ => ?_
  exact (pc_continuous p T L ε x k).continuousAt

theorem au_concave [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (hε : 0 ≤ ε)
    (x : O → S → ℝ) : ConcaveOn ℝ Set.univ (au p T L ε x) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := O))
    (fun k => pc p T L ε x k (a • y + b • z))
  have h1 : au p T L ε x y ≤ pc p T L ε x k y :=
    Finset.inf'_le (fun k => pc p T L ε x k y) (mem_univ k)
  have h2 : au p T L ε x z ≤ pc p T L ε x k z :=
    Finset.inf'_le (fun k => pc p T L ε x k z) (mem_univ k)
  have e : au p T L ε x (a • y + b • z) = pc p T L ε x k (a • y + b • z) := by
    unfold au; rw [hk]
  rw [e, smul_eq_mul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have := pc_concave p T L ε hε x k y z a b ha hb hab
  linarith

theorem au_strictMono [Nonempty O] (p : O → S → ℝ) (T : O → ℝ) (L ε : ℝ) (hε : 0 ≤ ε)
    (x : O → S → ℝ) (hsmall : ∀ k s, ε * Real.exp (-x k s) < L * T k * p k s)
    (y z : S → ℝ) (hyz : ∀ s, y s ≤ z s) (hlt : ∃ s, y s < z s) :
    au p T L ε x y < au p T L ε x z := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := O))
    (fun k => pc p T L ε x k z)
  have h1 : au p T L ε x y ≤ pc p T L ε x k y :=
    Finset.inf'_le (fun k => pc p T L ε x k y) (mem_univ k)
  have h2 := pc_strictMono p T L ε hε x k (hsmall k) y z hyz hlt
  have e : au p T L ε x z = pc p T L ε x k z := by unfold au; rw [hk]
  rw [e]
  linarith

/-- **Strict Afriat inequalities** from a strict potential. -/
theorem strict_afriat (p : O → S → ℝ) (x : O → S → ℝ) (h : O → ℝ)
    (hpot : ∀ k l, k ≠ l → dot (p k) (x l) ≤ 0 → h k < h l) :
    ∃ (L : ℝ) (T : O → ℝ), 0 < L ∧ (∀ k, 0 < T k) ∧
      ∀ k l, k ≠ l → -T l < -T k + L * T k * dot (p k) (x l) := by
  set a : O → O → ℝ := fun k l => dot (p k) (x l) with ha
  set g : O → O → ℝ := fun k l => if 0 < a k l then 1 / a k l else 0 with hg
  have hg0 : ∀ k l, 0 ≤ g k l := by
    intro k l
    simp only [hg]
    split_ifs with hh
    · exact (one_div_pos.2 hh).le
    · exact le_rfl
  set L : ℝ := 1 + ∑ k, ∑ l, g k l with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ ∑ k, ∑ l, g k l :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hg0 k l
    linarith
  have hLa : ∀ k l, 0 < a k l → 1 ≤ L * a k l := by
    intro k l hpos
    have h1 : g k l ≤ ∑ l', g k l' :=
      Finset.single_le_sum (f := fun l' => g k l') (fun l' _ => hg0 k l') (mem_univ l)
    have h2 : ∑ l', g k l' ≤ ∑ k', ∑ l', g k' l' :=
      Finset.single_le_sum (f := fun k' => ∑ l', g k' l')
        (fun k' _ => Finset.sum_nonneg fun l' _ => hg0 k' l') (mem_univ k)
    have h3 : g k l = 1 / a k l := by simp only [hg]; rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
    have h4 : 1 / a k l ≤ L := by linarith
    have := mul_le_mul_of_nonneg_right h4 hpos.le
    rwa [one_div_mul_cancel hpos.ne'] at this
  have hev : ∀ k l, ∀ᶠ θ in atTop,
      (k ≠ l → a k l ≤ 0 → 1 + L * (-a k l) < Real.exp (θ * (h l - h k))) := by
    intro k l
    by_cases hc : k ≠ l ∧ a k l ≤ 0
    · have hlt : 0 < h l - h k := sub_pos.2 (hpot k l hc.1 hc.2)
      have ht : Tendsto (fun θ : ℝ => Real.exp (θ * (h l - h k))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hlt)
      exact (ht.eventually_gt_atTop _).mono fun θ hθ _ _ => hθ
    · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ hc
  obtain ⟨θ, hθ⟩ := (Filter.eventually_all.2 fun k => Filter.eventually_all.2 (hev k)).exists
  set T : O → ℝ := fun k => Real.exp (θ * h k) with hT
  have hTpos : ∀ k, 0 < T k := fun k => Real.exp_pos _
  refine ⟨L, T, by linarith, hTpos, fun k l hkl => ?_⟩
  show -T l < -T k + L * T k * a k l
  by_cases hpos : 0 < a k l
  · have h1 := hLa k l hpos
    have h2 : T k ≤ L * T k * a k l := by nlinarith [hTpos k]
    linarith [hTpos l]
  · replace hpos := not_lt.1 hpos
    have h1 := hθ k l hkl hpos
    have h2 : T l = T k * Real.exp (θ * (h l - h k)) := by
      simp only [hT]
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := mul_lt_mul_of_pos_left h1 (hTpos k)
    rw [← h2] at h3
    have h4 : T k * (1 + L * -a k l) = T k - L * T k * a k l := by ring
    linarith

theorem ev_small (c d : ℝ) (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < d := by
  have ht : Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.mul continuous_const).tendsto 0
  rw [zero_mul] at ht
  exact (ht.eventually (gt_mem_nhds hd)).filter_mono nhdsWithin_le_nhds

/-- **Afriat with unique demand.** Data with a strict potential is rationalised by a
continuous, concave, strictly monotone utility for which each observed bundle is the
*unique* optimum on its budget set. -/
theorem afriat_unique [Nonempty O] (p x : O → S → ℝ) (h : O → ℝ)
    (hp : ∀ k s, 0 < p k s) (hx : ∀ k, dot (p k) (x k) = 0)
    (hpot : ∀ k l, k ≠ l → dot (p k) (x l) ≤ 0 → h k < h l) :
    ∃ u : (S → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ y z : S → ℝ, (∀ s, y s ≤ z s) → (∃ s, y s < z s) → u y < u z) ∧
      ∀ k y, dot (p k) y ≤ 0 → y ≠ x k → u y < u (x k) := by
  obtain ⟨L, T, hL, hT, hA⟩ := strict_afriat p x h hpot
  have hC1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k s, ε * Real.exp (-x k s) < L * T k * p k s :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun s =>
      ev_small _ _ (mul_pos (mul_pos hL (hT k)) (hp k s))
  have hC2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k l, k ≠ l →
      ε * (-∑ s, bg (x l s) (x k s)) < -T k + L * T k * dot (p k) (x l) + T l := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun ε hne => absurd hkl hne
    · exact (ev_small _ _ (by linarith [hA k l hkl])).mono fun ε hε _ => hε
  obtain ⟨ε, ⟨hεpos, hs1⟩, hs2⟩ := ((eventually_mem_nhdsWithin.and hC1).and hC2).exists
  have hε : 0 < ε := hεpos
  have hself : ∀ k, pc p T L ε x k (x k) = -T k := by
    intro k
    unfold pc
    rw [hx k]
    simp only [bg_self, Finset.sum_const_zero, mul_zero, add_zero]
  have hxk : ∀ k, au p T L ε x (x k) = -T k := by
    intro k
    apply le_antisymm
    · exact (Finset.inf'_le (fun j => pc p T L ε x j (x k)) (mem_univ k)).trans_eq (hself k)
    · refine Finset.le_inf' _ _ fun j _ => ?_
      by_cases hjk : j = k
      · rw [hjk, hself k]
      · have h1 := hs2 j k hjk
        unfold pc
        linarith
  refine ⟨au p T L ε x, au_continuous p T L ε x, au_concave p T L ε hε.le x,
    au_strictMono p T L ε hε.le x hs1, fun k y hy hne => ?_⟩
  rw [hxk k]
  have h1 : au p T L ε x y ≤ pc p T L ε x k y :=
    Finset.inf'_le (fun j => pc p T L ε x j y) (mem_univ k)
  obtain ⟨s0, hs0⟩ : ∃ s, y s ≠ x k s := by
    by_contra hcon
    exact hne (funext fun s => not_not.1 fun h' => hcon ⟨s, h'⟩)
  have hlt := Finset.sum_lt_sum (s := univ) (f := fun s => bg (y s) (x k s))
    (g := fun _ => (0 : ℝ)) (fun s _ => bg_nonpos _ _) ⟨s0, mem_univ _, bg_neg _ _ hs0⟩
  have hneg : ∑ s, bg (y s) (x k s) < 0 := lt_of_lt_of_eq hlt Finset.sum_const_zero
  have h2 : L * T k * dot (p k) y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hL (hT k)).le hy
  have h3 : ε * ∑ s, bg (y s) (x k s) < 0 := mul_neg_of_pos_of_neg hε hneg
  unfold pc at h1
  linarith

variable [DecidableEq S]

/-- Debreu's direction for consumer `i` at prices `p`. -/
def mdir (p : O → S → ℝ) (i : S) (k : O) (s : S) : ℝ := (if s = i then 1 else 0) - p k i * p k s

/-- Debreu's scale for consumer `i`. -/
def mcoef (p Z : O → S → ℝ) (c : ℝ) (i : S) (k : O) : ℝ := Z k i + c * p k i

omit [Fintype O] in
theorem dot_mdir (p : O → S → ℝ) (hunit : ∀ k, ∑ s, p k s ^ 2 = 1) (i : S) (k : O) :
    dot (p k) (mdir p i k) = 0 := by
  unfold dot mdir
  have e : ∀ s, p k s * ((if s = i then 1 else 0) - p k i * p k s) =
      (if s = i then p k s else 0) - p k i * p k s ^ 2 := by
    intro s
    split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hunit k]
  ring

/-- **Mantel's theorem on finite price sets, with continuous preferences.** -/
theorem mantel_finite [Nonempty O] (p : O → S → ℝ) (hp : ∀ k s, 0 < p k s)
    (hunit : ∀ k, ∑ s, p k s ^ 2 = 1) (hinj : Function.Injective p) (Z : O → S → ℝ)
    (hW : ∀ k, dot (p k) (Z k) = 0) :
    ∃ (u : S → (S → ℝ) → ℝ) (x : S → O → S → ℝ),
      (∀ i, Continuous (u i)) ∧ (∀ i, ConcaveOn ℝ Set.univ (u i)) ∧
      (∀ i (y z : S → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) → u i y < u i z) ∧
      (∀ i k, dot (p k) (x i k) = 0) ∧
      (∀ i k y, dot (p k) y ≤ 0 → u i y ≤ u i (x i k)) ∧
      (∀ k s, ∑ i, x i k s = Z k s) := by
  set c : ℝ := 1 + ∑ k, ∑ i, |Z k i| / p k i with hc
  have hα : ∀ i k, 0 < mcoef p Z c i k := by
    intro i k
    have h1 : |Z k i| / p k i ≤ ∑ i', |Z k i'| / p k i' :=
      Finset.single_le_sum (f := fun i' => |Z k i'| / p k i')
        (fun i' _ => div_nonneg (abs_nonneg _) (hp k i').le) (mem_univ i)
    have h2 : ∑ i', |Z k i'| / p k i' ≤ ∑ k', ∑ i', |Z k' i'| / p k' i' :=
      Finset.single_le_sum (f := fun k' => ∑ i', |Z k' i'| / p k' i')
        (fun k' _ => Finset.sum_nonneg fun i' _ => div_nonneg (abs_nonneg _) (hp k' i').le)
        (mem_univ k)
    have h3 : |Z k i| / p k i ≤ c - 1 := by linarith
    have h4 : |Z k i| ≤ (c - 1) * p k i := (div_le_iff₀ (hp k i)).1 h3
    have h5 : (c - 1) * p k i = c * p k i - p k i := by ring
    have h6 := neg_abs_le (Z k i)
    unfold mcoef
    linarith [hp k i]
  set x : S → O → S → ℝ := fun i k s => mcoef p Z c i k * mdir p i k s with hx
  have hbud : ∀ i k, dot (p k) (x i k) = 0 := by
    intro i k
    have e : dot (p k) (x i k) = mcoef p Z c i k * dot (p k) (mdir p i k) := by
      simp only [hx, dot]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, dot_mdir p hunit, mul_zero]
  have hagg : ∀ k s, ∑ i, x i k s = Z k s := by
    intro k s
    have e1 : ∑ i, x i k s =
        ∑ i, (if s = i then mcoef p Z c i k else 0) - p k s * ∑ i, mcoef p Z c i k * p k i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hx, mdir]
      split_ifs <;> ring
    have e2 : ∑ i, mcoef p Z c i k * p k i = c := by
      unfold mcoef
      have a1 : ∑ i, (Z k i + c * p k i) * p k i =
          ∑ i, p k i * Z k i + c * ∑ i, p k i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have := hW k
      unfold dot at this
      rw [a1, this, hunit k]
      ring
    rw [e1, e2, Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_univ s))]
    unfold mcoef
    ring
  have hpot : ∀ i k l, k ≠ l → dot (p k) (x i l) ≤ 0 → p k i < p l i := by
    intro i k l hkl hle
    set C := ∑ s, p k s * p l s with hC
    obtain ⟨s0, hs0⟩ : ∃ s, p k s ≠ p l s := by
      by_contra hcon
      exact hkl (hinj (funext fun s => not_not.1 fun hne => hcon ⟨s, hne⟩))
    have hpos : 0 < ∑ s, (p k s - p l s) ^ 2 :=
      Finset.sum_pos' (fun s _ => sq_nonneg _)
        ⟨s0, mem_univ _, lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hs0)))⟩
    have hexp : ∑ s, (p k s - p l s) ^ 2 = 2 - 2 * C := by
      have e : ∀ s, (p k s - p l s) ^ 2 = p k s ^ 2 + p l s ^ 2 - 2 * (p k s * p l s) :=
        fun s => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hunit]
      ring
    have hC1 : C < 1 := by linarith
    have hd : dot (p k) (x i l) = mcoef p Z c i l * (p k i - p l i * C) := by
      have e : ∀ s, p k s * (mcoef p Z c i l * ((if s = i then 1 else 0) - p l i * p l s)) =
          mcoef p Z c i l * ((if s = i then p k s else 0) - p l i * (p k s * p l s)) := by
        intro s
        split_ifs <;> ring
      simp only [dot, hx, mdir, e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [← hC]
    rw [hd] at hle
    have h1 : p k i - p l i * C ≤ 0 := by
      by_contra hcon
      have := mul_pos (hα i l) (not_le.1 hcon)
      linarith
    have h2 : p l i * C < p l i := mul_lt_of_lt_one_right (hp l i) hC1
    linarith
  have hA := fun i => afriat_potential p (x i) (fun k => p k i) hp (hbud i) (hpot i)
  choose u hu using hA
  exact ⟨u, x, fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hu i).2.2.1, hbud,
    fun i => (hu i).2.2.2, hagg⟩


/-- **Mantel on finite price sets with unique demand.** As stage 296, and in addition each
consumer's assigned net trade is the *unique* utility maximiser on its budget set. -/
theorem mantel_finite_unique [Nonempty O] (p : O → S → ℝ) (hp : ∀ k s, 0 < p k s)
    (hunit : ∀ k, ∑ s, p k s ^ 2 = 1) (hinj : Function.Injective p) (Z : O → S → ℝ)
    (hW : ∀ k, dot (p k) (Z k) = 0) :
    ∃ (u : S → (S → ℝ) → ℝ) (x : S → O → S → ℝ),
      (∀ i, Continuous (u i)) ∧ (∀ i, ConcaveOn ℝ Set.univ (u i)) ∧
      (∀ i (y z : S → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) → u i y < u i z) ∧
      (∀ i k, dot (p k) (x i k) = 0) ∧
      (∀ i k y, dot (p k) y ≤ 0 → y ≠ x i k → u i y < u i (x i k)) ∧
      (∀ k s, ∑ i, x i k s = Z k s) := by
  set c : ℝ := 1 + ∑ k, ∑ i, |Z k i| / p k i with hc
  have hα : ∀ i k, 0 < mcoef p Z c i k := by
    intro i k
    have h1 : |Z k i| / p k i ≤ ∑ i', |Z k i'| / p k i' :=
      Finset.single_le_sum (f := fun i' => |Z k i'| / p k i')
        (fun i' _ => div_nonneg (abs_nonneg _) (hp k i').le) (mem_univ i)
    have h2 : ∑ i', |Z k i'| / p k i' ≤ ∑ k', ∑ i', |Z k' i'| / p k' i' :=
      Finset.single_le_sum (f := fun k' => ∑ i', |Z k' i'| / p k' i')
        (fun k' _ => Finset.sum_nonneg fun i' _ => div_nonneg (abs_nonneg _) (hp k' i').le)
        (mem_univ k)
    have h3 : |Z k i| / p k i ≤ c - 1 := by linarith
    have h4 : |Z k i| ≤ (c - 1) * p k i := (div_le_iff₀ (hp k i)).1 h3
    have h5 : (c - 1) * p k i = c * p k i - p k i := by ring
    have h6 := neg_abs_le (Z k i)
    unfold mcoef
    linarith [hp k i]
  set x : S → O → S → ℝ := fun i k s => mcoef p Z c i k * mdir p i k s with hx
  have hbud : ∀ i k, dot (p k) (x i k) = 0 := by
    intro i k
    have e : dot (p k) (x i k) = mcoef p Z c i k * dot (p k) (mdir p i k) := by
      simp only [hx, dot]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, dot_mdir p hunit, mul_zero]
  have hagg : ∀ k s, ∑ i, x i k s = Z k s := by
    intro k s
    have e1 : ∑ i, x i k s =
        ∑ i, (if s = i then mcoef p Z c i k else 0) - p k s * ∑ i, mcoef p Z c i k * p k i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hx, mdir]
      split_ifs <;> ring
    have e2 : ∑ i, mcoef p Z c i k * p k i = c := by
      unfold mcoef
      have a1 : ∑ i, (Z k i + c * p k i) * p k i =
          ∑ i, p k i * Z k i + c * ∑ i, p k i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have := hW k
      unfold dot at this
      rw [a1, this, hunit k]
      ring
    rw [e1, e2, Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_univ s))]
    unfold mcoef
    ring
  have hpot : ∀ i k l, k ≠ l → dot (p k) (x i l) ≤ 0 → p k i < p l i := by
    intro i k l hkl hle
    set C := ∑ s, p k s * p l s with hC
    obtain ⟨s0, hs0⟩ : ∃ s, p k s ≠ p l s := by
      by_contra hcon
      exact hkl (hinj (funext fun s => not_not.1 fun hne => hcon ⟨s, hne⟩))
    have hpos : 0 < ∑ s, (p k s - p l s) ^ 2 :=
      Finset.sum_pos' (fun s _ => sq_nonneg _)
        ⟨s0, mem_univ _, lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hs0)))⟩
    have hexp : ∑ s, (p k s - p l s) ^ 2 = 2 - 2 * C := by
      have e : ∀ s, (p k s - p l s) ^ 2 = p k s ^ 2 + p l s ^ 2 - 2 * (p k s * p l s) :=
        fun s => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hunit]
      ring
    have hC1 : C < 1 := by linarith
    have hd : dot (p k) (x i l) = mcoef p Z c i l * (p k i - p l i * C) := by
      have e : ∀ s, p k s * (mcoef p Z c i l * ((if s = i then 1 else 0) - p l i * p l s)) =
          mcoef p Z c i l * ((if s = i then p k s else 0) - p l i * (p k s * p l s)) := by
        intro s
        split_ifs <;> ring
      simp only [dot, hx, mdir, e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [← hC]
    rw [hd] at hle
    have h1 : p k i - p l i * C ≤ 0 := by
      by_contra hcon
      have := mul_pos (hα i l) (not_le.1 hcon)
      linarith
    have h2 : p l i * C < p l i := mul_lt_of_lt_one_right (hp l i) hC1
    linarith
  have hA := fun i => afriat_unique p (x i) (fun k => p k i) hp (hbud i) (hpot i)
  choose u hu using hA
  exact ⟨u, x, fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hu i).2.2.1, hbud,
    fun i => (hu i).2.2.2, hagg⟩


/-! ### Stage 329: endowments -/

/-- Utility over consumption bundles: the trade utility of `(c − e)/λ`. -/
def eu (u : (S → ℝ) → ℝ) (e : S → ℝ) (lam : ℝ) (c : S → ℝ) : ℝ :=
  u (fun s => (c s - e s) / lam)

omit [Fintype S] [Fintype O] [DecidableEq S] in
theorem eu_continuous (u : (S → ℝ) → ℝ) (e : S → ℝ) (lam : ℝ) (hu : Continuous u) :
    Continuous (eu u e lam) :=
  hu.comp (by fun_prop)

omit [Fintype S] [Fintype O] [DecidableEq S] in
theorem eu_concave (u : (S → ℝ) → ℝ) (e : S → ℝ) (lam : ℝ) (hu : ConcaveOn ℝ Set.univ u) :
    ConcaveOn ℝ Set.univ (eu u e lam) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  have key : (fun s => ((a • y + b • z) s - e s) / lam) =
      a • (fun s => (y s - e s) / lam) + b • (fun s => (z s - e s) / lam) := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h : a * y s + b * z s - e s = a * (y s - e s) + b * (z s - e s) := by
      linear_combination (e s) * hab
    rw [h]
    ring
  show a • u (fun s => (y s - e s) / lam) + b • u (fun s => (z s - e s) / lam) ≤
    u (fun s => ((a • y + b • z) s - e s) / lam)
  rw [key]
  exact hu.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

omit [Fintype S] [Fintype O] [DecidableEq S] in
theorem eu_strictMono (u : (S → ℝ) → ℝ) (e : S → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hu : ∀ (y z : S → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) → u y < u z)
    (y z : S → ℝ) (hyz : ∀ s, y s ≤ z s) (hlt : ∃ s, y s < z s) : eu u e lam y < eu u e lam z := by
  obtain ⟨s0, hs0⟩ := hlt
  exact hu _ _ (fun s => div_le_div_of_nonneg_right (sub_le_sub_right (hyz s) _) hlam.le)
    ⟨s0, div_lt_div_of_pos_right (sub_lt_sub_right hs0 _) hlam⟩

omit [Fintype O] [DecidableEq S] in
theorem dot_shift (p e x : S → ℝ) (lam : ℝ) :
    dot p (fun s => e s + lam * x s) = dot p e + lam * dot p x := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

omit [Fintype O] [DecidableEq S] in
theorem dot_scale (p c e : S → ℝ) (lam : ℝ) :
    dot p (fun s => (c s - e s) / lam) = (dot p c - dot p e) / lam := by
  unfold dot
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

omit [Fintype O] [DecidableEq S] in
/-- **Transfer to consumption.**  A trade utility with unique optimal trades `x` gives a
consumption utility with unique optimal consumption `e + λ x` on the budget `p·c ≤ p·e`. -/
theorem endow_transfer (p : O → S → ℝ) (u : (S → ℝ) → ℝ) (x : O → S → ℝ) (e : S → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hb : ∀ k, dot (p k) (x k) = 0)
    (hopt : ∀ k y, dot (p k) y ≤ 0 → y ≠ x k → u y < u (x k)) (k : O) :
    dot (p k) (fun s => e s + lam * x k s) = dot (p k) e ∧
      ∀ c, dot (p k) c ≤ dot (p k) e → c ≠ (fun s => e s + lam * x k s) →
        eu u e lam c < eu u e lam (fun s => e s + lam * x k s) := by
  refine ⟨by rw [dot_shift, hb k, mul_zero, add_zero], fun c hc hne => ?_⟩
  have hback : (fun s => ((e s + lam * x k s) - e s) / lam) = x k := by
    funext s
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hlam.ne']
  have hy : dot (p k) (fun s => (c s - e s) / lam) ≤ 0 := by
    rw [dot_scale]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
  have hne' : (fun s => (c s - e s) / lam) ≠ x k := by
    intro h
    apply hne
    funext s
    have h1 := congrFun h s
    rw [div_eq_iff hlam.ne'] at h1
    linarith [mul_comm (x k s) lam]
  unfold eu
  rw [hback]
  exact hopt k _ hy hne'

/-- **Mantel on finite price sets with endowments.**  For the economy of stage 326 there is a
bound `M` such that, for every scale `λ > 0` and every endowment profile with all coordinates
at least `λ M`, consumer `i` with endowment `e i` and the continuous, concave, strictly monotone
consumption utility `c ↦ u_i ((c − e_i)/λ)` uniquely demands `e_i + λ x_i(p_k)` on the budget
`p_k · c ≤ p_k · e_i`; consumption is nonnegative and aggregate excess demand is `λ Z`.
With `λ = 1` this is `Z` itself for endowments at least `M`; for any floor `η > 0`,
`λ = η / (M + 1)` admits every endowment at least `η`. -/
theorem mantel_finite_endow [Nonempty O] (p : O → S → ℝ) (hp : ∀ k s, 0 < p k s)
    (hunit : ∀ k, ∑ s, p k s ^ 2 = 1) (hinj : Function.Injective p) (Z : O → S → ℝ)
    (hW : ∀ k, dot (p k) (Z k) = 0) :
    ∃ (u : S → (S → ℝ) → ℝ) (x : S → O → S → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ (lam : ℝ) (e : S → S → ℝ), 0 < lam → (∀ i s, lam * M ≤ e i s) →
        (∀ i, Continuous (eu (u i) (e i) lam)) ∧
        (∀ i, ConcaveOn ℝ Set.univ (eu (u i) (e i) lam)) ∧
        (∀ i (y z : S → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
          eu (u i) (e i) lam y < eu (u i) (e i) lam z) ∧
        (∀ k s, ∑ i, ((e i s + lam * x i k s) - e i s) = lam * Z k s) ∧
        (∀ i k s, 0 ≤ e i s + lam * x i k s) ∧
        (∀ i k, dot (p k) (fun s => e i s + lam * x i k s) = dot (p k) (e i)) ∧
        (∀ i k c, dot (p k) c ≤ dot (p k) (e i) → c ≠ (fun s => e i s + lam * x i k s) →
          eu (u i) (e i) lam c < eu (u i) (e i) lam (fun s => e i s + lam * x i k s)) := by
  obtain ⟨u, x, hc, hcc, hm, hb, hopt, hagg⟩ := mantel_finite_unique p hp hunit hinj Z hW
  set M : ℝ := ∑ i, ∑ k, ∑ s, |x i k s| with hMdef
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ i k s, |x i k s| ≤ M := by
    intro i k s
    calc |x i k s| ≤ ∑ s', |x i k s'| :=
          Finset.single_le_sum (f := fun s' => |x i k s'|) (fun _ _ => abs_nonneg _)
            (mem_univ s)
      _ ≤ ∑ k', ∑ s', |x i k' s'| :=
          Finset.single_le_sum (f := fun k' => ∑ s', |x i k' s'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)
      _ ≤ M :=
          Finset.single_le_sum (f := fun i' => ∑ k', ∑ s', |x i' k' s'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (mem_univ i)
  refine ⟨u, x, M, hM0, fun lam e hlam he => ⟨fun i => eu_continuous _ _ _ (hc i),
    fun i => eu_concave _ _ _ (hcc i), fun i => eu_strictMono _ _ _ hlam (hm i),
    fun k s => ?_, fun i k s => ?_, fun i k => (endow_transfer p (u i) (x i) (e i) lam hlam
      (hb i) (hopt i) k).1, fun i k => (endow_transfer p (u i) (x i) (e i) lam hlam
      (hb i) (hopt i) k).2⟩⟩
  · simp only [add_sub_cancel_left]
    rw [← Finset.mul_sum, hagg k s]
  · have h1 := (abs_le.1 (hM i k s)).1
    have h2 : lam * (-M) ≤ lam * x i k s := mul_le_mul_of_nonneg_left h1 hlam.le
    have h3 := he i s
    linarith

/-- Non-vacuity witness for `mantel_finite_endow`. Two goods, one price
vector `![3 / 5, 4 / 5]` (strictly positive, squared length `1`, injective
on the one-element index), excess demand `![4, -3]`, which obeys Walras'
law: `3 / 5 * 4 + 4 / 5 * (-3) = 0`. Every hypothesis holds and the
headline is applied. Composition with earlier stages is OPEN: this module
imports only Mathlib and reproduces stage 326 internally; inside the
module `mantel_finite_endow` uses `mantel_finite_unique`,
`endow_transfer` and the `eu_*` lemmas. -/
theorem mantel_finite_endow_witness :
    (∀ (k : Fin 1) (s : Fin 2), 0 < (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s) ∧
    (∀ (k : Fin 1), ∑ s : Fin 2, (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s ^ 2 = 1) ∧
    Function.Injective (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) ∧
    (∀ (k : Fin 1), dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k)
      ((fun (_ : Fin 1) => (![4, -3] : Fin 2 → ℝ)) k) = 0) ∧
    ∃ (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 1 → Fin 2 → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ (lam : ℝ) (e : Fin 2 → Fin 2 → ℝ), 0 < lam → (∀ i s, lam * M ≤ e i s) →
        (∀ i, Continuous (eu (u i) (e i) lam)) ∧
        (∀ i, ConcaveOn ℝ Set.univ (eu (u i) (e i) lam)) ∧
        (∀ i (y z : Fin 2 → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
          eu (u i) (e i) lam y < eu (u i) (e i) lam z) ∧
        (∀ k s, ∑ i, ((e i s + lam * x i k s) - e i s)
          = lam * (fun (_ : Fin 1) => (![4, -3] : Fin 2 → ℝ)) k s) ∧
        (∀ i k s, 0 ≤ e i s + lam * x i k s) ∧
        (∀ i k, dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k)
          (fun s => e i s + lam * x i k s)
          = dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) (e i)) ∧
        (∀ i k c, dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) c
            ≤ dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) (e i) →
          c ≠ (fun s => e i s + lam * x i k s) →
          eu (u i) (e i) lam c < eu (u i) (e i) lam (fun s => e i s + lam * x i k s)) := by
  have hp : ∀ (k : Fin 1) (s : Fin 2), 0 < (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s := by
    intro k s
    fin_cases s <;> norm_num
  have hunit : ∀ (k : Fin 1), ∑ s : Fin 2, (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s ^ 2
      = 1 := by
    intro k
    simp [Fin.sum_univ_two]
    norm_num
  have hinj : Function.Injective
      (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) := by
    intro a b _
    exact Subsingleton.elim a b
  have hW : ∀ (k : Fin 1), dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k)
      ((fun (_ : Fin 1) => (![4, -3] : Fin 2 → ℝ)) k) = 0 := by
    intro k
    simp [dot, Fin.sum_univ_two]
    norm_num
  exact ⟨hp, hunit, hinj, hW,
    mantel_finite_endow (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) hp hunit hinj
      (fun (_ : Fin 1) => (![4, -3] : Fin 2 → ℝ)) hW⟩

/-- NEGATIVE for `mantel_finite_endow`, dropping the named Walras
hypothesis `hW`. Same price vector, but excess demand `![1, 0]`, whose
value at the price is `3 / 5 ≠ 0`. No utilities, trades and bound `M`
meet the conclusion: at scale `lam = 1` with every endowment coordinate
equal to `M`, the aggregate clause makes the net trades sum to `![1, 0]`
while each consumer's budget clause makes each net trade worth `0` at
the price, and budget-balanced trades cannot sum to a demand violating
Walras' law. -/
theorem mantel_finite_endow_NEGATIVE :
    (∀ (k : Fin 1) (s : Fin 2), 0 < (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s) ∧
    (∀ (k : Fin 1), ∑ s : Fin 2, (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s ^ 2 = 1) ∧
    Function.Injective (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) ∧
    ¬ (∀ (k : Fin 1), dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k)
      ((fun (_ : Fin 1) => (![1, 0] : Fin 2 → ℝ)) k) = 0) ∧
    ¬ ∃ (u : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → Fin 1 → Fin 2 → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ (lam : ℝ) (e : Fin 2 → Fin 2 → ℝ), 0 < lam → (∀ i s, lam * M ≤ e i s) →
        (∀ i, Continuous (eu (u i) (e i) lam)) ∧
        (∀ i, ConcaveOn ℝ Set.univ (eu (u i) (e i) lam)) ∧
        (∀ i (y z : Fin 2 → ℝ), (∀ s, y s ≤ z s) → (∃ s, y s < z s) →
          eu (u i) (e i) lam y < eu (u i) (e i) lam z) ∧
        (∀ k s, ∑ i, ((e i s + lam * x i k s) - e i s)
          = lam * (fun (_ : Fin 1) => (![1, 0] : Fin 2 → ℝ)) k s) ∧
        (∀ i k s, 0 ≤ e i s + lam * x i k s) ∧
        (∀ i k, dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k)
          (fun s => e i s + lam * x i k s)
          = dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) (e i)) ∧
        (∀ i k c, dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) c
            ≤ dot ((fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k) (e i) →
          c ≠ (fun s => e i s + lam * x i k s) →
          eu (u i) (e i) lam c < eu (u i) (e i) lam (fun s => e i s + lam * x i k s)) := by
  have hp : ∀ (k : Fin 1) (s : Fin 2), 0 < (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s := by
    intro k s
    fin_cases s <;> norm_num
  have hunit : ∀ (k : Fin 1), ∑ s : Fin 2, (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) k s ^ 2
      = 1 := by
    intro k
    simp [Fin.sum_univ_two]
    norm_num
  have hinj : Function.Injective
      (fun (_ : Fin 1) => (![3 / 5, 4 / 5] : Fin 2 → ℝ)) := by
    intro a b _
    exact Subsingleton.elim a b
  refine ⟨hp, hunit, hinj, ?_, ?_⟩
  · intro h
    have := h 0
    simp [dot, Fin.sum_univ_two] at this
  · rintro ⟨u, x, M, -, h⟩
    obtain ⟨-, -, -, hagg, -, hbud, -⟩ :=
      h 1 (fun _ _ => M) (by norm_num) (fun i s => by simp)
    have ha0 := hagg 0 0
    have ha1 := hagg 0 1
    have hb0 := hbud 0 0
    have hb1 := hbud 1 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
    simp only [dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
    linarith

end MantelFiniteEndow

end

#print axioms MantelFiniteEndow.dot_affine
#print axioms MantelFiniteEndow.afriat_continuous
#print axioms MantelFiniteEndow.afriat_concave
#print axioms MantelFiniteEndow.afriat_strictMono
#print axioms MantelFiniteEndow.afriat_potential
#print axioms MantelFiniteEndow.dot_mdir
#print axioms MantelFiniteEndow.mantel_finite
#print axioms MantelFiniteEndow.bg_self
#print axioms MantelFiniteEndow.bg_nonpos
#print axioms MantelFiniteEndow.bg_neg
#print axioms MantelFiniteEndow.bg_concave
#print axioms MantelFiniteEndow.step_le
#print axioms MantelFiniteEndow.step_lt
#print axioms MantelFiniteEndow.pc_sum
#print axioms MantelFiniteEndow.pc_continuous
#print axioms MantelFiniteEndow.pc_concave
#print axioms MantelFiniteEndow.pc_strictMono
#print axioms MantelFiniteEndow.au_continuous
#print axioms MantelFiniteEndow.au_concave
#print axioms MantelFiniteEndow.au_strictMono
#print axioms MantelFiniteEndow.strict_afriat
#print axioms MantelFiniteEndow.ev_small
#print axioms MantelFiniteEndow.afriat_unique
#print axioms MantelFiniteEndow.mantel_finite_unique
#print axioms MantelFiniteEndow.eu_continuous
#print axioms MantelFiniteEndow.eu_concave
#print axioms MantelFiniteEndow.eu_strictMono
#print axioms MantelFiniteEndow.dot_shift
#print axioms MantelFiniteEndow.dot_scale
#print axioms MantelFiniteEndow.endow_transfer
#print axioms MantelFiniteEndow.mantel_finite_endow
#print axioms MantelFiniteEndow.mantel_finite_endow_witness
#print axioms MantelFiniteEndow.mantel_finite_endow_NEGATIVE
