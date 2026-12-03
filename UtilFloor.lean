import Mathlib

/-! Stage 574 (draft): the utility interface behind stage 390, step 1 of the Gap C redesign.

Stage 390 (`ConsumptionFloor`) proves equilibrium existence for CRRA utility with `γ > 1`. Its proof
uses only a few facts about `u`. This file collects those facts in a structure `Util`:

* `u` is differentiable on `c > 0` with derivative `d c`, which is positive and strictly
  decreasing (strict concavity);
* `u ≤ Λ` on `c > 0` (bounded above);
* a level map `lowb` with `L ≤ u c → lowb L ≤ c` and `lowb L > 0` (the floor).

Contents:
* `crra γ hγ`: stage 390's CRRA utility as an instance (`Λ = 0`, `d c = c^{−γ}`).
* `logCap E hE`: an instance for log utility capped above `E`. It equals `log c` for `c ≤ E`
  and `log E + 1 − E / c` for `c > E`. It is C¹ with slope `1/E` at `E`, strictly concave,
  increasing, and bounded above by `log E + 1`. This replaces stage 571's
  `log c − (max (c − E) 0)²`, which is not monotone above `E`: its derivative goes negative,
  and `q_pos`/`foc_buy` need `u' > 0`.
* The generic floor block, copied from stage 390 with `u γ` replaced by `V.u`: `U`, the floor
  `δ`, `floor`, `δ_pos`, `marg_le`, `tan_lt`, `tan`, `comb`, `mid_lt`, `U_comb`, `U_mid_lt`, the
  tangent continuation `uh` with `uh_eq`, `uh_le`, `u_le_uh`, `uh_cont`, and `exists_eps`.

Status: this file is step 1 of `open_problems/GAP_C_ASSEMBLY_PLAN.md`. Gap C (`γ = 1`) stays
OPEN. Still to do: the event-tree half of stage 390 (`foc_sell` through `equilibrium_exists`)
generalised to `V`, the price cap stated with `d` in place of `E^{−γ}`, and the final lift
(equilibrium consumption ≤ aggregate endowment `< E`, so `ũ = log` along the equilibrium). -/

noncomputable section

open Finset Filter Topology

namespace UtilFloor

/-- The facts about a period utility that stage 390's existence proof uses. -/
structure Util where
  u : ℝ → ℝ
  d : ℝ → ℝ
  deriv : ∀ c, 0 < c → HasDerivAt u (d c) c
  d_pos : ∀ c, 0 < c → 0 < d c
  d_strict : ∀ x y, 0 < x → x < y → d y < d x
  Λ : ℝ
  le_Λ : ∀ c, 0 < c → u c ≤ Λ
  lowb : ℝ → ℝ
  lowb_pos : ∀ L, 0 < lowb L
  low : ∀ L c, 0 < c → L ≤ u c → lowb L ≤ c

namespace Util

variable (V : Util)

theorem d_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : V.d y ≤ V.d x := by
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · exact (V.d_strict x y hx h).le

theorem ucont {c : ℝ} (hc : 0 < c) : ContinuousAt V.u c := (V.deriv c hc).continuousAt

end Util

/-! ## Instance 1: CRRA with `γ > 1` (stage 390) -/

/-- Stage 390's CRRA utility `u c = −c^{1−γ}/(γ−1)` (copied so this file does not need the
stage 390 build). -/
def cu (γ c : ℝ) : ℝ := -(c ^ (1 - γ)) / (γ - 1)

theorem cu_nonpos {γ c : ℝ} (hγ : 1 < γ) (hc : 0 ≤ c) : cu γ c ≤ 0 := by
  unfold cu
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hc _)) (by linarith)

theorem cu_deriv (γ : ℝ) (hγ : 1 < γ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (cu γ) (c ^ (-γ)) c := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).neg.div_const (γ - 1)
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hd : -((1 - γ) * c ^ (1 - γ - 1)) / (γ - 1) = c ^ (-γ) := by
    rw [show 1 - γ - 1 = -γ by ring, div_eq_iff hγ1]; ring
  exact h.congr_deriv hd

/-- Lower level map for CRRA. -/
def crraLow (γ L : ℝ) : ℝ := if L < 0 then (-L * (γ - 1)) ^ (1 - γ)⁻¹ else 1

theorem crra_low (γ : ℝ) (hγ : 1 < γ) (L c : ℝ) (hc : 0 < c)
    (hL : L ≤ cu γ c) : crraLow γ L ≤ c := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hneg : cu γ c < 0 := by
    unfold cu
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hc _)) hγ1
  unfold crraLow
  split_ifs with h
  · have hm : c ^ (1 - γ) ≤ -L * (γ - 1) := by
      unfold cu at hL
      rw [le_div_iff₀ hγ1] at hL
      linarith
    have hx : 0 < c ^ (1 - γ) := Real.rpow_pos_of_pos hc _
    have hz : (1 - γ)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
    calc (-L * (γ - 1)) ^ (1 - γ)⁻¹ ≤ (c ^ (1 - γ)) ^ (1 - γ)⁻¹ :=
          Real.rpow_le_rpow_of_nonpos hx hm hz
      _ = c := Real.rpow_rpow_inv hc.le (by linarith)
  · exact absurd (lt_of_le_of_lt hL hneg) h

/-- Stage 390's CRRA utility as a `Util`. -/
def crra (γ : ℝ) (hγ : 1 < γ) : Util where
  u := cu γ
  d := fun c => c ^ (-γ)
  deriv := fun c hc => cu_deriv γ hγ hc
  d_pos := fun c hc => Real.rpow_pos_of_pos hc _
  d_strict := fun x y hx hxy => Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
  Λ := 0
  le_Λ := fun c hc => cu_nonpos hγ hc.le
  lowb := crraLow γ
  lowb_pos := fun L => by
    unfold crraLow
    split_ifs with h
    · exact Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _
    · exact one_pos
  low := fun L c hc hL => crra_low γ hγ L c hc hL

/-! ## Instance 2: log utility, capped above `E` -/

/-- `log c` up to `E`, continued above `E` by `log E + 1 − E / c`. -/
def lu (E c : ℝ) : ℝ := if c ≤ E then Real.log c else Real.log E + 1 - E * c⁻¹

/-- Its derivative: `1/c` up to `E`, `E / c²` above. -/
def ld (E c : ℝ) : ℝ := if c ≤ E then c⁻¹ else E * (c ^ 2)⁻¹

theorem lu_of_le {E c : ℝ} (h : c ≤ E) : lu E c = Real.log c := by
  unfold lu; rw [ite_eq_left h]

theorem lu_deriv {E : ℝ} (hE : 0 < E) {c : ℝ} (hc : 0 < c) : HasDerivAt (lu E) (ld E c) c := by
  have hg : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => Real.log E + 1 - E * y⁻¹) (E * (x ^ 2)⁻¹) x :=
    fun x hx => by
      have h := ((hasDerivAt_inv hx.ne').const_mul E).const_sub (Real.log E + 1)
      exact h.congr_deriv (by ring)
  rcases lt_trichotomy c E with h | h | h
  · unfold ld; rw [ite_eq_left h.le]
    refine (Real.hasDerivAt_log hc.ne').congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact lu_of_le (le_of_lt hx)
  · subst h
    have hd : ld c c = c⁻¹ := by unfold ld; rw [ite_eq_left le_rfl]
    rw [hd]
    have h1 : HasDerivWithinAt (lu c) c⁻¹ (Set.Iic c) c :=
      (Real.hasDerivAt_log hc.ne').hasDerivWithinAt.congr (fun x hx => lu_of_le hx)
        (lu_of_le le_rfl)
    have h2 : HasDerivWithinAt (lu c) c⁻¹ (Set.Ici c) c := by
      have h3 := (hg c hc).hasDerivWithinAt (s := Set.Ici c)
      have h4 : c * (c ^ 2)⁻¹ = c⁻¹ := by field_simp
      rw [h4] at h3
      refine h3.congr (fun x hx => ?_) ?_
      · unfold lu
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with h5 | h5
        · rw [← h5, ite_eq_left le_rfl, mul_inv_cancel₀ hc.ne']; ring
        · rw [ite_eq_right (not_le.2 h5)]
      · unfold lu; rw [ite_eq_left le_rfl, mul_inv_cancel₀ hc.ne']; ring
    have h5 := h1.union h2
    rw [Set.Iic_union_Ici] at h5
    exact h5.hasDerivAt Filter.univ_mem
  · unfold ld; rw [ite_eq_right (not_le.2 h)]
    refine (hg c hc).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    unfold lu; rw [ite_eq_right (not_le.2 hx)]

theorem ld_strict {E : ℝ} (hE : 0 < E) (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ld E y < ld E x := by
  have hy : 0 < y := hx.trans hxy
  unfold ld
  by_cases hyE : y ≤ E
  · rw [ite_eq_left hyE, ite_eq_left (hxy.le.trans hyE)]
    exact (inv_lt_inv₀ hy hx).2 hxy
  · push Not at hyE
    rw [ite_eq_right (not_le.2 hyE)]
    by_cases hxE : x ≤ E
    · rw [ite_eq_left hxE, show E * (y ^ 2)⁻¹ = E / y ^ 2 by ring, div_lt_iff₀ (by positivity),
        inv_mul_eq_div, lt_div_iff₀ hx]
      nlinarith
    · rw [ite_eq_right hxE]
      exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by positivity) (by positivity)).2
        (by nlinarith)) hE

/-- Log utility capped above `E`, as a `Util`. -/
def logCap (E : ℝ) (hE : 0 < E) : Util where
  u := lu E
  d := ld E
  deriv := fun c hc => lu_deriv hE hc
  d_pos := fun c hc => by
    unfold ld
    split_ifs
    · exact inv_pos.2 hc
    · positivity
  d_strict := ld_strict hE
  Λ := Real.log E + 1
  le_Λ := fun c hc => by
    unfold lu
    split_ifs with h
    · linarith [Real.log_le_log hc h]
    · have : 0 ≤ E * c⁻¹ := by positivity
      linarith
  lowb := fun L => min (Real.exp L) E
  lowb_pos := fun L => lt_min (Real.exp_pos L) hE
  low := fun L c hc hL => by
    unfold lu at hL
    split_ifs at hL with h
    · refine (min_le_left _ _).trans ?_
      calc Real.exp L ≤ Real.exp (Real.log c) := Real.exp_le_exp.2 hL
        _ = c := Real.exp_log hc
    · exact (min_le_right _ _).trans (le_of_lt (not_le.1 h))

/-- Below the cap the two utilities agree: the final lift of Gap C uses this. -/
theorem logCap_u_eq {E : ℝ} (hE : 0 < E) {c : ℝ} (h : c ≤ E) :
    (logCap E hE).u c = Real.log c := lu_of_le h

/-! ## The generic floor block (stage 390, with `u γ` replaced by `V.u`) -/

variable (V : Util)
variable {Nd : Type*} [Fintype Nd]

def U (π c : Nd → ℝ) : ℝ := ∑ n, π n * V.u (c n)

/-- The utility level node `n` must reach when the plan is at least as good as `e`. -/
def lev (π e : Nd → ℝ) (n : Nd) : ℝ := (U V π e - (∑ k, π k - π n) * V.Λ) / π n

/-- The floor. -/
def δ (π e : Nd → ℝ) (n : Nd) : ℝ := V.lowb (lev V π e n)

theorem δ_pos (π e : Nd → ℝ) (n : Nd) : 0 < δ V π e n := V.lowb_pos _

/-- **Price-free consumption floor** for any `Util`. -/
theorem floor (π e c : Nd → ℝ) (hπ : ∀ n, 0 < π n) (hc : ∀ n, 0 < c n)
    (hU : U V π e ≤ U V π c) (n : Nd) : δ V π e n ≤ c n := by
  classical
  have hrest : ∑ k ∈ univ.erase n, π k * V.u (c k) ≤ ∑ k ∈ univ.erase n, π k * V.Λ :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (V.le_Λ _ (hc k)) (hπ k).le
  have hsplit : U V π c = π n * V.u (c n) + ∑ k ∈ univ.erase n, π k * V.u (c k) := by
    unfold U; exact (Finset.add_sum_erase _ _ (mem_univ n)).symm
  have hΛ : ∑ k ∈ univ.erase n, π k * V.Λ = (∑ k, π k - π n) * V.Λ := by
    rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (mem_univ n)]
  have hlev : lev V π e n ≤ V.u (c n) := by
    unfold lev
    rw [div_le_iff₀ (hπ n)]
    linarith
  exact V.low _ _ (hc n) hlev

theorem marg_le (π e c : Nd → ℝ) (hπ : ∀ n, 0 < π n) (hc : ∀ n, 0 < c n)
    (hU : U V π e ≤ U V π c) (n : Nd) : V.d (c n) ≤ V.d (δ V π e n) :=
  V.d_anti (δ_pos V π e n) (floor V π e c hπ hc hU n)

theorem tan_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    V.u y - V.u x < V.d x * (y - x) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V.u V.d h
      (fun z hz => (V.deriv z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => V.deriv z (by linarith [hz.1]))
    have h1 : V.d c < V.d x := V.d_strict x c hx hc.1
    rw [eq_div_iff (by linarith)] at hcs
    have := mul_lt_mul_of_pos_right h1 (sub_pos.2 h)
    linarith
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope V.u V.d h
      (fun z hz => (V.deriv z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => V.deriv z (by linarith [hz.1]))
    have h1 : V.d x < V.d c := V.d_strict c x (by linarith [hc.1]) hc.2
    rw [eq_div_iff (by linarith)] at hcs
    have := mul_lt_mul_of_pos_right h1 (sub_pos.2 h)
    linarith

theorem tan {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : V.u y - V.u x ≤ V.d x * (y - x) := by
  rcases eq_or_ne x y with h | h
  · subst h; simp
  · exact (tan_lt V hx hy h).le

theorem comb {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * V.u x + t * V.u y ≤ V.u ((1 - t) * x + t * y) := by
  have hz : 0 < (1 - t) * x + t * y := by
    have hm : 0 < min x y := lt_min hx hy
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (min_le_right x y) ht0]
  have h1 := mul_le_mul_of_nonneg_left (tan V hz hx) (sub_nonneg.2 ht1)
  have h2 := mul_le_mul_of_nonneg_left (tan V hz hy) ht0
  have h3 : (1 - t) * (V.d ((1 - t) * x + t * y) * (x - ((1 - t) * x + t * y))) +
      t * (V.d ((1 - t) * x + t * y) * (y - ((1 - t) * x + t * y))) = 0 := by ring
  linarith

theorem mid_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (1 / 2) * V.u x + (1 / 2) * V.u y < V.u ((1 / 2) * x + (1 / 2) * y) := by
  have hz : 0 < (1 / 2) * x + (1 / 2) * y := by linarith
  have hzx : (1 / 2) * x + (1 / 2) * y ≠ x := by
    intro h; apply hxy; linarith
  have h1 := tan_lt V hz hx hzx
  have h2 := tan V hz hy
  have h3 : V.d ((1 / 2) * x + (1 / 2) * y) * (x - ((1 / 2) * x + (1 / 2) * y)) +
      V.d ((1 / 2) * x + (1 / 2) * y) * (y - ((1 / 2) * x + (1 / 2) * y)) = 0 := by ring
  linarith

theorem U_comb (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, 0 < c n) (hc' : ∀ n, 0 < c' n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * U V π c + t * U V π c' ≤ U V π (fun n => (1 - t) * c n + t * c' n) := by
  unfold U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (comb V (hc n) (hc' n) ht0 ht1) (hπ n).le
  linarith

theorem U_mid_lt (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, 0 < c n) (hc' : ∀ n, 0 < c' n) (hne : ∃ n, c n ≠ c' n) :
    (1 / 2) * U V π c + (1 / 2) * U V π c' <
      U V π (fun n => (1 / 2) * c n + (1 / 2) * c' n) := by
  unfold U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨n0, hn0⟩ := hne
  apply Finset.sum_lt_sum
  · intro n _
    show _ ≤ π n * V.u ((1 / 2) * c n + (1 / 2) * c' n)
    rcases eq_or_ne (c n) (c' n) with h | h
    · rw [h, show (1 / 2) * c' n + (1 / 2) * c' n = c' n by ring]; linarith
    · have := mul_lt_mul_of_pos_left (mid_lt V (hc n) (hc' n) h) (hπ n); linarith
  · refine ⟨n0, Finset.mem_univ _, ?_⟩
    show _ < π n0 * V.u ((1 / 2) * c n0 + (1 / 2) * c' n0)
    have := mul_lt_mul_of_pos_left (mid_lt V (hc n0) (hc' n0) hn0) (hπ n0)
    linarith

/-- `V.u` continued below `ε` by its tangent line at `ε`: continuous on all of `ℝ`. -/
def uh (ε c : ℝ) : ℝ := V.u (max c ε) + V.d ε * min (c - ε) 0

theorem uh_eq {ε c : ℝ} (h : ε ≤ c) : uh V ε c = V.u c := by
  unfold uh
  rw [max_eq_left h, min_eq_right (by linarith : (0 : ℝ) ≤ c - ε)]
  ring

theorem uh_le {ε : ℝ} (hε : 0 < ε) (c : ℝ) : uh V ε c ≤ V.u (max c ε) := by
  unfold uh
  have := mul_nonpos_of_nonneg_of_nonpos (V.d_pos ε hε).le (min_le_right (c - ε) 0)
  linarith

theorem u_le_uh {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) : V.u c ≤ uh V ε c := by
  rcases le_total ε c with h | h
  · rw [uh_eq V h]
  · unfold uh
    rw [max_eq_right h, min_eq_left (by linarith : c - ε ≤ 0)]
    have := tan V hε hc
    linarith

theorem uh_cont {ε : ℝ} (hε : 0 < ε) : Continuous (uh V ε) := by
  unfold uh
  have h1 : Continuous fun c : ℝ => V.u (max c ε) := by
    rw [continuous_iff_continuousAt]
    intro c
    exact ContinuousAt.comp (V.ucont (lt_of_lt_of_le hε (le_max_right c ε)))
      (continuous_id.max continuous_const).continuousAt
  exact h1.add (continuous_const.mul ((continuous_id.sub continuous_const).min continuous_const))

/-- A level `ε` strictly below every floor and below the endowment. -/
theorem exists_eps (π e : Nd → ℝ) (he : ∀ n, 0 < e n) :
    ∃ ε, 0 < ε ∧ (∀ n, ε < δ V π e n) ∧ ∀ n, ε ≤ e n := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + ∑ n, (1 / δ V π e n + 1 / e n) := ⟨_, rfl⟩
  have hterm : ∀ n, 0 ≤ 1 / δ V π e n + 1 / e n := fun n =>
    add_nonneg (one_div_pos.2 (δ_pos V π e n)).le (one_div_pos.2 (he n)).le
  have hle : ∀ n, 1 / δ V π e n + 1 / e n < s := fun n => by
    have := Finset.single_le_sum (f := fun n => 1 / δ V π e n + 1 / e n)
      (fun k _ => hterm k) (Finset.mem_univ n)
    linarith
  have hs0 : 0 < s := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm k
    linarith
  refine ⟨1 / s, one_div_pos.2 hs0, fun n => ?_, fun n => ?_⟩
  · have h1 : 1 / δ V π e n < s := by
      have := (one_div_pos.2 (he n)).le; linarith [hle n]
    have := one_div_lt_one_div_of_lt (one_div_pos.2 (δ_pos V π e n)) h1
    rwa [one_div_one_div] at this
  · have h1 : 1 / e n < s := by
      have := (one_div_pos.2 (δ_pos V π e n)).le; linarith [hle n]
    have := one_div_lt_one_div_of_lt (one_div_pos.2 (he n)) h1
    rw [one_div_one_div] at this
    exact this.le

end UtilFloor

end

#print axioms UtilFloor.floor
#print axioms UtilFloor.logCap
#print axioms UtilFloor.uh_cont
#print axioms UtilFloor.U_mid_lt
