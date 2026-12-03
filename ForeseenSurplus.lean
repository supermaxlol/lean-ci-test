import EquilibriumContinuity

/-! Stage 654 (draft): saving that foresees next period's founders' surplus (stage 510's open limit).

In stage 510 a household foresees next period's pooled portfolio income when it saves, but not its share `ς h` of
next period's founders' surplus. Next period, with aggregate savings `A`, the household's foreseen income in state
`t` from saving `x` is `a t A * x + c t A`: `a` is the pooled, kept return per unit saved (stage 503's `foreseen`,
linear in own saving), `c ≥ 0` collects the pooled share of others' savings PLUS `ς h ·` next period's surplus.
One-period-ahead log value: `V x = log (y − x) + γ Σ_t π t · log (a t x + c t)`.

(i)   `opt_exists`: for income `y > 0`, `a t > 0`, `c t > 0`, some saving `x ∈ [0, y)` is optimal among all
      `x' ∈ [0, y)` (the value falls to `−∞` near `y`, so the search is over a compact interval).
(ii)  `opt_unique`: the optimum is unique (`log (y − x)` is strictly concave; the rest is concave).
(iii) `cycle_fixed`: if each household's optimal saving `σ h A ∈ [0, y h]` is continuous in the anticipated aggregate
      `A ∈ [0, Y]` with `Y = Σ y h` (stage 651 `cont_of_unique` gives this from (ii) when `a`, `c` are continuous
      in `A`, e.g. via the next period's equilibrium), then some anticipated aggregate `A` equals the aggregate
      actually saved: `Σ_h σ h A = A`. The step of stage 510 exists with the surplus foreseen.

Not claimed: uniqueness of the step (510's `wstep_unique` uses the closed form available without surplus); the
continuity of next period's surplus in `A` is used as a hypothesis (it follows from 651 where the next period's
equilibrium is unique). Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace ForeseenSurplus

variable {T : Type*} [Fintype T]

/-- One-period-ahead log value with foreseen lump-sum income `c`. -/
def V (γ : ℝ) (π a c : T → ℝ) (y x : ℝ) : ℝ :=
  Real.log (y - x) + γ * ∑ t, π t * Real.log (a t * x + c t)

/-- (i) An optimal saving exists. -/
theorem opt_exists {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y : ℝ} (hy : 0 < y) :
    ∃ x ∈ Ico (0 : ℝ) y, ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x := by
  -- upper bound of the future part on [0, y]
  set M := γ * ∑ t, π t * |Real.log (a t * y + c t)| + γ * ∑ t, π t * |Real.log (c t)| with hM
  have hfut : ∀ x ∈ Icc (0 : ℝ) y, γ * ∑ t, π t * Real.log (a t * x + c t)
      ≤ γ * ∑ t, π t * |Real.log (a t * y + c t)| := fun x hx => by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hπ t)) hγ
    refine (Real.log_le_log (by nlinarith [ha t, hc t, hx.1]) (by nlinarith [ha t, hx.2])).trans
      (le_abs_self _)
  -- choose δ ∈ (0, y) with log δ + bound < V 0
  set B := γ * ∑ t, π t * |Real.log (a t * y + c t)|
  set v0 := V γ π a c y 0
  set δ := min (y / 2) (Real.exp (v0 - B - 1)) with hδdef
  have hδ0 : 0 < δ := lt_min (half_pos hy) (Real.exp_pos _)
  have hδy : δ < y := (min_le_left _ _).trans_lt (half_lt_self hy)
  have hfar : ∀ x ∈ Ico (0 : ℝ) y, y - δ < x → V γ π a c y x < v0 := fun x hx hxδ => by
    have hyx : 0 < y - x := sub_pos.2 hx.2
    have h1 : Real.log (y - x) < Real.log δ := Real.log_lt_log hyx (by linarith)
    have h2 : Real.log δ ≤ v0 - B - 1 := by
      rw [← Real.log_exp (v0 - B - 1)]
      exact Real.log_le_log hδ0 (min_le_right _ _)
    have h3 := hfut x ⟨hx.1, hx.2.le⟩
    unfold V; linarith
  -- maximise on the compact interval [0, y − δ]
  have hcont : ContinuousOn (V γ π a c y) (Icc 0 (y - δ)) := by
    unfold V
    refine ContinuousOn.add ?_ (continuousOn_const.mul (continuousOn_finset_sum _ fun t _ =>
      continuousOn_const.mul ?_))
    · exact (continuousOn_const.sub continuousOn_id).log fun x hx => by
        have := hx.2; exact (sub_pos.2 (by linarith : x < y)).ne'
    · exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).log fun x hx => by
        have := hx.1; exact (show 0 < a t * x + c t by nlinarith [ha t, hc t, mul_nonneg (ha t).le this]).ne'
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hcont
  refine ⟨x, ⟨hx.1, by linarith [hx.2]⟩, fun x' hx' => ?_⟩
  by_cases hfx : y - δ < x'
  · exact (hfar x' hx' hfx).le.trans (hmax ⟨le_rfl, by linarith⟩)
  · exact hmax ⟨hx'.1, not_lt.1 hfx⟩

/-- (ii) The optimum is unique. -/
theorem opt_unique {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y x₁ x₂ : ℝ} (h₁ : x₁ ∈ Ico (0 : ℝ) y) (h₂ : x₂ ∈ Ico (0 : ℝ) y)
    (hm₁ : ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x₁)
    (hm₂ : ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x₂) : x₁ = x₂ := by
  by_contra hne
  set m := (x₁ + x₂) / 2 with hmdef
  have hm : m ∈ Ico (0 : ℝ) y := ⟨by linarith [h₁.1, h₂.1, hmdef], by linarith [h₁.2, h₂.2, hmdef]⟩
  have hs : Real.log (y - x₁) / 2 + Real.log (y - x₂) / 2 < Real.log (y - m) := by
    have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (sub_pos.2 h₁.2)) (mem_Ioi.2 (sub_pos.2 h₂.2))
      (by intro h; exact hne (by linarith)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    convert this using 2 <;> (try rw [hmdef]) <;> ring_nf
  have hf : ∀ t, Real.log (a t * x₁ + c t) / 2 + Real.log (a t * x₂ + c t) / 2
      ≤ Real.log (a t * m + c t) := fun t => by
    have p1 : 0 < a t * x₁ + c t := by nlinarith [ha t, hc t, h₁.1]
    have p2 : 0 < a t * x₂ + c t := by nlinarith [ha t, hc t, h₂.1]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 p1) (mem_Ioi.2 p2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    convert this using 2 <;> (try rw [hmdef]) <;> ring_nf
  have hF : γ * ∑ t, π t * Real.log (a t * x₁ + c t) / 2 + γ * ∑ t, π t * Real.log (a t * x₂ + c t) / 2
      ≤ γ * ∑ t, π t * Real.log (a t * m + c t) := by
    have : ∑ t, π t * Real.log (a t * x₁ + c t) / 2 + ∑ t, π t * Real.log (a t * x₂ + c t) / 2
        ≤ ∑ t, π t * Real.log (a t * m + c t) := by
      rw [← sum_div, ← sum_div, ← add_div, div_le_iff₀ two_pos, sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun t _ => by nlinarith [mul_le_mul_of_nonneg_left (hf t) (hπ t)]
    nlinarith [mul_le_mul_of_nonneg_left this hγ]
  have hv := hm₁ m hm
  have hv2 := hm₂ m hm
  have h12 : V γ π a c y x₁ = V γ π a c y x₂ := le_antisymm (hm₂ x₁ h₁) (hm₁ x₂ h₂)
  simp only [← Finset.sum_div] at hF
  unfold V at hv h12
  linarith

/-- (iii) A step with foreseen surplus exists: the anticipated aggregate is the aggregate saved. -/
theorem cycle_fixed {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} {Y : ℝ} (hY : 0 ≤ Y)
    (hσ : ∀ h, ContinuousOn (σ h) (Icc 0 Y)) (hσ0 : ∀ h, ∀ A ∈ Icc (0 : ℝ) Y, 0 ≤ σ h A)
    (hσY : ∀ A ∈ Icc (0 : ℝ) Y, ∑ h, σ h A ≤ Y) :
    ∃ A ∈ Icc (0 : ℝ) Y, ∑ h, σ h A = A := by
  set g : ℝ → ℝ := fun A => ∑ h, σ h A - A
  have hg : ContinuousOn g (Icc 0 Y) :=
    (continuousOn_finset_sum _ fun h _ => hσ h).sub continuousOn_id
  have h0 : 0 ≤ g 0 := by
    simp only [g, sub_zero]
    exact sum_nonneg fun h _ => hσ0 h 0 ⟨le_rfl, hY⟩
  have h1 : g Y ≤ 0 := by simp only [g]; linarith [hσY Y ⟨hY, le_rfl⟩]
  obtain ⟨A, hA, hgA⟩ := intermediate_value_Icc' hY hg ⟨h1, h0⟩
  exact ⟨A, hA, by simp only [g] at hgA; linarith⟩

end ForeseenSurplus

end

#print axioms ForeseenSurplus.opt_exists
#print axioms ForeseenSurplus.opt_unique
#print axioms ForeseenSurplus.cycle_fixed
