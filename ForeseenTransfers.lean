import ForeseenSurplus

/-! Stage 660 (draft): saving that foresees later transfers, for every CRRA `δ > −1` (stage 517's open limit).

Stage 517 values consumption now and wealth later by `log c + γ Val`, with `Val` the log certainty equivalent of
stage 516, and gets the closed form `c = y/(1+γ)` because `Val` is log-homogeneous in wealth. That closed form
breaks once next period's wealth includes a FORESEEN transfer `τ s > 0` (a surplus share, a pooled payout, anything
paid as a lump sum in state `s`): wealth is `R z + τ`, no longer proportional to saving.

With `ρ = −δ < 1`, `ρ ≠ 0`, the log certainty equivalent is `L w = (1/ρ) log Σ_s π s w_s^ρ`
(`= CrraOverlap.logU π δ R z` when `w = R z`); for `δ = 0` it is `Σ π log w`.

(i)   `rpow_convex_neg`, `M_concave`, `L_concave`: the certainty equivalent `M = (Σ π w^ρ)^{1/ρ}` is concave on
      positive wealth vectors for every `ρ < 1`, `ρ ≠ 0` (homogeneity plus convex upper level sets), so `L = log M`
      is concave. `Llog_concave`: the same for `δ = 0`.
(ii)  For ANY concave `L`, continuous on positive vectors, and a foreseen transfer `τ > 0`:
      `opt_exists`: an optimal portfolio `z ≥ 0` with `q·z < y` exists for `V z = log (y − q·z) + γ L (R z + τ)`;
      `saving_unique`: all optimal portfolios have the same saving `q·z` (strict concavity of `log`).
(iii) `step_exists`: if the unique optimal savings are continuous in the anticipated aggregate (651
      `cont_of_unique`), the anticipated aggregate equals the realised one for some `A` (stage 654 `cycle_fixed`).

So the step of 517 exists with later transfers foreseen, for every risk aversion `1 + δ`, `δ > −1`.
Not claimed: uniqueness of the portfolio itself (only of saving), uniqueness of the step, and the continuity of the
transfer in `A` (a hypothesis, as in 654). Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace ForeseenTransfers

lemma one_le_rpow_iff_of_pos' {x y : ℝ} (hx : 0 < x) :
    1 ≤ x ^ y ↔ 1 ≤ x ∧ 0 ≤ y ∨ x ≤ 1 ∧ y ≤ 0 := by
  rw [← Real.log_nonneg_iff (Real.rpow_pos_of_pos hx y), Real.log_rpow hx, mul_nonneg_iff,
    Real.log_nonneg_iff hx, Real.log_nonpos_iff hx.le]
  tauto


variable {Sx J : Type*} [Fintype Sx] [Fintype J] [Nonempty Sx]

/-- Positive vectors. -/
def P : Set (Sx → ℝ) := {w | ∀ s, 0 < w s}

omit [Fintype Sx] [Nonempty Sx] in
lemma P_convex : Convex ℝ (P : Set (Sx → ℝ)) := fun x hx y hy a b ha hb hab s => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | rfl
  · nlinarith [hx s, hy s, mul_pos ha' (hx s), mul_nonneg hb (hy s).le]
  · simp only [zero_add] at hab; subst hab; simpa using hy s

/-- (i) `x ↦ x^p` is convex on `(0, ∞)` for `p < 0`. -/
theorem rpow_convex_neg {p : ℝ} (hp : p < 0) : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ p := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hm : 0 < a * x + b * y := by
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
    · simp only [zero_add] at hab; subst hab; simpa using hy'
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).2 hx hy ha hb hab
    simpa [smul_eq_mul] using this
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
  calc Real.exp (Real.log (a * x + b * y) * p)
      ≤ Real.exp (a * (Real.log x * p) + b * (Real.log y * p)) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ ≤ a * Real.exp (Real.log x * p) + b * Real.exp (Real.log y * p) := by
        have := convexOn_exp.2 (mem_univ (Real.log x * p)) (mem_univ (Real.log y * p)) ha hb hab
        simpa [smul_eq_mul] using this

variable (ρ : ℝ) (π : Sx → ℝ)

/-- `Σ π w^ρ`. -/
def S (w : Sx → ℝ) : ℝ := ∑ s, π s * w s ^ ρ

/-- The certainty equivalent. -/
def M (w : Sx → ℝ) : ℝ := S ρ π w ^ (1 / ρ)

/-- The log certainty equivalent. -/
def L (w : Sx → ℝ) : ℝ := Real.log (M ρ π w)

variable {ρ π}

lemma S_pos (hπ : ∀ s, 0 < π s) {w : Sx → ℝ} (hw : w ∈ P) : 0 < S ρ π w :=
  sum_pos (fun s _ => mul_pos (hπ s) (Real.rpow_pos_of_pos (hw s) ρ)) univ_nonempty

lemma M_pos (hπ : ∀ s, 0 < π s) {w : Sx → ℝ} (hw : w ∈ P) : 0 < M ρ π w :=
  Real.rpow_pos_of_pos (S_pos hπ hw) _

omit [Nonempty Sx] in
lemma S_smul {t : ℝ} (ht : 0 < t) {w : Sx → ℝ} (hw : w ∈ P) : S ρ π (t • w) = t ^ ρ * S ρ π w := by
  simp only [S, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ => by rw [Real.mul_rpow ht.le (hw s).le]; ring

/-- Homogeneity of the certainty equivalent. -/
lemma M_smul (hρ : ρ ≠ 0) (hπ : ∀ s, 0 < π s) {t : ℝ} (ht : 0 < t) {w : Sx → ℝ} (hw : w ∈ P) :
    M ρ π (t • w) = t * M ρ π w := by
  unfold M
  rw [S_smul ht hw, Real.mul_rpow (Real.rpow_pos_of_pos ht ρ).le (S_pos hπ hw).le,
    ← Real.rpow_mul ht.le, mul_one_div_cancel hρ, Real.rpow_one]

/-- `M ≥ 1` in terms of `S`. -/
lemma M_ge_one_iff (hρ : ρ ≠ 0) (hπ : ∀ s, 0 < π s) {w : Sx → ℝ} (hw : w ∈ P) :
    1 ≤ M ρ π w ↔ (0 < ρ → 1 ≤ S ρ π w) ∧ (ρ < 0 → S ρ π w ≤ 1) := by
  have hS := S_pos (ρ := ρ) hπ hw
  unfold M
  rcases lt_or_gt_of_ne hρ with hn | hp
  · rw [one_le_rpow_iff_of_pos' hS]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h2 (not_le.2 (one_div_neg.2 hn))
      · exact ⟨fun h => absurd h (not_lt.2 hn.le), fun _ => h1⟩
    · rintro ⟨-, h⟩
      exact Or.inr ⟨h hn, (one_div_neg.2 hn).le⟩
  · rw [one_le_rpow_iff_of_pos' hS]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact ⟨fun _ => h1, fun h => absurd h (not_lt.2 hp.le)⟩
      · exact absurd h2 (not_le.2 (one_div_pos.2 hp))
    · rintro ⟨h, -⟩; exact Or.inl ⟨h hp, (one_div_pos.2 hp).le⟩

/-- Convex upper level set `{M ≥ 1}`. -/
lemma M_level (hρ : ρ ≠ 0) (hρ1 : ρ < 1) (hπ : ∀ s, 0 < π s) {a b : Sx → ℝ} (ha : a ∈ P) (hb : b ∈ P)
    (hMa : 1 ≤ M ρ π a) (hMb : 1 ≤ M ρ π b) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 ≤ M ρ π (θ • a + (1 - θ) • b) := by
  have hm : θ • a + (1 - θ) • b ∈ P := P_convex ha hb h0 (by linarith) (by ring)
  have hSa := (M_ge_one_iff hρ hπ ha).1 hMa
  have hSb := (M_ge_one_iff hρ hπ hb).1 hMb
  have hcomb : ∀ s, (θ • a + (1 - θ) • b) s = θ * a s + (1 - θ) * b s := fun s => by
    simp [smul_eq_mul]
  refine (M_ge_one_iff hρ hπ hm).2 ⟨fun hp => ?_, fun hn => ?_⟩
  · have hc := Real.concaveOn_rpow hp.le hρ1.le
    have : θ * S ρ π a + (1 - θ) * S ρ π b ≤ S ρ π (θ • a + (1 - θ) • b) := by
      simp only [S, hcomb, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      have := hc.2 (mem_Ici.2 (ha s).le) (mem_Ici.2 (hb s).le) h0 (by linarith : 0 ≤ 1 - θ) (by ring)
      simp only [smul_eq_mul] at this
      nlinarith [(hπ s).le]
    nlinarith [hSa.1 hp, hSb.1 hp]
  · have hc := rpow_convex_neg hn
    have : S ρ π (θ • a + (1 - θ) • b) ≤ θ * S ρ π a + (1 - θ) * S ρ π b := by
      simp only [S, hcomb, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      have := hc.2 (mem_Ioi.2 (ha s)) (mem_Ioi.2 (hb s)) h0 (by linarith : 0 ≤ 1 - θ) (by ring)
      simp only [smul_eq_mul] at this
      nlinarith [(hπ s).le]
    nlinarith [hSa.2 hn, hSb.2 hn]

/-- (i) The certainty equivalent is concave on positive vectors. -/
theorem M_concave (hρ : ρ ≠ 0) (hρ1 : ρ < 1) (hπ : ∀ s, 0 < π s) : ConcaveOn ℝ P (M ρ π) := by
  refine ⟨P_convex, fun x hx y hy l m hl hm hlm => ?_⟩
  simp only [smul_eq_mul]
  set a := M ρ π x
  set b := M ρ π y
  have ha := M_pos (ρ := ρ) hπ hx
  have hb := M_pos (ρ := ρ) hπ hy
  have hs : 0 < l * a + m * b := by
    rcases hl.lt_or_eq with hl' | rfl
    · nlinarith [mul_pos hl' ha, mul_nonneg hm hb.le]
    · simp only [zero_add] at hlm; subst hlm; simpa using hb
  set θ := l * a / (l * a + m * b)
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hl ha.le) hs.le
  have hθ1 : θ ≤ 1 := (div_le_one hs).2 (by nlinarith [mul_nonneg hm hb.le])
  have hxa : a⁻¹ • x ∈ P := fun s => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.2 ha) (hx s)
  have hyb : b⁻¹ • y ∈ P := fun s => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.2 hb) (hy s)
  have hMxa : M ρ π (a⁻¹ • x) = 1 := by rw [M_smul hρ hπ (inv_pos.2 ha) hx]; field_simp
  have hMyb : M ρ π (b⁻¹ • y) = 1 := by rw [M_smul hρ hπ (inv_pos.2 hb) hy]; field_simp
  have hlev := M_level hρ hρ1 hπ hxa hyb hMxa.ge hMyb.ge hθ0 hθ1
  have hmix : l • x + m • y = (l * a + m * b) • (θ • a⁻¹ • x + (1 - θ) • b⁻¹ • y) := by
    funext s
    have h1 : (l * a + m * b) * θ = l * a := by simp only [θ]; field_simp
    have h2 : (l * a + m * b) * (1 - θ) = m * b := by rw [mul_sub, h1]; ring
    have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(a⁻¹ * x s)) * h1 + (-(b⁻¹ * y s)) * h2 + (-(l * x s)) * ha1 + (-(m * y s)) * hb1
  have hmP : θ • a⁻¹ • x + (1 - θ) • b⁻¹ • y ∈ P := P_convex hxa hyb hθ0 (by linarith) (by ring)
  rw [hmix, M_smul hρ hπ hs hmP]
  nlinarith

/-- (i) The log certainty equivalent is concave. -/
theorem L_concave (hρ : ρ ≠ 0) (hρ1 : ρ < 1) (hπ : ∀ s, 0 < π s) : ConcaveOn ℝ P (L ρ π) := by
  refine ⟨P_convex, fun x hx y hy l m hl hm hlm => ?_⟩
  simp only [smul_eq_mul, L]
  have hMx := M_pos (ρ := ρ) hπ hx
  have hMy := M_pos (ρ := ρ) hπ hy
  have h1 := (M_concave hρ hρ1 hπ).2 hx hy hl hm hlm
  simp only [smul_eq_mul] at h1
  have h2 := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 hMx) (mem_Ioi.2 hMy) hl hm hlm
  simp only [smul_eq_mul] at h2
  have hpos : 0 < l * M ρ π x + m * M ρ π y := by
    rcases hl.lt_or_eq with hl' | rfl
    · nlinarith [mul_pos hl' hMx, mul_nonneg hm hMy.le]
    · simp only [zero_add] at hlm; subst hlm; simpa using hMy
  exact h2.trans (Real.log_le_log hpos h1)

omit [Nonempty Sx] in
/-- (i) The log case `δ = 0`. -/
theorem Llog_concave (hπ : ∀ s, 0 ≤ π s) : ConcaveOn ℝ P (fun w : Sx → ℝ => ∑ s, π s * Real.log (w s)) := by
  refine ⟨P_convex, fun x hx y hy l m hl hm hlm => ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (hx s)) (mem_Ioi.2 (hy s)) hl hm hlm
  simp only [smul_eq_mul] at this
  nlinarith [hπ s]

/-! (ii) The household with a foreseen transfer, for any concave continuous `L`. -/

/-- Next period's wealth. -/
def Wt (R : Sx → J → ℝ) (τ : Sx → ℝ) (z : J → ℝ) : Sx → ℝ := fun s => ∑ j, R s j * z j + τ s

/-- The value of portfolio `z`. -/
def V (Lf : (Sx → ℝ) → ℝ) (γ y : ℝ) (q : J → ℝ) (R : Sx → J → ℝ) (τ : Sx → ℝ) (z : J → ℝ) : ℝ :=
  Real.log (y - ∑ j, q j * z j) + γ * Lf (Wt R τ z)

/-- Feasible portfolios. -/
def Fz (y : ℝ) (q : J → ℝ) (z : J → ℝ) : Prop := (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j < y

variable {Lf : (Sx → ℝ) → ℝ} {γ y : ℝ} {q : J → ℝ} {R : Sx → J → ℝ} {τ : Sx → ℝ}

omit [Fintype Sx] [Nonempty Sx] in
lemma Wt_pos (hR : ∀ s j, 0 ≤ R s j) (hτ : ∀ s, 0 < τ s) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j) : Wt R τ z ∈ P :=
  fun s => add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => mul_nonneg (hR s j) (hz j)) (hτ s)

omit [Fintype Sx] [Nonempty Sx] in
lemma Wt_cont (R : Sx → J → ℝ) (τ : Sx → ℝ) : Continuous (Wt R τ) :=
  continuous_pi fun _s => (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).add
    continuous_const

omit [Fintype Sx] [Nonempty Sx] in
/-- (ii) An optimal portfolio exists. -/
theorem opt_exists (hL : ContinuousOn Lf P) (hγ : 0 ≤ γ) (hy : 0 < y) (hq : ∀ j, 0 < q j)
    (hR : ∀ s j, 0 ≤ R s j) (hτ : ∀ s, 0 < τ s) :
    ∃ z, Fz y q z ∧ ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z := by
  set Box : Set (J → ℝ) := {z | (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j ≤ y}
  have hqz : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → ∀ j, q j * z j ≤ ∑ j, q j * z j := fun z hz j =>
    single_le_sum (f := fun j => q j * z j) (fun j _ => mul_nonneg (hq j).le (hz j)) (mem_univ j)
  have hcl : ∀ c : ℝ, IsClosed {z : J → ℝ | (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j ≤ c} := fun c => by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)) continuous_const)
  have hbdd : ∀ c : ℝ, IsCompact {z : J → ℝ | (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j ≤ c} := fun c => by
    refine (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := |c| / q j)).of_isClosed_subset (hcl c)
      fun z hz j _ => ⟨hz.1 j, ?_⟩
    rw [le_div_iff₀ (hq j)]
    have := (hqz z hz.1 j).trans hz.2
    nlinarith [le_abs_self c]
  have hLc : ContinuousOn (fun z => Lf (Wt R τ z)) Box :=
    hL.comp (Wt_cont R τ).continuousOn fun z hz => Wt_pos hR hτ hz.1
  have hBne : Box.Nonempty := ⟨0, fun _ => le_rfl, by simp [hy.le]⟩
  obtain ⟨zb, -, hzb⟩ := (hbdd y).exists_isMaxOn hBne hLc
  set Bd := Lf (Wt R τ zb)
  have hLle : ∀ z, Fz y q z → Lf (Wt R τ z) ≤ Bd := fun z hz => hzb ⟨hz.1, hz.2.le⟩
  set v0 := V Lf γ y q R τ 0
  set η := min (y / 2) (Real.exp (v0 - γ * Bd - 1))
  have hη : 0 < η := lt_min (by linarith) (Real.exp_pos _)
  have hηy : η < y := (min_le_left _ _).trans_lt (by linarith)
  have hlow : ∀ z, Fz y q z → y - η < ∑ j, q j * z j → V Lf γ y q R τ z < v0 := fun z hz hlt => by
    have hc : 0 < y - ∑ j, q j * z j := by linarith [hz.2]
    have h1 : Real.log (y - ∑ j, q j * z j) < Real.log η := Real.log_lt_log hc (by linarith)
    have h2 : Real.log η ≤ v0 - γ * Bd - 1 := by
      rw [← Real.log_exp (v0 - γ * Bd - 1)]; exact Real.log_le_log hη (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left (hLle z hz) hγ
    unfold V; linarith
  set K := {z : J → ℝ | (∀ j, 0 ≤ z j) ∧ ∑ j, q j * z j ≤ y - η}
  have hKsub : ∀ z ∈ K, Fz y q z := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hVc : ContinuousOn (V Lf γ y q R τ) K := by
    refine ContinuousOn.add ?_ (continuousOn_const.mul (hLc.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩))
    refine (continuousOn_const.sub (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)).continuousOn).log fun z hz => ?_
    exact (show 0 < y - ∑ j, q j * z j by linarith [hz.2]).ne'
  have h0K : (0 : J → ℝ) ∈ K := ⟨fun _ => le_rfl, by simp; linarith⟩
  obtain ⟨z, hzK, hmax⟩ := (hbdd (y - η)).exists_isMaxOn ⟨0, h0K⟩ hVc
  refine ⟨z, hKsub z hzK, fun z' hz' => ?_⟩
  by_cases h : ∑ j, q j * z' j ≤ y - η
  · exact hmax ⟨hz'.1, h⟩
  · exact (hlow z' hz' (not_le.1 h)).le.trans (hmax h0K)

omit [Fintype Sx] [Nonempty Sx] in
/-- (ii) Optimal saving is unique. -/
theorem saving_unique (hLcv : ConcaveOn ℝ P Lf) (hγ : 0 ≤ γ) (hR : ∀ s j, 0 ≤ R s j) (hτ : ∀ s, 0 < τ s)
    {z₁ z₂ : J → ℝ} (h₁ : Fz y q z₁) (h₂ : Fz y q z₂)
    (ho₁ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₁)
    (ho₂ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₂) :
    ∑ j, q j * z₁ j = ∑ j, q j * z₂ j := by
  by_contra hne
  set zm : J → ℝ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  have hsum : ∑ j, q j * zm j = (1 / 2) * ∑ j, q j * z₁ j + (1 / 2) * ∑ j, q j * z₂ j := by
    simp only [zm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hm : Fz y q zm := ⟨fun j => by
      show 0 ≤ (1 / 2 : ℝ) * z₁ j + (1 / 2 : ℝ) * z₂ j; linarith [h₁.1 j, h₂.1 j], by rw [hsum]; linarith [h₁.2, h₂.2]⟩
  have hW : Wt R τ zm = (1 / 2 : ℝ) • Wt R τ z₁ + (1 / 2 : ℝ) • Wt R τ z₂ := by
    funext s
    simp only [Wt, zm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : ∑ j, R s j * (1 / 2 * z₁ j + 1 / 2 * z₂ j)
        = 1 / 2 * ∑ j, R s j * z₁ j + 1 / 2 * ∑ j, R s j * z₂ j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e]; ring
  have hLm : (1 / 2) * Lf (Wt R τ z₁) + (1 / 2) * Lf (Wt R τ z₂) ≤ Lf (Wt R τ zm) := by
    rw [hW]
    have := hLcv.2 (Wt_pos hR hτ h₁.1) (Wt_pos hR hτ h₂.1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul] using this
  have hc1 : 0 < y - ∑ j, q j * z₁ j := by linarith [h₁.2]
  have hc2 : 0 < y - ∑ j, q j * z₂ j := by linarith [h₂.2]
  have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hc1) (mem_Ioi.2 hc2)
    (fun h => hne (by linarith)) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlog
  have hcm : y - ∑ j, q j * zm j = 1 / 2 * (y - ∑ j, q j * z₁ j) + 1 / 2 * (y - ∑ j, q j * z₂ j) := by
    rw [hsum]; ring
  have hv : V Lf γ y q R τ z₁ = V Lf γ y q R τ z₂ := le_antisymm (ho₂ z₁ h₁) (ho₁ z₂ h₂)
  have hbetter : V Lf γ y q R τ z₁ < V Lf γ y q R τ zm := by
    unfold V at hv ⊢
    rw [hcm]
    nlinarith [mul_le_mul_of_nonneg_left hLm hγ]
  linarith [ho₁ zm hm]

/-- (iii) The step with transfers foreseen exists (654's fixed point). -/
theorem step_exists {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} {Y : ℝ} (hY : 0 ≤ Y)
    (hσ : ∀ h, ContinuousOn (σ h) (Icc 0 Y)) (hσ0 : ∀ h, ∀ A ∈ Icc (0 : ℝ) Y, 0 ≤ σ h A)
    (hσY : ∀ A ∈ Icc (0 : ℝ) Y, ∑ h, σ h A ≤ Y) :
    ∃ A ∈ Icc (0 : ℝ) Y, ∑ h, σ h A = A :=
  ForeseenSurplus.cycle_fixed hY hσ hσ0 hσY

end ForeseenTransfers

end

#print axioms ForeseenTransfers.L_concave
#print axioms ForeseenTransfers.opt_exists
#print axioms ForeseenTransfers.saving_unique
