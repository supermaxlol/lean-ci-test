import ForeseenTransfers

/-! Stage 666 (draft): uniqueness of the portfolio in stage 660 (660's "only saving is unique").

Stage 660: a household chooses holdings `z ≥ 0` with `q·z < y` to maximise
`log(y − q·z) + γ L(Rz + τ)`, `L = log M`, `M` the CRRA certainty equivalent `(Σ π w^ρ)^(1/ρ)` (`ρ < 1, ρ ≠ 0`)
or the log case `Σ π log w`. 660's `saving_unique` gives a unique amount saved `q·z`.

(i)   `rpow_strict_neg`: `w ↦ w^ρ` is strictly convex on `(0,∞)` for `ρ < 0` (strict concavity of `log`,
      then convexity and strict monotonicity of `exp`).
(ii)  `L_strict`: with all `π s > 0`, `L` is STRICTLY concave on positive state wealth. Different certainty
      equivalents: strict concavity of `log` on `M`'s concavity bound. Equal certainty equivalents: then
      `S = Σ π w^ρ` agrees, and `S` is strictly convex (`ρ < 0`) or strictly concave (`0 < ρ < 1`) componentwise,
      so `M` strictly rises at the mix. `Llog_strict`: the log case directly.
(iii) `wealth_unique`: for any strictly concave `Lf` and `γ > 0`, all optimal portfolios give the SAME state
      wealth `Rz + τ` (midpoint argument with 660's `saving_unique`).
(iv)  `portfolio_unique`: if no portfolio is redundant (`Rz = Rz'` forces `z = z'`), the portfolio is unique.

Not claimed: uniqueness with redundant issues (then only state wealth is pinned down, which is all that matters
for payoffs). Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace PortfolioUnique
open ForeseenTransfers

variable {Sx J : Type*} [Fintype Sx] [Fintype J] [Nonempty Sx]

/-- (i) Negative powers are strictly convex. -/
theorem rpow_strict_neg {p : ℝ} (hp : p < 0) : StrictConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ p := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hm : 0 < a * x + b * y := by nlinarith
  have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
  have h1 : Real.log (a * x + b * y) * p < a * (Real.log x * p) + b * (Real.log y * p) := by nlinarith
  calc Real.exp (Real.log (a * x + b * y) * p) < Real.exp (a * (Real.log x * p) + b * (Real.log y * p)) :=
        Real.exp_lt_exp.2 h1
    _ ≤ a * Real.exp (Real.log x * p) + b * Real.exp (Real.log y * p) := by
        have := convexOn_exp.2 (mem_univ (Real.log x * p)) (mem_univ (Real.log y * p)) ha.le hb.le hab
        simpa [smul_eq_mul] using this

omit [Nonempty Sx] in
/-- `S` is strictly monotone in the right direction at a nontrivial mix. -/
lemma S_mix {ρ : ℝ} (_hρ : ρ ≠ 0) (hρ1 : ρ < 1) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {w₁ w₂ : Sx → ℝ}
    (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) (hne : w₁ ≠ w₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (ρ < 0 → S ρ π (a • w₁ + b • w₂) < a * S ρ π w₁ + b * S ρ π w₂) ∧
      (0 < ρ → a * S ρ π w₁ + b * S ρ π w₂ < S ρ π (a • w₁ + b • w₂)) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, w₁ s ≠ w₂ s := by
    by_contra h; push Not at h; exact hne (funext h)
  constructor
  · intro hn
    have hc := rpow_strict_neg hn
    unfold S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun s _ => ?_) ⟨s₀, mem_univ _, ?_⟩
    · have := hc.convexOn.2 (mem_Ioi.2 (h₁ s)) (mem_Ioi.2 (h₂ s)) ha.le hb.le hab
      simp only [smul_eq_mul] at this
      nlinarith [hπ s]
    · have := hc.2 (mem_Ioi.2 (h₁ s₀)) (mem_Ioi.2 (h₂ s₀)) hs₀ ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hπ s₀]
  · intro hp
    have hc := Real.strictConcaveOn_rpow hp hρ1
    unfold S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun s _ => ?_) ⟨s₀, mem_univ _, ?_⟩
    · have := hc.concaveOn.2 (mem_Ici.2 (h₁ s).le) (mem_Ici.2 (h₂ s).le) ha.le hb.le hab
      simp only [smul_eq_mul] at this
      nlinarith [hπ s]
    · have := hc.2 (mem_Ici.2 (h₁ s₀).le) (mem_Ici.2 (h₂ s₀).le) hs₀ ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hπ s₀]

/-- (ii) The log certainty equivalent is strictly concave. -/
theorem L_strict {ρ : ℝ} (hρ : ρ ≠ 0) (hρ1 : ρ < 1) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) :
    StrictConcaveOn ℝ P (L ρ π) := by
  refine ⟨P_convex, fun w₁ h₁ w₂ h₂ hne a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, L]
  have hM₁ := M_pos (ρ := ρ) hπ h₁
  have hM₂ := M_pos (ρ := ρ) hπ h₂
  have hmix : a • w₁ + b • w₂ ∈ (P : Set (Sx → ℝ)) := P_convex h₁ h₂ ha.le hb.le hab
  have hMc := (M_concave hρ hρ1 hπ).2 h₁ h₂ ha.le hb.le hab
  simp only [smul_eq_mul] at hMc
  by_cases hMe : M ρ π w₁ = M ρ π w₂
  · -- equal certainty equivalents: the mix is strictly better
    have hS₁ := S_pos (ρ := ρ) hπ h₁
    have hS₂ := S_pos (ρ := ρ) hπ h₂
    have hSe : S ρ π w₁ = S ρ π w₂ := by
      have := congrArg (fun m : ℝ => m ^ ρ) hMe
      simp only [M] at this
      rwa [← Real.rpow_mul hS₁.le, ← Real.rpow_mul hS₂.le, one_div_mul_cancel hρ, Real.rpow_one,
        Real.rpow_one] at this
    have hSm := S_pos (ρ := ρ) hπ hmix
    have hgt : M ρ π w₁ < M ρ π (a • w₁ + b • w₂) := by
      obtain ⟨hneg, hpos⟩ := S_mix hρ hρ1 hπ h₁ h₂ hne ha hb hab
      rcases lt_or_gt_of_ne hρ with hn | hp
      · have hlt := hneg hn
        rw [← hSe, ← add_mul, hab, one_mul] at hlt
        exact Real.rpow_lt_rpow_of_neg hSm hlt (one_div_neg.2 hn)
      · have hlt := hpos hp
        rw [← hSe, ← add_mul, hab, one_mul] at hlt
        exact Real.rpow_lt_rpow hS₁.le hlt (one_div_pos.2 hp)
    have := Real.log_lt_log hM₁ hgt
    rw [← hMe] at ⊢
    nlinarith [mul_lt_mul_of_pos_left this ha, mul_lt_mul_of_pos_left this hb,
      show a * Real.log (M ρ π (a • w₁ + b • w₂)) + b * Real.log (M ρ π (a • w₁ + b • w₂))
        = Real.log (M ρ π (a • w₁ + b • w₂)) by rw [← add_mul, hab, one_mul]]
  · have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hM₁) (mem_Ioi.2 hM₂) hMe ha hb hab
    simp only [smul_eq_mul] at hlog
    exact hlog.trans_le (Real.log_le_log (by nlinarith) hMc)

omit [Nonempty Sx] in
/-- (ii) The log case is strictly concave. -/
theorem Llog_strict {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) :
    StrictConcaveOn ℝ P (fun w : Sx → ℝ => ∑ s, π s * Real.log (w s)) := by
  refine ⟨P_convex, fun w₁ h₁ w₂ h₂ hne a b ha hb hab => ?_⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s, w₁ s ≠ w₂ s := by
    by_contra h; push Not at h; exact hne (funext h)
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun s _ => ?_) ⟨s₀, mem_univ _, ?_⟩
  · have := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 (h₁ s)) (mem_Ioi.2 (h₂ s)) ha.le hb.le hab
    simp only [smul_eq_mul] at this
    nlinarith [hπ s]
  · have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (h₁ s₀)) (mem_Ioi.2 (h₂ s₀)) hs₀ ha hb hab
    simp only [smul_eq_mul] at this
    nlinarith [hπ s₀]

variable {Lf : (Sx → ℝ) → ℝ} {γ y : ℝ} {q : J → ℝ} {R : Sx → J → ℝ} {τ : Sx → ℝ}

omit [Fintype Sx] [Nonempty Sx] in
lemma Wt_mid (z₁ z₂ : J → ℝ) :
    Wt R τ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) = (1 / 2 : ℝ) • Wt R τ z₁ + (1 / 2 : ℝ) • Wt R τ z₂ := by
  funext s
  simp only [Wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  have : ∀ j, R s j * (1 / 2 * z₁ j) = 1 / 2 * (R s j * z₁ j) := fun j => by ring
  have : ∀ j, R s j * (1 / 2 * z₂ j) = 1 / 2 * (R s j * z₂ j) := fun j => by ring
  simp only [*]
  ring

omit [Nonempty Sx] in
/-- (iii) All optimal portfolios give the same state wealth. -/
theorem wealth_unique (hLs : StrictConcaveOn ℝ P Lf) (hγ : 0 < γ) (hR : ∀ s j, 0 ≤ R s j) (hτ : ∀ s, 0 < τ s)
    {z₁ z₂ : J → ℝ} (h₁ : Fz y q z₁) (h₂ : Fz y q z₂)
    (ho₁ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₁)
    (ho₂ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₂) :
    Wt R τ z₁ = Wt R τ z₂ := by
  have hsave := saving_unique hLs.concaveOn hγ.le hR hτ h₁ h₂ ho₁ ho₂
  by_contra hne
  set zm : J → ℝ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  have hqm : ∑ j, q j * zm j = ∑ j, q j * z₁ j := by
    simp only [zm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    have e1 : ∑ j, q j * (1 / 2 * z₁ j) = 1 / 2 * ∑ j, q j * z₁ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, q j * (1 / 2 * z₂ j) = 1 / 2 * ∑ j, q j * z₂ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e1, e2, ← hsave]; ring
  have hm : Fz y q zm := ⟨fun j => by
    simp only [zm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h₁.1 j, h₂.1 j], by rw [hqm]; exact h₁.2⟩
  have hW := hLs.2 (Wt_pos hR hτ h₁.1) (Wt_pos hR hτ h₂.1) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [← Wt_mid] at hW
  simp only [smul_eq_mul] at hW
  have hv₁ := ho₂ z₁ h₁
  have hv₂ := ho₁ z₂ h₂
  have hvm := ho₁ zm hm
  unfold V at hv₁ hv₂ hvm
  rw [hqm] at hvm
  rw [hsave] at hv₁ hv₂ hvm
  nlinarith [mul_lt_mul_of_pos_left hW hγ]

omit [Nonempty Sx] in
/-- (iv) Without redundant issues the portfolio is unique. -/
theorem portfolio_unique (hLs : StrictConcaveOn ℝ P Lf) (hγ : 0 < γ) (hR : ∀ s j, 0 ≤ R s j)
    (hτ : ∀ s, 0 < τ s) (hinj : ∀ z z' : J → ℝ, (∀ s, ∑ j, R s j * z j = ∑ j, R s j * z' j) → z = z')
    {z₁ z₂ : J → ℝ} (h₁ : Fz y q z₁) (h₂ : Fz y q z₂)
    (ho₁ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₁)
    (ho₂ : ∀ z', Fz y q z' → V Lf γ y q R τ z' ≤ V Lf γ y q R τ z₂) : z₁ = z₂ := by
  have hW := wealth_unique hLs hγ hR hτ h₁ h₂ ho₁ ho₂
  refine hinj z₁ z₂ fun s => ?_
  have := congrFun hW s
  simp only [Wt] at this
  linarith

end PortfolioUnique

end

#print axioms PortfolioUnique.L_strict
#print axioms PortfolioUnique.Llog_strict
#print axioms PortfolioUnique.wealth_unique
#print axioms PortfolioUnique.portfolio_unique
