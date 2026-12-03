import CohortBox

/-! Stage 582: Gap B at horizon `N = 2`: uniqueness for every issuance level, any number
of households, any patience profile.

Stage 565's household system at `N = 2`, `x = ρ_1`, `y = ρ_2`, `ρ_0 = 1`:

  `x^p = g1(x, y) = ∑_h π_h s_h/(1 + s_h)`,                         `s_h = b_h x + b_h² y`,
  `y^p = g2(x, y) = ∑_h π_h c_h/(1 + s_h) + e x^p ∑_h c_h/(b_h x + c_h)`, `c_h = b_h² y`.

Argument (no derivatives, no nondegeneracy hypothesis). Take two solutions with `y ≤ y'` and
put `λ = y'/y ≥ 1`.
(1) `g1_scale`: `s ↦ s/(1+s)` is increasing and `f(νs) ≤ ν f(s)` for `ν ≥ 1`. So
    `g1(x₂, y₂) ≤ ν g1(x₁, y₁)` when `x₂ ≤ ν x₁` and `y₂ ≤ ν y₁`. Since `ν^p > ν`, the first
    equation forces `x ≤ x' ≤ λ x` (`x_le`, `x_le_lam`).
(2) `g2_bound`: with `x ≤ x' ≤ λ x`, the private part grows at most by `λ` and the transfer
    part at most by `λ^p`. The private part is strictly positive (`t1_pos`), so `λ > 1` would
    give `y'^p = g2(x', λy) < λ^p g2(x, y) = y'^p`. Hence `λ = 1`, then `x = x'`.

Scope: horizon two only. For `N ≥ 3` the final-date bound (2) goes through whenever the
ratios `ρ'_t/ρ_t` of two solutions are nondecreasing in `t`, from 1 at `t = 0` to `λ` at
`t = N`. The analogue of step (1), that this ordering is forced by equations `1..N−1`, is
not proved (finding 81). Gap B for general `N` and heterogeneous patience stays OPEN.

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). -/

noncomputable section

open Finset

namespace TwoPeriodIssuance

variable {H : Type*} [Fintype H]

def g1 (π b : H → ℝ) (x y : ℝ) : ℝ :=
  ∑ h, π h * ((b h * x + b h ^ 2 * y) / (1 + (b h * x + b h ^ 2 * y)))

def t1 (π b : H → ℝ) (x y : ℝ) : ℝ :=
  ∑ h, π h * (b h ^ 2 * y / (1 + (b h * x + b h ^ 2 * y)))

def t2 (b : H → ℝ) (x y : ℝ) : ℝ :=
  ∑ h, b h ^ 2 * y / (b h * x + b h ^ 2 * y)

def g2 (π b : H → ℝ) (p e x y : ℝ) : ℝ := t1 π b x y + e * x ^ p * t2 b x y

/-- The `N = 2` fixed-point equations in closed form. -/
theorem fix_eqs {π b : H → ℝ} {p e : ℝ} {ρ : ℕ → ℝ} (hf : CohortBox.IsFix 2 π b p e ρ) :
    ρ 1 ^ p = g1 π b (ρ 1) (ρ 2) ∧ ρ 2 ^ p = g2 π b p e (ρ 1) (ρ 2) := by
  obtain ⟨h0, -, hfix⟩ := hf
  have e1 := hfix 1 le_rfl (by norm_num)
  have e2 := hfix 2 (by norm_num) le_rfl
  simp only [CohortBox.RHS, CohortBox.T, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Finset.sum_range_zero, h0] at e1 e2
  norm_num at e1 e2
  refine ⟨?_, ?_⟩
  · rw [e1]; unfold g1
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  · rw [e2]; unfold g2 t1 t2
    congr 1
    · refine Finset.sum_congr rfl fun h _ => ?_
      ring
    · ring

theorem f_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : s / (1 + s) ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem f_scale {s ν : ℝ} (hs : 0 ≤ s) (hν : 1 ≤ ν) :
    ν * s / (1 + ν * s) ≤ ν * (s / (1 + s)) := by
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact div_le_div_of_nonneg_left hs (by linarith) (by nlinarith)

variable {π b : H → ℝ}

/-- (1) Scaling bound for the first equation. -/
theorem g1_scale (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {ν x₁ y₁ x₂ y₂ : ℝ} (hν : 1 ≤ ν)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (h1 : x₂ ≤ ν * x₁) (h2 : y₂ ≤ ν * y₁) : g1 π b x₂ y₂ ≤ ν * g1 π b x₁ y₁ := by
  unfold g1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have hbh := (hb h).le
  have hs1 : 0 ≤ b h * x₁ + b h ^ 2 * y₁ :=
    add_nonneg (mul_nonneg hbh hx₁) (mul_nonneg (sq_nonneg _) hy₁)
  have hs2 : 0 ≤ b h * x₂ + b h ^ 2 * y₂ :=
    add_nonneg (mul_nonneg hbh hx₂) (mul_nonneg (sq_nonneg _) hy₂)
  have hle : b h * x₂ + b h ^ 2 * y₂ ≤ ν * (b h * x₁ + b h ^ 2 * y₁) := by
    have e : ν * (b h * x₁ + b h ^ 2 * y₁) = b h * (ν * x₁) + b h ^ 2 * (ν * y₁) := by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hbh)
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have key := (f_mono hs2 hle).trans (f_scale hs1 hν)
  calc π h * ((b h * x₂ + b h ^ 2 * y₂) / (1 + (b h * x₂ + b h ^ 2 * y₂)))
      ≤ π h * (ν * ((b h * x₁ + b h ^ 2 * y₁) / (1 + (b h * x₁ + b h ^ 2 * y₁)))) :=
        mul_le_mul_of_nonneg_left key (hπ h)
    _ = ν * (π h * ((b h * x₁ + b h ^ 2 * y₁) / (1 + (b h * x₁ + b h ^ 2 * y₁)))) := by ring

theorem g1_nonneg (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ g1 π b x y :=
  Finset.sum_nonneg fun h _ => by
    have hs : 0 ≤ b h * x + b h ^ 2 * y :=
      add_nonneg (mul_nonneg (hb h).le hx) (mul_nonneg (sq_nonneg _) hy)
    exact mul_nonneg (hπ h) (div_nonneg hs (by linarith))

theorem nu_lt {ν p : ℝ} (hν : 1 < ν) (hp : 1 < p) : ν < ν ^ p := by
  have := Real.rpow_lt_rpow_of_exponent_lt hν hp
  rwa [Real.rpow_one] at this

/-- From the first equation: if `x' < x` while `y ≤ y'`, contradiction. -/
theorem x_le (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p : ℝ} (hp : 1 < p)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') (hyy : y ≤ y')
    (e1 : x ^ p = g1 π b x y) (e1' : x' ^ p = g1 π b x' y') : x ≤ x' := by
  by_contra hlt
  push Not at hlt
  set ν := x / x' with hνdef
  have hν : 1 < ν := by rw [hνdef, lt_div_iff₀ hx']; linarith
  have hxν : x = ν * x' := by rw [hνdef]; field_simp
  have hb1 := g1_scale hπ hb hν.le hx'.le hy'.le hx.le hy.le hxν.le
    (hyy.trans (le_mul_of_one_le_left hy'.le hν.le))
  have hxp : x ^ p = ν ^ p * x' ^ p := by rw [hxν, Real.mul_rpow (by linarith) hx'.le]
  have hpos : 0 < x' ^ p := Real.rpow_pos_of_pos hx' p
  have := nu_lt hν hp
  rw [← e1, ← e1', hxp] at hb1
  nlinarith

/-- From the first equation: `x' ≤ λ x` where `y' = λ y`. -/
theorem x_le_lam (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p : ℝ} (hp : 1 < p)
    {x y x' lam : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hlam : 1 ≤ lam)
    (e1 : x ^ p = g1 π b x y) (e1' : x' ^ p = g1 π b x' (lam * y)) : x' ≤ lam * x := by
  by_contra hlt
  push Not at hlt
  set ν := x' / x with hνdef
  have hνl : lam < ν := by rw [hνdef, lt_div_iff₀ hx]; linarith
  have hν : 1 < ν := lt_of_le_of_lt hlam hνl
  have hxν : x' = ν * x := by rw [hνdef]; field_simp
  have hb1 := g1_scale hπ hb hν.le hx.le hy.le hx'.le (by positivity) hxν.le
    (mul_le_mul_of_nonneg_right hνl.le hy.le)
  have hxp : x' ^ p = ν ^ p * x ^ p := by rw [hxν, Real.mul_rpow (by linarith) hx.le]
  have hpos : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have := nu_lt hν hp
  rw [← e1, ← e1', hxp] at hb1
  nlinarith

/-- The private part of the second equation is positive whenever the first holds. -/
theorem t1_pos (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (e1 : x ^ p = g1 π b x y) : 0 < t1 π b x y := by
  have hg : 0 < g1 π b x y := e1 ▸ Real.rpow_pos_of_pos hx p
  have hg' : ∑ _k : H, (0 : ℝ) <
      ∑ k, π k * ((b k * x + b k ^ 2 * y) / (1 + (b k * x + b k ^ 2 * y))) := by
    simpa [g1] using hg
  obtain ⟨h, -, hh⟩ := Finset.exists_lt_of_sum_lt hg'
  have hπh : 0 < π h := by
    by_contra hn
    have : π h = 0 := le_antisymm (not_lt.1 hn) (hπ h)
    rw [this, zero_mul] at hh
    exact lt_irrefl _ hh
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k =>
    π k * (b k ^ 2 * y / (1 + (b k * x + b k ^ 2 * y)))) (fun k _ => ?_) (Finset.mem_univ h))
  · have hbh := hb h
    exact mul_pos hπh (div_pos (by positivity) (by positivity))
  · have hbk := hb k
    exact mul_nonneg (hπ k) (div_nonneg (by positivity) (by positivity))

/-- (2) Growth bound for the second equation. -/
theorem g2_bound (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p e : ℝ} (hp : 1 < p) (he : 0 ≤ e)
    {x y x' lam : ℝ} (hx : 0 < x) (hy : 0 < y) (hlam : 1 ≤ lam) (hxx : x ≤ x')
    (hxl : x' ≤ lam * x) :
    g2 π b p e x' (lam * y) ≤ lam * t1 π b x y + lam ^ p * (e * x ^ p * t2 b x y) := by
  have hx' : 0 < x' := lt_of_lt_of_le hx hxx
  have hl0 : 0 < lam := by linarith
  unfold g2
  refine add_le_add ?_ ?_
  · unfold t1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have hbh := hb h
    have hD : 0 < 1 + (b h * x + b h ^ 2 * y) := by positivity
    have hDD : 1 + (b h * x + b h ^ 2 * y) ≤ 1 + (b h * x' + b h ^ 2 * (lam * y)) := by
      have := mul_le_mul_of_nonneg_left hxx hbh.le
      have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy.le hlam)
        (sq_nonneg (b h))
      linarith
    have hn : 0 ≤ b h ^ 2 * (lam * y) := by positivity
    calc π h * (b h ^ 2 * (lam * y) / (1 + (b h * x' + b h ^ 2 * (lam * y))))
        ≤ π h * (b h ^ 2 * (lam * y) / (1 + (b h * x + b h ^ 2 * y))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn hD hDD) (hπ h)
      _ = lam * (π h * (b h ^ 2 * y / (1 + (b h * x + b h ^ 2 * y)))) := by ring
  · -- `K = λ^(p-1) x^(p-1)`
    set K := lam ^ (p - 1) * x ^ (p - 1) with hK
    have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hl0.le _) (Real.rpow_nonneg hx.le _)
    have hsplit : ∀ z : ℝ, 0 < z → z ^ p = z ^ (p - 1) * z := fun z hz => by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add_one hz.ne']
    have hx'p : x' ^ p ≤ K * x' := by
      rw [hsplit x' hx', hK, ← Real.mul_rpow hl0.le hx.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx'.le hxl (by linarith)) hx'.le
    have hlx : lam ^ p * x ^ p = K * (lam * x) := by
      rw [hsplit lam hl0, hsplit x hx, hK]; ring
    have ht2' : 0 ≤ t2 b x' (lam * y) := Finset.sum_nonneg fun h _ => by
      have := hb h
      exact div_nonneg (by positivity) (by positivity)
    have hterm : x' * t2 b x' (lam * y) ≤ lam * x * t2 b x y := by
      unfold t2
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      have hbh := hb h
      have hc : 0 < b h ^ 2 * y := by positivity
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hxl
        (by positivity : 0 ≤ lam * (b h ^ 2 * y) ^ 2)
      nlinarith [this]
    calc e * x' ^ p * t2 b x' (lam * y)
        ≤ e * (K * x') * t2 b x' (lam * y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'p he) ht2'
      _ = e * K * (x' * t2 b x' (lam * y)) := by ring
      _ ≤ e * K * (lam * x * t2 b x y) :=
          mul_le_mul_of_nonneg_left hterm (mul_nonneg he hK0)
      _ = lam ^ p * (e * x ^ p * t2 b x y) := by linear_combination (-(e * t2 b x y)) * hlx

theorem t2_nonneg (hb : ∀ h, 0 < b h) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ t2 b x y := Finset.sum_nonneg fun h _ => by
  have := hb h
  exact div_nonneg (by positivity) (by positivity)

/-- One-sided core: `y ≤ y'` forces equality. -/
theorem core (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p e : ℝ} (hp : 1 < p) (he : 0 ≤ e)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') (hyy : y ≤ y')
    (e1 : x ^ p = g1 π b x y) (e2 : y ^ p = g2 π b p e x y)
    (e1' : x' ^ p = g1 π b x' y') (e2' : y' ^ p = g2 π b p e x' y') : x = x' ∧ y = y' := by
  set lam := y' / y with hldef
  have hy'l : y' = lam * y := by rw [hldef]; field_simp
  have hlam : 1 ≤ lam := by rw [hldef, le_div_iff₀ hy]; linarith
  have hxx := x_le hπ hb hp hx hy hx' hy' hyy e1 e1'
  rw [hy'l] at e1' e2'
  have hxl := x_le_lam hπ hb hp hx hy hx' hlam e1 e1'
  have hl1 : lam = 1 := by
    by_contra hne
    have hl : 1 < lam := lt_of_le_of_ne hlam (Ne.symm hne)
    have hB := g2_bound hπ hb hp he hx hy hlam hxx hxl
    have ht1 := t1_pos hπ hb hx hy e1
    have hlt := nu_lt hl hp
    have ht2 := mul_nonneg (mul_nonneg he (Real.rpow_nonneg hx.le p)) (t2_nonneg hb hx hy)
    have hyp : (lam * y) ^ p = lam ^ p * y ^ p := Real.mul_rpow (by linarith) hy.le
    rw [← e2', hyp, e2] at hB
    unfold g2 at hB
    nlinarith
  rw [hl1, one_mul] at hy'l hxl
  exact ⟨le_antisymm hxx hxl, hy'l.symm⟩

/-- **Stage 582. Gap B at `N = 2`: one equilibrium for every issuance level.** -/
theorem unique_two (π b : H → ℝ) (hπ : ∀ h, 0 ≤ π h) (hb : ∀ h, 0 < b h) {p e : ℝ}
    (hp : 1 < p) (he : 0 ≤ e) (ρ ρ' : ℕ → ℝ) (hf : CohortBox.IsFix 2 π b p e ρ)
    (hf' : CohortBox.IsFix 2 π b p e ρ') : ∀ k ≤ 2, ρ k = ρ' k := by
  obtain ⟨e1, e2⟩ := fix_eqs hf
  obtain ⟨e1', e2'⟩ := fix_eqs hf'
  have hp1 := hf.2.1 1 (by norm_num)
  have hp2 := hf.2.1 2 le_rfl
  have hq1 := hf'.2.1 1 (by norm_num)
  have hq2 := hf'.2.1 2 le_rfl
  have h12 : ρ 1 = ρ' 1 ∧ ρ 2 = ρ' 2 := by
    rcases le_total (ρ 2) (ρ' 2) with h | h
    · exact core hπ hb hp he hp1 hp2 hq1 hq2 h e1 e2 e1' e2'
    · obtain ⟨a, c⟩ := core hπ hb hp he hq1 hq2 hp1 hp2 h e1' e2' e1 e2
      exact ⟨a.symm, c.symm⟩
  intro k hk
  interval_cases k
  · rw [hf.1, hf'.1]
  · exact h12.1
  · exact h12.2

end TwoPeriodIssuance

end

#print axioms TwoPeriodIssuance.unique_two
