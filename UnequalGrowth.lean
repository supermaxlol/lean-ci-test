import ExactGrowth

/-! Stage 522 (draft): growth with different saving rates.

Scale follows total savings and beliefs are common, as in stage 511; saving rates `β_h` may differ. Write `w_s` for
output and `σ₀` for surplus per unit of total savings.

(i) `step_formula`: next savings are `β_h ((1−τ)(S_h w_s + ς_h A σ₀) + τ A (w_s + σ₀)/N)`.
(ii) `total_bounds`, `path_bounds`: the total grows by a factor between `β_min (w_s + σ₀)` and `β_max (w_s + σ₀)`.
(iii) `full_pool_exact`: with full pooling the factor is exactly `mean(β) (w_s + σ₀)`.
(iv) `perron`: if output per unit is the same in all states and everyone has some surplus or pooled income, there are
     shares that reproduce themselves, with a growth factor `λ`.
(v) `sandwich`, `exact_rate`: then from any starting distribution the long-run growth rate is exactly `log λ`.
(vi) `lambda_bounds`: `λ` lies between `β_min (w + σ₀)` and `β_max (w + σ₀)`.

Limits: with output varying across states and incomplete pooling only the bounds in (ii) are proved; the exact rate is
then a growth rate of a product of random matrices. Different beliefs are covered only by the wider bounds of stages
505 and 515. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology Set

namespace UnequalGrowth
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth ExactGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) The next state. -/
theorem step_formula [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S S' : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx}
    (h : GStep E S s S') (k : Hh) :
    S' k = E.β k * ((1 - E.τ) * (S k * W E.R X0 s
        + E.ς k * ((∑ i, S i) * unitSurplus E q0 X0))
      + E.τ * ((∑ i, S i) * (W E.R X0 s + unitSurplus E q0 X0) / Fintype.card Hh)) := by
  obtain ⟨hA, hst⟩ := h
  set E' := scale E (∑ h, S h) hA with hE'
  have e := prop_eqm hcom e0 hS hA
  have hst' : Step E' S s (next E' q0 (fun h j => S h * X0 j) s) :=
    ⟨q0, _, e, fun _ => rfl⟩
  have hEq := step_unique E' hS hst hst'
  have hinc : ∀ i, income E' q0 (fun h j => S h * X0 j) s i
      = S i * W E.R X0 s + E.ς i * ((∑ i, S i) * unitSurplus E q0 X0) := fun i => by
    unfold income
    rw [surplus_prop, W_scale]
    rfl
  have hsum : ∑ i, income E' q0 (fun h j => S h * X0 j) s i
      = (∑ i, S i) * (W E.R X0 s + unitSurplus E q0 X0) := by
    simp only [hinc, Finset.sum_add_distrib, ← Finset.sum_mul, E.hς1, one_mul]
    ring
  rw [hEq]
  unfold EndogenousCycle.next
  rw [hsum, hinc k]
  rfl

/-- Total income before saving. -/
theorem total_income [Nonempty Hh] (E : Economy Sx J Hh) (S : Hh → ℝ) (w σ : ℝ) :
    ∑ k, ((1 - E.τ) * (S k * w + E.ς k * ((∑ i, S i) * σ))
      + E.τ * ((∑ i, S i) * (w + σ) / Fintype.card Hh)) = (∑ i, S i) * (w + σ) := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, E.hς1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem unitSurplus_nonneg {E : Economy Sx J Hh} {π : Sx → ℝ} {q0 X0 : J → ℝ}
    (e0 : UnitEq E π q0 X0) : 0 ≤ unitSurplus E q0 X0 := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h := supplyC_optimal (c := E.c j) (q := q0 j) (E.hθ j) (E.hK j) le_rfl (E.hK j).le
  rw [← unit_clears e0 j] at h
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  exact h

/-- Income before saving is nonnegative. -/
theorem income_nonneg {E : Economy Sx J Hh} {S : Hh → ℝ} (hS : ∀ h, 0 ≤ S h) {w σ : ℝ}
    (hw : 0 ≤ w) (hσ : 0 ≤ σ) (k : Hh) :
    0 ≤ (1 - E.τ) * (S k * w + E.ς k * ((∑ i, S i) * σ))
      + E.τ * ((∑ i, S i) * (w + σ) / Fintype.card Hh) := by
  have hA : 0 ≤ ∑ i, S i := Finset.sum_nonneg fun i _ => hS i
  exact add_nonneg (mul_nonneg (sub_nonneg.2 E.hτ1) (add_nonneg (mul_nonneg (hS k) hw)
    (mul_nonneg (E.hς k) (mul_nonneg hA hσ))))
    (mul_nonneg E.hτ0 (div_nonneg (mul_nonneg hA (add_nonneg hw hσ)) (Nat.cast_nonneg _)))

/-- (ii) Bounds on the growth of the total. -/
theorem total_bounds [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {β0 β1 : ℝ} (hβ0 : ∀ h, β0 ≤ E.β h) (hβ1 : ∀ h, E.β h ≤ β1) {q0 X0 : J → ℝ}
    (e0 : UnitEq E π q0 X0) {S S' : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx} (h : GStep E S s S') :
    rate E β0 q0 X0 s * ∑ h, S h ≤ ∑ h, S' h ∧ ∑ h, S' h ≤ rate E β1 q0 X0 s * ∑ h, S h := by
  have hσ := unitSurplus_nonneg e0
  have hw : 0 ≤ W E.R X0 s := ((e0.kelly ()).wpos s).le
  have hY := income_nonneg (E := E) (fun h => (hS h).le) hw hσ
  have hT := total_income E S (W E.R X0 s) (unitSurplus E q0 X0)
  have hf := step_formula hcom e0 hS h
  unfold rate
  constructor
  · calc β0 * (W E.R X0 s + unitSurplus E q0 X0) * ∑ h, S h
        = β0 * ((∑ i, S i) * (W E.R X0 s + unitSurplus E q0 X0)) := by ring
      _ ≤ ∑ h, S' h := by
        rw [← hT, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => by
          rw [hf k]; exact mul_le_mul_of_nonneg_right (hβ0 k) (hY k)
  · calc ∑ h, S' h ≤ β1 * ((∑ i, S i) * (W E.R X0 s + unitSurplus E q0 X0)) := by
          rw [← hT, Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ => by
            rw [hf k]; exact mul_le_mul_of_nonneg_right (hβ1 k) (hY k)
      _ = _ := by ring

/-- (ii) Bounds along a path. -/
theorem path_bounds [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {β0 β1 : ℝ} (hβ00 : 0 < β0) (hβ0 : ∀ h, β0 ≤ E.β h) (hβ1 : ∀ h, E.β h ≤ β1)
    {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S : ℕ → Hh → ℝ} {ω : ℕ → Sx}
    (hS : ∀ t h, 0 < S t h) (hst : ∀ t, GStep E (S t) (ω t) (S (t + 1))) (T : ℕ) :
    (∑ h, S 0 h) * ∏ t ∈ Finset.range T, rate E β0 q0 X0 (ω t) ≤ ∑ h, S T h ∧
      ∑ h, S T h ≤ (∑ h, S 0 h) * ∏ t ∈ Finset.range T, rate E β1 q0 X0 (ω t) := by
  have hβ11 : 0 < β1 := by
    obtain ⟨k⟩ := (inferInstance : Nonempty Hh)
    exact lt_of_lt_of_le hβ00 (le_trans (hβ0 k) (hβ1 k))
  induction T with
  | zero => simp
  | succ n ih =>
      obtain ⟨b1, b2⟩ := total_bounds hcom hβ0 hβ1 e0 (hS n) (hst n)
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      constructor
      · have := mul_le_mul_of_nonneg_left ih.1 (rate_pos hβ00 e0 (ω n)).le
        linarith
      · have := mul_le_mul_of_nonneg_left ih.2 (rate_pos hβ11 e0 (ω n)).le
        linarith

/-- (iii) With full pooling the factor is exact. -/
theorem full_pool_exact [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    (hτ : E.τ = 1) {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S S' : Hh → ℝ}
    (hS : ∀ h, 0 < S h) {s : Sx} (h : GStep E S s S') :
    ∑ h, S' h = rate E ((∑ k, E.β k) / Fintype.card Hh) q0 X0 s * ∑ h, S h := by
  have hf : ∀ k, S' k = E.β k * ((∑ i, S i) * (W E.R X0 s + unitSurplus E q0 X0)
      / Fintype.card Hh) := fun k => by
    rw [step_formula hcom e0 hS h k, hτ, sub_self, zero_mul, zero_add, one_mul]
  simp only [hf, ← Finset.sum_mul]
  unfold rate
  ring

/-! ### The exact factor when output is the same in all states -/

/-- (iv) Shares that reproduce themselves. -/
theorem perron [Nonempty Hh] {a b : Hh → ℝ} (hb : ∀ h, 0 < b h) :
    ∃ (lam : ℝ) (v : Hh → ℝ), (∀ h, a h < lam) ∧ (∀ h, 0 < v h) ∧ ∑ h, v h = 1 ∧
      ∀ h, lam * v h = a h * v h + b h := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hk' : ∀ h, a h ≤ a k := fun h => hk h (Finset.mem_univ h)
  set lo := a k + b k with hlo
  set hi := a k + ∑ h, b h with hhi
  have hbs : b k ≤ ∑ h, b h :=
    Finset.single_le_sum (f := b) (fun h _ => (hb h).le) (Finset.mem_univ k)
  have hlh : lo ≤ hi := by rw [hlo, hhi]; linarith
  have hden : ∀ x ∈ Icc lo hi, ∀ h, 0 < x - a h := fun x hx h => by
    have := hk' h
    have := hb k
    have := hx.1
    rw [hlo] at this
    linarith
  have hcont : ContinuousOn (fun x => ∑ h, b h / (x - a h)) (Icc lo hi) :=
    continuousOn_finsetSum _ fun h _ => continuousOn_const.div
      (continuousOn_id.sub continuousOn_const) fun x hx => (hden x hx h).ne'
  have f1 : 1 ≤ ∑ h, b h / (lo - a h) := by
    have h1 := Finset.single_le_sum (f := fun h => b h / (lo - a h))
      (fun h _ => (div_pos (hb h) (hden lo ⟨le_rfl, hlh⟩ h)).le) (Finset.mem_univ k)
    have h2 : b k / (lo - a k) = 1 := by
      have : lo - a k = b k := by rw [hlo]; ring
      rw [this, div_self (hb k).ne']
    linarith
  have f2 : ∑ h, b h / (hi - a h) ≤ 1 := by
    have hB : 0 < ∑ h, b h := lt_of_lt_of_le (hb k) hbs
    have h1 : ∑ h, b h / (hi - a h) ≤ ∑ h, b h / (∑ i, b i) :=
      Finset.sum_le_sum fun h _ => div_le_div_of_nonneg_left (hb h).le hB (by
        rw [hhi]; linarith [hk' h])
    rw [← Finset.sum_div, div_self hB.ne'] at h1
    exact h1
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hlh hcont
    (show (1 : ℝ) ∈ Icc (∑ h, b h / (hi - a h)) (∑ h, b h / (lo - a h)) from ⟨f2, f1⟩)
  refine ⟨x, fun h => b h / (x - a h), fun h => sub_pos.1 (hden x hx h),
    fun h => div_pos (hb h) (hden x hx h), hfx, fun h => ?_⟩
  have h1 : b h / (x - a h) * (x - a h) = b h := div_mul_cancel₀ _ (hden x hx h).ne'
  linarith

/-- The sequence stays between two multiples of the reproducing one. -/
theorem sandwich [Nonempty Hh] {a b v : Hh → ℝ} {lam : ℝ} (ha : ∀ h, 0 ≤ a h)
    (hb : ∀ h, 0 ≤ b h) (hv : ∀ h, 0 < v h) (hv1 : ∑ h, v h = 1)
    (hfix : ∀ h, lam * v h = a h * v h + b h) {S : ℕ → Hh → ℝ} (hS0 : ∀ h, 0 < S 0 h)
    (hst : ∀ t h, S (t + 1) h = a h * S t h + b h * ∑ i, S t i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t, c * lam ^ t ≤ ∑ h, S t h ∧ ∑ h, S t h ≤ C * lam ^ t := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun h => S 0 h / v h)
    Finset.univ_nonempty
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => S 0 h / v h)
    Finset.univ_nonempty
  set c := S 0 k / v k with hc
  set C := S 0 m / v m with hC
  have sumv : ∀ x : ℝ, ∑ h, x * v h = x := fun x => by rw [← Finset.mul_sum, hv1, mul_one]
  have hall : ∀ t h, c * lam ^ t * v h ≤ S t h ∧ S t h ≤ C * lam ^ t * v h := by
    intro t
    induction t with
    | zero =>
        intro h
        rw [pow_zero, mul_one, mul_one]
        exact ⟨(le_div_iff₀ (hv h)).1 (hk h (Finset.mem_univ h)),
          (div_le_iff₀ (hv h)).1 (hm h (Finset.mem_univ h))⟩
    | succ n ih =>
        intro h
        have e : ∀ x : ℝ, x * lam ^ (n + 1) * v h
            = a h * (x * lam ^ n * v h) + b h * (x * lam ^ n) := fun x => by
          have : x * lam ^ (n + 1) * v h = x * lam ^ n * (lam * v h) := by ring
          rw [this, hfix h]; ring
        have l1 : c * lam ^ n ≤ ∑ i, S n i := by
          rw [← sumv (c * lam ^ n)]; exact Finset.sum_le_sum fun i _ => (ih i).1
        have l2 : ∑ i, S n i ≤ C * lam ^ n := by
          rw [← sumv (C * lam ^ n)]; exact Finset.sum_le_sum fun i _ => (ih i).2
        rw [hst n h, e, e]
        exact ⟨add_le_add (mul_le_mul_of_nonneg_left (ih h).1 (ha h))
            (mul_le_mul_of_nonneg_left l1 (hb h)),
          add_le_add (mul_le_mul_of_nonneg_left (ih h).2 (ha h))
            (mul_le_mul_of_nonneg_left l2 (hb h))⟩
  refine ⟨c, C, div_pos (hS0 k) (hv k), div_pos (hS0 m) (hv m), fun t => ?_⟩
  rw [← sumv (c * lam ^ t), ← sumv (C * lam ^ t)]
  exact ⟨Finset.sum_le_sum fun h _ => (hall t h).1, Finset.sum_le_sum fun h _ => (hall t h).2⟩

/-- Growth between two geometric sequences has the rate `log λ`. -/
theorem rate_of_sandwich {A : ℕ → ℝ} {c C lam : ℝ} (hc : 0 < c) (hC : 0 < C) (hl : 0 < lam)
    (h : ∀ t, c * lam ^ t ≤ A t ∧ A t ≤ C * lam ^ t) :
    Tendsto (fun T : ℕ => Real.log (A T) / (T : ℝ)) atTop (𝓝 (Real.log lam)) := by
  have lim : ∀ x : ℝ, Tendsto (fun T : ℕ => x / (T : ℝ) + Real.log lam) atTop
      (𝓝 (Real.log lam)) := fun x => by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat x).add_const (Real.log lam)
  have hA : ∀ t, 0 < A t := fun t => lt_of_lt_of_le (mul_pos hc (pow_pos hl t)) (h t).1
  have hlog : ∀ x : ℝ, 0 < x → ∀ t : ℕ, 1 ≤ t →
      Real.log (x * lam ^ t) / (t : ℝ) = Real.log x / (t : ℝ) + Real.log lam := fun x hx t ht => by
    have ht0 : (t : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rw [Real.log_mul hx.ne' (pow_pos hl t).ne', Real.log_pow]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (Real.log c)) (lim (Real.log C)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hlog c hc t ht]
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc (pow_pos hl t)) (h t).1)
      (Nat.cast_nonneg t)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hlog C hC t ht]
    exact div_le_div_of_nonneg_right (Real.log_le_log (hA t) (h t).2) (Nat.cast_nonneg t)

/-- Retained part of the next period's savings. -/
def own (E : Economy Sx J Hh) (w : ℝ) (h : Hh) : ℝ := E.β h * ((1 - E.τ) * w)

/-- Part of next savings that depends on the total. -/
def common (E : Economy Sx J Hh) (w σ : ℝ) (h : Hh) : ℝ :=
  E.β h * ((1 - E.τ) * (E.ς h * σ) + E.τ * ((w + σ) / Fintype.card Hh))

/-- (v) The long-run growth rate with different saving rates. -/
theorem exact_rate [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {w : ℝ} (hw : ∀ s, W E.R X0 s = w) (hw0 : 0 < w)
    (hpos : ∀ h, 0 < common E w (unitSurplus E q0 X0) h) :
    ∃ (lam : ℝ) (v : Hh → ℝ), 0 < lam ∧ (∀ h, 0 < v h) ∧ ∑ h, v h = 1 ∧
      (∀ h, lam * v h = own E w h * v h + common E w (unitSurplus E q0 X0) h) ∧
      ∀ (S : ℕ → Hh → ℝ) (ω : ℕ → Sx), (∀ t h, 0 < S t h) →
        (∀ t, GStep E (S t) (ω t) (S (t + 1))) →
        Tendsto (fun T : ℕ => Real.log (∑ h, S T h) / (T : ℝ)) atTop (𝓝 (Real.log lam)) := by
  obtain ⟨lam, v, hl, hv, hv1, hfix⟩ := perron (a := own E w) hpos
  have ha : ∀ h, 0 ≤ own E w h := fun h =>
    mul_nonneg (E.hβ h).le (mul_nonneg (sub_nonneg.2 E.hτ1) hw0.le)
  have hlam : 0 < lam := by
    obtain ⟨k⟩ := (inferInstance : Nonempty Hh)
    exact lt_of_le_of_lt (ha k) (hl k)
  refine ⟨lam, v, hlam, hv, hv1, hfix, fun S ω hS hst => ?_⟩
  have hlin : ∀ t h, S (t + 1) h = own E w h * S t h
      + common E w (unitSurplus E q0 X0) h * ∑ i, S t i := fun t h => by
    rw [step_formula hcom e0 (hS t) (hst t) h, hw]
    unfold own common
    ring
  obtain ⟨c, C, hc, hC, hb⟩ := sandwich ha (fun h => (hpos h).le) hv hv1 hfix (hS 0) hlin
  exact rate_of_sandwich hc hC hlam hb

/-- (vi) The factor lies between those of the least and the most patient. -/
theorem lambda_bounds [Nonempty Hh] {E : Economy Sx J Hh} {w σ lam : ℝ} {v : Hh → ℝ}
    (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hv : ∀ h, 0 < v h) (hv1 : ∑ h, v h = 1)
    (hfix : ∀ h, lam * v h = own E w h * v h + common E w σ h) {β0 β1 : ℝ}
    (hβ0 : ∀ h, β0 ≤ E.β h) (hβ1 : ∀ h, E.β h ≤ β1) :
    β0 * (w + σ) ≤ lam ∧ lam ≤ β1 * (w + σ) := by
  have hY := income_nonneg (E := E) (fun h => (hv h).le) hw hσ
  have hT := total_income E v w σ
  rw [hv1] at hT hY
  simp only [one_mul] at hT hY
  have hl : lam = ∑ h, E.β h * ((1 - E.τ) * (v h * w + E.ς h * σ)
      + E.τ * ((w + σ) / Fintype.card Hh)) := by
    have h1 : lam = ∑ h, lam * v h := by rw [← Finset.mul_sum, hv1, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hfix h]
    unfold own common
    ring
  rw [hl]
  constructor
  · have a := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hβ0 k) (hY k)
    rw [← Finset.mul_sum, hT] at a
    exact a
  · have a := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hβ1 k) (hY k)
    rw [← Finset.mul_sum, hT] at a
    exact a

end UnequalGrowth

end

#print axioms UnequalGrowth.step_formula
#print axioms UnequalGrowth.total_bounds
#print axioms UnequalGrowth.path_bounds
#print axioms UnequalGrowth.full_pool_exact
#print axioms UnequalGrowth.perron
#print axioms UnequalGrowth.sandwich
#print axioms UnequalGrowth.exact_rate
#print axioms UnequalGrowth.lambda_bounds
