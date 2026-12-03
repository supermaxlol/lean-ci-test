import InvestmentGrowth

/-! Stage 515 (draft): growth with start-up costs and capacity limits, beliefs and saving rates differing.

Setting of stage 498 (scale follows total savings, assumed). Stage 505 needed no start-up cost and slack capacity.

(i) `surplus_le`, `surplus_lower`, `surplus_slack`: founders' surplus is at most total savings `A` and at least
    `(A − Σ c_j X_j)/2`, with equality when no capacity binds.
(ii) `half_fails`: with slack capacity and a financed project with a start-up cost, surplus is below `A/2`. So the
     stage-505 value does not extend.
(iii) `some_financed`: if `ℓ_j ≤ K_j`, `ℓ_j > 0` and `(c_j + ℓ_j/θ_j) ℓ_j ≤ 1/n`, some project has `X_j ≥ A ℓ_j`.
(iv) `costly_bounds`: total savings grow by a factor between `β₀ lo` and `β₁ (Σ_j R_sj K_j + 1)`, where `lo ≤ R_sj ℓ_j` for all `j`.
(v) `costly_grows`, `costly_shrinks`: sufficient conditions for growth and decline.

Limits: bounds only, and wide ones; the lower factor ignores the surplus. With common beliefs and saving
rates the exact factor is in stage 511, which allows start-up costs and binding capacity. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace CostlyGrowth
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section surplus
variable {E : Economy Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

theorem cap_nonneg (e : Eqm E S q u) (j : J) : 0 ≤ ∑ h, u h j :=
  Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j

/-- (i) Surplus is at most the savings spent. -/
theorem surplus_le (e : Eqm E S q u) : surplus E q u ≤ ∑ h, S h := by
  rw [← spending E e]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 0 ≤ realCost E u j := add_nonneg (mul_nonneg (E.hc j) (cap_nonneg e j))
    (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  linarith

/-- Capacity is at most the unconstrained supply. -/
theorem cap_le (e : Eqm E S q u) (j : J) :
    (∑ h, u h j) ^ 2 ≤ E.θ j * ((q j - E.c j) * ∑ h, u h j) := by
  have h0 := cap_nonneg e j
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp
  · have h1 : ∑ h, u h j ≤ E.θ j * max (q j - E.c j) 0 := by
      rw [e.clears j]; exact min_le_left _ _
    have h2 : 0 < max (q j - E.c j) 0 := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos (E.hθ j).le (not_lt.1 hc)
      linarith
    have h3 : max (q j - E.c j) 0 = q j - E.c j := by
      rcases le_total (q j - E.c j) 0 with h4 | h4
      · rw [max_eq_right h4] at h2; exact absurd h2 (lt_irrefl 0)
      · exact max_eq_left h4
    rw [h3] at h1
    have := mul_le_mul_of_nonneg_right h1 h0
    nlinarith

/-- (i) Surplus is at least half of savings less start-up costs. -/
theorem surplus_lower (e : Eqm E S q u) :
    (∑ h, S h - ∑ j, E.c j * ∑ h, u h j) / 2 ≤ surplus E q u := by
  rw [← spending E e, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (∑ h, u h j) ^ 2 / (2 * E.θ j) ≤ (q j - E.c j) * (∑ h, u h j) / 2 := by
    rw [div_le_div_iff₀ (by have := E.hθ j; linarith) two_pos]
    have := cap_le e j
    linarith
  unfold realCost
  linarith

/-- (i) Equality when no capacity binds. -/
theorem surplus_slack (e : Eqm E S q u) (hsl : ∀ j, ∑ h, u h j < E.K j) :
    surplus E q u = (∑ h, S h - ∑ j, E.c j * ∑ h, u h j) / 2 := by
  rw [← spending E e, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hθ := (E.hθ j).ne'
  have hX : ∑ h, u h j = E.θ j * max (q j - E.c j) 0 := by
    have h1 := e.clears j
    have h2 := hsl j
    unfold supplyC at h1
    rcases min_choice (E.θ j * max (q j - E.c j) 0) (E.K j) with hm | hm
    · rw [h1, hm]
    · rw [h1, hm] at h2; exact absurd h2 (lt_irrefl _)
  have hsq : (∑ h, u h j) ^ 2 = E.θ j * ((q j - E.c j) * ∑ h, u h j) := by
    rcases le_total (q j - E.c j) 0 with h4 | h4
    · rw [max_eq_right h4, mul_zero] at hX; rw [hX]; simp
    · rw [max_eq_left h4] at hX
      rw [sq]
      nth_rewrite 1 [hX]
      ring
  unfold realCost
  rw [hsq]
  field_simp
  ring

/-- (ii) A start-up cost takes surplus below one half. -/
theorem half_fails (e : Eqm E S q u) (hsl : ∀ j, ∑ h, u h j < E.K j) {i : J} (hc : 0 < E.c i)
    (hi : 0 < ∑ h, u h i) : surplus E q u < (∑ h, S h) / 2 := by
  rw [surplus_slack e hsl]
  have h1 : 0 < ∑ j, E.c j * ∑ h, u h j :=
    Finset.sum_pos' (fun j _ => mul_nonneg (E.hc j) (cap_nonneg e j))
      ⟨i, Finset.mem_univ i, mul_pos hc hi⟩
  linarith

end surplus

/-- (iii) Some project is financed on at least the scale `ℓ`. -/
theorem some_financed {E : Economy Sx J Hh} {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm (scale E (∑ h, S h) hA) S q u) {ℓ : J → ℝ}
    (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) :
    ∃ j, (∑ h, S h) * ℓ j ≤ ∑ h, u h j := by
  set A := ∑ h, S h with hAdef
  by_contra hc
  push Not at hc
  have hsp : ∑ j, q j * (∑ h, u h j) = A := spending _ e
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hsp
    linarith
  have hn : (0 : ℝ) < Fintype.card J := by
    rw [← Finset.card_univ]; exact_mod_cast Finset.card_pos.2 hne
  have hterm : ∀ j, q j * (∑ h, u h j) < A / Fintype.card J := fun j => by
    set X := ∑ h, u h j with hX
    have hX0 : 0 ≤ X := cap_nonneg e j
    have hθ := E.hθ j
    rcases eq_or_lt_of_le hX0 with h0 | h0
    · rw [← h0, mul_zero]; exact div_pos hA hn
    · have hcl : X = min (A * E.θ j * max (q j - E.c j) 0) (A * E.K j) := e.clears j
      have hlt : X < A * E.K j :=
        lt_of_lt_of_le (hc j) (mul_le_mul_of_nonneg_left (hℓK j) hA.le)
      have hX1 : X = A * E.θ j * max (q j - E.c j) 0 := by
        rcases min_choice (A * E.θ j * max (q j - E.c j) 0) (A * E.K j) with hm | hm
        · exact hcl.trans hm
        · exact absurd (hcl.trans hm) hlt.ne
      have hX2 : X = A * E.θ j * (q j - E.c j) := by
        rcases le_total (q j - E.c j) 0 with h4 | h4
        · rw [max_eq_right h4, mul_zero] at hX1; linarith
        · rwa [max_eq_left h4] at hX1
      have hAne := hA.ne'
      have hθne := hθ.ne'
      have hq : q j = E.c j + X / A / E.θ j := by
        rw [hX2]; field_simp; ring
      set x := X / A with hx
      have hXx : X = A * x := by rw [hx]; field_simp
      have hx0 : 0 < x := div_pos h0 hA
      have hxl : x < ℓ j := by
        rw [hx, div_lt_iff₀ hA]; linarith [hc j]
      have h5 : (E.c j + x / E.θ j) * x < (E.c j + ℓ j / E.θ j) * ℓ j := by
        have hd : x / E.θ j < ℓ j / E.θ j := div_lt_div_of_pos_right hxl hθ
        have hc0 := E.hc j
        have hp : 0 < x / E.θ j := div_pos hx0 hθ
        exact mul_lt_mul'' (by linarith) hxl (by linarith) hx0.le
      have h6 : (E.c j + x / E.θ j) * x * Fintype.card J < 1 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right h5 hn) (hℓ j)
      rw [lt_div_iff₀ hn, hXx, hq]
      calc (E.c j + x / E.θ j) * (A * x) * Fintype.card J
          = A * ((E.c j + x / E.θ j) * x * Fintype.card J) := by ring
        _ < A * 1 := mul_lt_mul_of_pos_left h6 hA
        _ = A := mul_one A
  have h7 := Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm j
  rw [hsp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'] at h7
  exact lt_irrefl _ h7

/-- (iv) Two-sided bounds on the growth of the total. -/
theorem costly_bounds [Nonempty Hh] {E : Economy Sx J Hh} {β0 β1 : ℝ} (hβ00 : 0 ≤ β0)
    (hβ0 : ∀ h, β0 ≤ E.β h) (hβ1 : ∀ h, E.β h ≤ β1) {ℓ : J → ℝ}
    (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) {S S' : Hh → ℝ} {s : Sx} (h : GStep E S s S') :
    β0 * lo s * (∑ h, S h) ≤ ∑ h, S' h ∧
      ∑ h, S' h ≤ β1 * (∑ j, E.R s j * E.K j + 1) * (∑ h, S h) := by
  obtain ⟨hA, q, u, e, hn⟩ := h
  have hβ10 : 0 ≤ β1 := by
    obtain ⟨k⟩ := (inferInstance : Nonempty Hh)
    exact le_trans (E.hβ k).le (hβ1 k)
  set E' := scale E (∑ h, S h) hA with hE'
  set Y : Hh → ℝ := fun h => (1 - E.τ) * income E' q u s h
    + E.τ * ((∑ k, income E' q u s k) / Fintype.card Hh) with hY
  have hS' : ∀ h, S' h = E.β h * Y h := hn
  have hY0 : ∀ h, 0 ≤ Y h := fun h =>
    add_nonneg (mul_nonneg (sub_nonneg.2 E.hτ1) (income_pos E' e s h).le)
      (mul_nonneg E.hτ0 (div_nonneg (Finset.sum_nonneg fun k _ => (income_pos E' e s k).le)
        (Nat.cast_nonneg _)))
  have hsum : ∑ h, Y h = ∑ j, E.R s j * (∑ h, u h j) + surplus E' q u :=
    (pool_conserves E' q u s).trans (income_sum E' q u s)
  have hup : ∑ j, E.R s j * (∑ h, u h j) ≤ (∑ h, S h) * ∑ j, E.R s j * E.K j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ∑ h, u h j ≤ (∑ h, S h) * E.K j := by
      rw [e.clears j]; exact min_le_right _ _
    calc E.R s j * (∑ h, u h j) ≤ E.R s j * ((∑ h, S h) * E.K j) :=
          mul_le_mul_of_nonneg_left h1 (E.hR s j)
      _ = _ := by ring
  have hdn : (∑ h, S h) * lo s ≤ ∑ j, E.R s j * (∑ h, u h j) := by
    obtain ⟨j, hj⟩ := some_financed hA e hℓK hℓ
    have h1 := Finset.single_le_sum (f := fun j => E.R s j * ∑ h, u h j)
      (fun k _ => mul_nonneg (E.hR s k) (cap_nonneg e k)) (Finset.mem_univ j)
    have h2 := mul_le_mul_of_nonneg_left hj (E.hR s j)
    have h3 := mul_le_mul_of_nonneg_left (hlo s j) hA.le
    have h4 : (∑ h, S h) * (E.R s j * ℓ j) = E.R s j * ((∑ h, S h) * ℓ j) := by ring
    linarith
  have hs0 := surplus_nonneg E' e
  have hs1 := surplus_le e
  simp only [hS']
  constructor
  · have a1 : β0 * ∑ h, Y h ≤ ∑ h, E.β h * Y h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hβ0 h) (hY0 h)
    have a2 : β0 * ((∑ h, S h) * lo s) ≤ β0 * ∑ h, Y h :=
      mul_le_mul_of_nonneg_left (by rw [hsum]; linarith) hβ00
    calc β0 * lo s * (∑ h, S h) = β0 * ((∑ h, S h) * lo s) := by ring
      _ ≤ _ := le_trans a2 a1
  · have a1 : ∑ h, E.β h * Y h ≤ β1 * ∑ h, Y h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hβ1 h) (hY0 h)
    have a2 : β1 * ∑ h, Y h
        ≤ β1 * ((∑ h, S h) * (∑ j, E.R s j * E.K j) + ∑ h, S h) :=
      mul_le_mul_of_nonneg_left (by rw [hsum]; linarith) hβ10
    calc ∑ h, E.β h * Y h ≤ _ := le_trans a1 a2
      _ = _ := by ring

/-- (v) Sufficient condition for growth. -/
theorem costly_grows [Nonempty Hh] {E : Economy Sx J Hh} {β0 : ℝ} (hβ00 : 0 ≤ β0)
    (hβ0 : ∀ h, β0 ≤ E.β h) {ℓ : J → ℝ} (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) {S : ℕ → Hh → ℝ} {ω : ℕ → Sx}
    (hstep : ∀ t, GStep E (S t) (ω t) (S (t + 1))) {g : ℝ} (hg : 1 < g)
    (hge : ∀ t, g ≤ β0 * lo (ω t)) : Tendsto (fun t => ∑ h, S t h) atTop atTop := by
  have hA : ∀ t, 0 < ∑ h, S t h := fun t => (hstep t).1
  have hind : ∀ t, g ^ t * ∑ h, S 0 h ≤ ∑ h, S t h := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
        have h1 := (costly_bounds hβ00 hβ0 (fun h => E.hβb h) hℓK hℓ hlo (hstep n)).1
        have h2 := mul_le_mul_of_nonneg_right (hge n) (hA n).le
        have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ g)
        calc g ^ (n + 1) * ∑ h, S 0 h = g * (g ^ n * ∑ h, S 0 h) := by ring
          _ ≤ _ := le_trans h3 (le_trans h2 h1)
  exact tendsto_atTop_mono hind ((tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const (hA 0))

/-- (v) Sufficient condition for decline. -/
theorem costly_shrinks [Nonempty Hh] {E : Economy Sx J Hh} {β1 : ℝ} (hβ1 : ∀ h, E.β h ≤ β1)
    {S : ℕ → Hh → ℝ} {ω : ℕ → Sx} (hstep : ∀ t, GStep E (S t) (ω t) (S (t + 1))) {g : ℝ}
    (hg0 : 0 ≤ g) (hg : g < 1) (hle : ∀ t, β1 * (∑ j, E.R (ω t) j * E.K j + 1) ≤ g) :
    Tendsto (fun t => ∑ h, S t h) atTop (𝓝 0) := by
  have hA : ∀ t, 0 < ∑ h, S t h := fun t => (hstep t).1
  have hind : ∀ t, ∑ h, S t h ≤ g ^ t * ∑ h, S 0 h := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
        have h1 := (costly_bounds (ℓ := fun _ => 0) (lo := fun _ => 0) le_rfl
          (fun h => (E.hβ h).le) hβ1 (fun j => (E.hK j).le) (fun j => by simp)
          (fun s j => by simp) (hstep n)).2
        have h2 := mul_le_mul_of_nonneg_right (hle n) (hA n).le
        have h3 := mul_le_mul_of_nonneg_left ih hg0
        calc ∑ h, S (n + 1) h ≤ g * (g ^ n * ∑ h, S 0 h) := le_trans h1 (le_trans h2 h3)
          _ = _ := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg).mul_const (∑ h, S 0 h)
  rw [zero_mul] at hlim
  exact squeeze_zero (fun t => (hA t).le) hind hlim

end CostlyGrowth

end

#print axioms CostlyGrowth.surplus_le
#print axioms CostlyGrowth.surplus_lower
#print axioms CostlyGrowth.surplus_slack
#print axioms CostlyGrowth.half_fails
#print axioms CostlyGrowth.some_financed
#print axioms CostlyGrowth.costly_bounds
#print axioms CostlyGrowth.costly_grows
#print axioms CostlyGrowth.costly_shrinks
