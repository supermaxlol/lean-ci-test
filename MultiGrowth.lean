import InvestmentGrowth

/-! Stage 505 (draft): growth with many projects.

Setting of stage 498 (scale follows total savings, assumed) with any number of projects, no start-up
cost and `√θ_j ≤ K_j`. Household beliefs, shares and saving rates may differ.

(i) `slack`: every project's capacity is `X_j = A θ_j q_j`, where `A` is total savings.
(ii) `price_sphere`: prices satisfy `Σ θ_j q_j² = 1`, so the founders' surplus is `A/2`.
(iii) `output_bounds`: output is between `A lo` and `A hi` with `lo = min_j R_sj √θ_j` (any lower bound)
      and `hi = √(Σ_j θ_j R_sj²)`.
(iv) `multi_bounds`: total savings grow by a factor between `β₀ (lo + 1/2)` and `β₁ (hi + 1/2)`, where
     `β₀ ≤ β_h ≤ β₁`, whatever the distribution of savings.
(v) `multi_grows`, `multi_shrinks`: totals tend to infinity if the lower factor is at least `g > 1` in
    every state that occurs, and to zero if the upper factor is at most `g < 1`.

Between the two bounds the factor depends on the distribution of savings and beliefs; no exact
long-run rate is claimed. Start-up costs and binding capacity are not covered. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace MultiGrowth
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Capacity is slack. -/
theorem slack (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0) (hbig : ∀ j, √(E.θ j) ≤ E.K j)
    {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (scale E (∑ h, S h) hA) S q u) (j : J) :
    ∑ h, u h j = (∑ h, S h) * (E.θ j * q j) := by
  set A := ∑ h, S h with hAdef
  have hq : 0 < q j := e.price_pos j
  have hθ := E.hθ j
  have hKpos := E.hK j
  set X := ∑ h, u h j with hX
  have hX0 : ∀ k, 0 ≤ q k * ∑ h, u h k := fun k =>
    mul_nonneg (e.price_pos k).le (Finset.sum_nonneg fun h _ => (e.kelly h).nonneg k)
  have hsp : q j * X ≤ A := by
    rw [hAdef, ← spending _ e]
    exact Finset.single_le_sum (f := fun k => q k * ∑ h, u h k) (fun k _ => hX0 k)
      (Finset.mem_univ j)
  have hcl : X = min (A * E.θ j * q j) (A * E.K j) := by
    have h1 := e.clears j
    have h2 : supplyC (A * E.θ j) (A * E.K j) (E.c j) (q j)
        = min (A * E.θ j * q j) (A * E.K j) := by
      unfold supplyC; rw [hc, sub_zero, max_eq_left hq.le]
    exact h1.trans h2
  rcases min_choice (A * E.θ j * q j) (A * E.K j) with hm | hm
  · rw [hcl, hm]; ring
  · have hx : X = A * E.K j := hcl.trans hm
    have hle : A * E.K j ≤ A * E.θ j * q j := by rw [← hm]; exact min_le_left _ _
    have h1 : E.K j ≤ E.θ j * q j := by
      have : A * E.K j ≤ A * (E.θ j * q j) := by linarith
      exact le_of_mul_le_mul_left this hA
    have h2 : q j * E.K j ≤ 1 := by
      have : A * (q j * E.K j) ≤ A * 1 := by rw [hx] at hsp; linarith
      exact le_of_mul_le_mul_left this hA
    have h3 : E.θ j ≤ E.K j * E.K j := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) (hbig j)
      rwa [Real.mul_self_sqrt hθ.le] at this
    have h4 : E.θ j * q j ≤ E.K j := by
      have a1 := mul_le_mul_of_nonneg_right h3 hq.le
      have a2 := mul_le_mul_of_nonneg_left h2 hKpos.le
      linarith
    rw [hx, le_antisymm h1 h4]

/-- (ii) Prices lie on an ellipsoid. -/
theorem price_sphere (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0) (hbig : ∀ j, √(E.θ j) ≤ E.K j)
    {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (scale E (∑ h, S h) hA) S q u) : ∑ j, E.θ j * q j ^ 2 = 1 := by
  have h1 := spending _ e
  simp only [slack E hc hbig hA e] at h1
  have h2 : (∑ h, S h) * ∑ j, E.θ j * q j ^ 2 = (∑ h, S h) * 1 := by
    rw [mul_one]
    nth_rewrite 2 [← h1]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact mul_left_cancel₀ hA.ne' h2

/-- (ii) The founders' surplus. -/
theorem surplus_half (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0) (hbig : ∀ j, √(E.θ j) ≤ E.K j)
    {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (scale E (∑ h, S h) hA) S q u) :
    surplus (scale E (∑ h, S h) hA) q u = (∑ h, S h) / 2 := by
  have hterm : ∀ j, q j * (∑ h, u h j) - realCost (scale E (∑ h, S h) hA) u j
      = (∑ h, S h) / 2 * (E.θ j * q j ^ 2) := fun j => by
    unfold realCost
    change q j * (∑ h, u h j)
      - (E.c j * (∑ h, u h j) + (∑ h, u h j) ^ 2 / (2 * ((∑ h, S h) * E.θ j))) = _
    rw [slack E hc hbig hA e j, hc j]
    have h1 := (E.hθ j).ne'
    have h2 := hA.ne'
    field_simp
    ring
  unfold surplus
  simp only [hterm, ← Finset.mul_sum, price_sphere E hc hbig hA e, mul_one]

/-- (iii) Output per unit of savings. -/
theorem output_bounds (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0)
    (hbig : ∀ j, √(E.θ j) ≤ E.K j) {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm (scale E (∑ h, S h) hA) S q u) (s : Sx) {lo : ℝ} (hlo0 : 0 ≤ lo)
    (hlo : ∀ j, lo ≤ E.R s j * √(E.θ j)) :
    (∑ h, S h) * lo ≤ ∑ j, E.R s j * (∑ h, u h j) ∧
      ∑ j, E.R s j * (∑ h, u h j) ≤ (∑ h, S h) * √(∑ j, E.θ j * E.R s j ^ 2) := by
  set A := ∑ h, S h with hAdef
  have hsph := price_sphere E hc hbig hA e
  have hout : ∑ j, E.R s j * (∑ h, u h j) = A * ∑ j, E.R s j * E.θ j * q j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slack E hc hbig hA e j]; ring
  have hsq : ∀ j, √(E.θ j) * √(E.θ j) = E.θ j := fun j => Real.mul_self_sqrt (E.hθ j).le
  set x : J → ℝ := fun j => √(E.θ j) * q j with hx
  have hx0 : ∀ j, 0 ≤ x j := fun j => mul_nonneg (Real.sqrt_nonneg _) (e.price_pos j).le
  have hx2 : ∑ j, x j ^ 2 = 1 := by
    rw [← hsph]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hx, mul_pow, sq (√(E.θ j)), hsq]
  have hxs : 1 ≤ ∑ j, x j := by
    have hle1 : ∀ j, x j ≤ 1 := fun j => by
      have h1 := Finset.single_le_sum (f := fun j => x j ^ 2) (fun k _ => sq_nonneg (x k))
        (Finset.mem_univ j)
      simp only [hx2] at h1
      nlinarith [hx0 j]
    rw [← hx2]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hx0 j, hle1 j]
  have hterm : ∀ j, E.R s j * E.θ j * q j = (E.R s j * √(E.θ j)) * x j := fun j => by
    calc E.R s j * E.θ j * q j = E.R s j * (√(E.θ j) * √(E.θ j)) * q j := by rw [hsq]
      _ = (E.R s j * √(E.θ j)) * x j := by simp only [hx]; ring
  rw [hout]
  simp only [hterm]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hA.le
    calc lo = lo * 1 := (mul_one _).symm
      _ ≤ lo * ∑ j, x j := mul_le_mul_of_nonneg_left hxs hlo0
      _ = ∑ j, lo * x j := Finset.mul_sum _ _ _
      _ ≤ ∑ j, (E.R s j * √(E.θ j)) * x j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlo j) (hx0 j)
  · refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hA.le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => E.R s j * √(E.θ j)) x
    rw [hx2, mul_one] at hcs
    refine le_trans hcs (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [mul_pow, sq (√(E.θ j)), hsq]; ring

/-- (iv) Bounds on the growth of total savings, for any pooling rate. -/
theorem multi_bounds [Nonempty Hh] (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0)
    (hbig : ∀ j, √(E.θ j) ≤ E.K j) {β0 β1 : ℝ} (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h)
    (hβ1 : ∀ h, E.β h ≤ β1) {lo : Sx → ℝ} (hlo0 : ∀ s, 0 ≤ lo s)
    (hlo : ∀ s j, lo s ≤ E.R s j * √(E.θ j)) {S S' : Hh → ℝ} {s : Sx}
    (h : GStep E S s S') :
    β0 * (lo s + 1 / 2) * (∑ h, S h) ≤ ∑ h, S' h ∧
      ∑ h, S' h ≤ β1 * (√(∑ j, E.θ j * E.R s j ^ 2) + 1 / 2) * (∑ h, S h) := by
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
  have hsum : ∑ h, Y h = ∑ j, E.R s j * (∑ h, u h j) + (∑ h, S h) / 2 := by
    rw [← surplus_half E hc hbig hA e]
    exact (pool_conserves E' q u s).trans (income_sum E' q u s)
  obtain ⟨h1, h2⟩ := output_bounds E hc hbig hA e s (hlo0 s) (hlo s)
  simp only [hS']
  constructor
  · have a1 : β0 * ∑ h, Y h ≤ ∑ h, E.β h * Y h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hβ0 h) (hY0 h)
    have a2 : β0 * ((∑ h, S h) * lo s + (∑ h, S h) / 2) ≤ β0 * ∑ h, Y h :=
      mul_le_mul_of_nonneg_left (by rw [hsum]; linarith) hβ00
    calc β0 * (lo s + 1 / 2) * (∑ h, S h)
        = β0 * ((∑ h, S h) * lo s + (∑ h, S h) / 2) := by ring
      _ ≤ _ := le_trans a2 a1
  · have a1 : ∑ h, E.β h * Y h ≤ β1 * ∑ h, Y h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hβ1 h) (hY0 h)
    have a2 : β1 * ∑ h, Y h
        ≤ β1 * ((∑ h, S h) * √(∑ j, E.θ j * E.R s j ^ 2) + (∑ h, S h) / 2) :=
      mul_le_mul_of_nonneg_left (by rw [hsum]; linarith) hβ10
    calc ∑ h, E.β h * Y h
        ≤ β1 * ((∑ h, S h) * √(∑ j, E.θ j * E.R s j ^ 2) + (∑ h, S h) / 2) := le_trans a1 a2
      _ = _ := by ring

/-- (v) Sufficient condition for growth. -/
theorem multi_grows [Nonempty Hh] (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0)
    (hbig : ∀ j, √(E.θ j) ≤ E.K j) {β0 : ℝ} (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h)
    {lo : Sx → ℝ} (hlo0 : ∀ s, 0 ≤ lo s) (hlo : ∀ s j, lo s ≤ E.R s j * √(E.θ j))
    {S : ℕ → Hh → ℝ} {ω : ℕ → Sx} (hstep : ∀ t, GStep E (S t) (ω t) (S (t + 1))) {g : ℝ}
    (hg : 1 < g) (hge : ∀ t, g ≤ β0 * (lo (ω t) + 1 / 2)) :
    Tendsto (fun t => ∑ h, S t h) atTop atTop := by
  have hA : ∀ t, 0 < ∑ h, S t h := fun t => (hstep t).1
  have hind : ∀ t, g ^ t * ∑ h, S 0 h ≤ ∑ h, S t h := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
        have h1 := (multi_bounds E hc hbig hβ00 hβ0 (fun h => E.hβb h) hlo0 hlo (hstep n)).1
        have h2 := mul_le_mul_of_nonneg_right (hge n) (hA n).le
        have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ g)
        calc g ^ (n + 1) * ∑ h, S 0 h = g * (g ^ n * ∑ h, S 0 h) := by ring
          _ ≤ _ := le_trans h3 (le_trans h2 h1)
  exact tendsto_atTop_mono hind ((tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const (hA 0))

/-- (v) Sufficient condition for decline. -/
theorem multi_shrinks [Nonempty Hh] (E : Economy Sx J Hh) (hc : ∀ j, E.c j = 0)
    (hbig : ∀ j, √(E.θ j) ≤ E.K j) {β1 : ℝ} (hβ1 : ∀ h, E.β h ≤ β1)
    {S : ℕ → Hh → ℝ} {ω : ℕ → Sx} (hstep : ∀ t, GStep E (S t) (ω t) (S (t + 1))) {g : ℝ}
    (hg0 : 0 ≤ g) (hg : g < 1)
    (hle : ∀ t, β1 * (√(∑ j, E.θ j * E.R (ω t) j ^ 2) + 1 / 2) ≤ g) :
    Tendsto (fun t => ∑ h, S t h) atTop (𝓝 0) := by
  have hA : ∀ t, 0 < ∑ h, S t h := fun t => (hstep t).1
  have hind : ∀ t, ∑ h, S t h ≤ g ^ t * ∑ h, S 0 h := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
        have h1 := (multi_bounds E hc hbig le_rfl (fun h => (E.hβ h).le) hβ1
          (lo := fun _ => 0) (fun _ => le_rfl)
          (fun s j => mul_nonneg (E.hR s j) (Real.sqrt_nonneg _)) (hstep n)).2
        have h2 := mul_le_mul_of_nonneg_right (hle n) (hA n).le
        have h3 := mul_le_mul_of_nonneg_left ih hg0
        calc ∑ h, S (n + 1) h ≤ g * (g ^ n * ∑ h, S 0 h) := le_trans h1 (le_trans h2 h3)
          _ = _ := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg).mul_const (∑ h, S 0 h)
  rw [zero_mul] at hlim
  exact squeeze_zero (fun t => (hA t).le) hind hlim

end MultiGrowth

end

#print axioms MultiGrowth.slack
#print axioms MultiGrowth.price_sphere
#print axioms MultiGrowth.surplus_half
#print axioms MultiGrowth.output_bounds
#print axioms MultiGrowth.multi_bounds
#print axioms MultiGrowth.multi_grows
#print axioms MultiGrowth.multi_shrinks
