import InvestmentGrowth

/-! Stage 511 (draft): the exact long-run growth rate.

Setting of stage 498 (scale follows total savings, assumed) with any number of projects, start-up costs and
capacity limits, when households share beliefs `π` and the saving rate `β`. Shares of surplus and savings may differ.

(i) `unit_exists`: an equilibrium `q0, X0` of one household with unit savings.
(ii) `prop_eqm`: at savings `S` every household holding `S_h X0` is an equilibrium, with the same prices.
(iii) `total_exact`: total savings grow by exactly `rate s = β (W X0 s + σ0)`, where `σ0` is the unit surplus,
      whatever the distribution of savings and the pooling rate.
(iv) `path_exact`: `Σ S_T = Σ S_0 ∏_{t<T} rate (ω_t)`.
(v) `long_run`: if the time average of `log rate` converges, that limit is the long-run growth rate;
    `frequency`: with state frequencies `f`, it is `Σ_s f_s log rate s`.
(vi) `long_run_grows`, `long_run_shrinks`: a positive rate sends totals to infinity, a negative one to zero.

Limits: with different beliefs or saving rates the factor depends on the distribution and no exact rate is
claimed. Scale following savings is an assumption. State frequencies are given, not derived. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace ExactGrowth
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The equilibrium of one household with unit savings. -/
abbrev UnitEq (E : Economy Sx J Hh) (π : Sx → ℝ) (q0 X0 : J → ℝ) : Prop :=
  SelEq E.θ E.K E.c (fun _ : Unit => π) E.R (fun _ => 1) q0 (fun _ => X0)

/-- Surplus at unit savings. -/
def unitSurplus (E : Economy Sx J Hh) (q0 X0 : J → ℝ) : ℝ :=
  ∑ j, (q0 j * X0 j - (E.c j * X0 j + X0 j ^ 2 / (2 * E.θ j)))

/-- The growth factor in state `s`. -/
def rate (E : Economy Sx J Hh) (β : ℝ) (q0 X0 : J → ℝ) (s : Sx) : ℝ :=
  β * (W E.R X0 s + unitSurplus E q0 X0)

/-- (i) Existence at unit savings. -/
theorem unit_exists (E : Economy Sx J Hh) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) : ∃ q0 X0, UnitEq E π q0 X0 := by
  obtain ⟨q, u, e⟩ := sel_exists (Hh := Unit) (π := fun _ => π) (S := fun _ => 1)
    E.hθ E.hc E.hK (fun _ => one_pos) (fun _ => hπ) (fun _ => hπ1) E.hR E.hcov E.hpay
  exact ⟨q, u (), e⟩

theorem unit_clears {E : Economy Sx J Hh} {π : Sx → ℝ} {q0 X0 : J → ℝ} (e : UnitEq E π q0 X0)
    (j : J) : X0 j = supplyC (E.θ j) (E.K j) (E.c j) (q0 j) := by
  have h1 := e.clears j
  simpa only [Finset.univ_unique, Finset.sum_singleton] using h1

/-- (ii) Proportional holdings are an equilibrium. -/
theorem prop_eqm {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π) {q0 X0 : J → ℝ}
    (e : UnitEq E π q0 X0) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (hA : 0 < ∑ h, S h) :
    Eqm (scale E (∑ h, S h) hA) S q0 (fun h j => S h * X0 j) where
  price_pos := e.price_pos
  kelly h := by
    have hk := e.kelly ()
    have hres : ∀ j, resv π E.R (S h) (fun j => S h * X0 j) j = resv π E.R 1 X0 j := fun j => by
      have := resv_scale π E.R (hS h) 1 X0 j
      rwa [mul_one] at this
    change Kelly (E.π h) E.R (S h) q0 fun j => S h * X0 j
    rw [hcom h]
    exact
      { nonneg := fun j => mul_nonneg (hS h).le (hk.nonneg j)
        budget := by
          have h1 : ∑ j, q0 j * (S h * X0 j) = S h * ∑ j, q0 j * X0 j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hk.budget, mul_one]
        wpos := fun s => by rw [W_scale]; exact mul_pos (hS h) (hk.wpos s)
        foc_le := fun j => by rw [hres]; exact hk.foc_le j
        foc_eq := fun j hj => by
          rw [hres]; exact hk.foc_eq j ((mul_pos_iff_of_pos_left (hS h)).1 hj) }
  clears j := by
    rw [← Finset.sum_mul, unit_clears e j]
    exact (supplyC_scale hA _ _ _ _).symm

theorem surplus_prop (E : Economy Sx J Hh) (q0 X0 : J → ℝ) {S : Hh → ℝ} (hA : 0 < ∑ h, S h) :
    surplus (scale E (∑ h, S h) hA) q0 (fun h j => S h * X0 j)
      = (∑ h, S h) * unitSurplus E q0 X0 := by
  unfold surplus unitSurplus
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (E.hθ j).ne'
  have h2 := hA.ne'
  unfold realCost
  simp only [scale, ← Finset.sum_mul]
  field_simp

/-- (iii) Exact growth of the total. -/
theorem total_exact [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {β : ℝ} (hβ : ∀ h, E.β h = β) {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S S' : Hh → ℝ}
    (hS : ∀ h, 0 < S h) {s : Sx} (h : GStep E S s S') :
    ∑ h, S' h = rate E β q0 X0 s * ∑ h, S h := by
  obtain ⟨hA, hst⟩ := h
  set E' := scale E (∑ h, S h) hA with hE'
  have e := prop_eqm hcom e0 hS hA
  have hst' : Step E' S s (next E' q0 (fun h j => S h * X0 j) s) :=
    ⟨q0, _, e, fun _ => rfl⟩
  have hEq := step_unique E' hS hst hst'
  have hsum : ∑ h, ((1 - E'.τ) * income E' q0 (fun h j => S h * X0 j) s h
      + E'.τ * ((∑ k, income E' q0 (fun h j => S h * X0 j) s k) / Fintype.card Hh))
      = (∑ h, S h) * (W E.R X0 s + unitSurplus E q0 X0) := by
    rw [pool_conserves E' q0 _ s, income_sum E' q0 _ s, surplus_prop]
    have h1 : ∑ j, E'.R s j * ∑ h, S h * X0 j = (∑ h, S h) * W E.R X0 s := by
      unfold W
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      change E.R s j * _ = _
      ring
    rw [h1]; ring
  have hn : ∀ h, S' h = β * ((1 - E'.τ) * income E' q0 (fun h j => S h * X0 j) s h
      + E'.τ * ((∑ k, income E' q0 (fun h j => S h * X0 j) s k) / Fintype.card Hh)) := fun h => by
    rw [hEq, ← hβ h]; rfl
  simp only [hn, ← Finset.mul_sum, hsum]
  unfold rate
  ring

/-- The factor is positive. -/
theorem rate_pos {E : Economy Sx J Hh} {π : Sx → ℝ} {β : ℝ} (hβ : 0 < β) {q0 X0 : J → ℝ}
    (e0 : UnitEq E π q0 X0) (s : Sx) : 0 < rate E β q0 X0 s := by
  refine mul_pos hβ (add_pos_of_pos_of_nonneg ((e0.kelly ()).wpos s)
    (Finset.sum_nonneg fun j _ => ?_))
  have h := supplyC_optimal (c := E.c j) (q := q0 j) (E.hθ j) (E.hK j) le_rfl (E.hK j).le
  rw [← unit_clears e0 j] at h
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_zero] at h
  exact h

/-- (iv) The total along a path. -/
theorem path_exact [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {β : ℝ} (hβ : ∀ h, E.β h = β) {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S : ℕ → Hh → ℝ}
    {ω : ℕ → Sx} (hS : ∀ t h, 0 < S t h) (hst : ∀ t, GStep E (S t) (ω t) (S (t + 1))) (T : ℕ) :
    ∑ h, S T h = (∑ h, S 0 h) * ∏ t ∈ Finset.range T, rate E β q0 X0 (ω t) := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [total_exact hcom hβ e0 (hS n) (hst n), ih, Finset.prod_range_succ]
      ring

/-- Log of the total along a path. -/
theorem log_total {A r : ℕ → ℝ} (hA0 : 0 < A 0) (hr : ∀ t, 0 < r t)
    (hA : ∀ T, A T = A 0 * ∏ t ∈ Finset.range T, r t) (T : ℕ) :
    Real.log (A T) = Real.log (A 0) + ∑ t ∈ Finset.range T, Real.log (r t) := by
  rw [hA T, Real.log_mul hA0.ne' (Finset.prod_pos fun t _ => hr t).ne',
    Real.log_prod fun t _ => (hr t).ne']

/-- (v) The long-run growth rate. -/
theorem long_run {A r : ℕ → ℝ} (hA0 : 0 < A 0) (hr : ∀ t, 0 < r t)
    (hA : ∀ T, A T = A 0 * ∏ t ∈ Finset.range T, r t) {g : ℝ}
    (hg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, Real.log (r t)) / (T : ℝ)) atTop (𝓝 g)) :
    Tendsto (fun T : ℕ => Real.log (A T / A 0) / (T : ℝ)) atTop (𝓝 g) := by
  refine hg.congr fun T => ?_
  have hAT : 0 < A T := by
    rw [hA T]; exact mul_pos hA0 (Finset.prod_pos fun t _ => hr t)
  rw [Real.log_div hAT.ne' hA0.ne', log_total hA0 hr hA T]
  congr 1
  ring

/-- (v) Time averages from state frequencies. -/
theorem frequency (ω : ℕ → Sx) (φ : Sx → ℝ) {f : Sx → ℝ}
    (hf : ∀ s, Tendsto (fun T : ℕ =>
      (((Finset.range T).filter fun t => ω t = s).card : ℝ) / (T : ℝ)) atTop (𝓝 (f s))) :
    Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, φ (ω t)) / (T : ℝ)) atTop
      (𝓝 (∑ s, f s * φ s)) := by
  have h1 : Tendsto (fun T : ℕ => ∑ s,
      (((Finset.range T).filter fun t => ω t = s).card : ℝ) / (T : ℝ) * φ s) atTop
      (𝓝 (∑ s, f s * φ s)) :=
    tendsto_finsetSum _ fun s _ => (hf s).mul_const (φ s)
  refine h1.congr fun T => ?_
  have e : ∀ s, (((Finset.range T).filter fun t => ω t = s).card : ℝ) / (T : ℝ) * φ s
      = (∑ t ∈ Finset.range T, if ω t = s then φ s else 0) / (T : ℝ) := fun s => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  simp only [e, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by simp

theorem log_tends {A r : ℕ → ℝ} (hA0 : 0 < A 0) (hr : ∀ t, 0 < r t)
    (hA : ∀ T, A T = A 0 * ∏ t ∈ Finset.range T, r t) {T : ℕ} (hT : T ≠ 0) :
    A T = Real.exp (Real.log (A 0)
      + (T : ℝ) * ((∑ t ∈ Finset.range T, Real.log (r t)) / (T : ℝ))) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  have hAT : 0 < A T := by
    rw [hA T]; exact mul_pos hA0 (Finset.prod_pos fun t _ => hr t)
  rw [mul_div_cancel₀ _ hT', ← log_total hA0 hr hA T, Real.exp_log hAT]

/-- (vi) Growth when the rate is positive. -/
theorem long_run_grows {A r : ℕ → ℝ} (hA0 : 0 < A 0) (hr : ∀ t, 0 < r t)
    (hA : ∀ T, A T = A 0 * ∏ t ∈ Finset.range T, r t) {g : ℝ} (hg0 : 0 < g)
    (hg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, Real.log (r t)) / (T : ℝ)) atTop (𝓝 g)) :
    Tendsto A atTop atTop := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hg0 hg
  have h2 := Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left atTop (Real.log (A 0)) h1)
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  exact (log_tends hA0 hr hA hT).symm

/-- (vi) Decline when the rate is negative. -/
theorem long_run_shrinks {A r : ℕ → ℝ} (hA0 : 0 < A 0) (hr : ∀ t, 0 < r t)
    (hA : ∀ T, A T = A 0 * ∏ t ∈ Finset.range T, r t) {g : ℝ} (hg0 : g < 0)
    (hg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, Real.log (r t)) / (T : ℝ)) atTop (𝓝 g)) :
    Tendsto A atTop (𝓝 0) := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_neg hg0 hg
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left atTop (Real.log (A 0)) h1)
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  exact (log_tends hA0 hr hA hT).symm

/-- The cycle's growth rate from state frequencies. -/
theorem cycle_rate [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ h, E.β h = β) {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0)
    {S : ℕ → Hh → ℝ} {ω : ℕ → Sx} (hS : ∀ t h, 0 < S t h)
    (hst : ∀ t, GStep E (S t) (ω t) (S (t + 1))) {f : Sx → ℝ}
    (hf : ∀ s, Tendsto (fun T : ℕ =>
      (((Finset.range T).filter fun t => ω t = s).card : ℝ) / (T : ℝ)) atTop (𝓝 (f s))) :
    Tendsto (fun T : ℕ => Real.log ((∑ h, S T h) / ∑ h, S 0 h) / (T : ℝ)) atTop
      (𝓝 (∑ s, f s * Real.log (rate E β q0 X0 s))) :=
  long_run (A := fun T => ∑ h, S T h) (r := fun t => rate E β q0 X0 (ω t))
    (total_pos (hS 0)) (fun t => rate_pos hβ0 e0 (ω t)) (path_exact hcom hβ e0 hS hst)
    (frequency ω (fun s => Real.log (rate E β q0 X0 s)) hf)

end ExactGrowth

end

#print axioms ExactGrowth.unit_exists
#print axioms ExactGrowth.prop_eqm
#print axioms ExactGrowth.total_exact
#print axioms ExactGrowth.rate_pos
#print axioms ExactGrowth.path_exact
#print axioms ExactGrowth.long_run
#print axioms ExactGrowth.frequency
#print axioms ExactGrowth.long_run_grows
#print axioms ExactGrowth.long_run_shrinks
#print axioms ExactGrowth.cycle_rate
