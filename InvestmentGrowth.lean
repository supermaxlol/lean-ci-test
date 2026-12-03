import EndogenousCycle

/-! Stage 498 (draft): when the ownership economy grows.

With fixed technology stage 491 bounds total savings, so it cannot grow for ever. Here productive
scale follows investment: in a period with total savings `A = Σ S`, project `j` has `θ_j = A θ⁰_j` and
capacity `A K⁰_j` (learning or crowding-in from aggregate investment, assumed, not derived).

(i) `scale_eqm`: multiplying savings, `θ` and capacities by `g` keeps prices and multiplies holdings by `g`.
(ii) `gstep_homogeneous`: next savings are homogeneous of degree one in current savings, so growth
     depends on the distribution of savings and the realised state, not on the level.
(iii) `gpath_exists_unique`: each sequence of states gives exactly one path.
(iv) `one_project_growth`: with one project without start-up cost, a common saving rate `β` and
     `√θ⁰ ≤ K⁰`, total savings grow by exactly `β (R_s √θ⁰ + 1/2)` in state `s`, whatever the number of
     households, beliefs, pooling rate and distribution.
(v) `growth_path`, `grows_iff`: totals are the product of these factors; in a state repeated for
     ever they tend to infinity when the factor exceeds one and stay at or below their start otherwise.

Growth is therefore conditional: it needs the scale effect and a factor above one. Without the scale
effect stage 491's bound applies. Nothing here says that real economies satisfy either. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace InvestmentGrowth
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The economy with `θ` and capacities multiplied by `g`. -/
def scale (E : Economy Sx J Hh) (g : ℝ) (hg : 0 < g) : Economy Sx J Hh :=
  { E with
    θ := fun j => g * E.θ j
    K := fun j => g * E.K j
    hθ := fun j => mul_pos hg (E.hθ j)
    hK := fun j => mul_pos hg (E.hK j) }

omit [Fintype Sx] in
theorem W_scale (R : Sx → J → ℝ) (g : ℝ) (u : J → ℝ) (s : Sx) :
    W R (fun j => g * u j) s = g * W R u s := by
  unfold W
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem resv_scale (π : Sx → ℝ) (R : Sx → J → ℝ) {g : ℝ} (hg : 0 < g) (S : ℝ) (u : J → ℝ) (j : J) :
    resv π R (g * S) (fun j => g * u j) j = resv π R S u j := by
  unfold resv
  simp only [W_scale]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, mul_div_assoc', mul_left_comm, ← mul_div_assoc,
    mul_div_mul_left _ _ hg.ne']
  ring

theorem supplyC_scale {g : ℝ} (hg : 0 < g) (θ K c q : ℝ) :
    supplyC (g * θ) (g * K) c q = g * supplyC θ K c q := by
  unfold supplyC
  rw [mul_min_of_nonneg _ _ hg.le, mul_assoc]

/-- (i) Equilibrium scales. -/
theorem scale_eqm (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm E S q u) :
    Eqm (scale E g hg) (fun h => g * S h) q (fun h j => g * u h j) where
  price_pos := e.price_pos
  kelly h :=
    { nonneg := fun j => mul_nonneg hg.le ((e.kelly h).nonneg j)
      budget := by
        rw [← (e.kelly h).budget, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      wpos := fun s => by
        rw [W_scale]; exact mul_pos hg ((e.kelly h).wpos s)
      foc_le := fun j => by rw [resv_scale _ _ hg]; exact (e.kelly h).foc_le j
      foc_eq := fun j hj => by
        rw [resv_scale _ _ hg]
        exact (e.kelly h).foc_eq j ((mul_pos_iff_of_pos_left hg).1 hj) }
  clears j := by
    rw [← Finset.mul_sum, e.clears j]
    exact (supplyC_scale hg _ _ _ _).symm

theorem surplus_scale (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) (q : J → ℝ) (u : Hh → J → ℝ) :
    surplus (scale E g hg) q (fun h j => g * u h j) = g * surplus E q u := by
  unfold surplus
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (E.hθ j).ne'
  have h2 := hg.ne'
  unfold realCost
  simp only [scale, ← Finset.mul_sum]
  field_simp

theorem income_scale (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) (q : J → ℝ) (u : Hh → J → ℝ)
    (s : Sx) (h : Hh) :
    income (scale E g hg) q (fun h j => g * u h j) s h = g * income E q u s h := by
  unfold income
  rw [surplus_scale]
  simp only [scale, W_scale]
  ring

theorem next_scale (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) (q : J → ℝ) (u : Hh → J → ℝ)
    (s : Sx) (h : Hh) :
    next (scale E g hg) q (fun h j => g * u h j) s h = g * next E q u s h := by
  unfold next
  simp only [income_scale, ← Finset.mul_sum]
  simp only [scale]
  ring

/-- Steps scale. -/
theorem step_scale (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) {S S' : Hh → ℝ} {s : Sx}
    (h : Step E S s S') : Step (scale E g hg) (fun h => g * S h) s (fun h => g * S' h) := by
  obtain ⟨q, u, e, hn⟩ := h
  exact ⟨q, _, scale_eqm E hg e, fun k => by
    rw [next_scale, ← hn k]⟩

/-- One period when productive scale follows total savings. -/
def GStep (E : Economy Sx J Hh) (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ hA : 0 < ∑ h, S h, Step (scale E (∑ h, S h) hA) S s S'

/-- (ii) Homogeneity of degree one. -/
theorem gstep_homogeneous (E : Economy Sx J Hh) {g : ℝ} (hg : 0 < g) {S S' : Hh → ℝ} {s : Sx}
    (h : GStep E S s S') : GStep E (fun h => g * S h) s (fun h => g * S' h) := by
  obtain ⟨hA, hs⟩ := h
  have hA' : 0 < ∑ h, g * S h := by rw [← Finset.mul_sum]; exact mul_pos hg hA
  refine ⟨hA', ?_⟩
  have h1 := step_scale (scale E (∑ h, S h) hA) hg hs
  have e : scale (scale E (∑ h, S h) hA) g hg = scale E (∑ h, g * S h) hA' := by
    unfold scale
    simp only [← Finset.mul_sum, mul_assoc]
  rwa [e] at h1

theorem total_pos [Nonempty Hh] {S : Hh → ℝ} (hS : ∀ h, 0 < S h) : 0 < ∑ h, S h :=
  Finset.sum_pos (fun h _ => hS h) Finset.univ_nonempty

theorem gstep_exists [Nonempty Hh] (E : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (s : Sx) : ∃ S', GStep E S s S' := by
  obtain ⟨S', h⟩ := step_exists (scale E _ (total_pos hS)) hS s
  exact ⟨S', total_pos hS, h⟩

theorem gstep_pos [Nonempty Hh] (E : Economy Sx J Hh) {S S' : Hh → ℝ} {s : Sx}
    (h : GStep E S s S') (k : Hh) : 0 < S' k := by
  obtain ⟨hA, hs⟩ := h
  exact step_pos _ hs k

theorem gstep_unique (E : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx}
    {S1 S2 : Hh → ℝ} (h1 : GStep E S s S1) (h2 : GStep E S s S2) : S1 = S2 := by
  obtain ⟨_, a⟩ := h1
  obtain ⟨_, b⟩ := h2
  exact step_unique _ hS a b

/-- (iii) Exactly one path for each sequence of states. -/
theorem gpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, GStep E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, GStep E (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) => gstep_exists E S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), gstep_pos E (hf S (ω n))⟩) t
  have hstep : ∀ t, GStep E (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact gstep_unique E (g n).2 h1 (hstep n)

/-- The growth factor of the one-project economy in a state. -/
def factor (β r θ : ℝ) : ℝ := β * (r * √θ + 1 / 2)

/-- (iv) Exact growth with one project. -/
theorem one_project_growth [Nonempty Hh] [Unique J] (E : Economy Sx J Hh) {β : ℝ}
    (hβ : ∀ h, E.β h = β) (hc : E.c default = 0) (hbig : √(E.θ default) ≤ E.K default)
    {S S' : Hh → ℝ} {s : Sx} (h : GStep E S s S') :
    ∑ h, S' h = factor β (E.R s default) (E.θ default) * ∑ h, S h := by
  obtain ⟨hA, q, u, e, hn⟩ := h
  set A := ∑ h, S h with hAdef
  set θ := E.θ default with hθdef
  set K := E.K default with hKdef
  set X := ∑ h, u h default with hX
  have hθ : 0 < θ := E.hθ default
  have hr0 : 0 < √θ := Real.sqrt_pos.2 hθ
  have hr2 : √θ * √θ = θ := Real.mul_self_sqrt hθ.le
  have hq : 0 < q default := e.price_pos default
  have hsp : q default * X = A := by
    have := spending _ e
    rwa [Fintype.sum_unique] at this
  have hcl : X = min (A * θ * q default) (A * K) := by
    have h1 := e.clears default
    have h2 : supplyC (A * θ) (A * K) (E.c default) (q default)
        = min (A * θ * q default) (A * K) := by
      unfold supplyC; rw [hc, sub_zero, max_eq_left hq.le]
    exact h1.trans h2
  have hXval : X = A * √θ := by
    rcases min_choice (A * θ * q default) (A * K) with hm | hm
    · have hx : X = A * θ * q default := hcl.trans hm
      have h1 : A * (θ * q default ^ 2) = A * 1 := by
        calc A * (θ * q default ^ 2) = q default * (A * θ * q default) := by ring
          _ = A * 1 := by rw [← hx, hsp, mul_one]
      have h2 := mul_left_cancel₀ hA.ne' h1
      have h3 : (√θ * q default - 1) * (√θ * q default + 1) = 0 := by
        linear_combination h2 + q default ^ 2 * hr2
      have h4 : √θ * q default = 1 := by
        rcases mul_eq_zero.1 h3 with h5 | h5
        · linarith
        · exact absurd h5 (by positivity)
      rw [hx]
      linear_combination A * √θ * h4 - A * q default * hr2
    · have hx : X = A * K := hcl.trans hm
      have hqK : q default * K = 1 := by
        have : A * (q default * K) = A * 1 := by rw [mul_one]; nth_rewrite 2 [← hsp]; rw [hx]; ring
        exact mul_left_cancel₀ hA.ne' this
      have hle : A * K ≤ A * θ * q default := by rw [← hm]; exact min_le_left _ _
      have h1 : K ≤ θ * q default := by
        have : A * K ≤ A * (θ * q default) := by linarith
        exact le_of_mul_le_mul_left this hA
      have hKpos : 0 < K := E.hK default
      have h2 : K * K ≤ θ := by
        have := mul_le_mul_of_nonneg_right h1 hKpos.le
        have e1 : θ * q default * K = θ := by rw [mul_assoc, hqK, mul_one]
        linarith
      have h3 : K ≤ √θ := Real.le_sqrt_of_sq_le (by rw [sq]; exact h2)
      rw [hx, le_antisymm h3 hbig]
  have hsur : surplus (scale E A hA) q u = A / 2 := by
    unfold surplus realCost
    rw [Fintype.sum_unique]
    change q default * X - (E.c default * X + X ^ 2 / (2 * (A * θ))) = A / 2
    rw [hsp, hc, hXval]
    have : (A * √θ) ^ 2 / (2 * (A * θ)) = A / 2 := by
      rw [mul_pow, sq (√θ), hr2]
      field_simp
    rw [this]; ring
  have hinc : ∑ h, income (scale E A hA) q u s h = E.R s default * X + A / 2 := by
    rw [income_sum, hsur, Fintype.sum_unique]
    rfl
  have hnext : ∑ h, S' h = β * ∑ h, income (scale E A hA) q u s h := by
    rw [← pool_conserves (scale E A hA) q u s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hn h]
    unfold next
    congr 1
    exact hβ h
  rw [hnext, hinc, hXval]
  unfold factor
  ring

/-- (v) Totals along a path. -/
theorem growth_path [Nonempty Hh] [Unique J] (E : Economy Sx J Hh) {β : ℝ}
    (hβ : ∀ h, E.β h = β) (hc : E.c default = 0) (hbig : √(E.θ default) ≤ E.K default)
    {ω : ℕ → Sx} {S : ℕ → Hh → ℝ} (hstep : ∀ t, GStep E (S t) (ω t) (S (t + 1))) (t : ℕ) :
    ∑ h, S t h = (∏ i ∈ Finset.range t, factor β (E.R (ω i) default) (E.θ default))
      * ∑ h, S 0 h := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [one_project_growth E hβ hc hbig (hstep n), ih, Finset.prod_range_succ]
      ring

/-- (v) In a state repeated for ever, totals diverge exactly when the factor exceeds one. -/
theorem grows_iff [Nonempty Hh] [Unique J] (E : Economy Sx J Hh) {β : ℝ}
    (hβ : ∀ h, E.β h = β) (hc : E.c default = 0) (hbig : √(E.θ default) ≤ E.K default)
    {s : Sx} {S : ℕ → Hh → ℝ} (h0 : ∀ h, 0 < S 0 h)
    (hstep : ∀ t, GStep E (S t) s (S (t + 1))) :
    Tendsto (fun t => ∑ h, S t h) atTop atTop
      ↔ 1 < factor β (E.R s default) (E.θ default) := by
  set G := factor β (E.R s default) (E.θ default) with hG
  have hT := total_pos h0
  have hpath : ∀ t, ∑ h, S t h = G ^ t * ∑ h, S 0 h := fun t => by
    rw [growth_path E hβ hc hbig hstep t, Finset.prod_const, Finset.card_range]
  have hG0 : 0 ≤ G := by
    have hb : 0 < β := hβ (Classical.arbitrary Hh) ▸ E.hβ _
    exact mul_nonneg hb.le (add_nonneg (mul_nonneg (E.hR s default) (Real.sqrt_nonneg _))
      (by norm_num))
  rw [show (fun t => ∑ h, S t h) = fun t => G ^ t * ∑ h, S 0 h from funext hpath]
  constructor
  · intro h
    by_contra hle
    obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop (∑ h, S 0 h))).exists
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := t) hG0 (not_lt.1 hle)) hT.le
    linarith
  · intro h
    exact (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const hT

end InvestmentGrowth

end

#print axioms InvestmentGrowth.scale_eqm
#print axioms InvestmentGrowth.step_scale
#print axioms InvestmentGrowth.gstep_homogeneous
#print axioms InvestmentGrowth.gstep_exists
#print axioms InvestmentGrowth.gstep_pos
#print axioms InvestmentGrowth.gstep_unique
#print axioms InvestmentGrowth.gpath_exists_unique
#print axioms InvestmentGrowth.one_project_growth
#print axioms InvestmentGrowth.growth_path
#print axioms InvestmentGrowth.grows_iff
