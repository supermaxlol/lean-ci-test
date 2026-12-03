import InvestmentGrowth

/-! Stage 503 (draft): households that foresee the pool.

Common beliefs `π`. Portfolio payoffs are pooled at rate `τ`: household `h` keeps `1 − τ` of its payoff and
receives `τ/N` of all payoffs. Each household knows this, counts its own effect on the pool and takes
the others' plans as given. Write `keep = 1 − τ + τ/N` for what a unit of own payoff leaves it.

(i) `proportional_eqm`: the stage-490 equilibrium can be chosen so that household `h` holds the
    fraction `S_h / A` of every issue (`A` is total savings).
(ii) `foreseen_optimal`: that portfolio is optimal for a household that foresees the pool, at every
     rate. So prices, capacities and portfolios are those of stage 490, whatever rate is expected.
(iii) `pooled_payoff`, `rate_preference`, `vote_up`, `vote_down`: after pooling `h` has
      `((1 − τ) S_h + τ A/N) w_s / A`; it wants a higher rate exactly when its savings are below the mean.
      If at least half of the households are at or below the mean, full pooling is undefeated; if at
      least half are at or above, no pooling is.
(iv) `foreseen_saving`: when consumption and saving are also chosen, the best plan against a rate and
     the others' savings saves `S` with `keep (γ y − (1 + γ) S) = (τ/N) (A − S)`.
(v) `total_saving`, `crowding_out`: in any such profile with common `γ`, total saving is
    `γ k Y / (1 + γ k)` with `k = keep`, `Y` total income: strictly less than `γ Y / (1 + γ)` when `τ > 0`, `N > 1`.
(vi) `equal_saving_exists`: with equal incomes such a profile exists.

So foreseeing the pool leaves portfolios unchanged here but lowers saving, and the constant saving
rate of stages 493–497 is not the choice of households that foresee pooling.

Limits: common beliefs; only portfolio payoffs are pooled (no founders' surplus, no private
losses); each household treats the rate as independent of its own plan; with unequal incomes the
saving profile in (iv) may fail to be interior and existence is not shown. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenPool
open OverlapUniqueness OverlapHeteroExistence InvestmentGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Equilibrium with proportional portfolios. -/
theorem proportional_eqm [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ∃ q X, Kelly π R (∑ h, S h) q X ∧
      SelEq θ K c (fun _ => π) R S q (fun h j => S h / (∑ k, S k) * X j) := by
  have hA : 0 < ∑ h, S h := Finset.sum_pos (fun h _ => hS h) Finset.univ_nonempty
  obtain ⟨q, u, e⟩ := sel_exists (Hh := Unit) (c := c) (π := fun _ => π) (S := fun _ => ∑ h, S h)
    hθ hc0 hK (fun _ => hA) (fun _ => hπ) (fun _ => hπ1) hR hcov hpay
  have hk := e.kelly ()
  refine ⟨q, u (), hk, e.price_pos, fun h => ?_, fun j => ?_⟩
  · have hg : 0 < S h / (∑ k, S k) := div_pos (hS h) hA
    have hSA : S h = S h / (∑ k, S k) * ∑ k, S k := by field_simp
    have hres : ∀ j, resv π R (S h) (fun j => S h / (∑ k, S k) * u () j) j
        = resv π R (∑ k, S k) (u ()) j := fun j => by
      have := resv_scale π R hg (∑ k, S k) (u ()) j
      rwa [← hSA] at this
    exact
      { nonneg := fun j => mul_nonneg hg.le (hk.nonneg j)
        budget := by
          have h1 : ∑ j, q j * (S h / (∑ k, S k) * u () j)
              = S h / (∑ k, S k) * ∑ j, q j * u () j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hk.budget, ← hSA]
        wpos := fun s => by rw [W_scale]; exact mul_pos hg (hk.wpos s)
        foc_le := fun j => by rw [hres]; exact hk.foc_le j
        foc_eq := fun j hj => by
          rw [hres]; exact hk.foc_eq j ((mul_pos_iff_of_pos_left hg).1 hj) }
  · have h1 := e.clears j
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hA.ne', one_mul]
    exact h1

/-- What a unit of own payoff leaves the household. -/
def keep (τ : ℝ) (N : ℝ) : ℝ := 1 - τ + τ / N

/-- Payoff of a portfolio `v` when the others save `B` and hold the market portfolio. -/
def foreseen (R : Sx → J → ℝ) (X : J → ℝ) (A τ N B : ℝ) (v : J → ℝ) (s : Sx) : ℝ :=
  keep τ N * W R v s + τ / N * B / A * W R X s

/-- Any portfolio is worth at most its cost invested in the market portfolio. -/
theorem value_le {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ} {A : ℝ}
    (hA : 0 < A) {q X : J → ℝ} (hk : Kelly π R A q X) {a b : ℝ} (ha : 0 < a)
    {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (hpos : ∀ s, 0 < a * W R v s + b * W R X s) {T : ℝ}
    (hT : ∑ j, q j * v j ≤ T) (hTpos : 0 < a * (T / A) + b) :
    ∑ s, π s * Real.log (a * W R v s + b * W R X s)
      ≤ Real.log (a * (T / A) + b) + EU π R X := by
  set x0 := a * (T / A) + b with hx0
  have hterm : ∀ s, π s * Real.log (a * W R v s + b * W R X s)
      ≤ π s * Real.log x0 + π s * Real.log (W R X s)
        + ((a * (π s * (W R v s / W R X s)) + b * π s) / x0 - π s) := fun s => by
    have hw := hk.wpos s
    have hwne := hw.ne'
    have hr : 0 < (a * W R v s + b * W R X s) / (x0 * W R X s) :=
      div_pos (hpos s) (mul_pos hTpos hw)
    have hl := Real.log_le_sub_one_of_pos hr
    rw [Real.log_div (hpos s).ne' (mul_pos hTpos hw).ne', Real.log_mul hTpos.ne' hwne] at hl
    have hm := mul_le_mul_of_nonneg_left hl (hπ s)
    have e : π s * ((a * W R v s + b * W R X s) / (x0 * W R X s) - 1)
        = (a * (π s * (W R v s / W R X s)) + b * π s) / x0 - π s := by
      have := hTpos.ne'
      field_simp
    rw [e] at hm
    linarith
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_mul, hπ1, one_mul, mul_one] at hs
  have h1 := spend_bound hk hA hv
  have h2 : (∑ j, q j * v j) / A ≤ T / A := div_le_div_of_nonneg_right hT hA.le
  have h3 : (a * ∑ s, π s * (W R v s / W R X s) + b) / x0 ≤ 1 := by
    rw [div_le_one hTpos, hx0]
    have := mul_le_mul_of_nonneg_left (le_trans h1 h2) ha.le
    linarith
  unfold EU
  linarith

theorem keep_pos {τ N : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) : 0 < keep τ N := by
  unfold keep
  have hN0 : 0 < N := by linarith
  rcases eq_or_lt_of_le hτ.2 with h | h
  · rw [h]; have := div_pos (zero_lt_one' ℝ) hN0; linarith
  · have := div_nonneg hτ.1 hN0.le; linarith

/-- (ii) The proportional portfolio is optimal for a household that foresees the pool. -/
theorem foreseen_optimal {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ}
    {A : ℝ} (hA : 0 < A) {q X : J → ℝ} (hk : Kelly π R A q X) {τ N : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) {S : ℝ} (hS : 0 < S) (hSA : S ≤ A) {v : J → ℝ}
    (hv : ∀ j, 0 ≤ v j) (hb : ∑ j, q j * v j ≤ S)
    (hpos : ∀ s, 0 < foreseen R X A τ N (A - S) v s) :
    ∑ s, π s * Real.log (foreseen R X A τ N (A - S) v s)
      ≤ ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s) := by
  have hkp := keep_pos hτ hN
  have hb0 : 0 ≤ τ / N * (A - S) / A := div_nonneg
    (mul_nonneg (div_nonneg hτ.1 (by linarith)) (sub_nonneg.2 hSA)) hA.le
  have hT : 0 < keep τ N * (S / A) + τ / N * (A - S) / A :=
    add_pos_of_pos_of_nonneg (mul_pos hkp (div_pos hS hA)) hb0
  have h1 := value_le hπ hπ1 hA hk hkp hv hpos hb hT
  have h2 : ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
      = Real.log (keep τ N * (S / A) + τ / N * (A - S) / A) + EU π R X := by
    have e : ∀ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
        = π s * Real.log (keep τ N * (S / A) + τ / N * (A - S) / A)
          + π s * Real.log (W R X s) := fun s => by
      unfold foreseen
      rw [W_scale, ← mul_add, ← Real.log_mul hT.ne' (hk.wpos s).ne']
      congr 2
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rfl
  rw [h2]
  exact h1

omit [Fintype Sx] in
/-- (iii) What the household has after the pool. -/
theorem pooled_payoff (R : Sx → J → ℝ) (X : J → ℝ) {A : ℝ} (hA : A ≠ 0) (τ : ℝ) {N : ℝ}
    (hN : N ≠ 0) (S : ℝ) (s : Sx) :
    foreseen R X A τ N (A - S) (fun j => S / A * X j) s
      = ((1 - τ) * S + τ * (A / N)) * (W R X s / A) := by
  unfold foreseen keep
  rw [W_scale]
  field_simp
  ring

/-- (iii) The household prefers the higher of two rates exactly when its savings are below the mean. -/
theorem rate_preference {S m τ τ' : ℝ} (h : τ < τ') :
    (1 - τ) * S + τ * m ≤ (1 - τ') * S + τ' * m ↔ S ≤ m := by
  constructor
  · intro h1
    by_contra hc
    have := mul_pos (sub_pos.2 h) (sub_pos.2 (not_le.1 hc))
    linarith
  · intro h1
    have := mul_nonneg (sub_pos.2 h).le (sub_nonneg.2 h1)
    linarith

/-- (iii) Full pooling is undefeated when at least half are at or below the mean. -/
theorem vote_up {S : Hh → ℝ} {m : ℝ}
    (hmaj : (Fintype.card Hh : ℝ) ≤ 2 * (Finset.univ.filter fun h => S h ≤ m).card) {τ : ℝ}
    (hτ : τ ≤ 1) :
    (Fintype.card Hh : ℝ) ≤ 2 * (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 1) * S h + 1 * m).card := by
  refine le_trans hmaj ?_
  have : (Finset.univ.filter fun h => S h ≤ m).card ≤ (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 1) * S h + 1 * m).card := by
    refine Finset.card_le_card fun h hh => Finset.mem_filter.2 ⟨Finset.mem_univ h, ?_⟩
    have h1 := (Finset.mem_filter.1 hh).2
    have := mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 h1)
    linarith
  have h2 : ((Finset.univ.filter fun h => S h ≤ m).card : ℝ) ≤ (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 1) * S h + 1 * m).card := by exact_mod_cast this
  linarith

/-- (iii) No pooling is undefeated when at least half are at or above the mean. -/
theorem vote_down {S : Hh → ℝ} {m : ℝ}
    (hmaj : (Fintype.card Hh : ℝ) ≤ 2 * (Finset.univ.filter fun h => m ≤ S h).card) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    (Fintype.card Hh : ℝ) ≤ 2 * (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 0) * S h + 0 * m).card := by
  refine le_trans hmaj ?_
  have : (Finset.univ.filter fun h => m ≤ S h).card ≤ (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 0) * S h + 0 * m).card := by
    refine Finset.card_le_card fun h hh => Finset.mem_filter.2 ⟨Finset.mem_univ h, ?_⟩
    have h1 := (Finset.mem_filter.1 hh).2
    have := mul_nonneg hτ (sub_nonneg.2 h1)
    linarith
  have h2 : ((Finset.univ.filter fun h => m ≤ S h).card : ℝ) ≤ (Finset.univ.filter fun h =>
      (1 - τ) * S h + τ * m ≤ (1 - 0) * S h + 0 * m).card := by exact_mod_cast this
  linarith

/-- The scalar saving problem. -/
theorem scalar_saving {γ y k B S : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hSy : S < y)
    (hpos : 0 < k * S + B) (hfoc : k * (γ * y - (1 + γ) * S) = B) {c T : ℝ} (hc : 0 < c)
    (hT : 0 < k * T + B) (hb : c + T ≤ y) :
    Real.log c + γ * Real.log (k * T + B) ≤ Real.log (y - S) + γ * Real.log (k * S + B) := by
  have hy : 0 < y - S := sub_pos.2 hSy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hT hpos)
  rw [Real.log_div hc.ne' hy.ne'] at h1
  rw [Real.log_div hT.ne' hpos.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
  have hD : k * S + B = k * γ * (y - S) := by rw [← hfoc]; ring
  have h4 : c / (y - S) - 1 + γ * ((k * T + B) / (k * S + B) - 1) ≤ 0 := by
    have e : c / (y - S) - 1 + γ * ((k * T + B) / (k * S + B) - 1)
        = (c + T - y) / (y - S) := by
      have e1 : (k * T + B) / (k * S + B) - 1 = (T - S) / (γ * (y - S)) := by
        have hne : k * γ * (y - S) ≠ 0 := by rw [← hD]; exact hpos.ne'
        rw [div_sub_one hpos.ne', hD]
        have e2 : k * T + B - k * γ * (y - S) = k * (T - S) := by rw [← hD]; ring
        rw [e2]
        have := hk.ne'; have := hγ.ne'; have := hy.ne'
        field_simp
      rw [e1]
      have := hγ.ne'; have := hy.ne'
      field_simp
      ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
  linarith

/-- (iv) Consumption, saving and portfolio chosen together by a household that foresees the pool. -/
theorem foreseen_saving {π : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {R : Sx → J → ℝ}
    {A : ℝ} (hA : 0 < A) {q X : J → ℝ} (hk : Kelly π R A q X) {τ N : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hN : 1 ≤ N) {γ y S : ℝ} (hγ : 0 < γ)
    (hS : 0 < S) (hSA : S ≤ A) (hSy : S < y)
    (hfoc : keep τ N * (γ * y - (1 + γ) * S) = τ / N * (A - S)) {c : ℝ} {v : J → ℝ}
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hb : c + ∑ j, q j * v j ≤ y)
    (hpos : ∀ s, 0 < foreseen R X A τ N (A - S) v s)
    (hT : 0 < keep τ N * (∑ j, q j * v j) + τ / N * (A - S)) :
    Real.log c + γ * ∑ s, π s * Real.log (foreseen R X A τ N (A - S) v s)
      ≤ Real.log (y - S)
        + γ * ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s) := by
  have hkp := keep_pos hτ hN
  have hB0 : 0 ≤ τ / N * (A - S) :=
    mul_nonneg (div_nonneg hτ.1 (by linarith)) (sub_nonneg.2 hSA)
  set T := ∑ j, q j * v j with hTdef
  have eT : ∀ x : ℝ, keep τ N * (x / A) + τ / N * (A - S) / A
      = (keep τ N * x + τ / N * (A - S)) / A := fun x => by ring
  have hTp : 0 < keep τ N * (T / A) + τ / N * (A - S) / A := by rw [eT]; exact div_pos hT hA
  have hSp' : 0 < keep τ N * S + τ / N * (A - S) :=
    add_pos_of_pos_of_nonneg (mul_pos hkp hS) hB0
  have hSp : 0 < keep τ N * (S / A) + τ / N * (A - S) / A := by rw [eT]; exact div_pos hSp' hA
  have h1 : ∑ s, π s * Real.log (foreseen R X A τ N (A - S) v s)
      ≤ Real.log (keep τ N * (T / A) + τ / N * (A - S) / A) + EU π R X :=
    value_le hπ hπ1 hA hk hkp hv hpos le_rfl hTp
  have h2 : ∑ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
      = Real.log (keep τ N * (S / A) + τ / N * (A - S) / A) + EU π R X := by
    have e : ∀ s, π s * Real.log (foreseen R X A τ N (A - S) (fun j => S / A * X j) s)
        = π s * Real.log (keep τ N * (S / A) + τ / N * (A - S) / A)
          + π s * Real.log (W R X s) := fun s => by
      unfold foreseen
      rw [W_scale, ← mul_add, ← Real.log_mul hSp.ne' (hk.wpos s).ne']
      congr 2
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rfl
  have h3 := scalar_saving hγ hkp hSy hSp' hfoc hc hT hb
  have h4 := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [h2]
  rw [eT, Real.log_div hT.ne' hA.ne'] at h4
  rw [eT, Real.log_div hSp'.ne' hA.ne']
  linarith

/-- (v) Total saving when the pool is foreseen. -/
theorem total_saving [Nonempty Hh] {γ τ : ℝ} {y S : Hh → ℝ} (hγ : 0 < γ)
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hfoc : ∀ h, keep τ (Fintype.card Hh) * (γ * y h - (1 + γ) * S h)
      = τ / Fintype.card Hh * (∑ k, S k - S h)) :
    ∑ h, S h = γ * keep τ (Fintype.card Hh) * (∑ h, y h)
      / (1 + γ * keep τ (Fintype.card Hh)) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hN0 : (Fintype.card Hh : ℝ) ≠ 0 := by linarith
  set k := keep τ (Fintype.card Hh) with hk
  have hkp : 0 < k := keep_pos hτ hN1
  have h1 := Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) => hfoc h
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h1
  have h2 : τ / Fintype.card Hh * ((Fintype.card Hh : ℝ) * ∑ k, S k - ∑ k, S k)
      = (1 - k) * ∑ k, S k := by
    rw [hk]; unfold keep; field_simp; ring
  rw [h2] at h1
  have hpos : 0 < 1 + γ * k := by have := mul_pos hγ hkp; linarith
  rw [eq_div_iff hpos.ne']
  linear_combination (-1 : ℝ) * h1

/-- (v) Foreseen pooling lowers total saving. -/
theorem crowding_out {γ τ N Y : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hN : 1 < N)
    (hY : 0 < Y) : γ * keep τ N * Y / (1 + γ * keep τ N) < γ * Y / (1 + γ) := by
  have hk := keep_pos ⟨hτ.le, hτ1⟩ hN.le
  have hk1 : keep τ N < 1 := by
    unfold keep
    have : τ / N < τ := div_lt_self hτ hN
    linarith
  rw [div_lt_div_iff₀ (by have := mul_pos hγ hk; linarith) (by linarith)]
  have := mul_pos (mul_pos hγ hY) (sub_pos.2 hk1)
  nlinarith

/-- (vi) With equal incomes the profile exists. -/
theorem equal_saving_exists [Nonempty Hh] {γ τ y : ℝ} (hγ : 0 < γ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hy : 0 < y) :
    ∃ S : ℝ, 0 < S ∧ S < y ∧
      keep τ (Fintype.card Hh) * (γ * y - (1 + γ) * S)
        = τ / Fintype.card Hh * (∑ _k : Hh, S - S) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hN0 : (Fintype.card Hh : ℝ) ≠ 0 := by linarith
  set k := keep τ (Fintype.card Hh) with hk
  have hkp : 0 < k := keep_pos hτ hN1
  have hgk := mul_pos hγ hkp
  have hpos : 0 < 1 + γ * k := by linarith
  refine ⟨γ * k * y / (1 + γ * k), div_pos (mul_pos hgk hy) hpos, ?_, ?_⟩
  · rw [div_lt_iff₀ hpos]
    nlinarith
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : ∀ x : ℝ, τ / Fintype.card Hh * ((Fintype.card Hh : ℝ) * x - x) = (1 - k) * x :=
      fun x => by rw [hk]; unfold keep; field_simp; ring
    rw [h2]
    field_simp
    ring

end ForeseenPool

end

#print axioms ForeseenPool.proportional_eqm
#print axioms ForeseenPool.value_le
#print axioms ForeseenPool.foreseen_optimal
#print axioms ForeseenPool.pooled_payoff
#print axioms ForeseenPool.rate_preference
#print axioms ForeseenPool.vote_up
#print axioms ForeseenPool.vote_down
#print axioms ForeseenPool.scalar_saving
#print axioms ForeseenPool.foreseen_saving
#print axioms ForeseenPool.total_saving
#print axioms ForeseenPool.crowding_out
#print axioms ForeseenPool.equal_saving_exists
