import FundedReturn

/-! Stage 792 (draft): a dividend floor `d > 0` from the model's primitives.

Stage 788 bounds the fund from below by `min(B₀, d / (1 − (1 − ρ)(1 − κ)))` whenever every date's dividend is at
least `d`, but leaves `d` as an input. Here `d` is derived.

(i)   `volume_lower`: at any date-equilibrium (749), total issued volume is at least `min(k₀, ΣS / Q̄)`, where
      every capacity is at least `k₀ > 0` and every issue's top-of-ramp price `c_j + K_j/θ_j` is at most `Q̄`.
      Either some issue is at capacity (volume ≥ `k₀`), or every issue is on its ramp, its price is below `Q̄`,
      and the savings budget `Σ_h Σ_j q_j u_hj = Σ_h S_h` forces volume ≥ `ΣS / Q̄`.
(ii)  `dividend_lower`: if every issue yields at least `r₀ ≥ 0` in the realised state and the tranche rate is at
      least `g₀ ≥ 0`, the dividend is at least `g₀ r₀ min(k₀, ΣS / Q̄)`.
(iii) `savings_lower`: along the gated path every household's savings stay at least `m`, if they start there and
      `m ≤ λ₀ (1 − τ) ι` (income floor `ι`, saving-rule floor `λ₀`).
(iv)  `primitive_floor`: hence the fund never falls below `min(B₀, d / (1 − (1 − ρ)(1 − κ)))` with the explicit
      `d = g₀ r₀ min(k₀, m / Q̄) > 0`; `primitive_income_floor`: reserve income keeps the matching positive floor.

Sharp in one direction (788 (iv), `dividend_zero_of_fail`): if every project fails in the realised state the
dividend is zero, so `r₀ > 0` in every state cannot be dropped in general. The floor needs output from EVERY issue
in every state because the equilibrium may put all the volume on the issue that fails; `r₀ > 0` is assumed, not
derived. Also assumed: a positive income floor `ι` (754b's `Inc ≥ 0` is strengthened to `Inc ≥ ι > 0`). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace DividendFloor
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Volume lower bound at a date-equilibrium. -/
theorem volume_lower {A : Type*} [Fintype A] {θ K c q : A → ℝ} {u : Hh → A → ℝ} {S : Hh → ℝ}
    (hθ : ∀ j, 0 < θ j) {k0 Qb : ℝ} (hQ : 0 < Qb) (hk : ∀ j, k0 ≤ K j) (hQb : ∀ j, c j + K j / θ j ≤ Qb)
    (hF : Feas K u) (hcl : ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j))
    (hb : ∀ h, ∑ j, q j * u h j = S h) :
    min k0 ((∑ h, S h) / Qb) ≤ ∑ j, ∑ h, u h j := by
  have hV0 : ∀ j, 0 ≤ ∑ h, u h j := fun j => sum_nonneg fun h _ => hF.1 h j
  by_cases hcap : ∃ j, K j ≤ ∑ h, u h j
  · obtain ⟨j, hj⟩ := hcap
    have := single_le_sum (fun i _ => hV0 i) (mem_univ j)
    exact (min_le_left _ _).trans (by linarith [hk j])
  · push Not at hcap
    have hper : ∀ j, q j * ∑ h, u h j ≤ Qb * ∑ h, u h j := by
      intro j
      rcases (hV0 j).lt_or_eq with hpos | hz
      · apply mul_le_mul_of_nonneg_right _ (hV0 j)
        have hc := hcl j
        unfold supplyC at hc
        have hlt := hcap j
        have hne : min (θ j * max (q j - c j) 0) (K j) ≠ K j := by rw [← hc]; exact ne_of_lt hlt
        have hmin : min (θ j * max (q j - c j) 0) (K j) = θ j * max (q j - c j) 0 := by
          rcases min_choice (θ j * max (q j - c j) 0) (K j) with h | h
          · exact h
          · exact absurd h hne
        rw [hmin] at hc
        have hmx : 0 < max (q j - c j) 0 := by
          by_contra hle; push Not at hle
          have : θ j * max (q j - c j) 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hθ j).le hle
          linarith
        have hmq : max (q j - c j) 0 = q j - c j := by
          rcases max_choice (q j - c j) 0 with h | h
          · exact h
          · rw [h] at hmx; exact absurd hmx (lt_irrefl 0)
        rw [hmq] at hc
        have hK : θ j * (q j - c j) < K j := by linarith
        have : q j - c j < K j / θ j := by rw [lt_div_iff₀ (hθ j)]; linarith
        linarith [hQb j]
      · rw [← hz]; simp
    have hsum : ∑ h, S h = ∑ j, q j * ∑ h, u h j := by
      rw [← sum_congr rfl fun h _ => hb h, sum_comm]
      exact sum_congr rfl fun j _ => by rw [mul_sum]
    have : ∑ h, S h ≤ Qb * ∑ j, ∑ h, u h j := by
      rw [hsum, mul_sum]; exact sum_le_sum fun j _ => hper j
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hQ]; linarith

/-- (ii) Dividend lower bound. -/
omit [Fintype Sx] [Fintype J] in
theorem dividend_lower {A : Finset J} {g : J → ℝ} {R : Sx → A → ℝ} {u : Hh → A → ℝ} {s : Sx}
    {g0 r0 : ℝ} (hg0 : 0 ≤ g0) (hr0 : 0 ≤ r0) (hg : ∀ j, g0 ≤ g j) (hR : ∀ i, r0 ≤ R s i)
    (hu : ∀ h i, 0 ≤ u h i) : g0 * r0 * ∑ i, ∑ h, u h i ≤ div g R s u := by
  unfold div
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hV : 0 ≤ ∑ h, u h i := sum_nonneg fun h _ => hu h i
  apply mul_le_mul_of_nonneg_right _ hV
  exact mul_le_mul (hg i) (hR i) hr0 (hg0.trans (hg i))

/-- The date's dividend is at least `g₀ r₀ min(k₀, ΣS / Q̄)` (primitive form). -/
theorem dividend_primitive {A : Finset J} {θ K c : A → ℝ} {π : Hh → Sx → ℝ} {R : Sx → A → ℝ} {y S : Hh → ℝ}
    {x : (Hh → ℝ) × (A → ℝ) × (Hh → A → ℝ)} (hx : IsEq θ K c π R y S x) (hθ : ∀ j, 0 < θ j)
    {k0 Qb g0 r0 : ℝ} (hQ : 0 < Qb) (hk : ∀ j, k0 ≤ K j) (hQb : ∀ j, c j + K j / θ j ≤ Qb)
    (hg0 : 0 ≤ g0) (hr0 : 0 ≤ r0) {g : J → ℝ} (hg : ∀ j, g0 ≤ g j) {s : Sx} (hR : ∀ i, r0 ≤ R s i) :
    g0 * r0 * min k0 ((∑ h, S h) / Qb) ≤ div g R s x.2.2 := by
  obtain ⟨-, hF, -, -, -, hcl, hb⟩ := hx
  have hV := volume_lower hθ hQ hk hQb hF hcl hb
  have := dividend_lower (s := s) hg0 hr0 hg hR hF.1
  have := mul_le_mul_of_nonneg_left hV (mul_nonneg hg0 hr0)
  linarith

variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

/-- One executed date keeps every household's savings at least `m`. -/
theorem nS_lower (hr : Ok r) {p : FSt Hh J} (hB : 0 < p.2) {ξ : Ξ} {s : Sx} {Wv : Hh → ℝ} {V : J → ℝ}
    {ι lam0 : ℝ} (hι : 0 ≤ ι) (hlam : 0 ≤ lam0) (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h)
    (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s) (h : Hh) : lam0 * ((1 - r.τ) * ι) ≤ nS r p ξ s Wv V h := by
  unfold nS res
  have hy := (yF_pos hr hB h).le
  have hc := cl_nonneg (ξ := ξ) (s := s) (Wv := Wv) (V := V) hr hB h
  have h1 : 0 ≤ 1 - r.τ := by linarith [hr.hτ1]
  have hres : ι ≤ r.Inc p ξ s Wv V h + yF r p.2 h + cl r p ξ s Wv V h := by
    linarith [hInc p ξ s Wv V h]
  have h2 : (1 - r.τ) * ι ≤ (1 - r.τ) * (r.Inc p ξ s Wv V h + yF r p.2 h + cl r p ξ s Wv V h) :=
    mul_le_mul_of_nonneg_left hres h1
  exact mul_le_mul (hLam p ξ s) h2 (mul_nonneg h1 hι) ((hlam).trans (hLam p ξ s))

/-- (iii) Savings floor along the gated path. -/
theorem savings_lower [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    {ι lam0 m : ℝ} (hι : 0 ≤ ι) (hlam : 0 ≤ lam0) (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h)
    (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) (h : Hh) :
    m ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).1.1 h := by
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  induction t generalizing h with
  | zero => exact hS0 h
  | succ n ih =>
      rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
      · obtain ⟨x, -, hx⟩ := hs
        rw [hx]
        exact hm.trans (nS_lower hr (hok n).2 hι hlam hInc hLam h)
      · rw [he]; exact ih h

/-- (iv) The fund floor with a dividend derived from primitives. -/
theorem primitive_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 r0 ι lam0 m : ℝ} (hQ : 0 < Qb) (hg0 : 0 ≤ g0) (hr0 : 0 ≤ r0) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) (t : ℕ) :
    min p0.2 (g0 * r0 * min k0 (m / Qb) / (1 - (1 - r.ρ) * (1 - r.κ)))
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ t).2 := by
  have hg : ∀ p ξ j, 0 ≤ g p ξ j := fun p ξ j => hg0.trans (hgf p ξ j)
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  set d := g0 * r0 * min k0 (m / Qb)
  set c := (1 - r.ρ) * (1 - r.κ)
  have hc0 : 0 < c := factor_pos hr
  have hc1 : c < 1 := by
    have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
    have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
    have h3 : 1 - r.ρ < 1 := by linarith [hr.hρ0]
    calc c = (1 - r.ρ) * (1 - r.κ) := rfl
      _ < 1 * (1 - r.κ) := mul_lt_mul_of_pos_right h3 h4
      _ ≤ 1 := by linarith
  set L := min p0.2 (d / (1 - c))
  have hL : (1 - c) * L ≤ d := by
    have := min_le_right p0.2 (d / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * (d / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = d := by field_simp
  -- the date's dividend is at least `d` at every reached state
  have hdiv : ∀ n (x : (Hh → ℝ) × (Av (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.1 → ℝ) ×
      (Hh → Av (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.1 → ℝ)),
      IsEq (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).θ
        (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).K
        (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).c
        (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).π
        (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).R
        (yF r (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2)
        (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.1 x →
      d ≤ div (g (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n) (ξ n))
        (P _ (ξ n) (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).1.2.2).R (σ n) x.2.2 := by
    intro n x hx
    set p := GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n
    have hD := dividend_primitive (A := Av p.1.2.1) hx (P p.1.2.1 (ξ n) p.1.2.2).hθ hQ
      (hk p.1.2.1 (ξ n) p.1.2.2) (hQb p.1.2.1 (ξ n) p.1.2.2) hg0 hr0
      (hgf p (ξ n)) (s := σ n) (fun i => hRf p.1.2.1 (ξ n) p.1.2.2 (σ n) i)
    obtain ⟨h0⟩ := ‹Nonempty Hh›
    have hS := savings_lower hAv P hr hg hι hlam hInc hLam hm cert hp0 hS0 ξ σ n
    have hsum : m ≤ ∑ h, p.1.1 h :=
      (hS h0).trans (single_le_sum (fun h _ => (hm0.trans (hS h))) (mem_univ h0))
    have hmin : min k0 (m / Qb) ≤ min k0 ((∑ h, p.1.1 h) / Qb) :=
      min_le_min_left _ (div_le_div_of_nonneg_right hsum hQ.le)
    have := mul_le_mul_of_nonneg_left hmin (mul_nonneg hg0 hr0)
    linarith
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
      · obtain ⟨x, hx, -, hB⟩ := return_lower hr hg (hok n) hs
        have := hdiv n x hx
        have h2 := mul_le_mul_of_nonneg_left ih hc0.le
        linarith
      · rw [he]; exact ih

/-- The derived dividend is strictly positive under the primitive conditions. -/
theorem primitive_d_pos {k0 Qb g0 r0 m : ℝ} (hk0 : 0 < k0) (hQ : 0 < Qb) (hg0 : 0 < g0) (hr0 : 0 < r0)
    (hm : 0 < m) : 0 < g0 * r0 * min k0 (m / Qb) :=
  mul_pos (mul_pos hg0 hr0) (lt_min hk0 (div_pos hm hQ))

/-- A savings level `m > 0` meeting the floor exists whenever `ι, λ₀ > 0` and the start is admissible. -/
theorem m_exists [Nonempty Hh] (hr : Ok r) {ι lam0 : ℝ} (hι : 0 < ι) (hlam : 0 < lam0) {p0 : FSt Hh J}
    (hp0 : FOk p0) : ∃ m, 0 < m ∧ m ≤ lam0 * ((1 - r.τ) * ι) ∧ ∀ h, m ≤ p0.1.1 h := by
  obtain ⟨h0⟩ := ‹Nonempty Hh›
  set s0 := univ.inf' ⟨h0, mem_univ h0⟩ p0.1.1 with hs0def
  have hs0 : 0 < s0 := by
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf' (s := univ) ⟨h0, mem_univ h0⟩ p0.1.1
    rw [hs0def, hb]; exact hp0.1.1 b
  refine ⟨min s0 (lam0 * ((1 - r.τ) * ι)), lt_min hs0 (mul_pos hlam (mul_pos (by linarith [hr.hτ1]) hι)),
    min_le_right _ _, fun h => (min_le_left _ _).trans (Finset.inf'_le _ (mem_univ h))⟩

#print axioms DividendFloor.volume_lower
#print axioms DividendFloor.dividend_lower
#print axioms DividendFloor.dividend_primitive
#print axioms DividendFloor.nS_lower
#print axioms DividendFloor.savings_lower
#print axioms DividendFloor.primitive_floor
#print axioms DividendFloor.primitive_d_pos
#print axioms DividendFloor.m_exists

end DividendFloor

end
