import RecurrentFloor

/-! Stage 798 (draft): the expected reserve floor under random shocks, including i.i.d. shocks with joint failure.

796 needs a productive executed date in every window of `k` dates. Under i.i.d. shocks with positive joint-failure
probability that fails almost surely (long failure runs occur). Here the floor is taken in expectation instead.

(i)   `exp_floor`: on any probability space, if every date keeps the share `c ∈ [0, 1)` of the balance and adds `d`
      on an event `G_t` of probability at least `p`, then `E[B_t] ≥ min(E[B₀], p d / (1 − c))` for every `t`.
      Only linearity of expectation is used: no independence, no stationarity.
(ii)  `path_step`: along every gated path of the funded cycle (788 with 792's primitives), each date's fund is at
      least `c B` plus `d = g₀ r̄ min(k₀, m/Q̄)` if the date is productive (`r₀(σ_t) ≥ r̄`) and certified, and at
      least `c B` otherwise (joint failure, or held).
(iii) `expected_floor`: with shock paths drawn from any probability law under which date `t` is productive and
      certified with probability at least `p`, the expected fund never falls below
      `min(E[B₀], p d / (1 − (1 − ρ)(1 − κ)))`. With `p > 0` this floor is positive and does not decay. This covers
      i.i.d. shocks, where `p` can be taken as the probability of a productive state when certification always
      succeeds.

Not claimed: a floor that holds path by path or with probability one (false under i.i.d. joint failure, see 796);
measurability and integrability of the fund along random paths are assumed, not derived from the gating rule. -/
noncomputable section
open scoped BigOperators
open Set Finset MeasureTheory
open scoped Classical

namespace ExpectedFloor
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DividendFloor RecurrentFloor

/-- (i) The expected floor for a randomly replenished balance. -/
theorem exp_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {G : ℕ → Set Ω} {c d p : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hint : ∀ t, Integrable (B t) μ) (hG : ∀ t, MeasurableSet (G t))
    (hstep : ∀ t ω, c * B t ω + (G t).indicator (fun _ => d) ω ≤ B (t + 1) ω)
    (hp : ∀ t, p ≤ μ.real (G t)) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c)) ≤ ∫ ω, B t ω ∂μ := by
  have hrec : ∀ n, c * ∫ ω, B n ω ∂μ + p * d ≤ ∫ ω, B (n + 1) ω ∂μ := by
    intro n
    have hi1 : Integrable (fun ω => c * B n ω) μ := (hint n).const_mul c
    have hi2 : Integrable (fun ω => (G n).indicator (fun _ => d) ω) μ := (integrable_const d).indicator (hG n)
    have hm : ∫ ω, (c * B n ω + (G n).indicator (fun _ => d) ω) ∂μ ≤ ∫ ω, B (n + 1) ω ∂μ :=
      integral_mono (hi1.add hi2) (hint (n + 1)) (fun ω => hstep n ω)
    rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_const d (hG n), smul_eq_mul] at hm
    have := mul_le_mul_of_nonneg_right (hp n) hd
    linarith
  set L := min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c))
  have hL : (1 - c) * L ≤ p * d := by
    have := min_le_right (∫ ω, B 0 ω ∂μ) (p * d / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * (p * d / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = p * d := by field_simp
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      have h1 := hrec n
      have h2 := mul_le_mul_of_nonneg_left ih hc0
      linarith

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype J] in
/-- (ii) One date of a gated path: keep the share `c`, add `d` on productive certified dates. -/
theorem path_step [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m : ℝ} {r0 : Sx → ℝ} (hk00 : 0 ≤ k0) (hQ : 0 < Qb) (hg0 : 0 ≤ g0)
    (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) (n : ℕ) :
    (1 - r.ρ) * (1 - r.κ) * (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2
      + (if rbar ≤ r0 (σ n) ∧ cert (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n) (ξ n) (σ n)
          then g0 * rbar * min k0 (m / Qb) else 0)
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ (n + 1)).2 := by
  have hg : ∀ p ξ j, 0 ≤ g p ξ j := fun p ξ j => hg0.trans (hgf p ξ j)
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  obtain ⟨hc0, hc1⟩ := c_bounds hr
  rcases hst n with ⟨-, hs⟩ | ⟨hnc, he⟩
  · obtain ⟨x, hx, hD0, hB⟩ := return_lower hr hg (hok n) hs
    split_ifs with hgood
    · set p := GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n
      have hD := dividend_primitive (A := Av p.1.2.1) hx (P p.1.2.1 (ξ n) p.1.2.2).hθ hQ
        (hk p.1.2.1 (ξ n) p.1.2.2) (hQb p.1.2.1 (ξ n) p.1.2.2) hg0 (hr0 (σ n))
        (hgf p (ξ n)) (s := σ n) (fun j => hRf p.1.2.1 (ξ n) p.1.2.2 (σ n) j)
      have hS : ∀ h, m ≤ p.1.1 h := fun h =>
        savings_lower hAv P hr hg hι hlam hInc hLam hm cert hp0 hS0 ξ σ n h
      obtain ⟨h0⟩ := ‹Nonempty Hh›
      have hsum : m ≤ ∑ h, p.1.1 h :=
        (hS h0).trans (single_le_sum (fun h _ => hm0.trans (hS h)) (mem_univ h0))
      have hmin : min k0 (m / Qb) ≤ min k0 ((∑ h, p.1.1 h) / Qb) :=
        min_le_min_left _ (div_le_div_of_nonneg_right hsum hQ.le)
      have h3 : g0 * rbar * min k0 (m / Qb) ≤ g0 * r0 (σ n) * min k0 ((∑ h, p.1.1 h) / Qb) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgood.1 hg0) hmin
          (le_min hk00 (div_nonneg hm0 hQ.le)) (mul_nonneg hg0 (hr0 (σ n)))
      linarith
    · linarith
  · rw [ite_eq_right (fun h => hnc h.2), he, add_zero]
    exact mul_le_of_le_one_left (hok n).2.le hc1

omit [Fintype J] in
/-- (iii) The expected fund floor under any shock law. -/
theorem expected_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m p : ℝ} {r0 : Sx → ℝ} (hk00 : 0 ≤ k0) (hQ : 0 < Qb) (hg0 : 0 ≤ g0)
    (hrbar : 0 ≤ rbar) (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℕ → Ξ) (σ : Ω → ℕ → Sx)
    (hint : ∀ t, Integrable (fun ω => (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t).2) μ)
    (hG : ∀ t, MeasurableSet {ω | rbar ≤ r0 (σ ω t) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t) (ξ ω t) (σ ω t)})
    (hp : ∀ t, p ≤ μ.real {ω | rbar ≤ r0 (σ ω t) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t) (ξ ω t) (σ ω t)}) (t : ℕ) :
    min (∫ ω, (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) 0).2 ∂μ)
        (p * (g0 * rbar * min k0 (m / Qb)) / (1 - (1 - r.ρ) * (1 - r.κ)))
      ≤ ∫ ω, (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t).2 ∂μ := by
  obtain ⟨hc0, hc1⟩ := c_bounds hr
  have hc1' : (1 - r.ρ) * (1 - r.κ) < 1 := by
    have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
    have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
    nlinarith [hr.hρ0]
  have hd : 0 ≤ g0 * rbar * min k0 (m / Qb) :=
    mul_nonneg (mul_nonneg hg0 hrbar) (le_min hk00 (div_nonneg hm0 hQ.le))
  refine exp_floor μ hc0.le hc1' hd hint hG (fun n ω => ?_) hp t
  have := path_step (rbar := rbar) hAv P hr hk00 hQ hg0 hr0 hι hlam hk hQb hRf hgf hInc hLam hm0 hm cert hp0
    hS0 (ξ ω) (σ ω) n
  rw [Set.indicator_apply]
  simpa only [Set.mem_ofPred_eq] using this

#print axioms ExpectedFloor.exp_floor
#print axioms ExpectedFloor.path_step
#print axioms ExpectedFloor.expected_floor

end ExpectedFloor

end
