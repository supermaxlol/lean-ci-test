import StationaryDependent
import KnifeErgodic
import UnequalGrowth

/-! Stage 642 (draft): the exact long-run growth rate with state-varying output and incomplete pooling.

Stage 522 (`UnequalGrowth`) proved the exact rate `log λ` only when output per unit is the same in every state, and
otherwise only the bounds `β_min (w + σ₀) ≤ factor ≤ β_max (w + σ₀)`, noting that "the exact rate is then a growth
rate of a product of random matrices". Here that rate is identified.

Savings follow `S_{n+1} k = g_s k · S_n k + e_s k · ∑ S_n` in state `s = ω n` (stage 522's step, `link522`, with
`g_s = own` and `e_s = common`). The share vector `x_n = S_n / ∑ S_n` then follows stage 531's `next`
(`share_step`), and the total grows by `Γ_s(x_n) = ∑_k (x_n k g_s k + e_s k)` (`tot_step`).

(i)   `rate_gap` (every path, any dependence): with `X` the stationary share process of stage 640,
      `(log ∑ S_n − ∑_{t<n} log Γ_{ω t}(X_t)) / n → 0`. The error is bounded by a constant, by share forgetting
      (stage 611/640) and the Lipschitz bound `logΓ_close`.
(ii)  `average_ae`: if the state sequence is stationary and ergodic, `(1/n) ∑_{t<n} log Γ_{ω t}(X_t) → Λ` a.s.,
      `Λ = E[log Γ_{ω 0}(X_0)]` (stage 635's ergodic theorem; `log Γ` is bounded).
(iii) `growth_rate`: hence, almost surely, EVERY savings path from shares above the floor grows at the exact rate
      `log(∑ S_n) / n → Λ`, the same for every starting distribution.

So the open "growth rate of a product of random matrices" is the top Lyapunov exponent of the matrices
`diag(g_s) + e_s 1ᵀ`, and it equals the stationary expectation `Λ`. Measurability of `ω ↦ log Γ_{ω 0}(X_0)` is
assumed (routine). Shares are above the floor `ε / D` from time 1 on in any case (612 `next_floor`).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace RandomGrowthRate
open ShareDynamics StationaryShares StationaryDependent

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [Nonempty A]
variable {g e : A → H → ℝ} {G ε D : ℝ}

/-- The growth factor of the total in state `a` at shares `x`. -/
def Γ (g e : A → H → ℝ) (a : A) (x : H → ℝ) : ℝ := ∑ k, raw x (g a) (e a) k

/-- The total. -/
def tot (S : ℕ → H → ℝ) (n : ℕ) : ℝ := ∑ i, S n i

/-- The shares. -/
def sh (S : ℕ → H → ℝ) (n : ℕ) : H → ℝ := fun k => S n k / tot S n

section Path
variable {ω : ℤ → A} {S : ℕ → H → ℝ} (hS : ∀ n k, 0 < S n k)
  (hstep : ∀ (n : ℕ) k, S (n + 1) k = g (ω n) k * S n k + e (ω n) k * ∑ i, S n i)
include hS

theorem tot_pos (n : ℕ) : 0 < tot S n := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact lt_of_lt_of_le (hS n h) (single_le_sum (fun k _ => (hS n k).le) (mem_univ h))

theorem sh_nonneg (n : ℕ) (k : H) : 0 ≤ sh S n k := div_nonneg (hS n k).le (tot_pos hS n).le

theorem sh_sum (n : ℕ) : ∑ k, sh S n k = 1 := by
  unfold sh
  rw [← sum_div]
  exact div_self (tot_pos hS n).ne'

include hstep

omit [Nonempty A] in
theorem raw_eq (n : ℕ) (k : H) : raw (sh S n) (g (ω n)) (e (ω n)) k = S (n + 1) k / tot S n := by
  have ht := (tot_pos hS n).ne'
  unfold raw sh
  rw [hstep n k]
  unfold tot at ht ⊢
  field_simp

omit [Nonempty A] in
theorem tot_step (n : ℕ) : tot S (n + 1) = tot S n * Γ g e (ω n) (sh S n) := by
  have ht := (tot_pos hS n).ne'
  unfold Γ
  rw [sum_congr rfl fun k _ => raw_eq hS hstep n k, ← sum_div]
  show tot S (n + 1) = tot S n * (tot S (n + 1) / tot S n)
  field_simp

omit [Nonempty A] in
/-- The shares follow stage 531's dynamics. -/
theorem share_step (n : ℕ) : sh S (n + 1) = next (sh S n) (g (ω n)) (e (ω n)) := by
  have ht := (tot_pos hS n).ne'
  have ht' := (tot_pos hS (n + 1)).ne'
  funext k
  unfold next
  rw [raw_eq hS hstep n k]
  have hΓ : ∑ j, raw (sh S n) (g (ω n)) (e (ω n)) j = tot S (n + 1) / tot S n := by
    rw [sum_congr rfl fun j _ => raw_eq hS hstep n j, ← sum_div]; rfl
  rw [hΓ]
  show S (n + 1) k / tot S (n + 1) = _
  field_simp

omit [Nonempty A] in
theorem log_tot (n : ℕ) :
    Real.log (tot S n) = Real.log (tot S 0) + ∑ t ∈ range n, Real.log (Γ g e (ω t) (sh S t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hΓ : 0 < Γ g e (ω n) (sh S n) := by
      have := tot_step hS hstep n
      have h1 := tot_pos hS (n + 1)
      rw [this] at h1
      exact pos_of_mul_pos_right h1 (tot_pos hS n).le
    rw [tot_step hS hstep n, Real.log_mul (tot_pos hS n).ne' hΓ.ne', ih, sum_range_succ]
    ring

end Path

omit [Nonempty A] in
/-- The growth factor is at least `ε`. -/
theorem Γ_ge (hb : Bounds g e G ε D) {x : H → ℝ} (hx : ∀ h, 0 ≤ x h) (a : A) : ε ≤ Γ g e a x := by
  obtain ⟨h0⟩ := ‹Nonempty H›
  unfold Γ raw
  calc ε ≤ e a h0 := hb.he a h0
    _ ≤ ∑ k, e a k := single_le_sum (fun k _ => hb.hε.le.trans (hb.he a k)) (mem_univ h0)
    _ ≤ ∑ k, (x k * g a k + e a k) :=
        sum_le_sum fun k _ => le_add_of_nonneg_left (mul_nonneg (hx k) (hb.hg a k))

omit [Nonempty H] [Nonempty A] in
/-- The growth factor is at most `D`. -/
theorem Γ_le (hb : Bounds g e G ε D) {x : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hx1 : ∑ k, x k = 1) (a : A) :
    Γ g e a x ≤ D := by
  unfold Γ raw
  rw [sum_add_distrib]
  refine le_trans ?_ (hb.hD a)
  refine add_le_add (sum_le_sum fun k _ => ?_) le_rfl
  have hk : x k ≤ 1 := by
    rw [← hx1]; exact single_le_sum (fun j _ => hx j) (mem_univ k)
  exact mul_le_of_le_one_left (hb.hg a k) hk

omit [Nonempty A] in
/-- Lipschitz bound for `log Γ` in the shares. -/
theorem logΓ_close (hb : Bounds g e G ε D) {x y : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hy : ∀ h, 0 ≤ y h) (a : A) :
    |Real.log (Γ g e a x) - Real.log (Γ g e a y)| ≤ G / ε * ∑ k, |x k - y k| := by
  set u := Γ g e a x with hu
  set v := Γ g e a y with hv
  have hu' : ε ≤ u := Γ_ge hb hx a
  have hv' : ε ≤ v := Γ_ge hb hy a
  have hu0 : 0 < u := hb.hε.trans_le hu'
  have hv0 : 0 < v := hb.hε.trans_le hv'
  have hdiff : |u - v| ≤ G * ∑ k, |x k - y k| := by
    have e1 : u - v = ∑ k, (x k - y k) * g a k := by
      rw [hu, hv]; unfold Γ raw
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e1, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hb.hg a k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb.hgG a k) (abs_nonneg _)
  have key : ∀ p q : ℝ, 0 < p → ε ≤ q → Real.log p - Real.log q ≤ |p - q| / ε := by
    intro p q hp hq
    have hq0 : 0 < q := hb.hε.trans_le hq
    rw [← Real.log_div hp.ne' hq0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq0)).trans ?_
    rw [div_sub_one hq0.ne']
    calc (p - q) / q ≤ |p - q| / q := div_le_div_of_nonneg_right (le_abs_self _) hq0.le
      _ ≤ |p - q| / ε := div_le_div_of_nonneg_left (abs_nonneg _) hb.hε hq
  have h1 := key u v hu0 hv'
  have h2 := key v u hv0 hu'
  rw [abs_sub_comm v u] at h2
  have h3 : |u - v| / ε ≤ G / ε * ∑ k, |x k - y k| := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hdiff hb.hε.le
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- (i) On every path, the log total minus the stationary sum stays bounded, so divided by `n` it vanishes. -/
theorem rate_gap (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    (ω : ℤ → A) {S : ℕ → H → ℝ} (hS : ∀ n k, 0 < S n k)
    (hstep : ∀ (n : ℕ) k, S (n + 1) k = g (ω n) k * S n k + e (ω n) k * ∑ i, S n i)
    (hφ0 : ∀ h, ε / D ≤ sh S 0 h) :
    Tendsto (fun n : ℕ => (Real.log (tot S n)
      - ∑ t ∈ range n, Real.log (Γ g e (ω t) (X g e x₀ ω t))) / n) atTop (𝓝 0) := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  set θ := G / (G + ε) with hθ
  set C0 := 1 / (ε / D) ^ 2 - 1 with hC0
  have hXs := X_simplex hb hxφ hx1 ω
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hfc : ∀ (n : ℕ) (h : H), |sh S n h - X g e x₀ ω n h| ≤ θ ^ n * C0 :=
    fun n h => forward_close hb hxφ hx1 ω hφ0 (sh_sum hS 0) (share_step hS hstep) n h
  have hC0n : 0 ≤ C0 := by
    have := (abs_nonneg _).trans (hfc 0 (Classical.arbitrary H))
    rwa [pow_zero, one_mul] at this
  have hG : 0 ≤ G := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (hb.hg a (Classical.arbitrary H)).trans (hb.hgG a _)
  set K := G / ε * (Fintype.card H * C0) with hK
  have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hG hb.hε.le) (mul_nonneg (Nat.cast_nonneg _) hC0n)
  have hterm : ∀ t : ℕ, |Real.log (Γ g e (ω t) (sh S t)) - Real.log (Γ g e (ω t) (X g e x₀ ω t))|
      ≤ K * θ ^ t := by
    intro t
    refine (logΓ_close hb (sh_nonneg hS t) (fun h => hφ.le.trans ((hXs t).1 h)) _).trans ?_
    have hs : ∑ k, |sh S t k - X g e x₀ ω t k| ≤ Fintype.card H * (θ ^ t * C0) := by
      calc ∑ k, |sh S t k - X g e x₀ ω t k| ≤ ∑ _k : H, θ ^ t * C0 := sum_le_sum fun k _ => hfc t k
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc G / ε * ∑ k, |sh S t k - X g e x₀ ω t k| ≤ G / ε * (Fintype.card H * (θ ^ t * C0)) :=
          mul_le_mul_of_nonneg_left hs (div_nonneg hG hb.hε.le)
      _ = K * θ ^ t := by rw [hK]; ring
  set B := |Real.log (tot S 0)| + K / (1 - θ) with hB
  have hbound : ∀ n : ℕ, |Real.log (tot S n) - ∑ t ∈ range n, Real.log (Γ g e (ω t) (X g e x₀ ω t))| ≤ B := by
    intro n
    have e1 : Real.log (tot S n) - ∑ t ∈ range n, Real.log (Γ g e (ω t) (X g e x₀ ω t))
        = Real.log (tot S 0) + ∑ t ∈ range n, (Real.log (Γ g e (ω t) (sh S t))
          - Real.log (Γ g e (ω t) (X g e x₀ ω t))) := by
      rw [log_tot hS hstep n, sum_sub_distrib]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ range n, |Real.log (Γ g e (ω t) (sh S t)) - Real.log (Γ g e (ω t) (X g e x₀ ω t))|
        ≤ ∑ t ∈ range n, K * θ ^ t := sum_le_sum fun t _ => hterm t
      _ = K * ∑ t ∈ range n, θ ^ t := by rw [mul_sum]
      _ ≤ K * (θ ^ 0 / (1 - θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          rw [range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one hθ0 hθ1
      _ = K / (1 - θ) := by rw [pow_zero]; ring
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat B)
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg n)

/-! (ii) The ergodic average along the stationary share process. -/

omit [Nonempty A] in
lemma T_iter (t : ℕ) (ω : ℤ → A) (i : ℤ) : (T^[t] ω) i = ω (i + t) := by
  induction t generalizing ω with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    show ω (i + t + 1) = ω (i + ((t + 1 : ℕ) : ℤ))
    congr 1; push_cast; ring

omit [Nonempty A] in
lemma past_iter (t : ℕ) (ω : ℤ → A) : past (T^[t] ω) 0 = past ω t := by
  funext i
  show (T^[t] ω) (0 - 1 - i) = ω (t - 1 - i)
  rw [T_iter]; congr 1; ring

/-- The stationary log growth factor at time `0`. -/
def φ (g e : A → H → ℝ) (x₀ : H → ℝ) (ω : ℤ → A) : ℝ := Real.log (Γ g e (ω 0) (X g e x₀ ω 0))

omit [Nonempty H] [Nonempty A] in
lemma φ_iter (x₀ : H → ℝ) (t : ℕ) (ω : ℤ → A) :
    φ g e x₀ (T^[t] ω) = Real.log (Γ g e (ω t) (X g e x₀ ω t)) := by
  unfold φ X
  rw [past_iter, T_iter, zero_add]

theorem average_ae [MeasurableSpace A] {μ : Measure (ℤ → A)} [IsProbabilityMeasure μ]
    (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    (herg : Ergodic T μ) (hm : AEStronglyMeasurable (φ g e x₀) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ t ∈ range n, Real.log (Γ g e (ω t) (X g e x₀ ω t))) / n) atTop
      (𝓝 (∫ ω, φ g e x₀ ω ∂μ)) := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hbd : ∀ ω, ‖φ g e x₀ ω‖ ≤ |Real.log ε| + |Real.log D| := by
    intro ω
    have hXs := X_simplex hb hxφ hx1 ω 0
    have hnn : ∀ h, 0 ≤ X g e x₀ ω 0 h := fun h => hφ.le.trans (hXs.1 h)
    have h1 := Γ_ge hb hnn (ω 0)
    have h2 := Γ_le hb hnn hXs.2 (ω 0)
    have hl1 := Real.log_le_log hb.hε h1
    have hl2 := Real.log_le_log (hb.hε.trans_le h1) h2
    rw [Real.norm_eq_abs, abs_le]
    unfold φ
    constructor
    · linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log D)]
    · linarith [le_abs_self (Real.log D), abs_nonneg (Real.log ε)]
  have hint : Integrable (φ g e x₀) μ := Integrable.of_bound hm _ (Eventually.of_forall hbd)
  filter_upwards [KnifeErgodic.ergodic_average herg hint] with ω hω
  refine hω.congr fun n => ?_
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun t _ => φ_iter x₀ t ω

/-- (iii) The exact long-run growth rate, almost surely, for every savings path. -/
theorem growth_rate [MeasurableSpace A] {μ : Measure (ℤ → A)} [IsProbabilityMeasure μ]
    (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    (herg : Ergodic T μ) (hm : AEStronglyMeasurable (φ g e x₀) μ) :
    ∀ᵐ ω ∂μ, ∀ S : ℕ → H → ℝ, (∀ n k, 0 < S n k) →
      (∀ (n : ℕ) k, S (n + 1) k = g (ω n) k * S n k + e (ω n) k * ∑ i, S n i) →
      (∀ h, ε / D ≤ sh S 0 h) →
      Tendsto (fun n : ℕ => Real.log (tot S n) / n) atTop (𝓝 (∫ ω, φ g e x₀ ω ∂μ)) := by
  filter_upwards [average_ae hb hxφ hx1 herg hm] with ω hω
  intro S hS hstep hφ0
  have h := (rate_gap hb hxφ hx1 ω hS hstep hφ0).add hω
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [← add_div, sub_add_cancel]

/-! Link to stage 522. -/

section Link
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth ExactGrowth UnequalGrowth
variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Stage 522's step is `S' = diag(own) S + common · ∑ S`. -/
theorem link522 [Nonempty Hh] {E : Economy Sx J Hh} {π : Sx → ℝ} (hcom : ∀ h, E.π h = π)
    {q0 X0 : J → ℝ} (e0 : UnitEq E π q0 X0) {S S' : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx}
    (h : GStep E S s S') (k : Hh) :
    S' k = own E (W E.R X0 s) k * S k + common E (W E.R X0 s) (unitSurplus E q0 X0) k * ∑ i, S i := by
  rw [step_formula hcom e0 hS h k]
  unfold own common
  ring

end Link

end RandomGrowthRate

end

#print axioms RandomGrowthRate.rate_gap
#print axioms RandomGrowthRate.average_ae
#print axioms RandomGrowthRate.growth_rate
#print axioms RandomGrowthRate.link522
