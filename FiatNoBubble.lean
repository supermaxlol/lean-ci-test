/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ForwardValuation
import OLGMoney

/-!
# Fiat money in an infinite horizon outside overlapping generations (Stage 1037)

Stage 369 (`OLGMoney`) gave fiat money a positive value in an overlapping-generations economy,
under the Samuelson condition. The roadmap asks whether fiat money can have positive value in
an infinite horizon outside that setting. The answer proved here is **NEGATIVE** in the stated
setting: with finitely many households who each price money by an Euler equation with equality
and each meet a transversality condition, an asset that pays nothing has price zero at every
date. A positive value is then proved only under a stated friction that acts as a dividend.

**Setting.** A price path `p_t` of an asset with dividend `d_t`. Discount factors `Q_t > 0`
(products of one-period marginal rates of substitution). The asset is priced when
`Q_t p_t = Q_{t+1} (p_{t+1} + d_{t+1})` at every date (`Prices`). The transversality condition
is `Q_t p_t → 0` (`TVC`). Fiat money is the case `d = 0`.

**Fundamental value.**

* `unroll`: `Q_t p_t = Σ_{k<n} Q_{t+k+1} d_{t+k+1} + Q_{t+n} p_{t+n}`.
* `tvc_shift`: transversality from date `0` gives it from every date.
* `fundamental`: with `d ≥ 0`, `Prices` and `TVC`, `Q_t p_t` is the sum of discounted
  dividends. There is no bubble term.

**No positive value of fiat money.**

* `no_bubble` (**NEGATIVE**): `d = 0`, `Prices`, `TVC` give `p_t = 0` at every date.
* `constant_not_priced`: with `Q_t = β^t`, `β < 1`, a positive constant price of fiat money
  violates the Euler equation. `euler_path`, `euler_path_not_tvc`: the only positive paths that
  meet it are `p_t = p_0 (1/β)^t`, and they violate transversality (`Q_t p_t = p_0`).
* `fiat_zero` (**NEGATIVE**): finitely many households `i`, each with its own discount factors
  `Q^i > 0` that price money (`Prices (Q i) p 0`), holdings `h^i_t` summing to a fixed stock
  `M > 0`, and each with its own transversality condition `Q^i_t p_t h^i_t → 0`. Then
  `p_t = 0` at every date. Households need not agree on discounting.
* `olg_contrast`: in Stage 369's economy positive value exists exactly under the Samuelson
  condition. There every household lives two periods, so the finite-household argument does not
  apply: infinitely many households hold money over time.

**Positive value under a stated friction** (**PARTIAL**).

* A liquidity service flow `ℓ_t` (standing for a cash-in-advance or money-in-utility friction,
  taken as a primitive) enters as a dividend. With `Q_t = β^t`: `prices_geom_iff` turns `Prices`
  into Stage 1036's recursion with dividend `β ℓ_{t+1}`.
* `service_value`: for `0 < β < 1` and bounded `ℓ`, every price path that meets `Prices` and
  `TVC` is Stage 1036's forward value of the service flow. `service_exists`: that value meets
  both.
* `constant_service`: a constant service `c` gives exactly the price `β c / (1 - β)` at every
  date, positive when `c > 0`.

Status: **NEGATIVE** for positive value of fiat money without frictions (finite households,
Euler equations with equality, individual transversality), **PROVED**. **PARTIAL** for positive
value: proved only when a service flow is supplied as a primitive.

**Not claimed here.** That transversality follows from household optimality in this setting
(Stage 297 derives it from position limits in a Lucas economy; it is a hypothesis here). Bubbles
under borrowing or short-sale constraints, where Euler equations hold as inequalities. Derivation
of the service flow from a cash-in-advance or money-in-utility model. Uncertainty.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace FiatNoBubble

/-- The asset with dividends `d` is priced at `p` under discount factors `Q`. -/
def Prices (Q p d : ℕ → ℝ) : Prop := ∀ t, Q t * p t = Q (t + 1) * (p (t + 1) + d (t + 1))

/-- The transversality condition. -/
def TVC (Q p : ℕ → ℝ) : Prop := Tendsto (fun t => Q t * p t) atTop (𝓝 0)

/-! ## Fundamental value -/

theorem unroll {Q p d : ℕ → ℝ} (h : Prices Q p d) (t n : ℕ) :
    Q t * p t = ∑ k ∈ range n, Q (t + k + 1) * d (t + k + 1) + Q (t + n) * p (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, h (t + n), show t + (n + 1) = t + n + 1 by ring]
    ring

theorem tvc_shift {Q p : ℕ → ℝ} (h : TVC Q p) (t : ℕ) :
    Tendsto (fun n => Q (t + n) * p (t + n)) atTop (𝓝 0) := by
  have := h.comp (tendsto_add_atTop_nat t)
  refine this.congr fun n => ?_
  simp [Function.comp, add_comm]

/-- **With transversality the price is the fundamental value.** -/
theorem fundamental {Q p d : ℕ → ℝ} (hQ : ∀ t, 0 < Q t) (hd : ∀ t, 0 ≤ d t)
    (h : Prices Q p d) (hT : TVC Q p) (t : ℕ) :
    HasSum (fun k => Q (t + k + 1) * d (t + k + 1)) (Q t * p t) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (hQ _).le (hd _))]
  have hlim := (tendsto_const_nhds (x := Q t * p t)).sub (tvc_shift hT t)
  rw [sub_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [unroll h t n]
  ring

/-! ## No positive value of fiat money -/

/-- **No bubble: fiat money priced with transversality is worth nothing.** -/
theorem no_bubble {Q p : ℕ → ℝ} (hQ : ∀ t, 0 < Q t) (h : Prices Q p fun _ => 0)
    (hT : TVC Q p) (t : ℕ) : p t = 0 := by
  have hc : ∀ n, Q (t + n) * p (t + n) = Q t * p t := fun n => by
    rw [unroll h t n]; simp
  have hlim := tvc_shift hT t
  simp only [hc] at hlim
  have h0 : Q t * p t = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (hQ t).ne'
  · exact h1

/-- **A positive constant price of fiat money violates the Euler equation.** -/
theorem constant_not_priced {β c : ℝ} (hβ1 : β < 1) (hc : 0 < c) :
    ¬ Prices (fun t => β ^ t) (fun _ => c) fun _ => 0 := by
  intro h
  have h0 := h 0
  simp only [pow_zero, one_mul, zero_add, pow_one, add_zero] at h0
  nlinarith

/-- The Euler path of fiat money: `p_t = p_0 (1/β)^t`. -/
theorem euler_path {β p0 : ℝ} (hβ0 : 0 < β) :
    Prices (fun t => β ^ t) (fun t => p0 * β⁻¹ ^ t) fun _ => 0 := by
  intro t
  simp only [add_zero, pow_succ]
  field_simp

/-- **Every Euler path is `p_0 (1/β)^t`, and a positive one violates transversality.** -/
theorem euler_path_not_tvc {β : ℝ} (hβ0 : 0 < β) {p : ℕ → ℝ}
    (h : Prices (fun t => β ^ t) p fun _ => 0) :
    (∀ t, p t = p 0 * β⁻¹ ^ t) ∧ (0 < p 0 → ¬ TVC (fun t => β ^ t) p) := by
  have hc : ∀ n, β ^ n * p n = p 0 := fun n => by
    have := unroll h 0 n
    simp only [zero_add, pow_zero, one_mul, mul_zero, sum_const_zero] at this
    exact this.symm
  refine ⟨fun t => ?_, fun hp hT => ?_⟩
  · have := hc t
    rw [inv_pow, ← this]
    field_simp
  · unfold TVC at hT
    simp only [hc] at hT
    exact hp.ne' (tendsto_nhds_unique tendsto_const_nhds hT)

/-- **Finitely many households: fiat money has zero value.** Each household prices money with
its own discount factors and meets its own transversality condition; the money stock is fixed
and positive. -/
theorem fiat_zero {I : Type*} [Fintype I] (Q : I → ℕ → ℝ) (p : ℕ → ℝ) (h : I → ℕ → ℝ)
    {M : ℝ} (hM : 0 < M) (hQ : ∀ i t, 0 < Q i t) (hP : ∀ i, Prices (Q i) p fun _ => 0)
    (hsum : ∀ t, ∑ i, h i t = M)
    (hT : ∀ i, Tendsto (fun t => Q i t * p t * h i t) atTop (𝓝 0)) (t : ℕ) : p t = 0 := by
  have hc : ∀ i n, Q i n * p n = Q i 0 * p 0 := fun i n => by
    have := unroll (hP i) 0 n
    simp only [zero_add, mul_zero, sum_const_zero] at this
    exact this.symm
  have hi : ∀ i, Tendsto (fun n => p 0 * h i n) atTop (𝓝 0) := fun i => by
    have := (hT i).div_const (Q i 0)
    rw [zero_div] at this
    refine this.congr fun n => ?_
    rw [hc i n]
    field_simp [(hQ i 0).ne']
  have hs := tendsto_finsetSum (s := univ) fun i _ => hi i
  simp only [sum_const_zero, ← mul_sum, hsum] at hs
  have h0 : p 0 * M = 0 := tendsto_nhds_unique tendsto_const_nhds hs
  have hp0 : p 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hM.ne'
  have hne : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have := hsum 0
    rw [Finset.univ_eq_empty, sum_empty] at this
    exact hM.ne' this.symm
  obtain ⟨i⟩ := hne
  have := hc i t
  rw [hp0, mul_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (hQ i t).ne'
  · exact h1

/-- **Contrast with overlapping generations** (Stage 369): there positive value exists exactly
under the Samuelson condition. -/
theorem olg_contrast (γ β G e1 e2 : ℝ) (u : ℝ → ℝ)
    (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (hγ : 0 < γ) (hβ : 0 < β) (hG : 0 < G)
    (he1 : 0 < e1) (he2 : 0 < e2) :
    (∃ m, OLGMoney.IsMonEq u β G e1 e2 m) ↔ OLGMoney.Samuelson γ β G e1 e2 :=
  OLGMoney.exists_iff γ β G e1 e2 u hu hγ hβ hG he1 he2

/-! ## Positive value under a stated friction -/

/-- With geometric discounting, pricing is Stage 1036's recursion with dividend `β ℓ_{t+1}`. -/
theorem prices_geom_iff {β : ℝ} (hβ0 : 0 < β) (p ℓ : ℕ → ℝ) :
    Prices (fun t => β ^ t) p ℓ ↔ ForwardValuation.Solves β (fun t => β * ℓ (t + 1)) p := by
  have hb : ∀ t, 0 < β ^ t := fun t => pow_pos hβ0 t
  constructor
  · intro h t
    have : β ^ t * p t = β ^ (t + 1) * (p (t + 1) + ℓ (t + 1)) := h t
    rw [pow_succ] at this
    have h2 : β ^ t * p t = β ^ t * (β * ℓ (t + 1) + β * p (t + 1)) := by rw [this]; ring
    have := mul_left_cancel₀ (hb t).ne' h2
    rw [this]
  · intro h t
    show β ^ t * p t = β ^ (t + 1) * (p (t + 1) + ℓ (t + 1))
    rw [h t, pow_succ]
    ring

/-- **With a bounded service flow, every price with transversality is the forward value of the
service.** -/
theorem service_value {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {ℓ p : ℕ → ℝ}
    (hℓ : ∀ t, |ℓ t| ≤ D) (h : Prices (fun t => β ^ t) p ℓ) (hT : TVC (fun t => β ^ t) p) :
    p = ForwardValuation.dsum β (fun t => β * ℓ (t + 1)) := by
  have hd : ∀ t, |β * ℓ (t + 1)| ≤ β * D := fun t => by
    rw [abs_mul, abs_of_pos hβ0]
    exact mul_le_mul_of_nonneg_left (hℓ _) hβ0.le
  have hs := (prices_geom_iff hβ0 p ℓ).1 h
  funext t
  have hsum := (ForwardValuation.dsum_summable hβ0.le hβ1 hd t).hasSum.tendsto_sum_nat
  have htail : Tendsto (fun n => β ^ n * p (t + n)) atTop (𝓝 0) := by
    have := (tvc_shift hT t).div_const (β ^ t)
    rw [zero_div] at this
    refine this.congr fun n => ?_
    rw [pow_add]
    field_simp [(pow_pos hβ0 t).ne']
  have hlim : Tendsto (fun n => ∑ k ∈ range n, β ^ k * (β * ℓ (t + k + 1))) atTop (𝓝 (p t)) := by
    have := (tendsto_const_nhds (x := p t)).sub htail
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [ForwardValuation.unroll hs t n]
    ring
  exact tendsto_nhds_unique hlim hsum

/-- The forward value of the service meets the pricing equation and transversality. -/
theorem service_exists {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {ℓ : ℕ → ℝ}
    (hℓ : ∀ t, |ℓ t| ≤ D) :
    Prices (fun t => β ^ t) (ForwardValuation.dsum β (fun t => β * ℓ (t + 1))) ℓ ∧
      TVC (fun t => β ^ t) (ForwardValuation.dsum β (fun t => β * ℓ (t + 1))) := by
  have hd : ∀ t, |β * ℓ (t + 1)| ≤ β * D := fun t => by
    rw [abs_mul, abs_of_pos hβ0]
    exact mul_le_mul_of_nonneg_left (hℓ _) hβ0.le
  refine ⟨(prices_geom_iff hβ0 _ ℓ).2 (ForwardValuation.dsum_solves hβ0.le hβ1 hd), ?_⟩
  have hb := ForwardValuation.dsum_abs_le hβ0.le hβ1 hd
  have hg : Tendsto (fun t => β ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hg' := hg.mul_const (β * D / (1 - β))
  rw [zero_mul] at hg'
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hg')
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hβ0 t)]
    exact mul_le_mul_of_nonneg_left (hb t) (pow_pos hβ0 t).le

/-- **A constant service flow `c` gives the price `β c / (1 - β)` at every date.** -/
theorem constant_service {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (p : ℕ → ℝ) :
    (Prices (fun t => β ^ t) p (fun _ => c) ∧ TVC (fun t => β ^ t) p) ↔
      p = fun _ => β * c / (1 - β) := by
  have hc : ∀ t, |(fun _ : ℕ => c) t| ≤ |c| := fun _ => le_refl _
  have hq : ForwardValuation.Solves β (fun t => β * (fun _ : ℕ => c) (t + 1))
      (fun _ => β * c / (1 - β)) := fun t => by
    have : (1 - β) ≠ 0 := by linarith
    field_simp
    ring
  have hqb : ∀ t, |(fun _ : ℕ => β * c / (1 - β)) t| ≤ |β * c / (1 - β)| := fun _ => le_refl _
  have hd : ∀ t, |β * (fun _ : ℕ => c) (t + 1)| ≤ β * |c| := fun t => by
    rw [abs_mul, abs_of_pos hβ0]
  have hval : (fun _ : ℕ => β * c / (1 - β)) =
      ForwardValuation.dsum β (fun t => β * (fun _ : ℕ => c) (t + 1)) :=
    (ForwardValuation.exists_unique_bounded hβ0.le hβ1 hd).2 _ _ hqb hq
  constructor
  · rintro ⟨h, hT⟩
    rw [service_value hβ0 hβ1 hc h hT, hval]
  · rintro rfl
    rw [hval]
    exact service_exists hβ0 hβ1 hc

theorem constant_service_pos {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) :
    0 < β * c / (1 - β) :=
  div_pos (mul_pos hβ0 hc) (by linarith)

end FiatNoBubble

end

#print axioms FiatNoBubble.unroll
#print axioms FiatNoBubble.tvc_shift
#print axioms FiatNoBubble.fundamental
#print axioms FiatNoBubble.no_bubble
#print axioms FiatNoBubble.constant_not_priced
#print axioms FiatNoBubble.euler_path
#print axioms FiatNoBubble.euler_path_not_tvc
#print axioms FiatNoBubble.fiat_zero
#print axioms FiatNoBubble.olg_contrast
#print axioms FiatNoBubble.prices_geom_iff
#print axioms FiatNoBubble.service_value
#print axioms FiatNoBubble.service_exists
#print axioms FiatNoBubble.constant_service
#print axioms FiatNoBubble.constant_service_pos
