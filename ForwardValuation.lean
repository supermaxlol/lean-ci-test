/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Forward valuation by contraction, beyond the fixed-point conditions of Stage 795 (Stage 1036)

Stage 795 priced a unit by the discounted value of its later payouts. There the payouts depend on
the holdings that buyers choose, so the value is a fixed point of `V ↦ C(holdings(V))`.
Existence needed Brouwer and 399's cost-demand condition on a whole box (`forward_exists`), and
uniqueness needed a contraction hypothesis on `C ∘ holdings` (`forward_unique`). This stage
treats a dividend stream that does not depend on holdings, and shows that then neither condition
is needed: the valuation operator itself is a contraction.

**Setting.** A dividend sequence `d : ℕ → ℝ`, bounded but of any sign, and a discount factor
`0 ≤ β < 1`. The value `v_t` of a claim at date `t` satisfies the forward recursion
`v_t = d_t + β v_{t+1}` (`Solves`). On bounded sequences, `ℕ →ᵇ ℝ` with the sup metric, this is
the fixed-point problem of the operator `T v = d + β · (shift v)` (`T`, `T_apply`).

**Contraction and the forward value.**

* `T_dist`, `contracting`: `dist (T v) (T w) ≤ β dist v w`. `T` is a `β`-contraction.
* `value`, `value_fixed`, `value_unique`: by Banach's theorem the forward value exists and is the
  only bounded fixed point. `tendsto_iterate`: iteration from any bounded start converges to it.
  `iterate_rate`: the error after `n` steps is at most `dist v₀ (T v₀) βⁿ / (1 - β)`.
* `dsum`: the discounted sum `Σ_k β^k d_{t+k}`, the same form as Stage 795's `pv` with payouts
  that do not depend on holdings. `dsum_summable`, `dsum_abs_le`: it converges and
  `|dsum t| ≤ D / (1 - β)` when `|d| ≤ D`. `dsum_solves`: it solves the recursion.
* `value_eq`: the forward value is the discounted sum at every date.
* `exists_unique_bounded`: on plain sequences, the discounted sum is a bounded solution, and every
  bounded solution equals it. `dsum_mem`: with `0 ≤ d ≤ D` it lies in `[0, D / (1 - β)]`, Stage
  795's box.

**Boundary.**

* `unroll`: any solution, bounded or not, satisfies
  `v_t = Σ_{k<n} β^k d_{t+k} + β^n v_{t+n}`.
* `beta_one_no_bounded` (**NEGATIVE**): at `β = 1` with `d = 1` no bounded solution exists.
* `beta_ge_one_not_unique` (**NEGATIVE**): for `β ≥ 1` with `d = 0` both `0` and `(1/β)^t` are
  bounded solutions, so the value is not unique.
* `unbounded_no_bounded` (**NEGATIVE**): for `0 < β < 1` and `d_t = (1/β)^t` (unbounded) no
  bounded solution exists, and `unbounded_not_summable`: the discounted sum diverges.
* `bubble_solves`, `bubble_unbounded`: for `0 < β < 1`, adding `c (1/β)^t` to a solution gives
  another solution, unbounded when `c ≠ 0`. So uniqueness holds only among bounded sequences.
  Stage 1037 rules out such terms by transversality.

Status: **PROVED** for the claims above. The boundary results are **NEGATIVE**.

**Not claimed here.** Payouts that depend on holdings. That is Stage 795's setting, and its
conditions are still needed there. Stochastic dividends and state-dependent discounting. This
module does not import Stage 795's `ForwardFormation`; `dsum` is written in the same form as its
`pv`.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology BoundedContinuousFunction

namespace ForwardValuation

/-- `v` solves the forward valuation recursion for dividends `d` and discount `β`. -/
def Solves (β : ℝ) (d v : ℕ → ℝ) : Prop := ∀ t, v t = d t + β * v (t + 1)

/-- The one-date shift of a bounded sequence. -/
def shift (v : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ := v.compContinuous ⟨Nat.succ, continuous_of_discreteTopology⟩

/-- The valuation operator `T v = d + β · shift v`. -/
def T (β : ℝ) (d v : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ := d + β • shift v

theorem T_apply (β : ℝ) (d v : ℕ →ᵇ ℝ) (t : ℕ) : T β d v t = d t + β * v (t + 1) := by
  simp [T, shift]

/-! ## Contraction -/

theorem T_dist {β : ℝ} (hβ : 0 ≤ β) (d v w : ℕ →ᵇ ℝ) :
    dist (T β d v) (T β d w) ≤ β * dist v w := by
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hβ dist_nonneg)).2 fun t => ?_
  rw [T_apply, T_apply, Real.dist_eq]
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) (t + 1)
  rw [Real.dist_eq] at h
  calc |d t + β * v (t + 1) - (d t + β * w (t + 1))| = β * |v (t + 1) - w (t + 1)| := by
        rw [show d t + β * v (t + 1) - (d t + β * w (t + 1)) = β * (v (t + 1) - w (t + 1)) by
          ring, abs_mul, abs_of_nonneg hβ]
    _ ≤ β * dist v w := mul_le_mul_of_nonneg_left h hβ

/-- **The valuation operator is a `β`-contraction on bounded sequences.** -/
theorem contracting {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ →ᵇ ℝ) :
    ContractingWith ⟨β, hβ0⟩ (T β d) :=
  ⟨show β < ((1 : NNReal) : ℝ) by rw [NNReal.coe_one]; exact hβ1,
    LipschitzWith.of_dist_le_mul fun v w => T_dist hβ0 d v w⟩

/-- The forward value: the fixed point of the valuation operator. -/
def value {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  ContractingWith.fixedPoint (T β d) (contracting hβ0 hβ1 d)

theorem value_fixed {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ →ᵇ ℝ) :
    T β d (value hβ0 hβ1 d) = value hβ0 hβ1 d :=
  (contracting hβ0 hβ1 d).fixedPoint_isFixedPt

/-- **Uniqueness: every bounded fixed point is the forward value.** -/
theorem value_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ →ᵇ ℝ) {v : ℕ →ᵇ ℝ}
    (hv : T β d v = v) : v = value hβ0 hβ1 d :=
  (contracting hβ0 hβ1 d).fixedPoint_unique hv

theorem tendsto_iterate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d v₀ : ℕ →ᵇ ℝ) :
    Tendsto (fun n => (T β d)^[n] v₀) atTop (𝓝 (value hβ0 hβ1 d)) :=
  (contracting hβ0 hβ1 d).tendsto_iterate_fixedPoint v₀

theorem iterate_rate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d v₀ : ℕ →ᵇ ℝ) (n : ℕ) :
    dist ((T β d)^[n] v₀) (value hβ0 hβ1 d) ≤ dist v₀ (T β d v₀) * β ^ n / (1 - β) :=
  (contracting hβ0 hβ1 d).apriori_dist_iterate_fixedPoint_le v₀ n

/-! ## The discounted sum -/

/-- The discounted sum of dividends from date `t` on. -/
def dsum (β : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ := ∑' k, β ^ k * d (t + k)

theorem dsum_summable {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ}
    (hd : ∀ t, |d t| ≤ D) (t : ℕ) : Summable fun k => β ^ k * d (t + k) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right D)
    fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
  exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hβ0 k)

theorem dsum_abs_le {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ}
    (hd : ∀ t, |d t| ≤ D) (t : ℕ) : |dsum β d t| ≤ D / (1 - β) := by
  have hg := summable_geometric_of_lt_one hβ0 hβ1
  have hn : Summable fun k => ‖β ^ k * d (t + k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hg.mul_right D)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
    exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hβ0 k)
  calc |dsum β d t| = ‖∑' k, β ^ k * d (t + k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖β ^ k * d (t + k)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, β ^ k * D := by
        refine Summable.tsum_le_tsum (fun k => ?_) hn (hg.mul_right D)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
        exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hβ0 k)
    _ = D / (1 - β) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- **The discounted sum solves the forward recursion.** -/
theorem dsum_solves {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ}
    (hd : ∀ t, |d t| ≤ D) : Solves β d (dsum β d) := by
  intro t
  unfold dsum
  rw [(dsum_summable hβ0 hβ1 hd t).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun k => ?_
    rw [show t + (k + 1) = t + 1 + k by ring, pow_succ]
    ring

/-- The discounted sum as a bounded sequence. -/
def dsumB {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ} (hd : ∀ t, |d t| ≤ D) :
    ℕ →ᵇ ℝ :=
  mkOfDiscrete (dsum β d) (2 * (D / (1 - β))) fun x y => by
    rw [Real.dist_eq]
    have h1 := dsum_abs_le hβ0 hβ1 hd x
    have h2 := dsum_abs_le hβ0 hβ1 hd y
    calc |dsum β d x - dsum β d y| ≤ |dsum β d x| + |dsum β d y| := abs_sub _ _
      _ ≤ 2 * (D / (1 - β)) := by linarith

/-- A bounded sequence as an element of `ℕ →ᵇ ℝ`. -/
def ofBounded {v : ℕ → ℝ} {B : ℝ} (hv : ∀ t, |v t| ≤ B) : ℕ →ᵇ ℝ :=
  mkOfDiscrete v (2 * B) fun x y => by
    rw [Real.dist_eq]
    calc |v x - v y| ≤ |v x| + |v y| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hv x, hv y]

/-- **The forward value is the discounted sum of dividends.** -/
theorem value_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : ℕ →ᵇ ℝ) (t : ℕ) :
    value hβ0 hβ1 d t = dsum β d t := by
  have hd : ∀ t, |d t| ≤ ‖d‖ := fun t => by
    rw [← Real.norm_eq_abs]; exact d.norm_coe_le_norm t
  have hfix : T β d (dsumB hβ0 hβ1 hd) = dsumB hβ0 hβ1 hd := by
    ext s
    rw [T_apply]
    exact (dsum_solves hβ0 hβ1 hd s).symm
  rw [← value_unique hβ0 hβ1 d hfix]
  rfl

/-- **Existence and uniqueness of the bounded forward value**, on plain sequences. -/
theorem exists_unique_bounded {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ}
    (hd : ∀ t, |d t| ≤ D) :
    (Solves β d (dsum β d) ∧ ∀ t, |dsum β d t| ≤ D / (1 - β)) ∧
      ∀ v : ℕ → ℝ, ∀ B : ℝ, (∀ t, |v t| ≤ B) → Solves β d v → v = dsum β d := by
  refine ⟨⟨dsum_solves hβ0 hβ1 hd, dsum_abs_le hβ0 hβ1 hd⟩, fun v B hv hs => ?_⟩
  have h1 : T β (ofBounded hd) (ofBounded hv) = ofBounded hv := by
    ext s
    rw [T_apply]
    exact (hs s).symm
  have h2 : T β (ofBounded hd) (dsumB hβ0 hβ1 hd) = dsumB hβ0 hβ1 hd := by
    ext s
    rw [T_apply]
    exact (dsum_solves hβ0 hβ1 hd s).symm
  have h := (value_unique hβ0 hβ1 _ h1).trans (value_unique hβ0 hβ1 _ h2).symm
  funext t
  exact congrArg (fun f : ℕ →ᵇ ℝ => f t) h

/-- With `0 ≤ d ≤ D` the forward value lies in Stage 795's box `[0, D / (1 - β)]`. -/
theorem dsum_mem {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → ℝ}
    (hd : ∀ t, 0 ≤ d t ∧ d t ≤ D) (t : ℕ) : 0 ≤ dsum β d t ∧ dsum β d t ≤ D / (1 - β) := by
  have ha : ∀ t, |d t| ≤ D := fun t => by rw [abs_of_nonneg (hd t).1]; exact (hd t).2
  refine ⟨tsum_nonneg fun k => mul_nonneg (pow_nonneg hβ0 k) (hd _).1, ?_⟩
  have h := dsum_abs_le hβ0 hβ1 ha t
  exact (le_abs_self _).trans h

/-! ## Boundary -/

/-- Any solution, bounded or not, unrolls over `n` dates. -/
theorem unroll {β : ℝ} {d v : ℕ → ℝ} (h : Solves β d v) (t n : ℕ) :
    v t = ∑ k ∈ range n, β ^ k * d (t + k) + β ^ n * v (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, h (t + n), show t + (n + 1) = t + n + 1 by ring, pow_succ]
    ring

/-- **At `β = 1` with a constant dividend no bounded solution exists.** -/
theorem beta_one_no_bounded :
    ¬ ∃ v : ℕ → ℝ, ∃ B : ℝ, (∀ t, |v t| ≤ B) ∧ Solves 1 (fun _ => 1) v := by
  rintro ⟨v, B, hB, hs⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  have h := unroll hs 0 n
  simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, zero_add] at h
  have h0 := abs_le.1 (hB 0)
  have h1 := abs_le.1 (hB n)
  linarith

/-- **For `β ≥ 1` the value is not unique: with no dividend, `0` and `(1/β)^t` both solve.** -/
theorem beta_ge_one_not_unique {β : ℝ} (hβ : 1 ≤ β) :
    Solves β (fun _ => 0) (fun _ => 0) ∧ Solves β (fun _ => 0) (fun t => β⁻¹ ^ t) ∧
      (∀ t, |β⁻¹ ^ t| ≤ 1) ∧ (fun t : ℕ => β⁻¹ ^ t) ≠ fun _ => 0 := by
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  refine ⟨fun t => by simp, fun t => ?_, fun t => ?_, fun h => ?_⟩
  · show β⁻¹ ^ t = 0 + β * β⁻¹ ^ (t + 1)
    rw [pow_succ]
    field_simp
    ring
  · rw [abs_of_nonneg (pow_nonneg (inv_nonneg.2 hβ0.le) t)]
    exact pow_le_one₀ (inv_nonneg.2 hβ0.le) (inv_le_one_of_one_le₀ hβ)
  · have := congrFun h 0
    simp at this

/-- **Unbounded dividends `d_t = (1/β)^t`: no bounded solution exists.** -/
theorem unbounded_no_bounded {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∃ v : ℕ → ℝ, ∃ B : ℝ, (∀ t, |v t| ≤ B) ∧ Solves β (fun t => β⁻¹ ^ t) v := by
  rintro ⟨v, B, hB, hs⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  have h := unroll hs 0 n
  have hk : ∑ k ∈ range n, β ^ k * β⁻¹ ^ (0 + k) = n := by
    rw [sum_congr rfl fun k _ => by rw [zero_add, ← mul_pow, mul_inv_cancel₀ hβ0.ne', one_pow]]
    simp
  rw [hk, zero_add] at h
  have hp : 0 ≤ β ^ n := pow_nonneg hβ0.le n
  have hp1 : β ^ n ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  have h0 := abs_le.1 (hB 0)
  have h1 := abs_le.1 (hB n)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h2 : -B ≤ β ^ n * v n := by nlinarith
  linarith

theorem unbounded_not_summable {β : ℝ} (hβ0 : 0 < β) :
    ¬ Summable fun k => β ^ k * β⁻¹ ^ k := by
  intro h
  have h1 := h.tendsto_atTop_zero
  have hk : (fun k => β ^ k * β⁻¹ ^ k) = fun _ => (1 : ℝ) := funext fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hβ0.ne', one_pow]
  rw [hk] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **A bubble term solves the homogeneous recursion.** -/
theorem bubble_solves {β : ℝ} (hβ0 : 0 < β) {d v : ℕ → ℝ} (h : Solves β d v) (c : ℝ) :
    Solves β d (fun t => v t + c * β⁻¹ ^ t) := by
  intro t
  show v t + c * β⁻¹ ^ t = d t + β * (v (t + 1) + c * β⁻¹ ^ (t + 1))
  rw [h t, pow_succ]
  field_simp
  ring

/-- **The bubble term is unbounded**: so uniqueness holds only among bounded sequences. -/
theorem bubble_unbounded {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {v : ℕ → ℝ} {B : ℝ}
    (hv : ∀ t, |v t| ≤ B) {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ B', ∀ t, |v t + c * β⁻¹ ^ t| ≤ B' := by
  rintro ⟨B', hB'⟩
  have hgt : 1 < β⁻¹ := (one_lt_inv₀ hβ0).2 hβ1
  have hc0 : 0 < |c| := abs_pos.2 hc
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop
    ((B + B') / |c|) |>.exists
  have h1 : |c * β⁻¹ ^ n| ≤ |v n + c * β⁻¹ ^ n| + |v n| := by
    calc |c * β⁻¹ ^ n| = |(v n + c * β⁻¹ ^ n) - v n| := by ring_nf
      _ ≤ |v n + c * β⁻¹ ^ n| + |v n| := abs_sub _ _
  rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hβ0.le) n)] at h1
  have h2 := (div_lt_iff₀ hc0).1 hn
  linarith [hB' n, hv n]

end ForwardValuation

end

#print axioms ForwardValuation.T_apply
#print axioms ForwardValuation.T_dist
#print axioms ForwardValuation.contracting
#print axioms ForwardValuation.value_fixed
#print axioms ForwardValuation.value_unique
#print axioms ForwardValuation.tendsto_iterate
#print axioms ForwardValuation.iterate_rate
#print axioms ForwardValuation.dsum_summable
#print axioms ForwardValuation.dsum_abs_le
#print axioms ForwardValuation.dsum_solves
#print axioms ForwardValuation.value_eq
#print axioms ForwardValuation.exists_unique_bounded
#print axioms ForwardValuation.dsum_mem
#print axioms ForwardValuation.unroll
#print axioms ForwardValuation.beta_one_no_bounded
#print axioms ForwardValuation.beta_ge_one_not_unique
#print axioms ForwardValuation.unbounded_no_bounded
#print axioms ForwardValuation.unbounded_not_summable
#print axioms ForwardValuation.bubble_solves
#print axioms ForwardValuation.bubble_unbounded
