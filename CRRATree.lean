/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import LucasTree
import BellmanContraction

/-!
# The ownership tree with CRRA households (Stage 1112)

Setting: Stage 286's economy. Finitely many Markov states `s`, transition weights `π s s'`,
output `Y s > 0`, one asset: the claim to all future output. Households now have CRRA
utility `c^{1-γ}/(1-γ)` with any `γ > 0` (log at `γ = 1`). The weight of next state `s'` in
the pricing equation is `M s s' = β π s s' (Y s' / Y s)^{1-γ}`. Assume every row of `M` sums
to at most `b < 1` (the CRRA version of `β < 1`).

**Results.**
* `ratio_exists`: there is exactly one price-dividend ratio `q` with
  `q s = ∑ M s s' (q s' + 1)`, and value iteration converges to it from any start.
  This is Stage 258's Blackwell theorem applied to the pricing operator.
* `ratio_nonneg`: the ratio is nonnegative.
* `crra_euler`: the tree price `p s = q s Y s` satisfies the CRRA Euler equation
  `p s Y s^{-γ} = β ∑ π s s' Y s'^{-γ} (p s' + Y s')`.
* `every_holder_euler`: a household that holds a constant share `θ > 0` and consumes `θ Y s`
  meets its own Euler equation at these prices. The share cancels, so the same price works
  for every household.
* `log_case`: at `γ = 1` the ratio is the constant `β / (1 - β)` of Stage 286.
* `crra_clears`: constant shares summing to one consume exactly output (Stage 286).

**What this closes.** Stage 286 priced the tree for log utility only. This stage prices it for
every CRRA level, with existence and uniqueness of the price.

**Built on.** Stage 258 (`blackwell_fixed_point`), Stage 286 (`tree_price_euler`,
`tree_clears`).

**Not claimed here.** Optimality of holding the share against every plan for `γ ≠ 1`: only
the Euler equation is shown (Stage 286 has the Bellman inequality for log). Households with
different `γ`. The row-sum condition is assumed, not derived.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace CRRATree

variable {S I : Type*} [Fintype S]

/-- Pricing weight of next state `s'`. -/
def M (β γ : ℝ) (π : S → S → ℝ) (Y : S → ℝ) (s s' : S) : ℝ := β * π s s' * (Y s' / Y s) ^ (1 - γ)

/-- The pricing operator on price-dividend ratios. -/
def T (β γ : ℝ) (π : S → S → ℝ) (Y : S → ℝ) (q : S → ℝ) : S → ℝ :=
  fun s => ∑ s', M β γ π Y s s' * (q s' + 1)

/-- Hypotheses: positive output, nonnegative weights, rows of `M` summing to at most `b < 1`. -/
structure Hyp (β γ : ℝ) (π : S → S → ℝ) (Y : S → ℝ) (b : ℝ) : Prop where
  hβ : 0 ≤ β
  hπ : ∀ s s', 0 ≤ π s s'
  hY : ∀ s, 0 < Y s
  hb0 : 0 ≤ b
  hb1 : b < 1
  hrow : ∀ s, ∑ s', M β γ π Y s s' ≤ b

variable {β γ b : ℝ} {π : S → S → ℝ} {Y : S → ℝ}

lemma M_nonneg (H : Hyp β γ π Y b) (s s' : S) : 0 ≤ M β γ π Y s s' :=
  mul_nonneg (mul_nonneg H.hβ (H.hπ s s')) (Real.rpow_nonneg (div_pos (H.hY s') (H.hY s)).le _)

lemma T_mono (H : Hyp β γ π Y b) (v w : S → ℝ) (h : ∀ x, v x ≤ w x) (x : S) :
    T β γ π Y v x ≤ T β γ π Y w x :=
  sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by linarith [h s']) (M_nonneg H x s')

lemma T_disc (H : Hyp β γ π Y b) (v : S → ℝ) (c : ℝ) (hc : 0 ≤ c) (x : S) :
    T β γ π Y (fun y => v y + c) x ≤ T β γ π Y v x + b * c := by
  have e : T β γ π Y (fun y => v y + c) x = T β γ π Y v x + c * ∑ s', M β γ π Y x s' := by
    unfold T
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s' _ => by ring
  rw [e]
  nlinarith [H.hrow x]

/-- Existence, uniqueness and convergence of the price-dividend ratio. -/
theorem ratio_exists (H : Hyp β γ π Y b) :
    ∃ q : S → ℝ, T β γ π Y q = q ∧ (∀ w, T β γ π Y w = w → w = q) ∧
      ∀ v0, Tendsto (fun n => (T β γ π Y)^[n] v0) atTop (𝓝 q) :=
  BellmanContraction.blackwell_fixed_point (T β γ π Y) b H.hb0 H.hb1 (T_mono H) (T_disc H)

/-- The ratio is nonnegative. -/
theorem ratio_nonneg (H : Hyp β γ π Y b) {q : S → ℝ}
    (hlim : ∀ v0, Tendsto (fun n => (T β γ π Y)^[n] v0) atTop (𝓝 q)) (s : S) : 0 ≤ q s := by
  have hpos : ∀ n, ∀ x, 0 ≤ (T β γ π Y)^[n] 0 x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact sum_nonneg fun s' _ => mul_nonneg (M_nonneg H x s') (by linarith [ih s'])
  have ht := ((continuous_apply s).tendsto q).comp (hlim 0)
  exact ge_of_tendsto' ht fun n => hpos n s

lemma pw {x : ℝ} (hx : 0 < x) (γ : ℝ) : x ^ (1 - γ) = x * x ^ (-γ) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

/-- The tree price `q s Y s` satisfies the CRRA Euler equation. -/
theorem crra_euler (H : Hyp β γ π Y b) {q : S → ℝ} (hq : T β γ π Y q = q) (s : S) :
    q s * Y s * Y s ^ (-γ) =
      β * ∑ s', π s s' * Y s' ^ (-γ) * (q s' * Y s' + Y s') := by
  have hfix : q s = ∑ s', M β γ π Y s s' * (q s' + 1) := by
    conv_lhs => rw [← hq]
    rfl
  have hYs := H.hY s
  have ha := Real.rpow_pos_of_pos hYs (-γ)
  rw [hfix, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  have hY' := H.hY s'
  unfold M
  rw [Real.div_rpow hY'.le hYs.le, pw hY', pw hYs]
  field_simp

/-- A household holding a constant share `θ > 0` meets its own Euler equation. -/
theorem every_holder_euler (H : Hyp β γ π Y b) {q : S → ℝ} (hq : T β γ π Y q = q)
    {θ : ℝ} (hθ : 0 < θ) (s : S) :
    q s * Y s * (θ * Y s) ^ (-γ) =
      β * ∑ s', π s s' * (θ * Y s') ^ (-γ) * (q s' * Y s' + Y s') := by
  have e : ∀ x, 0 < x → (θ * x) ^ (-γ) = θ ^ (-γ) * x ^ (-γ) := fun x hx =>
    Real.mul_rpow hθ.le hx.le
  rw [e _ (H.hY s)]
  simp_rw [e _ (H.hY _)]
  have := crra_euler H hq s
  calc q s * Y s * (θ ^ (-γ) * Y s ^ (-γ)) = θ ^ (-γ) * (q s * Y s * Y s ^ (-γ)) := by ring
    _ = θ ^ (-γ) * (β * ∑ s', π s s' * Y s' ^ (-γ) * (q s' * Y s' + Y s')) := by rw [this]
    _ = β * ∑ s', π s s' * (θ ^ (-γ) * Y s' ^ (-γ)) * (q s' * Y s' + Y s') := by
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun s' _ => by ring

/-- At log utility the ratio is Stage 286's constant `β / (1 - β)`. -/
theorem log_case (hsum : ∀ s, ∑ s', π s s' = 1) (hβ1 : β < 1)
    {q : S → ℝ} (huniq : ∀ w, T β 1 π Y w = w → w = q) :
    q = fun _ => β / (1 - β) := by
  symm
  apply huniq
  funext s
  unfold T M
  have h1 : (1 : ℝ) - β ≠ 0 := by linarith
  simp only [sub_self, Real.rpow_zero, mul_one]
  rw [← sum_mul, ← mul_sum, hsum, mul_one]
  field_simp
  ring

/-- Constant shares summing to one consume exactly output (Stage 286). -/
alias crra_clears := LucasTree.tree_clears

end CRRATree

#print axioms CRRATree.T_mono
#print axioms CRRATree.T_disc
#print axioms CRRATree.ratio_exists
#print axioms CRRATree.ratio_nonneg
#print axioms CRRATree.crra_euler
#print axioms CRRATree.every_holder_euler
#print axioms CRRATree.log_case
#print axioms CRRATree.crra_clears
