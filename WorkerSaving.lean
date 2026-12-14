/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnerTransition

/-!
# Workers' saving along any path of wages and returns (Stage 1124)

Stage 1117 derived owners' saving along the transition; workers there consume their pay.
This stage derives workers' saving for any path of wages and gross returns.

Setting: a worker with log utility and discount `β`, gross returns `R (t + 1) > 0`, wages
`w t ≥ 0`, financial wealth `a`, which includes the current wage:
`a (t + 1) = R (t + 1) (a t - c t) + w (t + 1)`. The value of future wages `H` satisfies
`R (t + 1) H t = w (t + 1) + H (t + 1)`.

* `total_plan`: total wealth `X = a + H` moves exactly as an owner's wealth in Stage 1116. So
  any plan with `0 < c ≤ a + H` (borrowing against future wages allowed) is a Stage 1116 plan.
* `worker_gain_bound`: no such plan beats the rule `c = (1 - β)(a + H)` by more than
  `β^n / (1 - β)` by date `n` (Stage 1116's bound).
* `carry_eq`, `saves_iff`: under the rule, what the worker carries is `β a - (1 - β) H`. A worker
  holding only the current wage saves exactly when `β w > (1 - β) H`.
* `constant_saves_iff`: with a constant wage `w > 0` and a constant return `R > 1`, the value of
  future wages is `w / (R - 1)`, and a worker holding only the wage saves exactly when `β R > 1`,
  consumes the wage when `β R = 1`, and wants to borrow when `β R < 1`.
* `no_borrowing_optimal`: if the rule never carries a negative amount, it is also optimal among
  plans that may not borrow.
* `borrowing_needed` (NEGATIVE): if `β w < (1 - β) H` for a worker holding only the wage, the rule
  needs a negative carry, so the no-borrowing limit binds (Stage 885 gives the generic case).

**Built on.** Stage 1116 (`Plan`, `polW`, `polC`, `gain_bound`), Stage 885 (total wealth with
grants, at a constant return), Stage 908 and Stage 950 (when a worker holds capital).

**Status: PARTIAL.** Wages and returns are given paths. Feeding workers' saving back into capital,
and the equilibrium path when the no-borrowing limit binds, are OPEN.

**Not claimed.** Any number from simulation or data.
-/

namespace WorkerSaving

open scoped BigOperators
open Finset Filter Topology

variable {R w H a c : ℕ → ℝ}

/-- **Total wealth moves as an owner's wealth.** -/
theorem total_plan (hH : ∀ t, R (t + 1) * H t = w (t + 1) + H (t + 1))
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1)) (hc : ∀ t, 0 < c t)
    (hcX : ∀ t, c t ≤ a t + H t) :
    OwnerTransition.Plan R (a 0 + H 0) (fun t => a t + H t) c where
  w0 := rfl
  law t := by rw [ha t]; linear_combination -hH t
  pos := hc
  nb := hcX

/-- **The rule `c = (1 - β)(a + H)` is optimal against every plan that may borrow against
future wages.** -/
theorem worker_gain_bound (hR : ∀ t, 0 < R t) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hX : 0 < a 0 + H 0) (hH : ∀ t, R (t + 1) * H t = w (t + 1) + H (t + 1))
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1)) (hc : ∀ t, 0 < c t)
    (hcX : ∀ t, c t ≤ a t + H t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) -
      Real.log (OwnerTransition.polC β (a 0 + H 0) R t)) ≤ β ^ n / (1 - β) :=
  OwnerTransition.gain_bound hR hβ hβ1 hX (total_plan hH ha hc hcX) n

/-- What the rule carries. -/
theorem carry_eq (β a H : ℝ) : a - (1 - β) * (a + H) = β * a - (1 - β) * H := by ring

/-- **A worker holding only the current wage saves exactly when `β w > (1 - β) H`.** -/
theorem saves_iff (β w H : ℝ) : 0 < w - (1 - β) * (w + H) ↔ (1 - β) * H < β * w := by
  constructor <;> intro h <;> linarith

/-- **Constant wage and return.** -/
theorem constant_saves_iff {β Rc wc : ℝ} (hR : 1 < Rc) (hw : 0 < wc) :
    Rc * (wc / (Rc - 1)) = wc + wc / (Rc - 1) ∧
      (0 < wc - (1 - β) * (wc + wc / (Rc - 1)) ↔ 1 < β * Rc) ∧
      (wc - (1 - β) * (wc + wc / (Rc - 1)) = 0 ↔ β * Rc = 1) ∧
      (wc - (1 - β) * (wc + wc / (Rc - 1)) < 0 ↔ β * Rc < 1) := by
  have hR1 : 0 < Rc - 1 := by linarith
  have key : wc - (1 - β) * (wc + wc / (Rc - 1)) = wc * (β * Rc - 1) / (Rc - 1) := by
    field_simp; ring
  refine ⟨by field_simp; ring, ?_, ?_, ?_⟩ <;> rw [key]
  · rw [div_pos_iff_of_pos_right hR1]
    constructor
    · intro h; nlinarith [(pos_of_mul_pos_right h hw.le)]
    · intro h; exact mul_pos hw (by linarith)
  · rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> [linarith; linarith; linarith]
    · intro h; left; right; linarith
  · rw [div_lt_iff₀ hR1, zero_mul]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith [mul_nonneg hw.le (sub_nonneg.2 h')]
    · intro h
      nlinarith [mul_pos hw (show 0 < 1 - β * Rc by linarith)]

/-- **If the rule never carries a negative amount, it is optimal among no-borrowing plans too.**
Every no-borrowing plan with non-negative value of future wages is a plan of `total_plan`. -/
theorem no_borrowing_optimal (hR : ∀ t, 0 < R t) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hX : 0 < a 0 + H 0) (hH0 : ∀ t, 0 ≤ H t)
    (hH : ∀ t, R (t + 1) * H t = w (t + 1) + H (t + 1))
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1)) (hc : ∀ t, 0 < c t)
    (hnb : ∀ t, c t ≤ a t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) -
      Real.log (OwnerTransition.polC β (a 0 + H 0) R t)) ≤ β ^ n / (1 - β) :=
  worker_gain_bound hR hβ hβ1 hX hH ha hc (fun t => (hnb t).trans (by linarith [hH0 t])) n

/-- **NEGATIVE.** When `β w < (1 - β) H`, the rule asks a worker holding only the wage to
borrow. -/
theorem borrowing_needed {β w H : ℝ} (h : β * w < (1 - β) * H) :
    w - (1 - β) * (w + H) < 0 := by linarith

end WorkerSaving

#print axioms WorkerSaving.total_plan
#print axioms WorkerSaving.worker_gain_bound
#print axioms WorkerSaving.carry_eq
#print axioms WorkerSaving.saves_iff
#print axioms WorkerSaving.constant_saves_iff
#print axioms WorkerSaving.no_borrowing_optimal
#print axioms WorkerSaving.borrowing_needed
