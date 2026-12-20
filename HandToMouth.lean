/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WorkerSaving

/-!
# When consuming the wage is optimal under no borrowing (Stage 1128)

Stage 1124 found the worker's rule when borrowing against wages is allowed, and showed that the
no-borrowing limit binds when the rule would borrow. This stage gives the constrained answer.

Setting: a worker with log utility and discount `β`, wages `w t > 0`, gross returns `R t > 0`,
financial wealth `a` with `a 0 = w 0` and `a (t + 1) = R (t + 1) (a t - c t) + w (t + 1)`, and
no borrowing, `c t ≤ a t`.

* `tele_bound`: for every date `n`, `Σ_{t<n} β^t (c t - w t) / w t + β^n (a n - w n) / w n ≤ 0`
  whenever `β R (t + 1) w t ≤ w (t + 1)` at every date.
* `hand_to_mouth_optimal`: under that condition, consuming the wage each date is optimal among
  all no-borrowing plans, at every horizon: `Σ_{t<n} β^t (log c t - log w t) ≤ 0`. No
  transversality condition is needed.
* `constant_case`: with a constant wage, the condition is `β R ≤ 1`.
* `composition_workerSaving`: at a constant wage and return with `β R ≤ 1`, Stage 1124's
  unconstrained rule carries a nonpositive amount, and consuming the wage is optimal among
  no-borrowing plans. The two statements share `β`, `R` and the wage.
* `saving_beats_wage_NEGATIVE` (NEGATIVE): with every other `hand_to_mouth_optimal` hypothesis
  kept and the wage growth condition dropped, saving part of the first wage beats consuming
  the wage. The condition cannot be dropped.

**Built on.** Stage 1124 (`WorkerSaving.constant_saves_iff`, applied in
`composition_workerSaving`). Stage 908 and Stage 950 are not imported or applied here.
The condition `β R ≤ 1` is identified by arithmetic in `constant_case` only.

**Status: PARTIAL. Given wage and return paths under the stated wage growth condition. Price formation is not proved.

**Not claimed.** That the condition holds along a particular equilibrium path. Stage 1129 checks
it in the owner and worker economy.
-/

namespace HandToMouth

open scoped BigOperators
open Finset

variable {β : ℝ} {R w a c : ℕ → ℝ}

/-- **The telescoped bound.** -/
theorem tele_bound (hβ : 0 < β) (hw : ∀ t, 0 < w t) (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1)) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * R (t + 1) * w t ≤ w (t + 1)) :
    ∀ n, ∑ t ∈ range n, β ^ t * ((c t - w t) / w t) + β ^ n * ((a n - w n) / w n) ≤ 0 := by
  intro n
  induction n with
  | zero => simp [ha0]
  | succ n ih =>
    rw [sum_range_succ]
    have hd : 0 ≤ a n - c n := sub_nonneg.2 (hnb n)
    have hwn := hw n
    have hwn1 := hw (n + 1)
    have hkey : β ^ n * ((c n - w n) / w n) + β ^ (n + 1) * ((a (n + 1) - w (n + 1)) / w (n + 1))
        = β ^ n * ((a n - w n) / w n) +
          β ^ n * (a n - c n) * (β * R (n + 1) / w (n + 1) - 1 / w n) := by
      rw [ha n]; field_simp; ring
    have hcoef : β * R (n + 1) / w (n + 1) - 1 / w n ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ hwn1 hwn]; linarith [hcond n]
    have hterm : β ^ n * (a n - c n) * (β * R (n + 1) / w (n + 1) - 1 / w n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_pos hβ n).le hd) hcoef
    linarith

theorem above_wage (hR : ∀ t, 0 < R t) (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1)) (hnb : ∀ t, c t ≤ a t) :
    ∀ n, w n ≤ a n
  | 0 => ha0.ge
  | n + 1 => by
    rw [ha n]
    nlinarith [mul_nonneg (hR (n + 1)).le (sub_nonneg.2 (hnb n))]

/-- **Consuming the wage is optimal among no-borrowing plans.** -/
theorem hand_to_mouth_optimal (hβ : 0 < β) (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t)
    (ha0 : a 0 = w 0) (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * R (t + 1) * w t ≤ w (t + 1)) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log (w t)) ≤ 0 := by
  have h1 : ∀ t, Real.log (c t) - Real.log (w t) ≤ (c t - w t) / w t := by
    intro t
    rw [← Real.log_div (hc t).ne' (hw t).ne']
    have := Real.log_le_sub_one_of_pos (div_pos (hc t) (hw t))
    rw [sub_div, div_self (hw t).ne'] at *
    linarith
  have h2 : 0 ≤ β ^ n * ((a n - w n) / w n) :=
    mul_nonneg (pow_pos hβ n).le
      (div_nonneg (sub_nonneg.2 (above_wage hR ha0 ha hnb n)) (hw n).le)
  calc _ ≤ ∑ t ∈ range n, β ^ t * ((c t - w t) / w t) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (pow_pos hβ t).le
    _ ≤ 0 := by linarith [tele_bound hβ hw ha0 ha hnb hcond n]

/-- With a constant wage the condition is `β R ≤ 1`. -/
theorem constant_case {β Rc wc : ℝ} (hw : 0 < wc) : β * Rc * wc ≤ wc ↔ β * Rc ≤ 1 := by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Composition with Stage 1124 at a constant wage and return.**
Stage 1124's unconstrained rule carries `β w - (1 - β) H` in the form
`w - (1 - β) (w + H)`. At `H = w / (R - 1)` that carry is nonpositive
exactly in the case `β R ≤ 1` covered here. So the rule wants to borrow,
or exactly consumes the wage at the boundary. Under no borrowing,
consuming the wage is optimal against every competing plan `c`. -/
theorem composition_workerSaving {β Rc wc : ℝ} {a c : ℕ → ℝ}
    (hβ : 0 < β) (hR : 1 < Rc) (hw : 0 < wc) (hbr : β * Rc ≤ 1)
    (ha0 : a 0 = wc)
    (ha : ∀ t, a (t + 1) = Rc * (a t - c t) + wc)
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t) (n : ℕ) :
    wc - (1 - β) * (wc + wc / (Rc - 1)) ≤ 0 ∧
      ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log wc) ≤ 0 := by
  obtain ⟨-, -, heq, hlt⟩ := WorkerSaving.constant_saves_iff hR hw
  have hcarry : wc - (1 - β) * (wc + wc / (Rc - 1)) ≤ 0 := by
    rcases eq_or_lt_of_le hbr with h | h
    · exact (heq.mpr h).le
    · exact (hlt.mpr h).le
  have hcond : ∀ t, β * (fun _ : ℕ => Rc) (t + 1) * (fun _ : ℕ => wc) t
      ≤ (fun _ : ℕ => wc) (t + 1) := by
    intro t
    show β * Rc * wc ≤ wc
    have h := mul_le_mul_of_nonneg_right hbr hw.le
    calc β * Rc * wc = (β * Rc) * wc := by ring
      _ ≤ 1 * wc := h
      _ = wc := one_mul wc
  have hopt := hand_to_mouth_optimal (R := fun _ : ℕ => Rc)
    (w := fun _ : ℕ => wc) hβ (fun _ => by linarith) (fun _ => hw)
    ha0 ha hc hnb hcond n
  exact ⟨hcarry, hopt⟩

/-- **NEGATIVE: without the wage growth condition, saving beats the wage.**
The wage is `1` at every date. The gross return is `3`. Discounting is `β = 1 / 2`.
So `β R w t = 3 / 2 > 1 = w (t + 1)` and the condition fails.
The worker consumes `7 / 8` at date `0` and `11 / 8` at date `1`.
After that the worker consumes the wage `1`.
No borrowing holds. The budget law holds. Consumption and wages are positive.
At horizon `2` discounted utility exceeds consuming the wage. -/
theorem saving_beats_wage_NEGATIVE :
    0 < (1 / 2 : ℝ) ∧
      (∀ t, 0 < (fun _ : ℕ => (3 : ℝ)) t) ∧
      (∀ t, 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
      (fun t : ℕ => if t = 1 then (11 / 8 : ℝ) else 1) 0 =
        (fun _ : ℕ => (1 : ℝ)) 0 ∧
      (∀ t, (fun t : ℕ => if t = 1 then (11 / 8 : ℝ) else 1) (t + 1) =
        (fun _ : ℕ => (3 : ℝ)) (t + 1) *
            ((fun t : ℕ => if t = 1 then (11 / 8 : ℝ) else 1) t -
              (fun t : ℕ => if t = 0 then (7 / 8 : ℝ) else if t = 1 then 11 / 8 else 1) t) +
          (fun _ : ℕ => (1 : ℝ)) (t + 1)) ∧
      (∀ t, 0 < (fun t : ℕ =>
        if t = 0 then (7 / 8 : ℝ) else if t = 1 then 11 / 8 else 1) t) ∧
      (∀ t, (fun t : ℕ =>
          if t = 0 then (7 / 8 : ℝ) else if t = 1 then 11 / 8 else 1) t ≤
        (fun t : ℕ => if t = 1 then (11 / 8 : ℝ) else 1) t) ∧
      ¬ (∀ t, (1 / 2 : ℝ) * (fun _ : ℕ => (3 : ℝ)) (t + 1) *
          (fun _ : ℕ => (1 : ℝ)) t ≤ (fun _ : ℕ => (1 : ℝ)) (t + 1)) ∧
      ¬ ∑ t ∈ range 2, (1 / 2 : ℝ) ^ t *
          (Real.log ((fun t : ℕ =>
              if t = 0 then (7 / 8 : ℝ) else if t = 1 then 11 / 8 else 1) t) -
            Real.log ((fun _ : ℕ => (1 : ℝ)) t)) ≤ 0 := by
  have hsum :
      ∑ t ∈ range 2, (1 / 2 : ℝ) ^ t *
          (Real.log ((fun t : ℕ =>
              if t = 0 then (7 / 8 : ℝ) else if t = 1 then 11 / 8 else 1) t) -
            Real.log ((fun _ : ℕ => (1 : ℝ)) t)) =
        Real.log (7 / 8) + (1 / 2) * Real.log (11 / 8) := by
    norm_num [sum_range_succ]
  have hpos : 0 < Real.log (7 / 8 : ℝ) + (1 / 2) * Real.log (11 / 8) := by
    have h2 : (0 : ℝ) < 2 * (Real.log (7 / 8) + (1 / 2) * Real.log (11 / 8)) := by
      have heq : 2 * (Real.log (7 / 8 : ℝ) + (1 / 2) * Real.log (11 / 8)) =
          Real.log (539 / 512) := by
        have hstep : 2 * (Real.log (7 / 8 : ℝ) + (1 / 2) * Real.log (11 / 8)) =
            Real.log ((7 / 8 : ℝ) ^ 2) + Real.log (11 / 8) := by
          rw [Real.log_pow]
          push_cast
          ring
        rw [hstep, ← Real.log_mul (by norm_num) (by norm_num)]
        congr 1
        norm_num
      rw [heq]
      exact Real.log_pos (by norm_num)
    linarith
  refine ⟨by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rcases t with _ | _ | t <;> norm_num
  · intro t
    rcases t with _ | _ | t <;> norm_num
  · intro t
    rcases t with _ | _ | t <;> norm_num
  · intro hcond
    have h0 := hcond 0
    norm_num at h0
  · rw [hsum]
    exact not_le_of_gt hpos

end HandToMouth

#print axioms HandToMouth.tele_bound
#print axioms HandToMouth.above_wage
#print axioms HandToMouth.hand_to_mouth_optimal
#print axioms HandToMouth.constant_case
#print axioms HandToMouth.composition_workerSaving
#print axioms HandToMouth.saving_beats_wage_NEGATIVE
