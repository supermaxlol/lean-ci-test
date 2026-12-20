import RepeatedShocks

/-! Stage 829: which capacity and reserve pay every claim on every path.

826 fixes the regular capacity `C` and the reserve target `T` and asks which claims paths are paid. Here `C` and
`T` are chosen. Claims at each date lie in `[0, Lmax]`; the excess over capacity is `L t − C`, and the buffer
shortfall is 826's `d`. A pair `(C, T)` covers when every claims path in `[0, Lmax]` is paid in full at every date.

(i)   `d_const`, `drains`: if the same excess `a > 0` arrives every date, the shortfall after `t` dates is `t·a`, so
      it passes any finite reserve.
(ii)  `covers_iff`: `(C, T)` with `T ≥ 0` covers exactly when `C ≥ Lmax`. No finite reserve makes up for a capacity
      below the largest claim.
(iii) `covers_any_T`: with `C ≥ Lmax` every reserve `T ≥ 0` covers; the reserve is then never drawn.
(iv)  `best_worst_case`: with steady payout `I − C` (806), the covering pair with the largest payout has `C = Lmax`,
      and it is the only covering capacity with that payout.

So under the every-path criterion the capacity is derived (`C = Lmax`) and the reserve has no role. A reserve
matters only if some paths may go unpaid, and then the tolerated probability must be stated: the choice of `C` and
`T` below `Lmax` depends on that criterion, which is a primitive of the model, not something it derives. -/
noncomputable section
open Finset

namespace ReserveChoice
open RepeatedShocks

/-- (i) A constant excess accumulates. -/
theorem d_const {a : ℝ} (ha : 0 ≤ a) : ∀ t : ℕ, d (fun _ => a) t = t * a := by
  intro t
  induction t with
  | zero => simp [d]
  | succ t ih =>
    show max 0 (d (fun _ => a) t + a) = _
    rw [ih, max_eq_right (by positivity)]
    push_cast; ring

/-- (i) It passes any finite reserve. -/
theorem drains {a : ℝ} (ha : 0 < a) (T : ℝ) : ∃ N : ℕ, T < d (fun _ => a) N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T / a)
  refine ⟨N, ?_⟩
  rw [d_const ha.le, ← div_lt_iff₀ ha]
  exact hN

theorem d_zero {x : ℕ → ℝ} (hx : ∀ t, x t ≤ 0) : ∀ t, d x t = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show max 0 (d x t + x t) = 0
    rw [ih, zero_add, max_eq_left (hx t)]

/-- `(C, T)` pays every claims path in `[0, Lmax]` in full at every date. -/
def covers (Lmax C T : ℝ) : Prop :=
  ∀ L : ℕ → ℝ, (∀ t, 0 ≤ L t ∧ L t ≤ Lmax) → ∀ t, max (L t - C) 0 ≤ T - d (fun s => L s - C) t

/-- (iii) Capacity at least the largest claim covers with any reserve. -/
theorem covers_any_T {Lmax C T : ℝ} (hT : 0 ≤ T) (hC : Lmax ≤ C) : covers Lmax C T := by
  intro L hL t
  have hx : ∀ s, L s - C ≤ 0 := fun s => by linarith [(hL s).2]
  rw [d_zero hx t, max_eq_right (hx t)]
  linarith

/-- (ii) Covering needs capacity at least the largest claim. -/
theorem covers_iff {Lmax C T : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ Lmax) : covers Lmax C T ↔ Lmax ≤ C := by
  refine ⟨fun h => ?_, covers_any_T hT⟩
  by_contra hlt0
  have hlt := not_le.1 hlt0
  obtain ⟨N, hN⟩ := drains (sub_pos.2 hlt) T
  have hc := (least_dynamic_reserve (fun _ => Lmax - C) N hT).1
    (fun t _ => h (fun _ => Lmax) (fun _ => ⟨hL, le_rfl⟩) t) N le_rfl
  linarith

/-- (iv) Among covering pairs the steady payout `I − C` is largest exactly at `C = Lmax`. -/
theorem best_worst_case {Lmax I : ℝ} (hL : 0 ≤ Lmax) :
    (∀ T, 0 ≤ T → covers Lmax Lmax T) ∧
    (∀ C T, 0 ≤ T → covers Lmax C T → I - C ≤ I - Lmax) ∧
    (∀ C T, 0 ≤ T → covers Lmax C T → I - C = I - Lmax → C = Lmax) := by
  refine ⟨fun T hT => covers_any_T hT le_rfl, fun C T hT h => ?_, fun C T hT h e => by linarith⟩
  have := (covers_iff hT hL).1 h
  linarith

#print axioms ReserveChoice.d_const
#print axioms ReserveChoice.drains
#print axioms ReserveChoice.d_zero
#print axioms ReserveChoice.covers_any_T
#print axioms ReserveChoice.covers_iff
#print axioms ReserveChoice.best_worst_case

/-- Connect witness (Stage 829): `covers_iff` at largest claim `5`, capacity
`5`, reserve `0`: capacity equal to the largest claim covers. -/
theorem witness_covers_iff : covers 5 5 0 := by
  exact (covers_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- Connect NEGATIVE (Stage 829): dropping the named hypothesis `hC`
(`Lmax ≤ C`, capacity at least the largest claim) in the same model breaks
coverage: capacity `3` against largest claim `5` does not cover, even with
reserve `10`, by `covers_iff`. -/
theorem covers_NEGATIVE : ¬ covers 5 3 10 := by
  intro h
  have hle := (covers_iff (by norm_num) (by norm_num)).1 h
  norm_num at hle

end ReserveChoice
#print axioms ReserveChoice.witness_covers_iff
#print axioms ReserveChoice.covers_NEGATIVE
