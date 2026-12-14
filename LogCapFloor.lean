import Mathlib

/-! Stage 571 (draft): a price-free consumption floor for log utility (first module of the stage-390 redesign for
Gap C at `γ = 1`; open-problems finding 59).

Stage 390 (`ConsumptionFloor.lean`) proves sequential existence for `γ > 1`. Its only use of `γ > 1` is that utility
is bounded above, which gives a consumption floor that does not depend on prices (`floor`), hence a price bound
(`price_bound`), hence a fixed compact price box. For log utility this fails: the floor obtained from levels needs an
upper bound on consumption, and that bound depended on the price box (finding 55: circular).

The redesign breaks the circle with a **utility cap fixed by the data**. With `Ē > 0` (later `Ē = 2 · aggregate
endowment`), each household maximises

  `ũ(c) = log c − (max (c − Ē) 0)^2`,

which equals `log` on `(0, Ē]`, is strictly concave on `(0, ∞)`, and is bounded above by `log Ē + 1/(4 Ē^2)`. So the
stage-390 mechanism runs with `ũ` in place of `u γ`:

* `ut_eq`: `ũ = log` on `(0, Ē]`; `ut_le`: the upper bound `Λ = log Ē + 1/(4Ē^2)`;
* `ut_strict`: `ũ` is strictly concave on `(0, ∞)` (uniqueness of truncated demand, as `U_mid_lt`);
* `floor_log` (**no prices appear**): if `∑ π_k ũ(c_k) ≥ ∑ π_k log e_k` with `0 < e ≤ Ē`, then
  `c n ≥ δ n = min (Ē n) (exp ((∑_k π_k log e_k − ∑_{k≠n} π_k Λ_k)/π_n))`;
* `ut_deriv`: below the cap `ũ` has derivative `1/c`, and with the floor `1/c ≤ 1/δ` (the analogue of `marg_le`).

Why the cap is harmless (to be assembled in the next modules, not proved here): in `clear_at_cap` the descent down
the tree gives `∑_i c_i m ≤ E m < Ē m` at each node before the price bound is used. So every household is strictly
below the cap at `m`, where `ũ = log` locally and the first-order condition `foc_sell` is the log one; the resulting
price cap `Q` depends only on `Ē`, `π`, `e`, `d` (no circularity). At the final fixed point every market clears, so
`c_i ≤ E < Ē` everywhere, and concavity along segments (as in `U_comb`) lifts `ũ`-optimality to log-optimality among
all positive plans.

Status: the four utility-level lemmas are PROVED here. The assembly (re-running stage 390's 1500 lines with a
utility interface instead of `u γ`) is NOT done, so Gap C at `γ = 1` stays OPEN in Lean; this file only removes the
specific circularity of finding 55. `γ < 1` is not covered: `ũ(0+)` is finite there, so no level floor exists
(stage 567, `level_floor_fails`). -/
noncomputable section
open Real Set Finset

namespace LogCapFloor

/-- Capped log utility. -/
def ut (E c : ℝ) : ℝ := log c - (max (c - E) 0) ^ 2

theorem ut_eq {E c : ℝ} (hc : c ≤ E) : ut E c = log c := by
  simp [ut, max_eq_right (by linarith : c - E ≤ 0)]

/-- Upper bound. -/
theorem ut_le {E c : ℝ} (hE : 0 < E) (hc : 0 < c) : ut E c ≤ log E + 1 / (4 * E ^ 2) := by
  have hq : 0 ≤ 1 / (4 * E ^ 2) := by positivity
  rcases le_or_gt c E with h | h
  · rw [ut_eq h]; linarith [log_le_log hc h]
  · unfold ut
    rw [max_eq_left (by linarith : 0 ≤ c - E)]
    have h1 : log (c / E) ≤ c / E - 1 := log_le_sub_one_of_pos (div_pos hc hE)
    rw [log_div hc.ne' hE.ne'] at h1
    have h2 : c / E - 1 - (c - E) ^ 2 ≤ 1 / (4 * E ^ 2) := by
      have : c / E - 1 = (c - E) / E := by field_simp
      rw [this]
      have hd : 0 ≤ ((c - E) - 1 / (2 * E)) ^ 2 := sq_nonneg _
      have : (c - E) / E - (c - E) ^ 2 = 1 / (4 * E ^ 2) - ((c - E) - 1 / (2 * E)) ^ 2 := by
        field_simp; ring
      linarith
    linarith

/-- Strict concavity. -/
theorem ut_strict {E : ℝ} : StrictConcaveOn ℝ (Ioi 0) (ut E) := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun c : ℝ => max (c - E) 0) := by
    have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun c : ℝ => c - E) :=
      (convexOn_id (convex_Ioi 0)).add_const (-E) |>.congr (fun c _ => by simp [sub_eq_add_neg])
    exact h1.sup (convexOn_const 0 (convex_Ioi 0))
  have hsq : ConvexOn ℝ (Ioi (0 : ℝ)) (fun c : ℝ => (max (c - E) 0) ^ 2) :=
    hconv.pow (fun c _ => le_max_right _ _) 2
  exact strictConcaveOn_log_Ioi.sub_convexOn hsq

/-- Derivative below the cap. -/
theorem ut_deriv {E c : ℝ} (hc : 0 < c) (hcE : c < E) : HasDerivAt (ut E) c⁻¹ c := by
  have hev : (fun x => log x) =ᶠ[nhds c] ut E := by
    filter_upwards [Iio_mem_nhds hcE] with x hx
    exact (ut_eq (le_of_lt hx)).symm
  exact (hasDerivAt_log hc.ne').congr_of_eventuallyEq hev.symm

variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- The upper level `Λ`. -/
def Λ (E : Nd → ℝ) (k : Nd) : ℝ := log (E k) + 1 / (4 * E k ^ 2)

/-- The floor. -/
def δ (pr e E : Nd → ℝ) (n : Nd) : ℝ :=
  min (E n) (exp ((∑ k, pr k * log (e k) - ∑ k ∈ univ.erase n, pr k * Λ E k) / pr n))

/-- Price-free floor for capped log utility. -/
theorem floor_log (pr e E c : Nd → ℝ) (hpr : ∀ n, 0 < pr n) (hE : ∀ n, 0 < E n) (hc : ∀ n, 0 < c n)
    (hU : ∑ k, pr k * log (e k) ≤ ∑ k, pr k * ut (E k) (c k)) (n : Nd) : δ pr e E n ≤ c n := by
  rcases le_or_gt (E n) (c n) with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    have hsplit := (add_sum_erase univ (fun k => pr k * ut (E k) (c k)) (mem_univ n)).symm
    have hrest : ∑ k ∈ univ.erase n, pr k * ut (E k) (c k) ≤ ∑ k ∈ univ.erase n, pr k * Λ E k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ut_le (hE k) (hc k)) (hpr k).le
    have hn : pr n * log (c n) ≥ ∑ k, pr k * log (e k) - ∑ k ∈ univ.erase n, pr k * Λ E k := by
      rw [← ut_eq h.le]; linarith
    have hl : (∑ k, pr k * log (e k) - ∑ k ∈ univ.erase n, pr k * Λ E k) / pr n ≤ log (c n) := by
      rw [div_le_iff₀ (hpr n)]; linarith
    calc exp (_ / pr n) ≤ exp (log (c n)) := exp_le_exp.2 hl
      _ = c n := exp_log (hc n)

/-- Marginal utility bound below the cap (analogue of `marg_le`). -/
theorem marg_le_log (pr e E c : Nd → ℝ) (hpr : ∀ n, 0 < pr n) (hE : ∀ n, 0 < E n)
    (hc : ∀ n, 0 < c n) (hU : ∑ k, pr k * log (e k) ≤ ∑ k, pr k * ut (E k) (c k)) (n : Nd) :
    (c n)⁻¹ ≤ (δ pr e E n)⁻¹ := by
  have hδ : 0 < δ pr e E n := lt_min (hE n) (exp_pos _)
  exact inv_anti₀ hδ (floor_log pr e E c hpr hE hc hU n)

omit [DecidableEq Nd] in
/-- The endowment satisfies the participation constraint when it lies below the cap. -/
theorem endow_ok (pr e E : Nd → ℝ) (heE : ∀ n, e n ≤ E n) :
    ∑ k, pr k * log (e k) ≤ ∑ k, pr k * ut (E k) (e k) :=
  le_of_eq (sum_congr rfl fun k _ => by rw [ut_eq (heE k)])

end LogCapFloor

end

#print axioms LogCapFloor.ut_le
#print axioms LogCapFloor.ut_strict
#print axioms LogCapFloor.ut_deriv
#print axioms LogCapFloor.floor_log
#print axioms LogCapFloor.marg_le_log
