import OperatingCost

/-! Stage 699 (draft): running costs committed before the state is known, with limited liability (690's open item).

In 690 a unit runs only after the state is known, so its operating cost is paid only when covered. Here the cost is
COMMITTED: a supplier (labour, materials) is promised the fee `f ≥ 0` per unit before the state is known. Under
limited liability the owner's obligation is capped by what the unit pays (`n ≥ 0`):
  owner receives `max(n − f, 0)`, supplier receives `min(n, f)`, supplier's shortfall `max(f − n, 0)`.

(i)   `split`: owner + supplier = what the unit pays. Nothing is created or lost, and owners' income never falls below
      zero, which was 690's worry about committed costs.
(ii)  `shortfall_eq`: supplier's receipt + shortfall = the fee; the shortfall is positive exactly in states where
      the unit does not cover the fee.
(iii) `fair_fee`: a supplier who must break even in expectation, `Σ_s π_s min(n_s, f) = c` (its real cost `c`),
      can do so with some fee `f ≥ 0` iff `0 ≤ c ≤ Σ_s π_s n_s`. Committed costs are financeable iff the unit
      covers them in expectation, and the fee then includes the premium for bearing the shortfall
      (`fee_ge`: `f ≥ c`).
(iv)  `ll_path`: owners' cash flow `max(n − f, 0)` is 690's with `oc := f` (state-independent), so 690's loop
      applies unchanged: exactly one path for every sequence of states, savings positive. Limited liability moves
      the bad-state loss onto the supplier, and the supplier prices it into the fee.

Not claimed: the supplier's own household problem (the fee is set by expected break-even, not by the supplier's
log utility over the shortfall states); fees that depend on the installed stock other than through `f X`.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace LimitedLiability
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle
  InstalledCapital JointLoop PooledLoop Reserves OperatingCost

/-- (i) Owner + supplier = the unit's payoff. -/
theorem split {n f : ℝ} (_hn : 0 ≤ n) : max (n - f) 0 + min n f = n := by
  rcases le_total n f with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- (ii) Supplier's receipt + shortfall = the fee. -/
theorem shortfall_eq (n f : ℝ) : min n f + max (f - n) 0 = f := by
  rcases le_total n f with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem shortfall_pos_iff (n f : ℝ) : 0 < max (f - n) 0 ↔ n < f := by
  constructor
  · intro h; by_contra h'; push Not at h'; rw [max_eq_right (by linarith)] at h; exact lt_irrefl _ h
  · intro h; rw [max_eq_left (by linarith)]; linarith

variable {Sx : Type*} [Fintype Sx]

/-- Expected receipt at fee `f`. -/
def recv (π n : Sx → ℝ) (f : ℝ) : ℝ := ∑ s, π s * min (n s) f

/-- (iii) A break-even fee exists iff the unit covers the cost in expectation. -/
theorem fair_fee {π n : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) {c : ℝ} (hc : 0 ≤ c) :
    (∃ f, 0 ≤ f ∧ recv π n f = c) ↔ c ≤ ∑ s, π s * n s := by
  constructor
  · rintro ⟨f, _, hf⟩
    rw [← hf]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hπ s)
  · intro hle
    set M := ∑ s, n s
    have hM : 0 ≤ M := sum_nonneg fun s _ => hn s
    have hcont : ContinuousOn (recv π n) (Icc 0 M) :=
      (continuous_finsetSum _ fun s _ => continuous_const.mul
        (continuous_const.min continuous_id)).continuousOn
    have h0 : recv π n 0 ≤ c := by
      unfold recv
      rw [show ∑ s, π s * min (n s) 0 = 0 from sum_eq_zero fun s _ => by
        rw [min_eq_right (hn s)]; ring]
      exact hc
    have hMv : recv π n M = ∑ s, π s * n s := by
      unfold recv
      exact sum_congr rfl fun s _ => by
        rw [min_eq_left (single_le_sum (f := n) (fun t _ => hn t) (mem_univ s))]
    obtain ⟨f, hf, hfv⟩ := intermediate_value_Icc hM hcont ⟨h0, hMv ▸ hle⟩
    exact ⟨f, hf.1, hfv⟩

/-- (iii) The fee is at least the cost (it carries the shortfall premium). -/
theorem fee_ge {π n : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) {f c : ℝ}
    (hf : recv π n f = c) : c ≤ f := by
  rw [← hf]; unfold recv
  calc ∑ s, π s * min (n s) f ≤ ∑ s, π s * f :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hπ s)
    _ = f := by rw [← sum_mul, hπ1, one_mul]

variable {J Hh : Type*} [Fintype J] [Fintype Hh]

/-- (iv) Owners' cash flow under limited liability is 690's with `oc := f`; the path exists and is unique. -/
theorem ll_path [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} (f : (J → ℝ) → J → ℝ)
    {d : J → ℝ} {lam : ℝ} (hd1 : ∀ j, d j ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {p0 : St Hh J} (hp0 : Ok p0) (ω : ℕ → Sx) :
    ∃ Pa : ℕ → St Hh J, (Pa 0 = p0 ∧ ∀ t, OStep P (fun X _ j => f X j) d lam (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, Ok (Pa t)) ∧
      ∀ Qa : ℕ → St Hh J, (Qa 0 = p0 ∧ ∀ t, OStep P (fun X _ j => f X j) d lam (Qa t) (ω t) (Qa (t + 1))) →
        Qa = Pa :=
  opath_exists_unique hd1 hl0 hl1 hp0 ω

end LimitedLiability

end

#print axioms LimitedLiability.split
#print axioms LimitedLiability.fair_fee
#print axioms LimitedLiability.ll_path
