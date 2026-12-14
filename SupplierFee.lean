import Mathlib

/-! Stage 720 (draft): the committed fee set by a log-utility supplier (699's open item).

699: the supplier of a committed running cost `c` receives `min(n_s, f)` in state `s` (owners keep
`max(n_s − f, 0)`), and a fee breaking even IN EXPECTATION exists iff `c ≤ E[n]`. Here the supplier is a household
with log utility and wealth `W0 > c`: it pays `c` now and receives `min(n_s, f)`, so it accepts a fee `f` iff
`g f = Σ_s π_s log(W0 − c + min(n_s, f)) ≥ log W0`.

(i)   `g_mono`: `g` is nondecreasing in the fee and bounded by its value with full pass-through `G = Σ π log(W0 − c + n)`.
(ii)  `fee_exists`: a fee at which the supplier exactly breaks even in expected log wealth exists, in
      `[0, Σ_s n_s]`, iff `log W0 ≤ G` (intermediate value theorem; `g 0 = log(W0 − c) < log W0`).
(iii) `fee_needs`: conversely, any acceptable fee requires `log W0 ≤ G`.

Since `log` is concave, `G ≤ log(W0 − c + E n)`, so the log supplier needs `c < E n` strictly whenever payoffs are
risky: risk aversion raises the break-even fee above 699's expected-value fee.
Not claimed: the supplier's saving and portfolio decision (here its wealth is fixed); equilibrium among
competing suppliers.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace SupplierFee

variable {Sx : Type*} [Fintype Sx]

/-- Expected log wealth of the supplier at fee `f`. -/
def g (π n : Sx → ℝ) (W0 c f : ℝ) : ℝ := ∑ s, π s * Real.log (W0 - c + min (n s) f)

variable {π n : Sx → ℝ} {W0 c : ℝ} (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) (hc : c < W0)
include hπ hn hc

omit [Fintype Sx] hπ in
lemma arg_pos {f : ℝ} (hf : 0 ≤ f) (s : Sx) : 0 < W0 - c + min (n s) f := by
  have := le_min (hn s) hf; linarith

/-- (i) The supplier's value rises with the fee, up to full pass-through. -/
theorem g_mono {f f' : ℝ} (hf : 0 ≤ f) (hff : f ≤ f') : g π n W0 c f ≤ g π n W0 c f' :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (arg_pos hn hc hf s) (by have := min_le_min_left (n s) hff; linarith)) (hπ s)

theorem g_le_full {f : ℝ} (hf : 0 ≤ f) : g π n W0 c f ≤ ∑ s, π s * Real.log (W0 - c + n s) :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (arg_pos hn hc hf s) (by have := min_le_left (n s) f; linarith)) (hπ s)

/-- (iii) An acceptable fee requires the full pass-through value to beat the status quo. -/
theorem fee_needs {f : ℝ} (hf : 0 ≤ f) (hacc : Real.log W0 ≤ g π n W0 c f) :
    Real.log W0 ≤ ∑ s, π s * Real.log (W0 - c + n s) :=
  hacc.trans (g_le_full hπ hn hc hf)

omit hπ in
/-- (ii) A break-even fee exists under the condition. -/
theorem fee_exists (hc0 : 0 < c) (h1 : ∑ s, π s = 1)
    (hG : Real.log W0 ≤ ∑ s, π s * Real.log (W0 - c + n s)) :
    ∃ f ∈ Icc (0 : ℝ) (∑ s, n s), g π n W0 c f = Real.log W0 := by
  have hN : 0 ≤ ∑ s, n s := sum_nonneg fun s _ => hn s
  have hcont : ContinuousOn (g π n W0 c) (Icc 0 (∑ s, n s)) := by
    unfold g
    refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log (by fun_prop) fun x hx => (arg_pos hn hc hx.1 s).ne'
  have h0 : g π n W0 c 0 = Real.log (W0 - c) := by
    unfold g
    have : ∀ s, min (n s) 0 = 0 := fun s => min_eq_right (hn s)
    simp only [this, add_zero]
    rw [← sum_mul, h1, one_mul]
  have hfull : g π n W0 c (∑ s, n s) = ∑ s, π s * Real.log (W0 - c + n s) := by
    unfold g
    refine sum_congr rfl fun s _ => ?_
    rw [min_eq_left (single_le_sum (fun t _ => hn t) (mem_univ s))]
  have hlow : g π n W0 c 0 ≤ Real.log W0 := by
    rw [h0]; exact Real.log_le_log (by linarith) (by linarith)
  obtain ⟨f, hf, hgf⟩ := intermediate_value_Icc hN hcont ⟨hlow, hfull ▸ hG⟩
  exact ⟨f, hf, hgf⟩

end SupplierFee

end

#print axioms SupplierFee.fee_exists
#print axioms SupplierFee.fee_needs
