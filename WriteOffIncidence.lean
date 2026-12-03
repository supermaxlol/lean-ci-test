import PrimaryCRRAFormation

/-! Stage 412 (draft): who bears the write-off, as a competitive equilibrium.

Stages 401–404 end with a write-off: loss beyond the reserve, the pool and owners'
limited liability. Someone outside the owners bears it. Here that party is a supplier
who delivers an input of cost `c > 0` now and is owed a price `P` later. In state `s`
(probability `π s`) the enterprise can pay at most `R s ≥ 0`, so the supplier receives
`min P (R s)` and writes off `max (P − R s) 0`. Suppliers are competitive: the price
gives them zero expected profit, `∑ π s · min P (R s) = c`.

Proved:

(i) existence: if `c ≤ ∑ π s · R s` (expected capacity covers cost), a zero-profit price
    `P ≥ 0` exists (intermediate value theorem);
(ii) incidence: at any zero-profit price the markup over cost equals the expected
     write-off exactly: `P − c = ∑ π s · max (P − R s) 0`. Realised write-offs fall on
     the supplier, but in expectation the owners pay them through the price;
(iii) rationing: if `c > ∑ π s · R s`, no price gives the supplier zero expected profit,
      so a competitive supplier does not deliver;
(iv) example: two equally likely states with capacity 12 and 0 and cost 4: the price is
     8, the expected write-off is 4, and the markup is 4.

This is a debt-like trade-credit contract. Nothing here says such contracts are
unnecessary; it says who bears the write-off and how it is priced. Not proved: risk-averse
suppliers, strategic default, renegotiation, legal priority among several creditors. -/
noncomputable section
open scoped BigOperators

namespace WriteOffIncidence

variable {S : Type*} [Fintype S]

/-- Expected receipts of the supplier at price `P`. -/
def receipts (π R : S → ℝ) (P : ℝ) : ℝ := ∑ s, π s * min P (R s)

/-- Expected write-off at price `P`. -/
def expectedWriteOff (π R : S → ℝ) (P : ℝ) : ℝ := ∑ s, π s * max (P - R s) 0

theorem receipts_continuous (π R : S → ℝ) : Continuous (receipts π R) := by
  unfold receipts
  exact continuous_finsetSum _ fun s _ =>
    continuous_const.mul (continuous_id.min continuous_const)

theorem receipts_zero (π R : S → ℝ) (hR : ∀ s, 0 ≤ R s) : receipts π R 0 = 0 := by
  unfold receipts
  exact Finset.sum_eq_zero fun s _ => by rw [min_eq_left (hR s), mul_zero]

theorem receipts_top (π R : S → ℝ) (hR : ∀ s, 0 ≤ R s) :
    receipts π R (∑ s, R s) = ∑ s, π s * R s := by
  unfold receipts
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [min_eq_right (Finset.single_le_sum (fun t _ => hR t) (Finset.mem_univ s))]

/-- Existence of a zero-profit price. -/
theorem price_exists (π R : S → ℝ) (hR : ∀ s, 0 ≤ R s) {c : ℝ} (hc : 0 < c)
    (hcap : c ≤ ∑ s, π s * R s) :
    ∃ P, 0 ≤ P ∧ receipts π R P = c := by
  have hsum : 0 ≤ ∑ s, R s := Finset.sum_nonneg fun s _ => hR s
  have hmem : c ∈ Set.Icc (receipts π R 0) (receipts π R (∑ s, R s)) := by
    rw [receipts_zero π R hR, receipts_top π R hR]
    exact ⟨hc.le, hcap⟩
  obtain ⟨P, hP, hPc⟩ := intermediate_value_Icc hsum
    (receipts_continuous π R).continuousOn hmem
  exact ⟨P, hP.1, hPc⟩

/-- Incidence: the markup equals the expected write-off. -/
theorem markup_eq_expected_writeOff (π R : S → ℝ) (hπ : ∑ s, π s = 1) {P c : ℝ}
    (hP : receipts π R P = c) : P - c = expectedWriteOff π R P := by
  rw [← hP]
  unfold receipts expectedWriteOff
  have h : ∀ s, π s * max (P - R s) 0 = π s * P - π s * min P (R s) := by
    intro s
    rcases le_total P (R s) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ,
    one_mul]

/-- Rationing: when expected capacity is below cost, no price gives zero profit. -/
theorem rationing (π R : S → ℝ) (hπ : ∀ s, 0 ≤ π s) {c : ℝ}
    (hcap : ∑ s, π s * R s < c) (P : ℝ) : receipts π R P ≠ c := by
  intro h
  have : receipts π R P ≤ ∑ s, π s * R s :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hπ s)
  linarith

/-! ### Example -/

def πx : Bool → ℝ := fun _ => 1 / 2
def Rx : Bool → ℝ := fun s => if s then 12 else 0

theorem example_price : receipts πx Rx 8 = 4 := by
  unfold receipts; rw [Fintype.sum_bool]; norm_num [πx, Rx]

theorem example_writeOff : expectedWriteOff πx Rx 8 = 4 := by
  unfold expectedWriteOff; rw [Fintype.sum_bool]; norm_num [πx, Rx]

end WriteOffIncidence

#print axioms WriteOffIncidence.price_exists
#print axioms WriteOffIncidence.markup_eq_expected_writeOff
#print axioms WriteOffIncidence.rationing
#print axioms WriteOffIncidence.example_price
#print axioms WriteOffIncidence.example_writeOff
