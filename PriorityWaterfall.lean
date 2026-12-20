import CreditorPriority

/-! Stage 419: any number of creditor classes; priority versus pro rata.

Stage 416 had two creditors. Here a list of claims `P₁, P₂, …` (most senior first) is paid
from capacity `r ≥ 0` by absolute priority: each class takes `min Pₖ (what is left)` and
passes on the rest.

Proved:

(i) `total_priority`: the classes together receive `min r (∑ P)`, for any number of classes;
(ii) `pay_le`, `pay_nonneg`: each class receives between 0 and its claim;
(iii) `priority_head`: if any later class receives anything, the first class is paid in
      full. Since the rule is the same at every level, this holds for every class relative
      to all classes behind it;
(iv) `total_prorata`: paying every class the same fraction `min r (∑ P) / ∑ P` of its claim
     pays the same total;
(v) example: two claims of 6 and capacity 6. Priority pays (6, 0) and pro rata pays (3, 3).
    The total is the same and the split differs. The choice between rules decides who bears
    the shortfall, not how large it is.

Not proved: which rule is fair or lawful, the effect of the rule on prices (stage 416 covers
two classes), strategic behaviour by classes. -/
noncomputable section
open scoped BigOperators

namespace PriorityWaterfall

/-- Payments under absolute priority, most senior first. -/
def pay : List ℝ → ℝ → List ℝ
  | [], _ => []
  | P :: Ps, r => min P r :: pay Ps (max (r - P) 0)

theorem total_priority : ∀ (Ps : List ℝ) (r : ℝ), 0 ≤ r → (∀ P ∈ Ps, 0 ≤ P) →
    (pay Ps r).sum = min r Ps.sum
  | [], r, hr, _ => by simp [pay, min_eq_right hr]
  | P :: Ps, r, hr, hP => by
    have hP0 : 0 ≤ P := hP P (by simp)
    have hrest : ∀ Q ∈ Ps, 0 ≤ Q := fun Q hQ => hP Q (by simp [hQ])
    have hsum : 0 ≤ Ps.sum := List.sum_nonneg hrest
    simp only [pay, List.sum_cons]
    rw [total_priority Ps _ (le_max_right _ _) hrest]
    rw [min_comm (max (r - P) 0) Ps.sum]
    exact CreditorPriority.total_paid hr hP0 hsum

theorem pay_nonneg : ∀ (Ps : List ℝ) (r : ℝ), 0 ≤ r → (∀ P ∈ Ps, 0 ≤ P) →
    ∀ x ∈ pay Ps r, 0 ≤ x
  | [], _, _, _ => by simp [pay]
  | P :: Ps, r, hr, hP => by
    intro x hx
    simp only [pay, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_min (hP P (by simp)) hr
    · exact pay_nonneg Ps _ (le_max_right _ _) (fun Q hQ => hP Q (by simp [hQ])) x hx

theorem pay_le : ∀ (Ps : List ℝ) (r : ℝ), List.Forall₂ (· ≤ ·) (pay Ps r) Ps
  | [], _ => List.Forall₂.nil
  | _ :: Ps, _ => List.Forall₂.cons (min_le_left _ _) (pay_le Ps _)

/-- If anyone behind the first class receives something, the first class is paid in full. -/
theorem priority_head (P : ℝ) (Ps : List ℝ) (r : ℝ) (hrest : ∀ Q ∈ Ps, 0 ≤ Q)
    (h : 0 < (pay Ps (max (r - P) 0)).sum) : min P r = P := by
  by_contra hne
  have hlt : r < P := by
    rcases lt_or_ge r P with h' | h'
    · exact h'
    · exact absurd (min_eq_left h') hne
  have h0 : max (r - P) 0 = 0 := max_eq_right (by linarith)
  rw [h0, total_priority Ps 0 le_rfl hrest] at h
  have hsum : 0 ≤ Ps.sum := List.sum_nonneg hrest
  rw [min_eq_left hsum] at h
  exact lt_irrefl 0 h

/-- Pro-rata payments: every class receives the same fraction of its claim. -/
def prorata (Ps : List ℝ) (r : ℝ) : List ℝ := Ps.map (fun P => P * (min r Ps.sum / Ps.sum))

theorem total_prorata (Ps : List ℝ) (r : ℝ) (hpos : 0 < Ps.sum) :
    (prorata Ps r).sum = min r Ps.sum := by
  unfold prorata
  set c := min r Ps.sum / Ps.sum with hc
  have key : ∀ L : List ℝ, (L.map fun P => P * c).sum = L.sum * c := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  rw [key, hc]
  field_simp

/-- Both rules pay the same total. -/
theorem same_total (Ps : List ℝ) (r : ℝ) (hr : 0 ≤ r) (hP : ∀ P ∈ Ps, 0 ≤ P)
    (hpos : 0 < Ps.sum) : (pay Ps r).sum = (prorata Ps r).sum := by
  rw [total_priority Ps r hr hP, total_prorata Ps r hpos]

theorem example_priority : pay [6, 6] 6 = [6, 0] := by
  norm_num [pay]

theorem example_prorata : prorata [6, 6] 6 = [3, 3] := by
  norm_num [prorata]


/-- Non-vacuity witness for `same_total` and `total_priority`: claims
`[6, 6]` against resources `6`. Priority pays `[6, 0]`, pro rata pays
`[3, 3]`, and both totals equal `min 6 ([6, 6] : List ℝ).sum = 6`. -/
theorem witness_same_total :
    pay [(6 : ℝ), 6] 6 = [6, 0] ∧
    prorata [(6 : ℝ), 6] 6 = [3, 3] ∧
    (pay [(6 : ℝ), 6] 6).sum = (prorata [(6 : ℝ), 6] 6).sum ∧
    (pay [(6 : ℝ), 6] 6).sum = min 6 ([(6 : ℝ), 6]).sum := by
  have hP : ∀ P ∈ [(6 : ℝ), 6], 0 ≤ P := by
    intro P hP
    fin_cases hP <;> norm_num
  exact ⟨example_priority, example_prorata,
    same_total _ _ (by norm_num) hP (by norm_num),
    total_priority _ _ (by norm_num) hP⟩

/-- NEGATIVE for `total_priority`, dropping the named hypothesis
`∀ P ∈ Ps, 0 ≤ P`. Claims `[12, -6]` against resources `6`: the
negative claim is not nonnegative, the waterfall pays
`[6, -6]` with total `0`, while `min 6 ([12, -6] : List ℝ).sum = 6`,
so the total formula fails. -/
theorem total_priority_NEGATIVE :
    ¬ (∀ P ∈ [(12 : ℝ), -6], 0 ≤ P) ∧
    ¬ (pay [(12 : ℝ), -6] 6).sum = min 6 ([(12 : ℝ), -6]).sum := by
  constructor
  · intro h
    have hneg := h (-6) (by simp)
    norm_num at hneg
  · norm_num [pay]
end PriorityWaterfall

#print axioms PriorityWaterfall.total_priority
#print axioms PriorityWaterfall.pay_nonneg
#print axioms PriorityWaterfall.pay_le
#print axioms PriorityWaterfall.priority_head
#print axioms PriorityWaterfall.total_prorata
#print axioms PriorityWaterfall.same_total
#print axioms PriorityWaterfall.example_priority
#print axioms PriorityWaterfall.example_prorata
#print axioms PriorityWaterfall.witness_same_total
#print axioms PriorityWaterfall.total_priority_NEGATIVE
