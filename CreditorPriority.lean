import WriteOffIncidence

/-! Stage 416: several creditors with legal priority.

Stage 412 had one trade creditor. Here a senior and a junior creditor deliver inputs of cost
`cs > 0` and `cj > 0` and are owed `Ps` and `Pj`. In state `s` the enterprise can pay at most
`R s ≥ 0`. Absolute priority: the senior receives `min Ps (R s)`, and the junior receives
`min Pj (max (R s − Ps) 0)`, so the junior is paid from what is left after the senior.

Proved:

(i) `total_paid`: in every state the two creditors together receive `min (R s) (Ps + Pj)`.
    Priority changes who is paid, not how much is paid in total;
(ii) `absolute_priority`: if the junior receives anything in a state, the senior is paid in
     full in that state;
(iii) `split_identity`: at any senior price, the senior's expected receipts plus the expected
      residual left for the junior equal expected capacity;
(iv) `both_funded`: if `cs + cj ≤ ∑ π s · R s`, competitive (zero-expected-profit) prices
     exist for both, senior first and then junior on the residual. Priority alone does not
     ration the junior when total expected capacity covers total cost;
(v) `junior_rationed`: if `cs + cj > ∑ π s · R s`, then at any senior zero-profit price no
    junior price gives the junior zero expected profit;
(vi) each creditor's markup equals its own expected write-off (stage 412's identity applied
     to each tranche);
(vii) example: two equally likely states with capacity 12 and 0, `cs = 2` and `cj = 3`. Then
      `Ps = 4` and `Pj = 6`, with markups (= expected write-offs) of 2 and 3.

Not proved: legal enforceability of priority, more than two classes, pro-rata sharing within a
class, risk-averse creditors, strategic default or renegotiation. Debt-like trade credit is
modelled, not ruled out. -/
noncomputable section
open scoped BigOperators

namespace CreditorPriority
open WriteOffIncidence

variable {S : Type*} [Fintype S]

/-- What is left for the junior after the senior is paid. -/
def residual (R : S → ℝ) (Ps : ℝ) (s : S) : ℝ := max (R s - Ps) 0

omit [Fintype S] in
theorem residual_nonneg (R : S → ℝ) (Ps : ℝ) (s : S) : 0 ≤ residual R Ps s :=
  le_max_right _ _

/-- (i) Total paid per state. -/
theorem total_paid {r Ps Pj : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ Ps) (hj : 0 ≤ Pj) :
    min Ps r + min Pj (max (r - Ps) 0) = min r (Ps + Pj) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- (ii) Absolute priority. -/
theorem absolute_priority {r Ps Pj : ℝ} (h : 0 < min Pj (max (r - Ps) 0)) :
    min Ps r = Ps := by
  by_contra hne
  have hlt : r < Ps := by
    rcases lt_or_ge r Ps with h' | h'
    · exact h'
    · exact absurd (min_eq_left h') hne
  have : max (r - Ps) 0 = 0 := max_eq_right (by linarith)
  rw [this] at h
  linarith [min_le_right Pj 0]

/-- (iii) Senior receipts plus the expected residual equal expected capacity. -/
theorem split_identity (π R : S → ℝ) (Ps : ℝ) :
    receipts π R Ps + ∑ s, π s * residual R Ps s = ∑ s, π s * R s := by
  unfold receipts residual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_add]
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- (iv) Both tranches are funded when total expected capacity covers total cost. -/
theorem both_funded (π R : S → ℝ) (hR : ∀ s, 0 ≤ R s) {cs cj : ℝ} (hcs : 0 < cs)
    (hcj : 0 < cj) (hcap : cs + cj ≤ ∑ s, π s * R s) :
    ∃ Ps Pj, 0 ≤ Ps ∧ 0 ≤ Pj ∧ receipts π R Ps = cs ∧
      receipts π (residual R Ps) Pj = cj := by
  obtain ⟨Ps, hPs, hrs⟩ := price_exists π R hR hcs (by linarith)
  have hres : cj ≤ ∑ s, π s * residual R Ps s := by
    have := split_identity π R Ps
    linarith
  obtain ⟨Pj, hPj, hrj⟩ := price_exists π (residual R Ps) (residual_nonneg R Ps) hcj hres
  exact ⟨Ps, Pj, hPs, hPj, hrs, hrj⟩

/-- (v) When total expected capacity is below total cost, the junior is rationed. -/
theorem junior_rationed (π R : S → ℝ) (hπ : ∀ s, 0 ≤ π s) {cs cj Ps : ℝ}
    (hcap : ∑ s, π s * R s < cs + cj) (hs : receipts π R Ps = cs) (Pj : ℝ) :
    receipts π (residual R Ps) Pj ≠ cj := by
  have := split_identity π R Ps
  exact rationing π (residual R Ps) hπ (by linarith) Pj

/-- (vi) Each tranche's markup is its expected write-off. -/
theorem markups (π R : S → ℝ) (hπ : ∑ s, π s = 1) {Ps Pj cs cj : ℝ}
    (hs : receipts π R Ps = cs) (hj : receipts π (residual R Ps) Pj = cj) :
    Ps - cs = expectedWriteOff π R Ps ∧
      Pj - cj = expectedWriteOff π (residual R Ps) Pj :=
  ⟨markup_eq_expected_writeOff π R hπ hs, markup_eq_expected_writeOff π _ hπ hj⟩

/-! ### Example -/

theorem example_senior : receipts πx Rx 4 = 2 := by
  unfold receipts; rw [Fintype.sum_bool]; norm_num [πx, Rx]

theorem example_junior : receipts πx (residual Rx 4) 6 = 3 := by
  unfold receipts residual; rw [Fintype.sum_bool]; norm_num [πx, Rx]

theorem example_writeOffs :
    expectedWriteOff πx Rx 4 = 2 ∧ expectedWriteOff πx (residual Rx 4) 6 = 3 := by
  unfold expectedWriteOff residual
  rw [Fintype.sum_bool, Fintype.sum_bool]
  norm_num [πx, Rx]


/-- Non-vacuity witness for `both_funded` on the stage-412 example
(two equally likely states, capacity `0` and `12`): senior cost `2`
and junior cost `3`, total `5 ≤ 6 = ∑ s : Bool, πx s * Rx s`, are both
funded at some prices, and each markup is the expected write-off of
its tranche, by `markups`. -/
theorem witness_both_funded :
    ∃ Ps Pj : ℝ, 0 ≤ Ps ∧ 0 ≤ Pj ∧ receipts πx Rx Ps = 2 ∧
      receipts πx (residual Rx Ps) Pj = 3 ∧
      Ps - 2 = expectedWriteOff πx Rx Ps ∧
      Pj - 3 = expectedWriteOff πx (residual Rx Ps) Pj := by
  obtain ⟨Ps, Pj, hPs, hPj, hs, hj⟩ := both_funded (cs := (2 : ℝ))
    (cj := (3 : ℝ)) πx Rx (fun s => by cases s <;> norm_num [Rx])
    (by norm_num) (by norm_num) (by norm_num [πx, Rx, Fintype.sum_bool])
  exact ⟨Ps, Pj, hPs, hPj, hs, hj,
    markups πx Rx (by norm_num [πx, Fintype.sum_bool]) hs hj⟩

/-- NEGATIVE for `both_funded`, dropping the named hypothesis
`hcap : cs + cj ≤ ∑ s, π s * R s`. Same example with senior cost `2`
and junior cost `5`, total `7 > 6`: the junior tranche cannot be
funded at any price once the senior is paid, by `junior_rationed`. -/
theorem both_funded_NEGATIVE :
    ¬ ((2 : ℝ) + 5 ≤ ∑ s : Bool, πx s * Rx s) ∧
    ¬ ∃ Ps Pj : ℝ, 0 ≤ Ps ∧ 0 ≤ Pj ∧ receipts πx Rx Ps = 2 ∧
      receipts πx (residual Rx Ps) Pj = 5 := by
  refine ⟨by norm_num [πx, Rx, Fintype.sum_bool], ?_⟩
  rintro ⟨Ps, Pj, -, -, hs, hj⟩
  exact junior_rationed πx Rx (fun s => by cases s <;> norm_num [πx])
    (by norm_num [πx, Rx, Fintype.sum_bool]) hs Pj hj
end CreditorPriority

#print axioms CreditorPriority.total_paid
#print axioms CreditorPriority.absolute_priority
#print axioms CreditorPriority.split_identity
#print axioms CreditorPriority.both_funded
#print axioms CreditorPriority.junior_rationed
#print axioms CreditorPriority.markups
#print axioms CreditorPriority.example_senior
#print axioms CreditorPriority.example_junior
#print axioms CreditorPriority.example_writeOffs
#print axioms CreditorPriority.witness_both_funded
#print axioms CreditorPriority.both_funded_NEGATIVE
