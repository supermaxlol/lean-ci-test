import GovernanceWelfare

/-! Stage 456 (draft): how distribution rules change future resources through reinvestment.

A total payout `T ≥ 0` is distributed as `d` (`Σ d = T`, `d ≥ 0`). Household `i` reinvests a
fraction `ρ_i` of its payout in productive issues with gross output `g_i`; its reinvestment
productivity is `m_i = ρ_i g_i ≥ 0`. Next-period productive resources are `next d = Σ m_i d_i`.

(i) `common_neutral`: if all households have the same productivity `m`, every full-payout rule
    gives the same next-period resources `m T`; the rule is then purely distributional (450).
(ii) `next_le_max`, `max_attains`: in general `next d ≤ T · max m`, attained by paying
     everything to a most productive reinvestor: maximising future resources alone favours
     concentration.
(iii) `pro_rata_minus_equal`: exactly,
      `next(pro rata x) − next(equal) = T · Σ_i (x_i − 1/n) m_i`:
      pro rata yields more future resources iff ownership shares are positively aligned with
      reinvestment productivity.
(iv) `tradeoff_example`: two households, shares (3/4, 1/4), productivities (2, 1), `T = 4`:
     pro rata gives next resources 7, equal split 6, while equal split gives higher same-date
     log welfare (log 2 + log 2 > log 3 + log 1). A rule that raises future resources can lower
     current welfare; choosing between them is a normative and empirical question.

Not proved: productivities that respond to the rule, or welfare over infinitely many cycles
with this feedback. -/
noncomputable section
open scoped BigOperators

namespace ReinvestmentRules
open GovernanceWelfare

variable {H : Type*} [Fintype H]

def next (m d : H → ℝ) : ℝ := ∑ i, m i * d i

theorem common_neutral (m0 : ℝ) {d d' : H → ℝ} {T : ℝ} (hd : ∑ i, d i = T)
    (hd' : ∑ i, d' i = T) : next (fun _ => m0) d = next (fun _ => m0) d' := by
  unfold next; rw [← Finset.mul_sum, ← Finset.mul_sum, hd, hd']

theorem next_le_max {m d : H → ℝ} {T M : ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd : ∑ i, d i = T)
    (hM : ∀ i, m i ≤ M) : next m d ≤ T * M := by
  unfold next
  calc ∑ i, m i * d i ≤ ∑ i, M * d i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (hd0 i)
    _ = T * M := by rw [← Finset.mul_sum, hd, mul_comm]

theorem max_attains [DecidableEq H] (m : H → ℝ) (T : ℝ) (k : H) :
    next m (fun i => if i = k then T else 0) = T * m k := by
  unfold next; simp [mul_comm]

theorem pro_rata_minus_equal [Nonempty H] (m x : H → ℝ) (T : ℝ) :
    next m (proRata T x) - next m (equalRule T)
      = T * ∑ i, (x i - 1 / Fintype.card H) * m i := by
  unfold next proRata equalRule
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def x2 : Fin 2 → ℝ := ![3 / 4, 1 / 4]
def m2 : Fin 2 → ℝ := ![2, 1]

theorem tradeoff_example :
    next m2 (proRata 4 x2) = 7 ∧ next m2 (equalRule (H := Fin 2) 4) = 6 ∧
      Real.log (proRata 4 x2 0) + Real.log (proRata 4 x2 1)
        < Real.log (equalRule (H := Fin 2) 4 0) + Real.log (equalRule (H := Fin 2) 4 1) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [next, proRata, x2, m2, Fin.sum_univ_two]
  · norm_num [next, equalRule, m2, Fin.sum_univ_two]
  · norm_num [proRata, equalRule, x2]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end ReinvestmentRules

#print axioms ReinvestmentRules.common_neutral
#print axioms ReinvestmentRules.next_le_max
#print axioms ReinvestmentRules.max_attains
#print axioms ReinvestmentRules.pro_rata_minus_equal
#print axioms ReinvestmentRules.tradeoff_example
