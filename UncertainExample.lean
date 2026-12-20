import MultiPeriodTrace
import GovernanceWelfare

/-! Stage 434: exact example under uncertainty with alternative governance rules.

Same economy as stage 423: households (5, 0), (3, 5), (2, 5) units of farm and workshop, 10
units each, outputs (2, 1), farm reserve 1, pool resources 6 at date 2. Date 1 is normal and
pays (10, 11, 9). Date 2 is UNCERTAIN: the good state (probability 1/2) has no loss, the bad
state (probability 1/2) a workshop loss of 14.

Two governance choices are compared, each in both states:

A. Distribution rule (stage 432): pro rata to holdings vs equal split of the total.
   * Pro rata: good (10, 11, 9), bad (10, 9, 7); expected (10, 10, 8); expected total 28.
   * Equal split: good (10, 10, 10), bad (26/3, 26/3, 26/3).
   * `log_equal_beats_pro_rata`: in BOTH states equal split gives higher total log welfare
     (1000 > 990 and (26/3)^3 > 630), but it pays household 1 less than its pro-rata claim in
     the good state (10 < 11) and household 0 less in the bad state (26/3 < 10).
B. Reserve rule for the workshop: reserve 4 (stage 423) vs reserve 0.
   * With reserve 0 the bad state's owners bear 8 instead of 4 (net per unit 1/5 instead of
     3/5), and pay-outs are (10, 7, 5) instead of (10, 9, 7). The reserve shifts loss from
     owners to the funded buffer; it does not remove it (accounting is exact in both).
Reinvestment: in each state each household reinvests half its date-2 pro-rata distribution in
a new farm issue at price 2; farm shares sum to 1 and next-date resources are positive in both
states.

The numbers are a fixture illustrating proved stages, not data about real enterprises. -/
noncomputable section
open scoped BigOperators

namespace UncertainExample
open CycleWaterfall MultiPeriodTrace

/-! ### Date-2 states -/

theorem good_net : net L1 B out N 6 (by norm_num) = ![2, 1] := by
  funext j
  fin_cases j <;>
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
      Fin.sum_univ_two, L1, B, out, N]

theorem good_dist : dist hold (net L1 B out N 6 (by norm_num)) = ![10, 11, 9] := by
  rw [good_net]; exact date1_dist

theorem bad_dist : dist hold (net L2 B out N 6 (by norm_num)) = ![10, 9, 7] := by
  rw [date2_net]; exact date2_dist

/-- Expected pro-rata distribution with probability 1/2 on each state. -/
theorem expected_dist (i : Fin 3) :
    (1 / 2) * dist hold (net L1 B out N 6 (by norm_num)) i +
      (1 / 2) * dist hold (net L2 B out N 6 (by norm_num)) i = (![10, 10, 8] : Fin 3 → ℝ) i := by
  rw [good_dist, bad_dist]
  fin_cases i <;> norm_num

/-- Expected total: 28 = (30 + 26)/2. -/
theorem expected_total :
    ∑ i, ((1 / 2) * dist hold (net L1 B out N 6 (by norm_num)) i +
      (1 / 2) * dist hold (net L2 B out N 6 (by norm_num)) i) = 28 := by
  simp only [expected_dist]
  norm_num [Fin.sum_univ_three]

/-! ### A. Distribution rule: pro rata vs equal split -/

theorem equal_good : (fun i : Fin 3 => GovernanceWelfare.equalRule 30 i) = fun _ => 10 := by
  funext i; norm_num [GovernanceWelfare.equalRule]

theorem equal_bad : (fun i : Fin 3 => GovernanceWelfare.equalRule 26 i) = fun _ => 26 / 3 := by
  funext i; norm_num [GovernanceWelfare.equalRule]

/-- Equal split gives higher total log welfare in both states. -/
theorem log_equal_beats_pro_rata :
    Real.log 10 + Real.log 11 + Real.log 9 < 3 * Real.log 10 ∧
      Real.log 10 + Real.log 9 + Real.log 7 < 3 * Real.log (26 / 3) := by
  constructor
  · rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- ... but it pays less than the pro-rata claim. -/
theorem equal_below_claims :
    GovernanceWelfare.equalRule (H := Fin 3) 30 1 < 11 ∧
      GovernanceWelfare.equalRule (H := Fin 3) 26 0 < 10 := by
  constructor <;> norm_num [GovernanceWelfare.equalRule]

/-! ### B. Reserve rule: workshop reserve 4 vs 0 -/

def B0 : Fin 2 → ℝ := ![1, 0]

theorem bad_waterfall_noReserve :
    reserveUse L2 B0 1 = 0 ∧ FundedProtection.payout (pool L2 B0 6 (by norm_num)) 1 = 6 ∧
      ownerLoss L2 B0 6 (by norm_num) 1 = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [reserveUse, ownerLoss, excess, pool, FundedProtection.payout,
      FundedProtection.total, Fin.sum_univ_two, L2, B0]

theorem bad_net_noReserve : net L2 B0 out N 6 (by norm_num) = ![2, 1 / 5] := by
  funext j
  fin_cases j <;>
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
      Fin.sum_univ_two, L2, B0, out, N]

theorem bad_dist_noReserve : dist hold (net L2 B0 out N 6 (by norm_num)) = ![10, 7, 5] := by
  rw [bad_net_noReserve]
  funext i
  fin_cases i <;> norm_num [MultiPeriodTrace.dist, hold, Fin.sum_univ_two]

/-- The good state is unaffected by the reserve choice. -/
theorem good_net_noReserve : net L1 B0 out N 6 (by norm_num) = ![2, 1] := by
  funext j
  fin_cases j <;>
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
      Fin.sum_univ_two, L1, B0, out, N]

/-! ### Reinvestment in each state -/

def units (d : Fin 3 → ℝ) (i : Fin 3) : ℝ := hold i 0 + d i / 2 / 2

theorem reinvest_shares (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, CycleGovernance.share (∑ k, units d k) (units d) i = 1 := by
  have hpos : 0 < ∑ k, units d k := by
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    rw [Fin.sum_univ_three]; norm_num [units, hold]; linarith
  unfold CycleGovernance.share
  rw [← Finset.sum_div, div_self hpos.ne']

theorem next_resources_pos :
    (∀ i, 0 < 1 + (![10, 11, 9] : Fin 3 → ℝ) i / 2) ∧
      (∀ i, 0 < 1 + (![10, 9, 7] : Fin 3 → ℝ) i / 2) ∧
      (∀ i, 0 < 1 + (![10, 7, 5] : Fin 3 → ℝ) i / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num


/-- Witness (Stage 434): `expected_total` and `reinvest_shares` on the
fixture: the expected pro-rata distribution over the good and bad states
totals `28`, and reinvesting the good-state distribution `![10, 11, 9]`
gives farm shares summing to `1`. -/
theorem stage434_witness_expected_reinvest :
    (∑ i : Fin 3, ((1 / 2 : ℝ) * dist hold (net L1 B out N 6 (by norm_num)) i +
        (1 / 2 : ℝ) * dist hold (net L2 B out N 6 (by norm_num)) i) = 28) ∧
      ∑ i : Fin 3,
        CycleGovernance.share (∑ k : Fin 3, units (![(10 : ℝ), 11, 9] : Fin 3 → ℝ) k)
          (units (![(10 : ℝ), 11, 9] : Fin 3 → ℝ)) i = 1 := by
  exact ⟨expected_total,
    reinvest_shares (![(10 : ℝ), 11, 9] : Fin 3 → ℝ)
      (fun i : Fin 3 => by fin_cases i <;> norm_num)⟩

/-- NEGATIVE (Stage 434): dropping the named hypothesis `hd`
(distributions are nonnegative) of `reinvest_shares` in the same fixture:
distribution `![-20, -12, -8]` makes every reinvested unit holding `0`,
so the shares sum to `0`, not `1`. -/
theorem stage434_negative_drop_dist_nonneg :
    ¬ ∑ i : Fin 3,
      CycleGovernance.share (∑ k : Fin 3, units (![(-20 : ℝ), -12, -8] : Fin 3 → ℝ) k)
        (units (![(-20 : ℝ), -12, -8] : Fin 3 → ℝ)) i = 1 := by
  norm_num [units, hold, CycleGovernance.share, Fin.sum_univ_three]

end UncertainExample

#print axioms UncertainExample.good_net
#print axioms UncertainExample.good_dist
#print axioms UncertainExample.bad_dist
#print axioms UncertainExample.expected_dist
#print axioms UncertainExample.expected_total
#print axioms UncertainExample.equal_good
#print axioms UncertainExample.equal_bad
#print axioms UncertainExample.log_equal_beats_pro_rata
#print axioms UncertainExample.equal_below_claims
#print axioms UncertainExample.bad_waterfall_noReserve
#print axioms UncertainExample.bad_net_noReserve
#print axioms UncertainExample.bad_dist_noReserve
#print axioms UncertainExample.good_net_noReserve
#print axioms UncertainExample.reinvest_shares
#print axioms UncertainExample.next_resources_pos
#print axioms UncertainExample.stage434_witness_expected_reinvest
#print axioms UncertainExample.stage434_negative_drop_dist_nonneg
