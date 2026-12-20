import CycleWaterfall
import CycleGovernance

/-! Stage 423: an exact three-household, two-enterprise, multi-date trace.

Two enterprises (0: farm, 1: workshop), each with 10 units outstanding. Households hold
(5, 0), (3, 5) and (2, 5) units, and each has income 1 per date. Reserves are 1 (farm) and
4 (workshop). The stage-401 waterfall (reserve → pool → owners → nothing written off unless
owners are protected by limited liability) is evaluated exactly.

* Date 1 (normal): outputs (2, 1), no losses, pool resources 2. Net distributions per unit
  are (2, 1); households receive 10, 11 and 9, which total 30 = 10·2 + 10·1.
* Date 2 (adverse event at the workshop): loss 14. The reserve takes 4 and the pool has 6
  for a claim of 10, so it pays 6 and the owners bear 4 (0.4 per unit). Accounting:
  4 + 6 + 4 = 14. Net per unit (2, 3/5); households receive 10, 9 and 7, total 26.
* Reinvestment: each household puts half its date-2 distribution into a new farm issue at
  price 2. Proceeds are 13; the farm's units become 33/2; ownership shares of the farm move
  from (1/2, 3/10, 1/5) to (5/11, 7/22, 5/22) and still sum to 1. Next-date resources
  (income + kept half) are (6, 11/2, 9/2), all positive.
* Date 3 (counterexample): a workshop loss of 30 with the same reserve and pool leaves
  owners a loss of 20, so net per unit is −1. Without limited liability (stage 402),
  owners would owe money beyond output.

The numbers are a fixture. They illustrate the proved stages; they are not data about any
real enterprise. -/
noncomputable section
open scoped BigOperators

namespace MultiPeriodTrace
open CycleWaterfall

/-- Distribution to household `i` from per-unit nets. -/
def dist {H J : Type*} [Fintype J] (a : H → J → ℝ) (nt : J → ℝ) (i : H) : ℝ :=
  ∑ j, a i j * nt j

/-- Total distributions equal per-enterprise units times net. -/
theorem dist_total {H J : Type*} [Fintype H] [Fintype J] (a : H → J → ℝ) (nt : J → ℝ) :
    ∑ i, dist a nt i = ∑ j, (∑ i, a i j) * nt j := by
  unfold dist
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

def hold : Fin 3 → Fin 2 → ℝ := ![![5, 0], ![3, 5], ![2, 5]]
def N : Fin 2 → ℝ := fun _ => 10
def B : Fin 2 → ℝ := ![1, 4]
def out : Fin 2 → ℝ := ![2, 1]
def L1 : Fin 2 → ℝ := ![0, 0]
def L2 : Fin 2 → ℝ := ![0, 14]
def L3 : Fin 2 → ℝ := ![0, 30]

theorem hold_sum (j : Fin 2) : ∑ i, hold i j = N j := by
  fin_cases j <;> norm_num [hold, N, Fin.sum_univ_three]

/-! ### Date 1 -/

theorem date1_net : net L1 B out N 2 (by norm_num) = ![2, 1] := by
  funext j
  fin_cases j <;>
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
      Fin.sum_univ_two, L1, B, out, N]

theorem date1_dist : dist hold ![2, 1] = ![10, 11, 9] := by
  funext i
  fin_cases i <;> norm_num [dist, hold, Fin.sum_univ_two]

/-! ### Date 2: adverse event -/

theorem date2_waterfall :
    reserveUse L2 B 1 = 4 ∧ FundedProtection.payout (pool L2 B 6 (by norm_num)) 1 = 6 ∧
      ownerLoss L2 B 6 (by norm_num) 1 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [reserveUse, ownerLoss, excess, pool, FundedProtection.payout,
      FundedProtection.total, Fin.sum_univ_two, L2, B]

theorem date2_net : net L2 B out N 6 (by norm_num) = ![2, 3 / 5] := by
  funext j
  fin_cases j <;>
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
      Fin.sum_univ_two, L2, B, out, N]

theorem date2_dist : dist hold ![2, 3 / 5] = ![10, 9, 7] := by
  funext i
  fin_cases i <;> norm_num [dist, hold, Fin.sum_univ_two]

/-- Distributions are conserved: households receive exactly units × net, summed. -/
theorem date2_conserved : ∑ i, dist hold (net L2 B out N 6 (by norm_num)) i = 26 := by
  rw [dist_total, date2_net]
  simp only [hold_sum]
  norm_num [N, Fin.sum_univ_two]

/-! ### Reinvestment into a new farm issue at price 2 -/

def newUnits (i : Fin 3) : ℝ := (![10, 9, 7] : Fin 3 → ℝ) i / 2 / 2

theorem proceeds : ∑ i, 2 * newUnits i = 13 := by
  norm_num [newUnits, Fin.sum_univ_three]

def farm' (i : Fin 3) : ℝ := hold i 0 + newUnits i

theorem farm_units : ∑ i, farm' i = 33 / 2 := by
  norm_num [farm', newUnits, hold, Fin.sum_univ_three]

theorem farm_shares :
    (fun i => CycleGovernance.share (33 / 2) farm' i) = ![5 / 11, 7 / 22, 5 / 22] := by
  funext i
  fin_cases i <;> norm_num [CycleGovernance.share, farm', newUnits, hold]

theorem farm_shares_sum : ∑ i, CycleGovernance.share (33 / 2) farm' i = 1 :=
  CycleGovernance.share_sum (by norm_num) farm' farm_units

def nextResources (i : Fin 3) : ℝ := 1 + (![10, 9, 7] : Fin 3 → ℝ) i / 2

theorem next_resources : nextResources = ![6, 11 / 2, 9 / 2] ∧ ∀ i, 0 < nextResources i := by
  refine ⟨?_, fun i => ?_⟩
  · funext i; fin_cases i <;> norm_num [nextResources]
  · fin_cases i <;> norm_num [nextResources]

/-! ### Date 3: limited liability is needed -/

theorem date3_net_neg : net L3 B out N 6 (by norm_num) 1 = -1 := by
  norm_num [net, ownerLoss, excess, pool, FundedProtection.payout, FundedProtection.total,
    Fin.sum_univ_two, L3, B, out, N]


/-- Non-vacuity witness for `dist_total` on the stage's exact trace
(three households, two enterprises, holdings `hold`, date-2 loss
`L2`, reserves `B`, output `out`, pool `6`): total distributions equal
`∑ j : Fin 2, (∑ i : Fin 3, hold i j) * net L2 B out N 6 _ j`, the
conserved total is `26`, the date-2 waterfall at enterprise `1` is
reserve `4`, pool `6`, owner loss `4`, farm shares after reinvestment
sum to `1`, and next resources are `6, 11 / 2, 9 / 2`, all positive. -/
theorem witness_dist_total :
    (∑ i : Fin 3, dist hold (net L2 B out N 6 (by norm_num)) i =
      ∑ j : Fin 2, (∑ i : Fin 3, hold i j) *
        net L2 B out N 6 (by norm_num) j) ∧
    (∑ i : Fin 3, dist hold (net L2 B out N 6 (by norm_num)) i = 26) ∧
    (reserveUse L2 B 1 = 4 ∧
      FundedProtection.payout (pool L2 B 6 (by norm_num)) 1 = 6 ∧
      ownerLoss L2 B 6 (by norm_num) 1 = 4) ∧
    (∑ i : Fin 3, CycleGovernance.share (33 / 2) farm' i = 1) ∧
    nextResources = ![6, 11 / 2, 9 / 2] ∧
    ∀ i : Fin 3, 0 < nextResources i :=
  ⟨dist_total _ _, date2_conserved, date2_waterfall, farm_shares_sum,
    next_resources⟩

/-- NEGATIVE for `CycleWaterfall.net_nonneg` on the same trace,
dropping its named hypothesis `hcover`. At date 3 the loss `L3` at
enterprise `1` is `30`: excess over reserve `4` is `26`, the pool
pays `6`, owner loss is `20 > 10 = N 1 * out 1`, coverage fails, and
the per-unit net distribution is `-1`, not nonnegative. This is the
boundary the trace was built to exhibit. -/
theorem net_nonneg_NEGATIVE :
    ¬ ownerLoss L3 B 6 (by norm_num) 1 ≤ N 1 * out 1 ∧
    ¬ 0 ≤ net L3 B out N 6 (by norm_num) 1 := by
  refine ⟨by norm_num [ownerLoss, excess, pool, FundedProtection.payout,
      FundedProtection.total, L3, B, N, out, Fin.sum_univ_two], ?_⟩
  rw [date3_net_neg]
  norm_num
end MultiPeriodTrace

#print axioms MultiPeriodTrace.dist_total
#print axioms MultiPeriodTrace.hold_sum
#print axioms MultiPeriodTrace.date1_net
#print axioms MultiPeriodTrace.date1_dist
#print axioms MultiPeriodTrace.date2_waterfall
#print axioms MultiPeriodTrace.date2_net
#print axioms MultiPeriodTrace.date2_dist
#print axioms MultiPeriodTrace.date2_conserved
#print axioms MultiPeriodTrace.proceeds
#print axioms MultiPeriodTrace.farm_units
#print axioms MultiPeriodTrace.farm_shares
#print axioms MultiPeriodTrace.farm_shares_sum
#print axioms MultiPeriodTrace.next_resources
#print axioms MultiPeriodTrace.date3_net_neg
#print axioms MultiPeriodTrace.witness_dist_total
#print axioms MultiPeriodTrace.net_nonneg_NEGATIVE
