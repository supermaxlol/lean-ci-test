import PrimaryCRRAFormation

/-! Stage 411: pricing protection contributions, moral hazard and verification.

A member of a mutual protection pool faces a loss `L > 0` that occurs with probability
`p e` depending on effort `e ∈ {0, 1}`; effort lowers the loss probability
(`p 1 < p 0`) and costs `κ > 0`. The pool covers a fraction `α ∈ [0, 1]` of the loss. A
member is risk-neutral over money here; the model isolates incentives, not risk sharing.

Proved:

(i) moral hazard: with full coverage (`α = 1`) and a contribution that does not depend
    on the member's effort, no effort is strictly preferred;
(ii) incentive compatibility: with an effort-independent contribution, effort is
     (weakly) chosen iff `κ ≤ (p 0 − p 1)(1 − α) L`; so the largest incentive-compatible
     coverage is `α* = 1 − κ / ((p 0 − p 1) L)`, and the member must keep at least the
     share `κ / ((p 0 − p 1) L)` of every loss — this identifies who bears the retained
     part of losses and why;
(iii) fair pricing: the contribution `p 1 · α · L` makes the pool's expected payout equal
     its expected receipts for each member who exerts effort, and summed over members
     the pool balances in expectation;
(iv) verification: if effort is verified and the contribution is `p e · α · L` (it
     depends on verified effort), then effort is chosen iff `κ ≤ (p 0 − p 1) L` for every
     coverage, including full coverage: verification removes the moral-hazard limit on
     coverage. With full coverage under verification the member's expected net cost
     under effort equals the first-best `p 1 L + κ`.

Not proved: risk aversion and optimal partial coverage, correlated losses, pool
solvency path by path (see the accepted `FundedProtection` for the realised-claims
payout), that verification is possible or cheap in practice. -/
noncomputable section
open scoped BigOperators

namespace ProtectionIncentives

/-- Loss probabilities by effort level (`true` = effort). -/
structure Risk where
  p : Bool → ℝ
  L : ℝ
  κ : ℝ
  L_pos : 0 < L
  κ_pos : 0 < κ
  effort_helps : p true < p false

/-- Expected net cost to the member: retained expected loss, effort cost and contribution. -/
def cost (R : Risk) (α π : ℝ) (e : Bool) : ℝ :=
  R.p e * (1 - α) * R.L + (if e then R.κ else 0) + π

/-- Moral hazard: full coverage with an effort-independent contribution makes shirking
strictly better. -/
theorem full_coverage_moral_hazard (R : Risk) (π : ℝ) :
    cost R 1 π false < cost R 1 π true := by
  unfold cost
  simp only [sub_self, mul_zero, zero_mul, ite_true]
  simp only [Bool.false_eq_true, ite_false]
  linarith [R.κ_pos]

/-- Incentive compatibility with an effort-independent contribution. -/
theorem effort_iff (R : Risk) (α π : ℝ) :
    cost R α π true ≤ cost R α π false ↔
      R.κ ≤ (R.p false - R.p true) * (1 - α) * R.L := by
  unfold cost
  simp only [ite_true, Bool.false_eq_true, ite_false]
  constructor <;> intro h <;> nlinarith

/-- The largest incentive-compatible coverage. -/
def maxCoverage (R : Risk) : ℝ := 1 - R.κ / ((R.p false - R.p true) * R.L)

theorem gap_pos (R : Risk) : 0 < (R.p false - R.p true) * R.L :=
  mul_pos (by linarith [R.effort_helps]) R.L_pos

/-- Coverage `α` is incentive compatible iff it does not exceed `maxCoverage`. -/
theorem ic_iff_le_max (R : Risk) (α π : ℝ) :
    cost R α π true ≤ cost R α π false ↔ α ≤ maxCoverage R := by
  rw [effort_iff, maxCoverage]
  have hg := gap_pos R
  rw [le_sub_comm, div_le_iff₀ hg]
  constructor <;> intro h <;> nlinarith

/-- The member's retained share under the largest incentive-compatible coverage. -/
theorem retained_share (R : Risk) :
    1 - maxCoverage R = R.κ / ((R.p false - R.p true) * R.L) := by
  unfold maxCoverage; ring

theorem retained_share_pos (R : Risk) : 0 < 1 - maxCoverage R := by
  rw [retained_share]; exact div_pos R.κ_pos (gap_pos R)

/-- Fair contribution under effort. -/
def fair (R : Risk) (α : ℝ) : ℝ := R.p true * α * R.L

/-- For each member exerting effort, expected payout equals the contribution. -/
theorem fair_balances (R : Risk) (α : ℝ) : R.p true * (α * R.L) = fair R α := by
  unfold fair; ring

/-- Summed over members, the pool balances in expectation. -/
theorem pool_balances {M : Type*} [Fintype M] (R : M → Risk) (α : M → ℝ) :
    ∑ m, (R m).p true * (α m * (R m).L) = ∑ m, fair (R m) (α m) :=
  Finset.sum_congr rfl fun m _ => fair_balances (R m) (α m)

/-- Verified effort: the contribution is priced on the verified effort level. -/
def verifiedCost (R : Risk) (α : ℝ) (e : Bool) : ℝ := cost R α (R.p e * α * R.L) e

/-- With verification, effort is chosen iff it is efficient, for every coverage. -/
theorem verified_effort_iff (R : Risk) (α : ℝ) :
    verifiedCost R α true ≤ verifiedCost R α false ↔
      R.κ ≤ (R.p false - R.p true) * R.L := by
  unfold verifiedCost cost
  simp only [ite_true, Bool.false_eq_true, ite_false]
  constructor <;> intro h <;> nlinarith

/-- With verification and full coverage, the member's cost under effort is first-best. -/
theorem verified_full_first_best (R : Risk) :
    verifiedCost R 1 true = R.p true * R.L + R.κ := by
  unfold verifiedCost cost
  simp only [ite_true]
  ring

/-- Example: loss 10, probabilities 3/10 (no effort) and 1/10 (effort), effort cost 1.
Full coverage induces shirking; the largest incentive-compatible coverage is 1/2, so the
member keeps half of every loss; with verification full coverage and effort coexist. -/
def example_risk : Risk where
  p := fun e => if e then 1 / 10 else 3 / 10
  L := 10
  κ := 1
  L_pos := by norm_num
  κ_pos := by norm_num
  effort_helps := by norm_num

theorem example_max_coverage : maxCoverage example_risk = 1 / 2 := by
  norm_num [maxCoverage, example_risk]

theorem example_verified_full :
    verifiedCost example_risk 1 true ≤ verifiedCost example_risk 1 false := by
  rw [verified_effort_iff]; norm_num [example_risk]


/-- Non-vacuity witness for `ic_iff_le_max` on `example_risk` (loss
`10`, probabilities `3 / 10` without effort and `1 / 10` with, effort
cost `1`): maximal incentive-compatible coverage is `1 / 2`, at
coverage `1 / 2` and contribution `1 / 10` effort is weakly chosen,
the retained share is `1 / 2`, and the fair contribution at that
coverage is `1 / 2`. -/
theorem witness_ic_iff_le_max :
    maxCoverage example_risk = 1 / 2 ∧
    cost example_risk (1 / 2) (1 / 10) true ≤
      cost example_risk (1 / 2) (1 / 10) false ∧
    1 - maxCoverage example_risk = 1 / 2 ∧
    fair example_risk (1 / 2) = 1 / 2 :=
  ⟨example_max_coverage,
    (ic_iff_le_max example_risk (1 / 2) (1 / 10)).mpr (by
      rw [example_max_coverage]),
    by rw [example_max_coverage]; norm_num,
    by norm_num [fair, example_risk]⟩

/-- NEGATIVE for `ic_iff_le_max`, dropping the named bound
`α ≤ maxCoverage R` on the right of the equivalence. Same
`example_risk` at full coverage `α = 1` and contribution `1 / 10`:
`1 ≤ maxCoverage example_risk = 1 / 2` fails, and effort is not
chosen — shirking is strictly cheaper, by
`full_coverage_moral_hazard`. -/
theorem ic_iff_le_max_NEGATIVE :
    ¬ ((1 : ℝ) ≤ maxCoverage example_risk) ∧
    ¬ cost example_risk 1 (1 / 10) true ≤ cost example_risk 1 (1 / 10) false := by
  refine ⟨by rw [example_max_coverage]; norm_num, fun h => ?_⟩
  have hlt := full_coverage_moral_hazard example_risk (1 / 10)
  linarith
end ProtectionIncentives

#print axioms ProtectionIncentives.full_coverage_moral_hazard
#print axioms ProtectionIncentives.effort_iff
#print axioms ProtectionIncentives.ic_iff_le_max
#print axioms ProtectionIncentives.retained_share_pos
#print axioms ProtectionIncentives.pool_balances
#print axioms ProtectionIncentives.verified_effort_iff
#print axioms ProtectionIncentives.verified_full_first_best
#print axioms ProtectionIncentives.example_max_coverage
#print axioms ProtectionIncentives.example_verified_full
#print axioms ProtectionIncentives.witness_ic_iff_le_max
#print axioms ProtectionIncentives.ic_iff_le_max_NEGATIVE
