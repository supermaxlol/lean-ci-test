/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceCost
import ArbiterIncentives

/-!
# Optimal audit under limited resources (Stage 1053)

Claims `i` carry gains `G i ≥ 0` from falsity; the penalty is `F > 0` and a check costs
`c > 0`. Deterring claim `i` needs check probability `G i / F` (Stage 1051).

* `deter_all_iff`: a budget `B` deters every claim at least cost exactly when
  `c ∑ G i / F ≤ B`.
* `budget_short` (NEGATIVE): with a smaller budget, every check plan within it leaves some claim
  checked below its deterring rate.

Built on earlier stages: Stage 1051 and Stage 418's `minAudit_least` (`least_audit_418`).

**Not claimed here.** Which claims to leave undeterred when the budget is short.
-/

namespace OptimalAudit

open Finset BigOperators

variable {ι : Type*}

theorem deter_all_iff (s : Finset ι) (G : ι → ℝ) {F c B : ℝ} :
    ∑ i ∈ s, c * (G i / F) ≤ B ↔ c * (∑ i ∈ s, G i) / F ≤ B := by
  rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]

theorem budget_short (s : Finset ι) (G a : ι → ℝ) {F c B : ℝ} (hc : 0 < c)
    (hplan : ∑ i ∈ s, c * a i ≤ B) (hshort : B < ∑ i ∈ s, c * (G i / F)) :
    ∃ i ∈ s, a i < G i / F := by
  by_contra h
  push Not at h
  have := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) hc.le
  linarith

/-- Stage 418: the least deterring audit is least. -/
alias least_audit_418 := ArbiterIncentives.minAudit_least

end OptimalAudit

#print axioms OptimalAudit.deter_all_iff
#print axioms OptimalAudit.budget_short
#print axioms OptimalAudit.least_audit_418
