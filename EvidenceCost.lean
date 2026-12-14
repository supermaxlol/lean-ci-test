/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RandomAudit
import BoundedPenalty
import ArbiterIncentives
import CostlyVerification

/-!
# The cost and incentives of evidence (Stage 1051)

A party gains `G > 0` by a false claim. A check finds it with probability `a` and then imposes
the penalty `F > 0`. Each check costs `c`.

* `deters_iff`: the false claim does not pay exactly when `G ≤ a F`.
* `least_audit`: the least deterring check probability is `G / F`, and `least_audit_cost`: its
  expected cost `c G / F` falls as the penalty rises.
* `no_audit_no_deterrence` (NEGATIVE): with no checks any positive gain pays.

Built on earlier stages: Stage 308's `astar_ic` (`random_audit_308`) and `cost_saving`
(`audit_saving_308`). Stage 313's `need_anti` (`bounded_penalty_313`): the needed audit rate
falls as the penalty bound rises. Stage 418's `minAudit_deters` (`arbiter_audit_418`).
Stage 301's `townsend` (`costly_verification_301`).

**Not claimed here.** Unbounded penalties. Penalties are taken as given numbers.
-/

namespace EvidenceCost

theorem deters_iff {G F a : ℝ} : G - a * F ≤ 0 ↔ G ≤ a * F := sub_nonpos

theorem least_audit {G F : ℝ} (hF : 0 < F) : G ≤ G / F * F ∧
    ∀ a, G ≤ a * F → G / F ≤ a := by
  refine ⟨by rw [div_mul_cancel₀ G hF.ne'], fun a ha => ?_⟩
  rwa [div_le_iff₀ hF]

theorem least_audit_cost {G F F' c : ℝ} (hG : 0 ≤ G) (hc : 0 ≤ c) (hF : 0 < F) (h : F ≤ F') :
    c * (G / F') ≤ c * (G / F) :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hG hF h) hc

theorem no_audit_no_deterrence {G F : ℝ} (hG : 0 < G) : ¬ G ≤ 0 * F := by simpa using hG

/-- Stage 308: the random audit rate is incentive compatible. -/
alias random_audit_308 := RandomAudit.astar_ic
/-- Stage 308: random audits save verification cost. -/
alias audit_saving_308 := RandomAudit.cost_saving
/-- Stage 313: larger penalty bounds need fewer audits. -/
alias bounded_penalty_313 := BoundedPenalty.need_anti
/-- Stage 418: the least audit that deters. -/
alias arbiter_audit_418 := ArbiterIncentives.minAudit_deters
/-- Stage 301: costly state verification. -/
alias costly_verification_301 := CostlyVerification.townsend

end EvidenceCost

#print axioms EvidenceCost.deters_iff
#print axioms EvidenceCost.least_audit
#print axioms EvidenceCost.least_audit_cost
#print axioms EvidenceCost.no_audit_no_deterrence
#print axioms EvidenceCost.random_audit_308
#print axioms EvidenceCost.audit_saving_308
#print axioms EvidenceCost.bounded_penalty_313
#print axioms EvidenceCost.arbiter_audit_418
#print axioms EvidenceCost.costly_verification_301
