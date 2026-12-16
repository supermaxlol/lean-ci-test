/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Autonomous production event recognition (Stage 1452)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 28 (1452--1456), ESC infrastructure for autonomous production, Stage 1452: `AutonomousProductionEventRecognition`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

An autonomous system reports production; the economy must decide
what quantity is recognised as having happened before any claim is
paid on it. True output `q`, false-positive quantity `p` recognised
but not produced, and false-negative quantity `m` produced but not
recognised give recognised output `q + p - m` in the stated layer.
Recognition error is therefore signed and exact: over-recognition is
exactly `p - m`, settlement paid per recognised unit overpays by
exactly that error times the unit price, and a recognised quantity
can be positive when nothing was produced. Trustless execution does
not mean trustless truth, for machine events as for human ones.

**Results.**

* `recognition_error_exact`: recognised minus true output is exactly false positives minus false negatives.
* `exact_recognition_iff`: recognition is exact exactly when false positives equal false negatives -- which can hold with both positive, so exactness of the total is not absence of error.
* `settlement_overpayment`: paying unit price per recognised unit overpays by price times the recognition error.
* `recognised_without_production_NEGATIVE (NEGATIVE)`: recognised output `10` with true output `0` at stated false positives.
* `recognition_bounds`: recognised output lies between true output minus false negatives and true output plus false positives.
* `autonomous_production_event_recognition (headline)`: error identity, exactness condition and overpayment joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** true output, false-positive and false-negative quantities and the unit settlement price. No sensor, oracle, attestation or audit technology is supplied; how the three quantities are measured is an evidence question for Stage 1455, not assumed here.
**Derived:** recognised output, its exact signed error, the exactness condition, settlement overpayment, recognition bounds, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; the landed event-recognition and ESC settlement modules in the formal library are the ancestors of this layer and neighbouring draft stages 1453--1456 are prose-cited only.

**Status: PARTIAL.** The signed-error accounting layer is complete as stated. Not yet joined: probabilistic recognition with stated error distributions, adversarial manipulation of reports, multi-source attestation, appeal and correction dynamics (Stage 1455), and settlement equilibrium (Stage 1456).

**Not claimed.** No claim that any real sensor, oracle or attestation system achieves stated error quantities, that false positives and negatives are observable without an independent check, or any number about a real production system.
-/

namespace AutonomousProductionEventRecognition

noncomputable section

/-- Recognised output from true output and recognition errors. -/
def recognised (q p m : ℝ) : ℝ := q + p - m

theorem recognition_error_exact (q p m : ℝ) :
    recognised q p m - q = p - m := by
  unfold recognised; ring

theorem exact_recognition_iff (q p m : ℝ) :
    recognised q p m = q ↔ p = m := by
  unfold recognised
  constructor <;> intro h <;> linarith

theorem settlement_overpayment (q p m price : ℝ) :
    price * recognised q p m - price * q = price * (p - m) := by
  unfold recognised; ring

theorem recognition_bounds (q p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    q - m ≤ recognised q p m ∧ recognised q p m ≤ q + p := by
  unfold recognised
  constructor <;> linarith

/-- NEGATIVE: recognised output can be positive with no production. -/
theorem recognised_without_production_NEGATIVE :
    recognised 0 10 0 = 10 ∧ (0 : ℝ) < recognised 0 10 0 ∧
    recognised 100 5 5 = 100 ∧ (5 : ℝ) ≠ 0 := by
  unfold recognised
  norm_num

theorem autonomous_production_event_recognition (q p m price : ℝ) :
    recognised q p m - q = p - m ∧
    (recognised q p m = q ↔ p = m) ∧
    price * recognised q p m - price * q = price * (p - m) := by
  exact ⟨recognition_error_exact q p m, exact_recognition_iff q p m,
    settlement_overpayment q p m price⟩

theorem witness_concrete :
    recognised 100 3 1 = 102 ∧ recognised 100 3 1 - 100 = 2 ∧
    recognised 100 0 0 = 100 := by
  unfold recognised
  norm_num

#print axioms AutonomousProductionEventRecognition.recognised
#print axioms AutonomousProductionEventRecognition.recognition_error_exact
#print axioms AutonomousProductionEventRecognition.exact_recognition_iff
#print axioms AutonomousProductionEventRecognition.settlement_overpayment
#print axioms AutonomousProductionEventRecognition.recognition_bounds
#print axioms AutonomousProductionEventRecognition.recognised_without_production_NEGATIVE
#print axioms AutonomousProductionEventRecognition.autonomous_production_event_recognition
#print axioms AutonomousProductionEventRecognition.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms AutonomousProductionEventRecognition.cited_distribution_leg

end

end AutonomousProductionEventRecognition
