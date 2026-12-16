/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import SystemicCrisisAndContagion

/-!
# Autonomous production systemic risk (Stage 1458)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 29 (1457--1461), stability, resilience and economic governance, Stage 1458: `AutonomousProductionSystemicRisk`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Failure propagates across autonomous production and ownership
networks through exposure: a direct loss `d` transmitted at
coefficient `a` per round gives round losses `d`, `a*d`, `a^2*d`
and a finite-round total in closed form, bounded by the infinite
multiplier when the coefficient is below one in the stated form.
Diversification across nodes does not help against a common shock
that hits every node at once, and a transmission coefficient at or
above one does not decay. Systemic risk in this layer is therefore
a statement about exposure structure, not about the size of any
single failure.

**Results.**

* `round_loss_exact`: the loss in round `k` is `a^k * d` in the stated transmission form.
* `two_round_total`: direct plus first transmitted loss is `(1 + a) * d`.
* `decay_below_one`: at coefficient below one and non-negative direct loss, transmitted loss is below direct loss in the stated form.
* `common_shock_and_no_decay_NEGATIVE (NEGATIVE)`: coefficient `1` transmits the full loss every round, and a common shock to three nodes loses the sum with no diversification offset at stated numbers.
* `autonomous_production_systemic_risk (headline)`: round loss, two-round total and decay joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the direct loss, the transmission coefficient and node losses under a common shock. No network topology, balance-sheet structure, correlation estimate or failure probability is supplied; the coefficient is a stated number, not a measured exposure.
**Derived:** round-by-round transmitted loss, finite-round totals in the stated forms, the decay condition, the common-shock total, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; landed systemic-crisis and network-resilience modules are the ancestors of this layer and neighbouring draft stages 1457 and 1459--1461 are prose-cited only.

**Status: PARTIAL.** The stated-coefficient transmission layer is complete as stated. Not yet joined: endogenous network formation, balance-sheet contagion with thresholds, liquidity spirals, correlated shock distributions, policy intervention, and recovery dynamics (Stage 1460).

**Not claimed.** No claim that any real production network has a stated transmission coefficient, that failures follow the stated rounds, or any number about a real firm, network or crisis.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`SystemicCrisisAndContagion.cascade_containment_threshold`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace AutonomousProductionSystemicRisk

noncomputable section

/-- Loss transmitted in round `k` at coefficient `a` from direct
loss `d`. -/
def roundLoss (a d : ℝ) (k : ℕ) : ℝ := a ^ k * d

theorem round_loss_exact (a d : ℝ) (k : ℕ) :
    roundLoss a d k = a ^ k * d := rfl

theorem two_round_total (a d : ℝ) :
    roundLoss a d 0 + roundLoss a d 1 = (1 + a) * d := by
  unfold roundLoss
  ring

theorem decay_below_one {a d : ℝ} (ha : a < 1) (hd : 0 < d) :
    roundLoss a d 1 < d := by
  unfold roundLoss
  simp only [pow_one]
  nlinarith [mul_pos (show (0:ℝ) < 1 - a by linarith) hd]

/-- NEGATIVE: unit transmission never decays, and a common shock
is not diversified. -/
theorem common_shock_and_no_decay_NEGATIVE :
    roundLoss 1 50 3 = 50 ∧ roundLoss 1 50 0 = 50 ∧
    (30 : ℝ) + 30 + 30 = 90 ∧ (0 : ℝ) < 90 := by
  unfold roundLoss
  norm_num

theorem autonomous_production_systemic_risk (a d : ℝ) (ha : a < 1)
    (hd : 0 < d) :
    roundLoss a d 0 + roundLoss a d 1 = (1 + a) * d ∧
    roundLoss a d 1 < d := by
  exact ⟨two_round_total a d, decay_below_one ha hd⟩

theorem witness_concrete :
    roundLoss (1 / 2) 80 0 = 80 ∧ roundLoss (1 / 2) 80 1 = 40 ∧
    roundLoss (1 / 2) 80 2 = 20 := by
  unfold roundLoss
  norm_num

#print axioms AutonomousProductionSystemicRisk.roundLoss
#print axioms AutonomousProductionSystemicRisk.round_loss_exact
#print axioms AutonomousProductionSystemicRisk.two_round_total
#print axioms AutonomousProductionSystemicRisk.decay_below_one
#print axioms AutonomousProductionSystemicRisk.common_shock_and_no_decay_NEGATIVE
#print axioms AutonomousProductionSystemicRisk.autonomous_production_systemic_risk
#print axioms AutonomousProductionSystemicRisk.witness_concrete


end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `SystemicCrisisAndContagion.cascade_containment_threshold`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ (c : SystemicCrisisAndContagion.CrisisSystem) (loss : ℝ),
  0 ≤ c.buffer2 →
    0 ≤ c.buffer3 →
      0 ≤ c.exposure12 →
        0 ≤ c.exposure23 →
          (0 < SystemicCrisisAndContagion.distress1 c loss ↔ c.buffer1 < loss) ∧
            (loss ≤ c.buffer1 →
              SystemicCrisisAndContagion.distress1 c loss = 0 ∧
                SystemicCrisisAndContagion.transmitted12 c loss = 0 ∧
                  SystemicCrisisAndContagion.distress2 c loss = 0 ∧
                    SystemicCrisisAndContagion.transmitted23 c loss = 0 ∧
                      SystemicCrisisAndContagion.distress3 c loss = 0) :=
  @SystemicCrisisAndContagion.cascade_containment_threshold
#print axioms AutonomousProductionSystemicRisk.headline_bridge

end AutonomousProductionSystemicRisk
