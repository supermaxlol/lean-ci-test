/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DecentralisedEquilibriumImplementation

/-!
# Coordination compatibility theorem (Stage 1566)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1566: `CoordinationCompatibilityTheorem`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Establish sufficient conditions under which individual decisions form a jointly feasible economic allocation.

Overlap: landed `DecentralisedEquilibriumImplementation` and `EquilibriumCore` already characterise coordination and clearing compatibility; this file is a bridge/interface layer joining joint-feasibility accounting to the landed clearing-price compatibility. Gate C content beyond this layer is not claimed.

**Results.**

* `jointSlack`
* `jointly_feasible_iff`
* `slack_mono_output`
* `individually_feasible_jointly_not_NEGATIVE`
* `headline` (proof uses `DecentralisedEquilibriumImplementation.implementation_conditions`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** household consumption, firm investment, available output, and the implementation economy in the headline.
**Derived:** joint slack, the joint feasibility condition, and the NEGATIVE.

**Built on.** `DecentralisedEquilibriumImplementation.implementation_conditions`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that individually optimal decisions are jointly feasible without the stated aggregate condition, or that a clearing price is reached dynamically. Witness numbers are stated numbers, not measurements.
-/

namespace CoordinationCompatibilityTheorem

noncomputable section

def jointSlack (output consumption investment : ℝ) : ℝ :=
  output - consumption - investment

theorem jointly_feasible_iff (output consumption investment : ℝ) :
    0 ≤ jointSlack output consumption investment ↔
      consumption + investment ≤ output := by
  unfold jointSlack
  constructor <;> intro h <;> linarith

theorem slack_mono_output (o₁ o₂ consumption investment : ℝ)
    (h : o₁ ≤ o₂) :
    jointSlack o₁ consumption investment ≤
      jointSlack o₂ consumption investment := by
  unfold jointSlack; linarith

/-- NEGATIVE: consumption and investment can each look affordable alone
while jointly exceeding output; individual feasibility is not joint. -/
theorem individually_feasible_jointly_not_NEGATIVE :
    jointSlack 100 70 50 = -20 ∧ jointSlack 100 70 50 < 0 ∧
    (70 : ℝ) ≤ 100 ∧ (50 : ℝ) ≤ 100 := by
  unfold jointSlack; norm_num

theorem headline
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature)
    (himpl : DecentralisedEquilibriumImplementation.Implements m) :
    jointSlack m.resource
        (m.agentCount * DecentralisedEquilibriumImplementation.socialAlloc m) 0 = 0 := by
  have h := (DecentralisedEquilibriumImplementation.implementation_conditions ha).mp himpl
  unfold jointSlack
  linarith [h.2.1]

theorem witness_concrete :
    jointSlack 100 60 30 = 10 ∧ 0 ≤ jointSlack 100 60 30 := by
  unfold jointSlack; norm_num

#print axioms CoordinationCompatibilityTheorem.jointSlack
#print axioms CoordinationCompatibilityTheorem.jointly_feasible_iff
#print axioms CoordinationCompatibilityTheorem.slack_mono_output
#print axioms CoordinationCompatibilityTheorem.individually_feasible_jointly_not_NEGATIVE
#print axioms CoordinationCompatibilityTheorem.headline
#print axioms CoordinationCompatibilityTheorem.witness_concrete

end

end CoordinationCompatibilityTheorem
