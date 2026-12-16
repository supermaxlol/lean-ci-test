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
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** household consumption, firm investment, available output, and the implementation economy in the cited leg.
**Derived:** joint slack, the joint feasibility condition, and the NEGATIVE.

**Built on.** `DecentralisedEquilibriumImplementation`: `DecentralisedEquilibriumImplementation.clearing_price_compatibility`, cited whole through
`cited_leg` and composed in `headline`.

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

/-- Cited landed leg: aggregate allocation clears the resource exactly
at the landed clearing price
(`DecentralisedEquilibriumImplementation.clearing_price_compatibility`). -/
theorem cited_leg
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature) (hn : 0 < m.agentCount) :
    ∀ q : ℝ, m.agentCount *
        DecentralisedEquilibriumImplementation.allocAtPrice m q =
        m.resource ↔
      q = m.benefit - m.curvature * m.resource / m.agentCount :=
  (DecentralisedEquilibriumImplementation.clearing_price_compatibility
    ha hn).1

theorem headline
    {m : DecentralisedEquilibriumImplementation.ImplementationEconomy}
    (ha : 0 < m.curvature) (hn : 0 < m.agentCount)
    (output consumption investment : ℝ) :
    (0 ≤ jointSlack output consumption investment ↔
      consumption + investment ≤ output) ∧
    ∀ q : ℝ, m.agentCount *
        DecentralisedEquilibriumImplementation.allocAtPrice m q =
        m.resource ↔
      q = m.benefit - m.curvature * m.resource / m.agentCount :=
  ⟨jointly_feasible_iff output consumption investment, cited_leg ha hn⟩

theorem witness_concrete :
    jointSlack 100 60 30 = 10 ∧ 0 ≤ jointSlack 100 60 30 := by
  unfold jointSlack; norm_num

#print axioms CoordinationCompatibilityTheorem.jointSlack
#print axioms CoordinationCompatibilityTheorem.jointly_feasible_iff
#print axioms CoordinationCompatibilityTheorem.slack_mono_output
#print axioms CoordinationCompatibilityTheorem.individually_feasible_jointly_not_NEGATIVE
#print axioms CoordinationCompatibilityTheorem.cited_leg
#print axioms CoordinationCompatibilityTheorem.headline
#print axioms CoordinationCompatibilityTheorem.witness_concrete

end

end CoordinationCompatibilityTheorem
