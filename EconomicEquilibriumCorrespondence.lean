/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdBestResponseCorrespondence

/-!
# Economic equilibrium correspondence (Stage 1565)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1565: `EconomicEquilibriumCorrespondence`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Establish the regularity properties of the joint decision and equilibrium correspondence.

Overlap: landed `EquilibriumCorrespondenceRegularity` and `HouseholdBestResponseCorrespondence` already establish correspondence regularity; this file is a bridge/interface layer joining a best-response gap to the landed portfolio correspondence non-emptiness.

**Results.**

* `optimalityGap`
* `gap_nonneg`
* `gap_zero_iff`
* `suboptimal_choice_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the chosen value, the best attainable value, and the portfolio returns and funds in the cited leg.
**Derived:** the optimality gap, its sign and zero conditions, and the NEGATIVE.

**Built on.** `HouseholdBestResponseCorrespondence`: `HouseholdBestResponseCorrespondence.portfolioBR_interval`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim of closed-graph regularity for the joint correspondence, uniqueness of equilibrium, or continuity at boundaries. Witness numbers are stated numbers, not measurements.
-/

namespace EconomicEquilibriumCorrespondence

noncomputable section

def optimalityGap (chosen best : ℝ) : ℝ := best - chosen

theorem gap_nonneg (chosen best : ℝ) (h : chosen ≤ best) :
    0 ≤ optimalityGap chosen best := by
  unfold optimalityGap; linarith

theorem gap_zero_iff (chosen best : ℝ) :
    optimalityGap chosen best = 0 ↔ chosen = best := by
  unfold optimalityGap
  constructor <;> intro h <;> linarith

/-- NEGATIVE: a positive gap means the chosen point is not a best
response; existence of a correspondence value is not optimality. -/
theorem suboptimal_choice_NEGATIVE :
    optimalityGap 70 100 = 30 ∧ 0 < optimalityGap 70 100 := by
  unfold optimalityGap; norm_num

/-- Cited landed leg: the portfolio best-response correspondence is
non-empty (`HouseholdBestResponseCorrespondence.portfolioBR_interval`). -/
theorem cited_leg {Rg Rc F : ℝ} (hF : 0 ≤ F) :
    (HouseholdBestResponseCorrespondence.portfolioBR Rg Rc F).Nonempty :=
  (HouseholdBestResponseCorrespondence.portfolioBR_interval hF).2.2.2.1

theorem headline {Rg Rc F : ℝ} (hF : 0 ≤ F) (chosen best : ℝ) :
    (optimalityGap chosen best = 0 ↔ chosen = best) ∧
    (HouseholdBestResponseCorrespondence.portfolioBR Rg Rc F).Nonempty :=
  ⟨gap_zero_iff chosen best, cited_leg hF⟩

theorem witness_concrete :
    optimalityGap 100 100 = 0 ∧ optimalityGap 90 100 = 10 := by
  unfold optimalityGap; norm_num

#print axioms EconomicEquilibriumCorrespondence.optimalityGap
#print axioms EconomicEquilibriumCorrespondence.gap_nonneg
#print axioms EconomicEquilibriumCorrespondence.gap_zero_iff
#print axioms EconomicEquilibriumCorrespondence.suboptimal_choice_NEGATIVE
#print axioms EconomicEquilibriumCorrespondence.cited_leg
#print axioms EconomicEquilibriumCorrespondence.headline
#print axioms EconomicEquilibriumCorrespondence.witness_concrete

end

end EconomicEquilibriumCorrespondence
