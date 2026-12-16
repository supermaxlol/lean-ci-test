/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ClaimsIncentive

/-!
# Information and incentive compatibility (Stage 1564)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1564: `InformationAndIncentiveCompatibility`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive participation and incentive conditions under private information.

Overlap: landed `ClaimsIncentive`, `IncentiveCompatibleAllocation` and `AgencyAndMoralHazardEquilibrium` already derive incentive conditions; this file is a bridge/interface layer joining a deviation-gain threshold to the landed incentive-compatibility condition.

**Results.**

* `deviationGain`
* `truthful_iff`
* `gain_mono_penalty`
* `profitable_deviation_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** deviation benefit, penalty, and the claim incentive quantities in the cited leg.
**Derived:** deviation gain, the truthfulness threshold, penalty monotonicity, and the NEGATIVE.

**Built on.** `ClaimsIncentive`: `ClaimsIncentive.ic_iff`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that types are known, that penalties are collectible, or that collusion is impossible. Witness numbers are stated numbers, not measurements.
-/

namespace InformationAndIncentiveCompatibility

noncomputable section

def deviationGain (benefit penalty : ℝ) : ℝ := benefit - penalty

theorem truthful_iff (benefit penalty : ℝ) :
    deviationGain benefit penalty ≤ 0 ↔ benefit ≤ penalty := by
  unfold deviationGain
  constructor <;> intro h <;> linarith

theorem gain_mono_penalty (benefit p₁ p₂ : ℝ) (h : p₁ ≤ p₂) :
    deviationGain benefit p₂ ≤ deviationGain benefit p₁ := by
  unfold deviationGain; linarith

/-- NEGATIVE: a penalty below the deviation benefit leaves a positive
gain from misreporting; the mechanism is not incentive compatible. -/
theorem profitable_deviation_NEGATIVE :
    deviationGain 30 10 = 20 ∧ 0 < deviationGain 30 10 := by
  unfold deviationGain; norm_num

/-- Cited landed leg: claim incentive compatibility holds exactly at the
landed threshold (`ClaimsIncentive.ic_iff`), cited whole. -/
theorem cited_leg {v b k : ℝ} (hbk : 0 < b + k) :
    ClaimsIncentive.gain v b k ≤ 0 ↔ b / (b + k) ≤ v :=
  ClaimsIncentive.ic_iff hbk

theorem headline {v b k : ℝ} (hbk : 0 < b + k)
    (benefit penalty : ℝ) :
    (deviationGain benefit penalty ≤ 0 ↔ benefit ≤ penalty) ∧
    (ClaimsIncentive.gain v b k ≤ 0 ↔ b / (b + k) ≤ v) :=
  ⟨truthful_iff benefit penalty, cited_leg hbk⟩

theorem witness_concrete :
    deviationGain 30 40 = -10 ∧ deviationGain 30 40 ≤ 0 := by
  unfold deviationGain; norm_num

#print axioms InformationAndIncentiveCompatibility.deviationGain
#print axioms InformationAndIncentiveCompatibility.truthful_iff
#print axioms InformationAndIncentiveCompatibility.gain_mono_penalty
#print axioms InformationAndIncentiveCompatibility.profitable_deviation_NEGATIVE
#print axioms InformationAndIncentiveCompatibility.cited_leg
#print axioms InformationAndIncentiveCompatibility.headline
#print axioms InformationAndIncentiveCompatibility.witness_concrete

end

end InformationAndIncentiveCompatibility
