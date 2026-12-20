/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernmentPrivateInstitutionInteraction1876

/-!
# Institutional configuration dynamics (Stage 1877)

Plan objective (Phase J): define candidate long-run
institutional configurations and their transition conditions.
A configuration is the slow-moving part of the Stage 1876
coupled system: capture boost, governance budget, and
whether the institutional veto is active. The fast variables
(policy choice, governability) are derived from the
configuration by the Stage 1873 mechanism and Stage 1875
feasibility, never supplied. Four candidate configurations
are named -- contestable, captured, brittle (policy chosen
but ungovernable), unvetoed -- and the transition rule is
the feedback the earlier stages identified: when the
gatekeeper proposal wins, rent-funded influence raises the
capture boost next period; when it loses, countervailing
pressure lowers it. The vote margin of Stage 1873 (3) is
therefore the separatrix of the dynamics, derived from
seats and ballots, not a calibrated constant.

Overlap audit (exact): Stage 1873 `chooseProposal` /
`canonicalMechanism` / vote margin, Stage 1875
`GovernanceFeasible`, Stage 1851 `gamma` composed. The
configuration is a projection of the Stage 1876 state, not a
second economy. Superseded index draft for 1877: 0 keep.

**Status: PARTIAL.** Transition rule stipulated as the
simplest feedback consistent with Stages 1867-1873; empirical
transition rates and configuration taxonomy adequacy OPEN.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- A long-run institutional configuration: capture boost,
governance budget, veto active. Slow variables only. -/
structure InstitutionConfig where
  captureBoost : Nat
  budget : Nat
  vetoActive : Bool
  deriving DecidableEq, Repr

/-- The Stage 1873 mechanism a configuration induces. -/
def configMechanism (c : InstitutionConfig) :
    GovernmentMechanism :=
  { canonicalMechanism with
    captureBoost := c.captureBoost,
    vetoed := if c.vetoActive then [4] else [] }

/-- Policy derived from a configuration by Stage 1873. -/
def configPolicy (c : InstitutionConfig) :
    Option PolicyProposal :=
  chooseProposal (configMechanism c) canonicalProposals

/-- Governability derived from a configuration by Stage 1875
(staff held at the canonical 8). -/
def configGovernable (c : InstitutionConfig) : Prop :=
  GovernanceFeasible ⟨c.budget, 8⟩ canonicalRequirements

/-- Candidate configurations. -/
def contestableConfig : InstitutionConfig := ⟨0, 80, true⟩
def capturedConfig : InstitutionConfig := ⟨4, 80, true⟩
def brittleConfig : InstitutionConfig := ⟨0, 60, true⟩
def unvetoedConfig : InstitutionConfig := ⟨0, 80, false⟩

def candidateConfigs : List InstitutionConfig :=
  [contestableConfig, capturedConfig, brittleConfig,
    unvetoedConfig]

/-- Exact policy characterization under an active veto: the
gatekeeper proposal B wins if and only if the capture boost
exceeds the Stage 1873 vote margin 3 (score 2 + boost > 5);
otherwise A wins, ties included. Computed from the
mechanism, for every boost. -/
theorem configPolicy_veto_active (boost budget : Nat) :
    configPolicy ⟨boost, budget, true⟩ =
      if 5 < 2 + boost then some proposalB else some proposalA := by
  simp [configPolicy, configMechanism, canonicalProposals,
    chooseProposal, proposalEligible, proposalScore,
    canonicalMechanism, proposalA, proposalB, proposalC,
    proposalD, proposalE]

/-- Transition: a gatekeeper win raises next period's capture
boost (rent-funded influence, Stages 1867-1869); a loss
lowers it (countervailing capacity, Stage 1871). Budget and
veto are slow and unchanged in one step. -/
def nextConfig (c : InstitutionConfig) : InstitutionConfig :=
  { c with captureBoost :=
      if configPolicy c = some proposalB then
        c.captureBoost + 1
      else c.captureBoost - 1 }

/-- Iterated configuration dynamics. -/
def iterateConfig : Nat → InstitutionConfig → InstitutionConfig
  | 0, c => c
  | n + 1, c => nextConfig (iterateConfig n c)

/-- Above the margin, capture is self-reinforcing: the boost
strictly rises every period, by the exact characterization. -/
theorem captured_boost_rises (boost budget : Nat)
    (h : 3 < boost) :
    (nextConfig ⟨boost, budget, true⟩).captureBoost =
      boost + 1 := by
  unfold nextConfig
  simp only []
  rw [configPolicy_veto_active]
  simp [show 5 < 2 + boost by omega]

/-- At or below the margin, the boost falls or stays at zero:
countervailing pressure dominates. -/
theorem contestable_boost_falls (boost budget : Nat)
    (h : boost ≤ 3) :
    (nextConfig ⟨boost, budget, true⟩).captureBoost =
      boost - 1 := by
  unfold nextConfig
  simp only []
  rw [configPolicy_veto_active]
  have hne : proposalA ≠ proposalB := by decide
  simp [show ¬ 5 < 2 + boost by omega, hne]

/-- Headline (PARTIAL as a stage, proved in-model): the four
candidate configurations derive four distinct regimes from
the same mechanism -- contestable chooses A governably,
captured chooses B, brittle chooses A ungovernably, unvetoed
chooses E -- and the contestable configuration is a rest
point of the dynamics while the captured boost rises. -/
theorem institutionalConfigurationDynamics1877_PARTIAL :
    configPolicy contestableConfig = some proposalA ∧
      configGovernable contestableConfig ∧
      configPolicy capturedConfig = some proposalB ∧
      configPolicy brittleConfig = some proposalA ∧
      ¬ configGovernable brittleConfig ∧
      configPolicy unvetoedConfig = some proposalE ∧
      nextConfig contestableConfig = contestableConfig ∧
      (nextConfig capturedConfig).captureBoost = 5 ∧
      candidateConfigs.length = 4 := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, by decide,
    by decide, by
      intro h
      have h1 := h.1
      simp [brittleConfig,
        canonicalRequirements, proposalA] at h1, by decide,
    by decide, by decide, by decide⟩

/-- Witness (Test A): from boost 3, exactly at the margin,
three periods of dynamics return the system to the
contestable rest point. -/
theorem witness_1877 :
    iterateConfig 3 ⟨3, 80, true⟩ = contestableConfig ∧
      configPolicy ⟨3, 80, true⟩ = some proposalA ∧
      iterateConfig 2 capturedConfig = ⟨6, 80, true⟩ := by
  refine ⟨by decide, by decide, by decide⟩

/-- NEGATIVE (Test B, dropped conditions). Without the veto
the highest-scoring proposal E wins however contestable the
boost; without budget the derived policy is ungovernable
however clean the vote; and above the margin the dynamics
never return: boost 4 iterates to 7 in three steps, away
from the contestable configuration. Long-run outcomes are
configuration-dependent, not mechanism-guaranteed. -/
theorem config_leg_drop_NEGATIVE :
    configPolicy ⟨0, 80, false⟩ = some proposalE ∧
      ¬ configGovernable ⟨0, 60, true⟩ ∧
      configPolicy ⟨0, 60, true⟩ = some proposalA ∧
      iterateConfig 3 capturedConfig = ⟨7, 80, true⟩ ∧
      iterateConfig 3 capturedConfig ≠ contestableConfig := by
  refine ⟨by decide, by
      intro h
      have h1 := h.1
      simp [canonicalRequirements,
        proposalA] at h1, by decide, by decide, by decide⟩

-- Hollow audit (Test D): configuration is not concentration
-- renamed. Gamma on the canonical matrix is 1/3 in both the
-- contestable and captured configurations, yet their derived
-- policies and successors differ; and equal boosts with the
-- veto dropped derive a different policy again.
theorem config_not_gamma_hollow :
    gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      configPolicy contestableConfig = some proposalA ∧
      configPolicy capturedConfig = some proposalB ∧
      nextConfig contestableConfig = contestableConfig ∧
      nextConfig capturedConfig ≠ capturedConfig ∧
      configPolicy ⟨0, 80, true⟩ ≠ configPolicy ⟨0, 80, false⟩ := by
  refine ⟨gamma_canonical, by decide, by decide, by decide,
    by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.configPolicy_veto_active
#print axioms InstitutionalAccessControl.captured_boost_rises
#print axioms InstitutionalAccessControl.contestable_boost_falls
#print axioms InstitutionalAccessControl.institutionalConfigurationDynamics1877_PARTIAL
#print axioms InstitutionalAccessControl.witness_1877
#print axioms InstitutionalAccessControl.config_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.config_not_gamma_hollow
