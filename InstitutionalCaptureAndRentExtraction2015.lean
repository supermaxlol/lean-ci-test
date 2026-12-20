/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CrossDomainPowerConcentration2014

/-!
# Institutional capture and rent extraction (Stage 2015, Wave VII)

Plan: model capture, preferential rules and extraction
mechanisms. Capture here joins two earlier mechanisms on
one path without identifying them: rent extraction at an
essential gate (Stage 1867: rent positive if and only if
essential, no alternative, fee above cost, users present)
and preferential rule choice under a capture boost
(Stages 1873-1880: the same proposals choose A in the
contestable configuration and B, the gatekeeper proposal,
in the captured configuration, and the boost then rises).
Rent without capture and capture without rent are both
exhibited, so neither mechanism is defined as the other.
Part VII negatives: a separated institution can still be
captured, and countervailing mechanisms can themselves
become concentrated -- nominal separation and nominal
concentration do not settle effective control (Stage 1866
NEGATIVE, composed in Stage 2013).

Overlap audit (exact): rent is Stage 1867 `accessRent` /
`RentConditions` / `canonicalFinancingGateEconomics`,
composed through its iff characterisation, not redefined;
preferential choice is Stage 1877 `configPolicy` over
Stage 1873 proposals, with Stage 1878-1880 basin and
capstone legs composed. `CaptureWithRent` is a named
conjunction of the two derived facts, with each leg
flipping independently in the hollow audit. No capture or
rent notion is duplicated.

**Status: PARTIAL (conditional).** Capture-rent
conjunction and their separation proved in-model; real
capture, fee-setting, demand response, welfare effects
and legitimacy of the preferential rule are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- Capture with rent extraction: positive access rent at
the gate and the preferential gatekeeper proposal chosen
under the configuration, while the contestable
configuration over the same proposals chooses A. A named
conjunction of Stage 1867 and Stage 1877 derived facts,
not a supplied capture field. -/
def CaptureWithRent (g : AccessGateEconomics)
    (c : InstitutionConfig) : Prop :=
  0 < accessRent g ∧
    configPolicy c = some proposalB ∧
    configPolicy contestableConfig = some proposalA

/-- Headline (PARTIAL as a stage, proved in-model): on the
canonical path capture with rent holds -- rent 12 at the
essential financing gate (Stage 1867, via its iff), the
captured configuration chooses the preferential proposal
B while the contestable configuration chooses A over the
same proposals (Stage 1877), the capture boost rises next
period (Stage 1877 dynamics), and the recursive capstone
leg holds (Stage 1880: contestable choice A with rent 12
in its witness). The farmer, not the bank, is claimant of
the herd claim: rent accrues without productive-asset
ownership. -/
theorem institutionalCaptureAndRentExtraction2015_PARTIAL :
    CaptureWithRent canonicalFinancingGateEconomics
        capturedConfig ∧
      accessRent canonicalFinancingGateEconomics = 12 ∧
      RentConditions canonicalFinancingGateEconomics ∧
      (nextConfig capturedConfig).captureBoost = 5 ∧
      configPolicy contestableConfig = some proposalA ∧
      herdClaim.claimant = farmer ∧
      Chokepoint canonicalNetwork 7 0 8 := by
  refine ⟨⟨?_, institutionalConfigurationDynamics1877_PARTIAL.2.2.1,
      institutionalConfigurationDynamics1877_PARTIAL.1⟩,
    witness_1867.1, witness_1867.2.1,
    institutionalConfigurationDynamics1877_PARTIAL.2.2.2.2.2.2.2.1,
    witness_1880.2.2.2.2.2.1, rfl,
    criticalGateIdentification1834_PARTIAL.1⟩
  exact (accessRentMechanics1867_PARTIAL
    canonicalFinancingGateEconomics).2 witness_1867.2.1

/-- Witness (Test A): headline applied -- rent raises the
bank's wealth stock 10 to 22 (Stage 1867) while the
captured configuration chooses B. -/
theorem witness_2015 :
    CaptureWithRent canonicalFinancingGateEconomics
        capturedConfig ∧
      (wealthAfterRent bankResources
        canonicalFinancingGateEconomics).wealth = 22 ∧
      configPolicy capturedConfig = some proposalB :=
  ⟨institutionalCaptureAndRentExtraction2015_PARTIAL.1,
    witness_1867.2.2.2.2.2.1,
    institutionalConfigurationDynamics1877_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named, one at a
time). An alternative route destroys rent at the same fee
and cost while capture of rule choice persists: capture
without rent. Dropping the capture boost (contestable
configuration) restores proposal A while rent persists:
rent without capture. A fee equal to cost is cost
recovery, not rent, under the same captured configuration.
Neither mechanism entails the other. -/
theorem capture_rent_separation_NEGATIVE :
    accessRent ⟨5, 2, 4, true, true⟩ = 0 ∧
      configPolicy capturedConfig = some proposalB ∧
      ¬ CaptureWithRent ⟨5, 2, 4, true, true⟩
          capturedConfig ∧
      0 < accessRent canonicalFinancingGateEconomics ∧
      configPolicy contestableConfig = some proposalA ∧
      ¬ CaptureWithRent canonicalFinancingGateEconomics
          contestableConfig ∧
      accessRent ⟨2, 2, 4, true, false⟩ = 0 := by
  refine ⟨restriction_not_always_rent_NEGATIVE.1,
    institutionalConfigurationDynamics1877_PARTIAL.2.2.1,
    ?_, ?_,
    institutionalConfigurationDynamics1877_PARTIAL.1, ?_,
    restriction_not_always_rent_NEGATIVE.2.1⟩
  · intro h
    unfold CaptureWithRent at h
    rw [restriction_not_always_rent_NEGATIVE.1] at h
    exact Nat.lt_irrefl 0 h.1
  · exact (accessRentMechanics1867_PARTIAL
      canonicalFinancingGateEconomics).2 witness_1867.2.1
  · intro h
    unfold CaptureWithRent at h
    rw [institutionalConfigurationDynamics1877_PARTIAL.1] at h
    have hne : proposalA ≠ proposalB := by decide
    exact hne (Option.some.inj h.2.1)

/-- Hollow audit (Test D): each leg flips under a named
change -- alternative route kills rent, contestable
configuration kills preferential choice -- while the other
leg holds, so the conjunction is not a supplied capture
field read back. -/
theorem capture_not_supplied_field_hollow :
    CaptureWithRent canonicalFinancingGateEconomics
        capturedConfig ∧
      ¬ CaptureWithRent ⟨5, 2, 4, true, true⟩
          capturedConfig ∧
      ¬ CaptureWithRent canonicalFinancingGateEconomics
          contestableConfig ∧
      proposalA ≠ proposalB := by
  refine ⟨institutionalCaptureAndRentExtraction2015_PARTIAL.1,
    capture_rent_separation_NEGATIVE.2.2.1,
    capture_rent_separation_NEGATIVE.2.2.2.2.2.1,
    by decide⟩

end PowerNetwork

#print axioms PowerNetwork.institutionalCaptureAndRentExtraction2015_PARTIAL
#print axioms PowerNetwork.witness_2015
#print axioms PowerNetwork.capture_rent_separation_NEGATIVE
#print axioms PowerNetwork.capture_not_supplied_field_hollow
