/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstitutionalRulemakingPower1986

/-!
# Enforcement and coercive power (Stage 1987, Wave IV)

Plan: capacity to enforce decisions and impose sanctions.
Legitimate enforcement here is bounded coercion: the enforcer
holds the Stage 1845 enforcement power, a facility over the exact
claim authorises a positive sanction up to its limit, and nothing
beyond that limit is legitimate in-model. Formal authority without
capacity, and capacity without authority, are both represented:
the registry holds no enforcement power; the bank holds it but
with no facility it legitimately enforces nothing, although the
claim is recognised (Part VII: a legal right does not imply the
practical capacity to exercise it; Stage 1985 composed).

Overlap audit (exact): Stage 1985 `EnforceableContract`,
`canonicalContract`, `canonicalFacilities`; Stage 1817
`Facility`, `RecognizedClaim`, `recognition_not_financing`;
Stage 1845 `Controls`, `Power.enforcement`. No second sanction
or facility type. Part V: same claim/facility/matrix path.

**Status: PARTIAL (conditional).** Bounded legitimate enforcement
proved in-model; actual coercive capacity, sanction effects on
behaviour, proportionality and normative legitimacy are OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- Legitimate enforcement of a sanction amount: enforcement power
held, and some facility over the exact claim bounds the positive
amount. Coercion beyond the authorised limit is not legitimate
in this model, whoever attempts it. -/
def LegitimateEnforcement (m : AuthorityMatrix)
    (facilities : List Facility) (i : Institution) (c : Claim)
    (amount : Nat) : Prop :=
  Controls m i Power.enforcement ∧
    ∃ f ∈ facilities, f.claim = c ∧ amount ≤ f.limit ∧
      0 < amount

/-- Headline (PARTIAL as a stage, proved in-model): the bank
legitimately enforces up to the facility limit of six; the
registry, holding no enforcement power, enforces nothing; and
the recognised claim with no facility supports no enforcement. -/
theorem enforcementCoercivePower1987_PARTIAL :
    LegitimateEnforcement canonicalMatrix canonicalFacilities
        bank herdClaim 6 ∧
      ¬ LegitimateEnforcement canonicalMatrix canonicalFacilities
          registry herdClaim 6 ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨⟨by decide, ⟨bank, herdClaim, 6⟩, by decide, rfl, by decide,
      by decide⟩,
    fun h => (by decide : ¬ Controls canonicalMatrix registry
      Power.enforcement) h.1,
    recognition_not_financing.1, recognition_not_financing.2⟩

/-- Witness (Test A): enforceable contract (1985) and legitimate
enforcement at the limit, on the same claim and facility. -/
theorem witness_1987 :
    EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      LegitimateEnforcement canonicalMatrix canonicalFacilities
        bank herdClaim 6 ∧
      LegitimateEnforcement canonicalMatrix canonicalFacilities
        bank herdClaim 1 :=
  ⟨contractualLegalPower1985_PARTIAL.1,
    enforcementCoercivePower1987_PARTIAL.1,
    ⟨by decide, ⟨bank, herdClaim, 6⟩, by decide, rfl, by decide,
      by decide⟩⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the facility,
exceed the authorised limit, or set a zero sanction -- each fails
legitimate enforcement for the bank itself, the authorised
enforcer. Authority alone does not bound or create coercion. -/
theorem enforcement_leg_drop_NEGATIVE :
    ¬ LegitimateEnforcement canonicalMatrix [] bank herdClaim 6 ∧
      ¬ LegitimateEnforcement canonicalMatrix canonicalFacilities
          bank herdClaim 7 ∧
      ¬ LegitimateEnforcement canonicalMatrix canonicalFacilities
          bank herdClaim 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨f, hf, -, -, -⟩ := h.2
    simp at hf
  · intro h
    obtain ⟨f, hf, -, hle, -⟩ := h.2
    simp [canonicalFacilities] at hf
    rw [hf] at hle
    exact absurd hle (by decide)
  · intro h
    obtain ⟨f, -, -, -, hpos⟩ := h.2
    exact absurd hpos (by decide)

/-- Hollow audit (Test D): legitimacy is not a field of the amount
or the claim. The same amount over the same claim is legitimate
for the bank with the facility, illegitimate for the registry,
and illegitimate for the bank without the facility. -/
theorem enforcement_not_supplied_hollow :
    LegitimateEnforcement canonicalMatrix canonicalFacilities
        bank herdClaim 6 ∧
      ¬ LegitimateEnforcement canonicalMatrix canonicalFacilities
          registry herdClaim 6 ∧
      ¬ LegitimateEnforcement canonicalMatrix [] bank herdClaim 6 :=
  ⟨enforcementCoercivePower1987_PARTIAL.1,
    enforcementCoercivePower1987_PARTIAL.2.1,
    enforcement_leg_drop_NEGATIVE.1⟩

end InstitutionalPower

#print axioms InstitutionalPower.enforcementCoercivePower1987_PARTIAL
#print axioms InstitutionalPower.witness_1987
#print axioms InstitutionalPower.enforcement_leg_drop_NEGATIVE
#print axioms InstitutionalPower.enforcement_not_supplied_hollow
