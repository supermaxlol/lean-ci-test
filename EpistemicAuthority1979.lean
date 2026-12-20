/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DataAccessAndSurveillance1978
import EvidenceAdmissibility1815

/-!
# Epistemic authority (Stage 1979, Wave III)

Plan: authority to determine which information counts as credible
evidence. Credibility here is explicitly rulebook-relative
(Stage 1815 `Admissible`, bridged not duplicated): the same
canonical evidence is credible under the registry's rulebook and
not under the bank's, and not under the stricter version-2
window. Who issues the rulebook is therefore a power position
distinct from who observed the event (1977) or who may access
the field (1978). Credible evidence is still not true evidence
(Stage 1814 `verified_intact_not_truth`, ROIE invariant 3).

Overlap audit (exact): reuses Stage 1815 `Admissible` /
`rulebookV1` / `rulebookV2` / `bankRulebook` /
`admissibility_rule_dependent` / `witness_1815`, Stage 1818
`evaluate` / `witness_1818`. `CredibleEvidence` is a named bridge
to `Admissible`, not a second admissibility definition.

**Status: PARTIAL (conditional).** Rule-dependence is proved
in-model; which rulebooks are legitimate, who may issue them and
appeal against exclusion are OPEN (contestability 1837–1844).
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl

/-- Bridge: evidence counts as credible under a rulebook at a time
exactly when it is admissible under that rulebook (Stage 1815).
The bridge names the epistemic-authority reading; it adds no leg. -/
def CredibleEvidence (ev : EvidenceRecord) (rb : Rulebook)
    (t : Time) : Prop :=
  Admissible ev rb t

/-- Headline (PARTIAL as a stage, proved in-model): one evidence
record, three credibility verdicts depending on whose rulebook
governs — registry V1 credible, registry V2 and bank not — with
distinct rulebook issuers. Epistemic authority is the issuer
position, exercised through the rulebook. -/
theorem epistemicAuthority1979_PARTIAL :
    CredibleEvidence canonicalEvidence rulebookV1 10 ∧
      ¬ CredibleEvidence canonicalEvidence rulebookV2 10 ∧
      ¬ CredibleEvidence canonicalEvidence bankRulebook 10 ∧
      rulebookV1.issuer ≠ bankRulebook.issuer :=
  ⟨admissibility_rule_dependent.1,
    admissibility_rule_dependent.2.1,
    admissibility_rule_dependent.2.2, by decide⟩

/-- Witness (Test A): credible evidence on the canonical path also
carries sound provenance (Stage 1815 witness) and the recognition
gate approves on it (Stage 1818), while the financing gate on the
same evidence is only conditional: credibility for recognition is
not credibility for financing. -/
theorem witness_1979 :
    CredibleEvidence canonicalEvidence rulebookV1 10 ∧
      ProvenanceSound canonicalEvidence canonicalRecord ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence
        [] 10).outcome = GateOutcome.approved ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
        [] 10).outcome = GateOutcome.conditional :=
  ⟨epistemicAuthority1979_PARTIAL.1, witness_1815.2.1,
    witness_1818.1, witness_1818.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: a governing rulebook).
Drop the rulebook index and credibility has no single truth value
on this path: no Boolean verdict on the evidence alone agrees
with both the registry-V1 and bank rulebooks. Authority cannot
be read off the evidence record itself. -/
theorem rulebook_drop_NEGATIVE :
    CredibleEvidence canonicalEvidence rulebookV1 10 ∧
      ¬ CredibleEvidence canonicalEvidence bankRulebook 10 ∧
      ¬ ∃ verdict : EvidenceRecord → Bool,
          (verdict canonicalEvidence = true ↔
            CredibleEvidence canonicalEvidence rulebookV1 10) ∧
          (verdict canonicalEvidence = true ↔
            CredibleEvidence canonicalEvidence bankRulebook 10) := by
  refine ⟨epistemicAuthority1979_PARTIAL.1,
    epistemicAuthority1979_PARTIAL.2.2.1, ?_⟩
  rintro ⟨verdict, h1, h2⟩
  exact epistemicAuthority1979_PARTIAL.2.2.1
    (h2.1 (h1.2 epistemicAuthority1979_PARTIAL.1))

/-- Hollow audit (Test D): credibility is not a supplied field of
the evidence — the identical record flips verdict across
rulebooks, and verified-intact evidence can still be about a
false claim (Stage 1814 composed). -/
theorem credibility_not_truth_hollow :
    CredibleEvidence canonicalEvidence rulebookV1 10 ∧
      ¬ CredibleEvidence canonicalEvidence bankRulebook 10 ∧
      canonicalEvidence.integrity = IntegrityStatus.intact ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨epistemicAuthority1979_PARTIAL.1,
    epistemicAuthority1979_PARTIAL.2.2.1, rfl,
    valid_rejection_case.2.1⟩

end EpistemicPower

#print axioms EpistemicPower.epistemicAuthority1979_PARTIAL
#print axioms EpistemicPower.witness_1979
#print axioms EpistemicPower.rulebook_drop_NEGATIVE
#print axioms EpistemicPower.credibility_not_truth_hollow
