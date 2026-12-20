/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndependentVerification1847

/-!
# Immutable rule versions: preserved versions and provenance (Stage 1848)

Plan objective (Phase E): preserve rule versions and the provenance
of decisions made under them. A decision trace names its governing
rule version (Stage 1818); that name is only provenance if the
rulebook it names cannot later be rewritten under the same version
number. The archive here is append-only: adopting a new version
appends its rulebook, every previously archived rulebook remains
archived unchanged, and a past decision's version still resolves to
the rulebook it was decided under.

The NEGATIVE is a silent rewrite: version 1 with its window narrowed
from ten periods to two, same version number. The canonical evidence,
admissible under the real version 1 at time 10, is inadmissible under
the rewrite, and the archived rulebook is gone -- provenance by
version number alone, without immutability, proves nothing.

Salvage (audited, 0 keep as-is): grandfathering leg of Stage 1825
composed, not copied; revocation/expiry material of the superseded
drafts folded into prospective adoption (Stage 1849), not kept.

Composition (exact): Stage 1815 `rulebookV1` / `rulebookV2` /
`admissibility_rule_dependent`, Stage 1818 trace rule version via
Stage 1828 `modular_composition_canonical`, Stage 1825
`witness_1825` grandfathering.

**Status: PARTIAL.** Append-only preservation proved in-model;
storage integrity, signing and who may append are supplied or Stage
1849, not established. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- A rule archive: rulebooks in adoption order. -/
abbrev RuleArchive := List Rulebook

/-- Append-only extension: the new archive is the old archive with
new rulebooks appended; nothing already archived is edited or
removed. -/
def AppendOnly (old new : RuleArchive) : Prop :=
  ∃ added : RuleArchive, new = old ++ added

/-- Append-only extension preserves every archived rulebook,
generally. -/
theorem appendOnly_preserves (old new : RuleArchive)
    (h : AppendOnly old new) (rb : Rulebook) (hrb : rb ∈ old) :
    rb ∈ new := by
  obtain ⟨added, rfl⟩ := h
  exact List.mem_append_left added hrb

/-- A decision's provenance resolves in an archive: some archived
rulebook carries exactly the version the trace names. -/
def DecisionProvenanceResolves (archive : RuleArchive)
    (d : GateDecision) : Prop :=
  ∃ rb : Rulebook, rb ∈ archive ∧ rb.version = d.ruleVersion

/-- Canonical archive before amendment: version 1 only. -/
def archiveV1 : RuleArchive := [rulebookV1]

/-- Canonical archive after adopting version 2: appended, version 1
preserved. -/
def archiveV2 : RuleArchive := [rulebookV1, rulebookV2]

/-- Headline (PARTIAL as a stage, proved in-model): adopting version
2 is append-only over version 1; the canonical recognition decision,
made under version 1, still resolves to the unchanged version-1
rulebook in the extended archive; and grandfathered eligibility
under the old criteria survives (Stage 1825) while version-2 criteria
alone classify the farmer ineligible. -/
theorem canonical_archive_preservation :
    AppendOnly archiveV1 archiveV2 ∧
      rulebookV1 ∈ archiveV2 ∧
      DecisionProvenanceResolves archiveV2
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).ruleVersion
        = ruleV1 ∧
      grandfatheredClassify ⟨ruleV1, 5⟩ ⟨ruleV2, 10⟩
          farmerData.qualification = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible := by
  refine ⟨⟨[rulebookV2], rfl⟩, by decide, ⟨rulebookV1, by decide, rfl⟩,
    rfl, witness_1825.1, witness_1825.2⟩

/-- Witness: provenance resolution survives extension for the actual
composed decisions of Stage 1828, and admissibility under the
preserved version 1 is unchanged after version 2 exists. -/
theorem witness_1848 :
    DecisionProvenanceResolves archiveV2
        (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1 ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      archiveV1.length = 1 ∧ archiveV2.length = 2 :=
  ⟨⟨rulebookV1, by decide, rfl⟩, admissibility_rule_dependent.1,
    admissibility_rule_dependent.2.1, rfl, rfl⟩

/-- Silently rewritten version 1: same version number, window narrowed
to two periods. -/
def rewrittenRulebookV1 : Rulebook :=
  { rulebookV1 with maxAge := 2 }

/-- NEGATIVE (dropped hypothesis: immutability). Replacing the archive
with the rewritten rulebook is not append-only, the original
rulebook is no longer archived, and the canonical evidence flips
from admissible to inadmissible under the same version number --
every past decision citing version 1 loses its provenance while
appearing unchanged. -/
theorem rewrite_breaks_provenance_NEGATIVE :
    rewrittenRulebookV1.version = ruleV1 ∧
      ¬ AppendOnly archiveV1 [rewrittenRulebookV1] ∧
      rulebookV1 ∉ [rewrittenRulebookV1] ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence rewrittenRulebookV1 10 := by
  refine ⟨rfl, ?_, by decide, admissibility_rule_dependent.1, ?_⟩
  · rintro ⟨added, hadded⟩
    have hmem : rulebookV1 ∈ [rewrittenRulebookV1] :=
      appendOnly_preserves archiveV1 [rewrittenRulebookV1]
        ⟨added, hadded⟩ rulebookV1 (by decide)
    simp at hmem
    exact absurd hmem (by decide)
  · intro h
    have hwin := h.2.2.2.2.2
    simp [rewrittenRulebookV1, rulebookV1, canonicalEvidence,
      evidenceFromRecord, canonicalRecord] at hwin

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.appendOnly_preserves
#print axioms InstitutionalAccessControl.canonical_archive_preservation
#print axioms InstitutionalAccessControl.witness_1848
#print axioms InstitutionalAccessControl.rewrite_breaks_provenance_NEGATIVE
