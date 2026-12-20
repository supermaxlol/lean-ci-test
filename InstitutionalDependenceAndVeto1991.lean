/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AuthoritySeparation1990

/-!
# Institutional dependence and veto (Stage 1991, Wave IV)

Plan: model veto rights, institutional dependencies and decision
bottlenecks. A decision passes when every veto holder assents;
each veto holder is therefore a bottleneck whose withheld assent
blocks the decision however many others assent. Dependence
bottlenecks compose Stage 1990: a shared information provider is
a channel bottleneck between formally separate institutions.
Veto is double-edged in-model: it blocks capture of the amendment
procedure (auditor review plus rule-authority adoption, Stage
1849) and it blocks the decision itself when assent is withheld;
neither direction is legitimacy, which remains OPEN.

Overlap audit (exact): Stage 1990 `DependenceChannels`,
`commonDependence`, `selfDependence`; Stage 1849
`ValidAmendmentProcedure`, `canonicalAmendment`; Stage 1844
`witness_1844` meaningful appeal; Stage 1877 veto configuration
is in the import cone via 1880 and is not restated. No second
assent or dependence type. Part VII negative: countervailing
veto can itself become the bottleneck.

**Status: PARTIAL (conditional).** Veto/bottleneck logic proved
in-model over supplied veto lists and channels; who should hold
vetoes, bargaining, and real dependence magnitudes are OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- A decision passes when every veto holder is in the assent
list. Non-veto assent is neither necessary nor sufficient. -/
def DecisionPasses (vetoers assent : List Institution) : Prop :=
  ∀ v ∈ vetoers, v ∈ assent

/-- Assent monotonicity, generally: enlarging the assent list
preserves passage. -/
theorem decisionPasses_mono {vetoers assent assent' :
    List Institution}
    (hsub : ∀ v ∈ assent, v ∈ assent')
    (h : DecisionPasses vetoers assent) :
    DecisionPasses vetoers assent' :=
  fun v hv => hsub v (h v hv)

/-- A channel bottleneck: two distinct institutions share one
information provider (Stage 1990 dependence). -/
def ChannelBottleneck (dep : DependenceChannels)
    (i j : Institution) : Prop :=
  i ≠ j ∧ dep.infoProvider i = dep.infoProvider j

/-- Headline (PARTIAL as a stage, proved in-model): with auditor
and rule authority as veto holders, joint assent passes and
either withheld assent blocks; the shared information provider
is a bottleneck between verifier and registry, absent under
self-dependence. -/
theorem institutionalDependenceAndVeto1991_PARTIAL :
    DecisionPasses [auditorInst, ruleAuthority]
        [auditorInst, ruleAuthority] ∧
      ¬ DecisionPasses [auditorInst, ruleAuthority]
          [auditorInst] ∧
      ¬ DecisionPasses [auditorInst, ruleAuthority]
          [ruleAuthority] ∧
      ChannelBottleneck commonDependence verifierInst registry ∧
      ¬ ChannelBottleneck selfDependence verifierInst registry := by
  refine ⟨?_, ?_, ?_, ⟨by decide, rfl⟩, ?_⟩
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> decide
  · intro h
    have := h ruleAuthority (by decide)
    simp at this
    exact absurd this (by decide)
  · intro h
    have := h auditorInst (by decide)
    simp at this
    exact absurd this (by decide)
  · intro h
    exact absurd h.2 (by decide)

/-- Witness (Test A): the two veto holders are the amendment
procedure's reviewer and adopter (Stage 1849), and the appeal
route's meaningfulness (Stage 1844) sits inside the same
institutional path the veto protects. -/
theorem witness_1991 :
    DecisionPasses [auditorInst, ruleAuthority]
        [auditorInst, ruleAuthority] ∧
      ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      canonicalAmendment.reviewer = auditorInst ∧
      canonicalAmendment.adopter = ruleAuthority ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst
        20 30 :=
  ⟨institutionalDependenceAndVeto1991_PARTIAL.1,
    canonical_amendment_procedure.1, rfl, rfl, witness_1844.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: veto-holder assent).
Assent by non-veto holders, however numerous on this path, does
not pass the decision; a sole veto holder blocks alone. The
veto bottleneck is load-bearing, not decorative. -/
theorem veto_leg_drop_NEGATIVE :
    ¬ DecisionPasses [auditorInst, ruleAuthority]
        [registry, bank, verifierInst] ∧
      DecisionPasses [auditorInst] [auditorInst] ∧
      ¬ DecisionPasses [auditorInst] [] ∧
      ¬ DecisionPasses [auditorInst] [bank, registry] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := h auditorInst (by decide)
    simp at this
    rcases this with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · intro v hv
    simp at hv
    rw [hv]
    decide
  · intro h
    have := h auditorInst (by decide)
    simp at this
  · intro h
    have := h auditorInst (by decide)
    simp at this
    rcases this with h1 | h1 <;> exact absurd h1 (by decide)

/-- Hollow audit (Test D): passage is not a field of the decision
or veto list. The same vetoers pass under joint assent and fail
under partial assent, and monotonicity shows the flip is exactly
the missing assent, nothing else. -/
theorem veto_not_supplied_hollow :
    DecisionPasses [auditorInst, ruleAuthority]
        [auditorInst, ruleAuthority] ∧
      ¬ DecisionPasses [auditorInst, ruleAuthority]
          [auditorInst] ∧
      DecisionPasses [auditorInst, ruleAuthority]
        [auditorInst, ruleAuthority, bank] :=
  ⟨institutionalDependenceAndVeto1991_PARTIAL.1,
    institutionalDependenceAndVeto1991_PARTIAL.2.1,
    decisionPasses_mono (fun v hv => by
        simp at hv ⊢
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
      institutionalDependenceAndVeto1991_PARTIAL.1⟩

end InstitutionalPower

#print axioms InstitutionalPower.decisionPasses_mono
#print axioms InstitutionalPower.institutionalDependenceAndVeto1991_PARTIAL
#print axioms InstitutionalPower.witness_1991
#print axioms InstitutionalPower.veto_leg_drop_NEGATIVE
#print axioms InstitutionalPower.veto_not_supplied_hollow
