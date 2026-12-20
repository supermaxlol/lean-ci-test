/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalChokepointsAndCutSets2012

/-!
# Domain-specific power concentration (Stage 2013, Wave VII)

Plan: measure concentration within individual power
domains. Concentration needs several separate measures --
distribution of resources and capabilities, of formal
authority, of practical control, network dependency,
substitutability, capacity to influence future rules and
ability to convert across domains -- examined per domain:
one institution may have concentrated infrastructural
power but limited legal authority, another limited
material resources but substantial rule-making authority.
This stage measures holder shares inside one domain at a
time; Stage 2014 compares the resulting profile across
domains without summing it.

Overlap audit (exact): Stage 1866 `gateConcentration`
(2/7 over seven gate kinds) and Stage 1851 `gamma` (1/3
over pipeline powers) are composed as bridge legs with
different denominators, not identified with domain shares
here; Stage 1866's own NEGATIVE (nominal concentration
misses captured effective control) is composed as the
boundary of every nominal share. Holdings are over Stage
1963 `PowerDomain` and existing institutions. No share
measure over domains existed to duplicate.

**Status: PARTIAL (conditional).** Per-domain shares
proved in-model from stipulated holdings; what the
holdings measure in any real domain, and effective (as
opposed to nominal) concentration under capture, are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- One holder's amount inside one power domain. Amounts
are stipulated indices within a domain; amounts in
different domains have no common unit (plan Part III.5),
which is why Stage 2014 never sums them. -/
structure DomainHolding where
  domain : PowerDomain
  holder : Institution
  amount : Nat
  deriving DecidableEq, Repr

/-- Total amount held in one domain. -/
def domainTotal (d : PowerDomain) :
    List DomainHolding → Nat
  | [] => 0
  | h :: rest =>
      (if h.domain = d then h.amount else 0) +
        domainTotal d rest

/-- One holder's amount in one domain. -/
def holderAmount (d : PowerDomain) (i : Institution) :
    List DomainHolding → Nat
  | [] => 0
  | h :: rest =>
      (if h.domain = d ∧ h.holder = i then h.amount
        else 0) + holderAmount d i rest

/-- A holder's share of one domain: amount over domain
total, as a rational. A within-domain measure only. -/
def domainShare (d : PowerDomain) (i : Institution)
    (holdings : List DomainHolding) : Rat :=
  (holderAmount d i holdings : Rat) /
    (domainTotal d holdings : Rat)

/-- Canonical holdings on the common path. Financial: bank
6, registry 2, verifier 2. Verification: verifier 5,
auditor 3, bank 2. Constitutional: rule authority 4, bank
1. Classificatory: registry 4, bank 3, verifier 3. The
bank is concentrated financially, minor in verification
and constitutional domains; the rule authority is the
reverse. -/
def canonicalHoldings : List DomainHolding :=
  [⟨PowerDomain.financial, bank, 6⟩,
   ⟨PowerDomain.financial, registry, 2⟩,
   ⟨PowerDomain.financial, verifierInst, 2⟩,
   ⟨PowerDomain.verification, verifierInst, 5⟩,
   ⟨PowerDomain.verification, auditorInst, 3⟩,
   ⟨PowerDomain.verification, bank, 2⟩,
   ⟨PowerDomain.constitutionalRulemaking, ruleAuthority,
     4⟩,
   ⟨PowerDomain.constitutionalRulemaking, bank, 1⟩,
   ⟨PowerDomain.classificatory, registry, 4⟩,
   ⟨PowerDomain.classificatory, bank, 3⟩,
   ⟨PowerDomain.classificatory, verifierInst, 3⟩]

/-- Headline (PARTIAL as a stage, proved in-model): the
bank's financial share is 3/5, its verification and
constitutional shares are each 1/5, the verifier's
verification share is 1/2 and the rule authority's
constitutional share is 4/5 -- concentration is
domain-specific for the same holder. Bridge legs: Stage
1866 gate concentration is 2/7 and Stage 1851 gamma is
1/3, different denominators, neither identified with a
domain share. -/
theorem domainSpecificPowerConcentration2013_PARTIAL :
    domainShare PowerDomain.financial bank
        canonicalHoldings = 3 / 5 ∧
      domainShare PowerDomain.verification bank
        canonicalHoldings = 1 / 5 ∧
      domainShare PowerDomain.constitutionalRulemaking bank
        canonicalHoldings = 1 / 5 ∧
      domainShare PowerDomain.verification verifierInst
        canonicalHoldings = 1 / 2 ∧
      domainShare PowerDomain.constitutionalRulemaking
        ruleAuthority canonicalHoldings = 4 / 5 ∧
      domainShare PowerDomain.financial bank
          canonicalHoldings >
        domainShare PowerDomain.verification bank
          canonicalHoldings ∧
      gateConcentration canonicalGateControl
          canonicalHolders = 2 / 7 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 := by
  refine ⟨by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority], by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority],
    by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority], by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority],
    by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority], by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority],
    gate_concentration_canonical, gamma_canonical⟩

/-- Witness (Test A): headline applied -- the financially
concentrated bank operates the Stage 2012 chokepoint,
while the constitutionally concentrated rule authority
operates no financing gate. -/
theorem witness_2013 :
    domainShare PowerDomain.financial bank
        canonicalHoldings = 3 / 5 ∧
      Chokepoint canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank ∧
      domainShare PowerDomain.constitutionalRulemaking
        ruleAuthority canonicalHoldings = 4 / 5 :=
  ⟨domainSpecificPowerConcentration2013_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.2.2.1,
    domainSpecificPowerConcentration2013_PARTIAL.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: domain
separation; and nominal-equals-effective). Aggregating
the bank's amounts across domains gives 12 of 35, a share
equal to neither its financial nor its constitutional
share: the aggregate destroys the domain information
(translation loss). And nominal gate concentration
reports 2/7 while captured governance effectively
controls all seven gates (Stage 1866 NEGATIVE, composed):
a nominal share is not effective concentration. -/
theorem aggregate_and_nominal_share_NEGATIVE :
    (6 + 2 + 1 + 3 : Rat) / 35 ≠ 3 / 5 ∧
      (6 + 2 + 1 + 3 : Rat) / 35 ≠ 1 / 5 ∧
      gateConcentration canonicalGateControl
          canonicalHolders = 2 / 7 ∧
      effectiveGateCount capturedGovernance
          canonicalGateControl ⟨9⟩ = 7 ∧
      ¬ EffectivelySeparated capturedGovernance
          canonicalMatrix := by
  refine ⟨by norm_num, by norm_num,
    gate_concentration_misses_capture_NEGATIVE.1,
    gate_concentration_misses_capture_NEGATIVE.2.1,
    gate_concentration_misses_capture_NEGATIVE.2.2.2.1⟩

/-- Hollow audit (Test D): shares are computed from
holdings. Raising the bank's financial amount raises its
financial share while its verification share is untouched,
so no share is a supplied holder field. -/
theorem share_not_holder_field_hollow :
    domainShare PowerDomain.financial bank
        (⟨PowerDomain.financial, bank, 6⟩ ::
          canonicalHoldings) = 6 / 8 ∧
      domainShare PowerDomain.financial bank
        canonicalHoldings = 3 / 5 ∧
      domainShare PowerDomain.verification bank
        canonicalHoldings = 1 / 5 := by
  refine ⟨by norm_num [domainShare, holderAmount, domainTotal, canonicalHoldings, bank, registry, verifierInst, auditorInst, ruleAuthority],
    domainSpecificPowerConcentration2013_PARTIAL.1,
    domainSpecificPowerConcentration2013_PARTIAL.2.1⟩

end PowerNetwork

#print axioms PowerNetwork.domainSpecificPowerConcentration2013_PARTIAL
#print axioms PowerNetwork.witness_2013
#print axioms PowerNetwork.aggregate_and_nominal_share_NEGATIVE
#print axioms PowerNetwork.share_not_holder_field_hollow
