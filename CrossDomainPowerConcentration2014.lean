/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DomainSpecificPowerConcentration2013

/-!
# Cross-domain power concentration (Stage 2014, Wave VII)

Plan: examine concentration across several domains
simultaneously. Critical constraint (Wave VI, Part III.5):
do not add all 16 domains into a single number called
total power -- scales may be incomparable and some domains
are qualitative authorities rather than quantities. Use
multidimensional profiles, partial orders and relational
comparisons; cross-domain dominance holds only where an
actor is at least as powerful under specified comparable
measures across all domains considered and strictly more
powerful in at least one, and dominance must not be
declared where measures are incomparable. Actor A may have
more financial power than B while B has greater regulatory
authority: neither dominates the other overall.

This stage proves the constraint has content: the bank and
the rule authority are incomparable under profile
dominance, and two explicit weightings of the same shares
rank them in opposite orders, so any total score is a
weighting choice, not a measured fact. No total-power
function is defined in this wave.

Overlap audit (exact): shares are Stage 2013
`domainShare` values composed into a profile; profile
inclusion dominance is Stage 1968 `Dominates` over
`bankProfile`/`ruleAuthorityProfile`, composed as a bridge
leg, not redefined. `SharesDominate` is the plan's
cross-domain dominance over comparable share coordinates,
which no earlier stage defines.

**Status: PARTIAL (conditional).** Incomparability and
weighting reversal proved in-model for three comparable
share coordinates; the remaining thirteen domains,
qualitative authorities and any defensible weighting are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- A cross-domain concentration profile over three
comparable share coordinates: financial, verification and
constitutional. A structured profile, never summed into a
total score in this wave. -/
structure DomainShares where
  financial : Rat
  verification : Rat
  constitutional : Rat
  deriving DecidableEq, Repr

/-- Cross-domain dominance (plan Part III.5): at least as
large in every coordinate considered and strictly larger
in at least one. A partial order; incomparable profiles
dominate neither way. -/
def SharesDominate (a b : DomainShares) : Prop :=
  b.financial ≤ a.financial ∧
    b.verification ≤ a.verification ∧
    b.constitutional ≤ a.constitutional ∧
    (b.financial < a.financial ∨
      b.verification < a.verification ∨
      b.constitutional < a.constitutional)

/-- Bank profile, coordinates the Stage 2013 shares. -/
def bankShares : DomainShares := ⟨3 / 5, 1 / 5, 1 / 5⟩

/-- Rule authority profile: no financial or verification
share, constitutional share 4/5. -/
def ruleAuthorityShares : DomainShares := ⟨0, 0, 4 / 5⟩

/-- Verifier profile: financial 1/5, verification 1/2, no
constitutional share. -/
def verifierShares : DomainShares := ⟨1 / 5, 1 / 2, 0⟩

/-- A weighted score, defined only to exhibit its
weighting dependence in the NEGATIVE: the weights are an
explicit choice supplied by whoever aggregates, and
reversing them reverses the ranking. This is not a
total-power measure and is used nowhere as one. -/
def weightedScore (w s : DomainShares) : Rat :=
  w.financial * s.financial +
    w.verification * s.verification +
    w.constitutional * s.constitutional

/-- Headline (PARTIAL as a stage, proved in-model): profile
coordinates are the Stage 2013 domain shares; bank and
rule authority are incomparable under cross-domain
dominance (bank higher financially, rule authority higher
constitutionally), as are bank and verifier; and Stage
1968 profile inclusion agrees -- neither domain profile
dominates the other. Concentration across domains is a
profile, not a rank. -/
theorem crossDomainPowerConcentration2014_PARTIAL :
    bankShares.financial =
        domainShare PowerDomain.financial bank
          canonicalHoldings ∧
      bankShares.constitutional =
        domainShare PowerDomain.constitutionalRulemaking
          bank canonicalHoldings ∧
      ruleAuthorityShares.constitutional =
        domainShare PowerDomain.constitutionalRulemaking
          ruleAuthority canonicalHoldings ∧
      ¬ SharesDominate bankShares ruleAuthorityShares ∧
      ¬ SharesDominate ruleAuthorityShares bankShares ∧
      ¬ SharesDominate bankShares verifierShares ∧
      ¬ SharesDominate verifierShares bankShares ∧
      ¬ Dominates bankProfile ruleAuthorityProfile ∧
      ¬ Dominates ruleAuthorityProfile bankProfile := by
  refine ⟨?_, ?_, ?_, by norm_num [SharesDominate, bankShares,
      ruleAuthorityShares],
    by norm_num [SharesDominate, bankShares,
      ruleAuthorityShares],
    by norm_num [SharesDominate, bankShares, verifierShares],
    by norm_num [SharesDominate, bankShares, verifierShares],
    by decide, by decide⟩
  · rw [domainSpecificPowerConcentration2013_PARTIAL.1]
    norm_num [bankShares]
  · rw [domainSpecificPowerConcentration2013_PARTIAL.2.2.1]
    norm_num [bankShares]
  · rw [domainSpecificPowerConcentration2013_PARTIAL.2.2.2.2.1]
    norm_num [ruleAuthorityShares]

/-- Witness (Test A): headline applied -- the bank's
profile is financially concentrated and constitutionally
minor, the rule authority's the reverse, on the same
holdings. -/
theorem witness_2014 :
    bankShares.financial = 3 / 5 ∧
      ruleAuthorityShares.constitutional = 4 / 5 ∧
      ¬ SharesDominate bankShares ruleAuthorityShares ∧
      ¬ SharesDominate ruleAuthorityShares bankShares :=
  ⟨by norm_num [bankShares],
    by norm_num [ruleAuthorityShares],
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.1,
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: comparability of
domains). Force a total score and the ranking is the
weights: financial-only weights rank the bank above the
rule authority, constitutional-only weights rank them
oppositely, on identical shares. A single total-power
number would report the weighting choice as if it were
the concentration fact. -/
theorem total_score_weighting_NEGATIVE :
    weightedScore ⟨1, 0, 0⟩ bankShares >
        weightedScore ⟨1, 0, 0⟩ ruleAuthorityShares ∧
      weightedScore ⟨0, 0, 1⟩ bankShares <
        weightedScore ⟨0, 0, 1⟩ ruleAuthorityShares ∧
      ¬ SharesDominate bankShares ruleAuthorityShares ∧
      ¬ SharesDominate ruleAuthorityShares bankShares := by
  refine ⟨by norm_num [weightedScore, bankShares,
      ruleAuthorityShares],
    by norm_num [weightedScore, bankShares,
      ruleAuthorityShares],
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.1,
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.2.1⟩

/-- Hollow audit (Test D): dominance is computed from
coordinates. Raising the bank's constitutional coordinate
to the rule authority's level makes the bank dominate,
while the canonical profile does not, so incomparability
is not a supplied label. -/
theorem dominance_not_label_hollow :
    SharesDominate ⟨3 / 5, 1 / 5, 4 / 5⟩
        ruleAuthorityShares ∧
      ¬ SharesDominate bankShares ruleAuthorityShares ∧
      bankShares.constitutional ≠
        ruleAuthorityShares.constitutional := by
  refine ⟨by norm_num [SharesDominate, ruleAuthorityShares],
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.1,
    by norm_num [bankShares, ruleAuthorityShares]⟩

end PowerNetwork

#print axioms PowerNetwork.crossDomainPowerConcentration2014_PARTIAL
#print axioms PowerNetwork.witness_2014
#print axioms PowerNetwork.total_score_weighting_NEGATIVE
#print axioms PowerNetwork.dominance_not_label_hollow
