/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MarkovPerfectGovernanceExistence

/-!
# General governance (Stage 1743)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** Governance existence in the base is general over the
governance data: for arbitrary finite governance states/agents,
weights, quotas, proposal map, payoff and discount satisfying the
admissibility package, a mixed stationary voting equilibrium with
an invariant law exists (`general_governance_exists_PARTIAL`, base
`admissible_equilibrium_exists`), and every such equilibrium obeys
the adoption dichotomy — proposals beating the status quo are
adopted with probability `1`, status-quo-beating proposals with
probability `0`, interior mixing only at indifference
(`general_governance_dichotomy_PARTIAL`, base `adoption_dichotomy`).

**Kill criterion applied.** Weights, quotas, proposals, payoffs and
discount are supplied data, and admissibility is a supplied package:
deriving vote weights from derived ownership shares at derived
incomes, or the menu/amendment rule from the joint tuple, would
need new supplied identification fields. Per the kill criterion
this stage stops at PARTIAL; governance is general over data, not
yet solved inside the equilibrium tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Governance data `d` (weights/quotas/proposal/payoff/discount), admissibility | Supplied |
| Mixed stationary voting equilibrium + invariant law | Derived (`admissible_equilibrium_exists`) |
| Adoption dichotomy at any equilibrium | Derived (`adoption_dichotomy`) |
| Weights = derived shares; menu endogenous; uniqueness | Not claimed; PARTIAL residual |

**NEGATIVE.** Two boundaries, both base exhibits transported:
`no_pure_ballot_NEGATIVE` (matching pennies has no pure ballot
equilibrium — mixing is necessary in general) and
`equilibrium_not_unique_NEGATIVE` (two pure-adoption equilibria at
the same data — generality does not select).

**Non-vacuity.** `witness_concrete`: the non-uniqueness exhibit
itself — equilibria with adoption identically `0` and identically
`1` at identical data.

**Status: PARTIAL (BRIDGE). Data-general governance existence and
dichotomy at supplied data/admissibility; derived-share ballots
remain open.**
-/

namespace GeneralGovernance

open MarkovPerfectGovernanceExistence

/-- **Headline leg 1 (BRIDGE, PARTIAL).** Mixed stationary voting
equilibrium with invariant law for arbitrary admissible governance
data (base `admissible_equilibrium_exists`). -/
theorem general_governance_exists_PARTIAL {G I : Type*} [Fintype G]
    [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I] [Nonempty I]
    (d : GovernanceData G I) (h : AdmissibleData d) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quotas d.proposal d.payoff d.discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf d.proposal eq.p) μ :=
  admissible_equilibrium_exists d h

/-- **Headline leg 2.** Adoption dichotomy at any equilibrium:
beating proposals adopted surely, beaten proposals rejected surely,
interior mixing only at indifference (base `adoption_dichotomy`). -/
theorem general_governance_dichotomy_PARTIAL {G I : Type*}
    [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I] [Nonempty I]
    (d : GovernanceData G I)
    (eq : MarkovGovernance.MixedStationaryVotingEquilibrium
      d.weights d.quotas d.proposal d.payoff d.discount)
    (c : G) :
    (MarkovGovernance.BeatsG d.weights d.quotas eq.V
        (d.proposal c) c → eq.p c = 1) ∧
      (MarkovGovernance.StatusQuoBeats d.weights d.quotas d.proposal
          eq.V c → eq.p c = 0) ∧
      (0 < eq.p c → eq.p c < 1 →
        ¬ MarkovGovernance.BeatsG d.weights d.quotas eq.V
            (d.proposal c) c ∧
          ¬ MarkovGovernance.StatusQuoBeats d.weights d.quotas
              d.proposal eq.V c) :=
  adoption_dichotomy d eq c

/-- **NEGATIVE.** No pure ballot equilibrium in general (matching
pennies, base `negative_no_pure_ballot_equilibrium`). -/
theorem no_pure_ballot_NEGATIVE :
    ¬ Nonempty (PureBallotMarkovPerfect matchingPenniesGame) :=
  negative_no_pure_ballot_equilibrium

/-- **NEGATIVE / witness.** Governance equilibrium is not unique in
general: adoption identically `0` and identically `1` at the same
data (base `negative_equilibrium_not_unique`). -/
theorem equilibrium_not_unique_NEGATIVE :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1) := by
  obtain ⟨eq₀, eq₁, -, -, h0, h1⟩ := negative_equilibrium_not_unique
  exact ⟨eq₀, eq₁, h0, h1⟩

theorem witness_concrete :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1) :=
  equilibrium_not_unique_NEGATIVE

end GeneralGovernance

#print axioms GeneralGovernance.general_governance_exists_PARTIAL
#print axioms GeneralGovernance.general_governance_dichotomy_PARTIAL
#print axioms GeneralGovernance.no_pure_ballot_NEGATIVE
#print axioms GeneralGovernance.equilibrium_not_unique_NEGATIVE
#print axioms GeneralGovernance.witness_concrete
