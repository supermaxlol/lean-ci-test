/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MarkovPerfectGovernanceExistence
import OwnershipShareMap

/-!
# Governance ballot equilibrium at derived shares (Stage 1721)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
equilibrium predicate and imports no separate draft.

**Headline.** `governance_ballot_equilibrium_PARTIAL` sets the
ballot weights of the Stage 1337 governance data to the derived
ownership successor shares
`OwnershipShareMap.shareSuccessor par con γi x` (constant across
constitutions) and composes
`MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`,
`equilibrium_value_bound` and `adoption_dichotomy` at that data:
a mixed stationary voting equilibrium with invariant law, value
bound and adoption dichotomy, at vote weights that are derived
shares, not a supplied weight field. Admissibility of the weights
is derived from `OwnershipShareMap.successor_simplex_floor`.

**Kill criterion applied.** Quotas, proposal/agenda, payoff and
discount remain supplied fields of `GovernanceData`, and payoff is
not derived from derived incomes `m_i` in this statement.
Deriving them would need new supplied fields identifying payoff
with the economic tuple, so per the kill criterion the stage
stops at PARTIAL and does not conjoin this ballot tuple with the
Stage 1656 compute tuple or any income tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `par`, validity, constitution bounds, issuance `γi`, current shares `x` on the simplex | Supplied |
| Quotas, proposal, payoff, discount, payoff bound and their admissibility inequalities | Supplied fields/hypotheses; kill-criterion residual |
| Vote weights `= shareSuccessor par con γi x`, on the simplex | Derived (Stage 1257 successor; `successor_simplex_floor`) |
| Ballot equilibrium, invariant law, value bound, adoption dichotomy | Derived in-proof (Stage 1337 theorems named above) |
| Payoff/menu derived from derived incomes; identification with Stage 1656 tuple; constitution-varying weights | Not claimed; PARTIAL residual |

**NEGATIVE.** Ballot equilibrium need not be unique
(`negative_equilibrium_not_unique`, Stage 1337): derived weights
do not select a unique adoption rule.

**Non-vacuity.** Concrete admissible ballot data at equal derived
weights `![1/2, 1/2]`, quota `1/2`, zero payoff, discount `1/2`.

**Status: PARTIAL (COMPOSE). Ballot equilibrium at derived
ownership-share weights; agenda/payoff/quotas supplied, no
identification with the economic tuple claimed.**
-/

namespace GovernanceBallotEquilibrium

/-- **Headline (COMPOSE, PARTIAL).** Mixed stationary voting
equilibrium, invariant law, value bound and adoption dichotomy
at ballot weights equal to the derived ownership successor
shares. -/
theorem governance_ballot_equilibrium_PARTIAL
    {G I κ J : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ con.lo) (hlo1 : con.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (quotas : G → ℝ) (proposal : G → G) (payoff : G → I → ℝ)
    (discount payoffBound : ℝ)
    (hquotas : ∀ c, 1 / 2 ≤ quotas c)
    (hdisc0 : 0 ≤ discount) (hdisc1 : discount < 1)
    (hbound0 : 0 ≤ payoffBound)
    (hbound : ∀ c i, |payoff c i| ≤ payoffBound) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ : G =>
          OwnershipShareMap.shareSuccessor par con γi x)
        quotas proposal payoff discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf proposal eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤ payoffBound / (1 - discount)) ∧
        ∀ c, (MarkovGovernance.BeatsG
            (fun _ : G =>
              OwnershipShareMap.shareSuccessor par con γi x)
            quotas eq.V (proposal c) c → eq.p c = 1) ∧
          (MarkovGovernance.StatusQuoBeats
            (fun _ : G =>
              OwnershipShareMap.shareSuccessor par con γi x)
            quotas proposal eq.V c → eq.p c = 0) ∧
          (0 < eq.p c → eq.p c < 1 →
            ¬ MarkovGovernance.BeatsG
                (fun _ : G =>
                  OwnershipShareMap.shareSuccessor par con γi x)
                quotas eq.V (proposal c) c ∧
            ¬ MarkovGovernance.StatusQuoBeats
                (fun _ : G =>
                  OwnershipShareMap.shareSuccessor par con γi x)
                quotas proposal eq.V c) := by
  have hsucc := (OwnershipShareMap.successor_simplex_floor par V con
    hlo0 hlo1 γi hγi x hx).1
  let d : MarkovPerfectGovernanceExistence.GovernanceData G I :=
    ⟨fun _ : G => OwnershipShareMap.shareSuccessor par con γi x,
      quotas, proposal, payoff, discount⟩
  let hAdm : MarkovPerfectGovernanceExistence.AdmissibleData d :=
    ⟨fun _ i => hsucc.1 i, hquotas, hdisc0, hdisc1, payoffBound,
      hbound0, hbound⟩
  obtain ⟨eq, μ, hlaw, hstat⟩ :=
    MarkovPerfectGovernanceExistence.admissible_equilibrium_exists
      d hAdm
  refine ⟨eq, μ, hlaw, hstat, fun c i => ?_,
    MarkovPerfectGovernanceExistence.adoption_dichotomy d eq⟩
  have hbound' :=
    MarkovPerfectGovernanceExistence.equilibrium_value_bound
      d hAdm eq c i
  simpa [d, hAdm] using hbound'

/-- **NEGATIVE.** Ballot equilibrium is not unique in general
(Stage 1337 `negative_equilibrium_not_unique`, transported):
two distinct pure adoption equilibria at the same data. -/
theorem ballot_equilibrium_not_unique_NEGATIVE :
    ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1 / 2)
        (fun c : Fin 2 => 1 - c) (fun (_ : Fin 2) (_ : Fin 2) => 0)
        (1 / 2),
      eq₀.p ≠ eq₁.p := by
  obtain ⟨eq₀, eq₁, -, -, h0, h1⟩ :=
    MarkovPerfectGovernanceExistence.negative_equilibrium_not_unique
  refine ⟨eq₀, eq₁, fun h => ?_⟩
  have hc := congrFun h 0
  rw [h0 0, h1 0] at hc
  norm_num at hc

/-- **Non-vacuity witness.** Admissible ballot data at equal
weights, quota `1/2`, identity proposal, zero payoff, discount
`1/2`, payoff bound `0`. -/
theorem witness_concrete :
    ∃ h : MarkovPerfectGovernanceExistence.AdmissibleData
      (G := Fin 2) (I := Fin 2)
      ⟨fun _ : Fin 2 => ![1 / 2, 1 / 2], fun _ => 1 / 2, id,
        fun _ _ => 0, 1 / 2⟩, h.payoffBound = 0 := by
  refine ⟨⟨fun c i => ?_, fun c => le_rfl, by norm_num, by norm_num,
    0, le_rfl, fun c i => by norm_num⟩, rfl⟩
  fin_cases i <;> norm_num

end GovernanceBallotEquilibrium

#print axioms
  GovernanceBallotEquilibrium.governance_ballot_equilibrium_PARTIAL
#print axioms
  GovernanceBallotEquilibrium.ballot_equilibrium_not_unique_NEGATIVE
#print axioms GovernanceBallotEquilibrium.witness_concrete
