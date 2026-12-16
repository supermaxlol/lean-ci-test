/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StateContingentContractFormation

/-!
# State-contingent contract formation (Stage 1552)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events, recognition and contractual claims, Stage 1552: `StateContingentContractFormation`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive contractual rights and obligations from recognised economic states.

Overlap: a landed formal module already carries exactly this name and result, so this file is bridge/interface only: it states the scalar share-of-payoff bound and joins it to the landed formation package result. The namespace is prefixed to avoid reopening the landed namespace.

**Results.**

* `claimAmount`
* `claim_le_payoff`
* `claim_nonneg`
* `overclaim_share_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the claim share, the state payoff, and the formation package with its share and payoff hypotheses in the cited leg.
**Derived:** the scalar claim amount, its bound by the payoff, and the NEGATIVE.

**Built on.** `StateContingentContractFormation`: `StateContingentContractFormation.never_defaults_from_recognised`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that contracts form without consent, that payoffs span all states, or that a formed claim is cash. Witness numbers are stated numbers, not measurements.
-/

namespace TEERStateContingentContractFormation

noncomputable section

def claimAmount (share payoff : ℝ) : ℝ := share * payoff

theorem claim_le_payoff (share payoff : ℝ)
    (_h0 : 0 ≤ share) (h1 : share ≤ 1) (hp : 0 ≤ payoff) :
    claimAmount share payoff ≤ payoff := by
  unfold claimAmount
  have h := mul_le_mul_of_nonneg_right h1 hp
  simpa using h

theorem claim_nonneg (share payoff : ℝ)
    (h0 : 0 ≤ share) (hp : 0 ≤ payoff) :
    0 ≤ claimAmount share payoff := by
  unfold claimAmount
  exact mul_nonneg h0 hp

/-- NEGATIVE: a share above one claims more than the state payoff;
formation arithmetic alone does not prevent over-claiming. -/
theorem overclaim_share_NEGATIVE :
    claimAmount 2 100 = 200 ∧ 100 < claimAmount 2 100 := by
  unfold claimAmount; norm_num

/-- Cited landed leg: in the landed formation package, the derived claim
never exceeds the derived payoff in any state
(`StateContingentContractFormation.never_defaults_from_recognised`). -/
theorem cited_leg {P S J : Type*} [Fintype P] [DecidableEq P]
    [Fintype S] [Fintype J]
    (pkg : StateContingentContractFormation.FormationPackage P S J)
    (hshare0 : 0 ≤ pkg.share) (hshare1 : pkg.share ≤ 1)
    (hpay : ∀ s : S, 0 ≤ StateContingentContractFormation.payoffOf pkg s) :
    ∀ s : S, StateContingentContractFormation.claimOf pkg s ≤
      StateContingentContractFormation.payoffOf pkg s :=
  (StateContingentContractFormation.never_defaults_from_recognised
    pkg hshare0 hshare1 hpay).1

theorem headline {P S J : Type*} [Fintype P] [DecidableEq P]
    [Fintype S] [Fintype J]
    (pkg : StateContingentContractFormation.FormationPackage P S J)
    (hshare0 : 0 ≤ pkg.share) (hshare1 : pkg.share ≤ 1)
    (hpay : ∀ s : S, 0 ≤ StateContingentContractFormation.payoffOf pkg s)
    (share payoff : ℝ) (h0 : 0 ≤ share) (h1 : share ≤ 1)
    (hp : 0 ≤ payoff) :
    claimAmount share payoff ≤ payoff ∧
    ∀ s : S, StateContingentContractFormation.claimOf pkg s ≤
      StateContingentContractFormation.payoffOf pkg s :=
  ⟨claim_le_payoff share payoff h0 h1 hp,
   cited_leg pkg hshare0 hshare1 hpay⟩

theorem witness_concrete :
    claimAmount (1 / 4) 200 = 50 ∧ claimAmount (1 / 4) 200 ≤ 200 := by
  unfold claimAmount; norm_num

#print axioms TEERStateContingentContractFormation.claimAmount
#print axioms TEERStateContingentContractFormation.claim_le_payoff
#print axioms TEERStateContingentContractFormation.claim_nonneg
#print axioms TEERStateContingentContractFormation.overclaim_share_NEGATIVE
#print axioms TEERStateContingentContractFormation.cited_leg
#print axioms TEERStateContingentContractFormation.headline
#print axioms TEERStateContingentContractFormation.witness_concrete

end

end TEERStateContingentContractFormation
