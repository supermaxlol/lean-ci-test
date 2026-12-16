/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IssuanceSettlement
import ComputeEquityIssueClearing
import EquilibriumIssuance
import UnequalPatienceComputeGE
import HouseholdOptimalityBinding

/-!
# Issuance fed by derived saving (Stage 1673)

Roadmap Closure 1667--1716, Milestone 46, Stage 1673:
`IssuanceFedByDerivedSaving`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit.

Stage 1638 joined issuance supply to the derived aggregate share
but kept the supplied `e.κ` in the next-shares leg. This stage
closes that leg: under the named identifications — supplied share
equals the derived share at aggregate patience (`hsid`, Stage
1670 object) and supplied fractions equal patience weights
(`hκid : e.κ = par.βi`, Stage 1668 derived fractions, with
`par.κ = weightsOf par` at log curvature so Stage 1318
`kappa_pinned` applies at the equilibrium tuple) — settled
issuance at full sale equals investment, clears at the unit
price, delivers next shares by the saving step at the derived
fractions, and equals the derived share of output. The compute
equity issue clears at its no-arbitrage price and the Stage 253
unit price is pinned at the same aggregate patience. Issuance is
thus fed by derived saving at both the aggregate and household
levels in one statement.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e`, validity, full sale `e.lam = 1`, equilibrium path, date | Supplied |
| Patience/distribution, policy paths, equity issue data, price data | Supplied |
| Identifications `hsid` (share), `hκid` (fractions), `par.κ = weightsOf par`, `par.σ = 1`, vote agreement | Supplied hypotheses, named; not discharged |
| Aggregate patience bounds; next wealth at derived share | Derived (Stages 1181/1177) |
| Settled issuance = investment = derived share of output, positive | Derived (issuance settlement + `hsid`) |
| Next shares by `saveStep` at derived fractions `par.βi` | Derived (settlement + `hκid`) |
| `par.κ = par.βi`, best response singleton, successor at tuple | Derived (Stage 1318 `kappa_pinned`) |
| Equity issue clearing price; unit price pin at aggregate patience | Derived (Stages 253/equity clearing) |
| Grant regime `lam < 1` full financing | Not derived; NEGATIVE below |
| Identifications discharged; retained coordinates derived | Not claimed; M47/M49 |

**NEGATIVE.** `grant_regime_settlement_shortfall_NEGATIVE`: with
`0 < e.lam < 1` clearing bids settle only `e.lam` times
investment, strictly below investment, even though the priced
issue still delivers next shares. Derived saving finances
investment in full only at full sale.

**Non-vacuity.** `witness_concrete`: aggregate patience `5/8` at
patience `(1/2, 3/4)` equal shares, derived share `1/8` at
`α = δ = 1/2` unit capital/output, Stage 253 pin inhabited.

**Status: PARTIAL (COMPOSE).** Issuance is fed by derived saving
aggregate and household levels under the two named
identifications. Discharging those identifications is M47; the
grant boundary stands exactly as tabled.
-/

namespace IssuanceFedByDerivedSaving

/-- **Headline (COMPOSE, PARTIAL).** At aggregate patience with
derived share and derived fractions under the named
identifications: next wealth at the derived share, settled
issuance equals investment and the derived share of output,
next shares by the saving step at patience weights, Stage 1318
pinning at the tuple, equity clearing and the unit price pin. -/
theorem issuance_fed_by_derived_saving_PARTIAL
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam = 1)
    {K L w r γpath : ℕ → ℝ} {ell xsh : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γpath ell xsh) (t : ℕ)
    {βi xdist : I → ℝ} {b B : ℝ}
    (hx : VotedOwnership.Simplex xdist)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (γc a0 : ℝ) {Lp Cp : ℕ → ℝ} (hA : 0 < e.A)
    (hKpol : ∀ s, 0 < PartialDepreciationHouseholdSaving.policyWealth
      e.A e.α γc (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ
      a0 Lp Cp s)
    (hLp : ∀ s, 0 < Lp s) (hCp : ∀ s, 0 < Cp s)
    (hsid : e.s = PartialDepreciationHouseholdSaving.saveShare e.α
        (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ
        (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
          (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp Cp
          t)
        (ComputeAugmentedProduction.Y e.A e.α γc
          (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
            (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
            Cp t)
          (Lp t) (Cp t)))
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (Vpar : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (bnd : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu bnd T)
    (hbK : 0 < bnd.Kmin) (ht : t < T)
    (hσ : par.σ = 1)
    (hκpar : par.κ = OwnershipShareMap.weightsOf par)
    (hlam : (eq.sel t).lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed
          (eq.state t).constitution (eq.state t).x)
    (hκid : e.κ = par.βi)
    (issue : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < issue.gi) (hlamI : 0 < issue.lam)
    (hlam1 : issue.lam ≤ 1)
    (hcash : issue.lam * issue.gi
        * NoArbitrageIssue.pstar issue.V0 issue.gi issue.lam
      ≤ issue.cash)
    (d g Kstock qunit : ℝ) (hKstock : 0 < Kstock)
    (hg : 0 < 1 + g)
    (hclear : UnequalPatienceComputeGE.aggPatience βi xdist
        * (qunit * ((1 + g) * Kstock) + d * Kstock)
      = (1 + UnequalPatienceComputeGE.aggPatience βi xdist)
        * qunit * ((1 + g) * Kstock)) :
    b ≤ UnequalPatienceComputeGE.aggPatience βi xdist ∧
    UnequalPatienceComputeGE.aggPatience βi xdist ≤ B ∧
    PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
        (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp Cp
        (t + 1)
      = PartialDepreciationHouseholdSaving.saveShare e.α
          (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ
          (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
            (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
            Cp t)
          (ComputeAugmentedProduction.Y e.A e.α γc
            (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
              (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
              Cp t)
            (Lp t) (Cp t))
        * ComputeAugmentedProduction.Y e.A e.α γc
            (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
              (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
              Cp t)
            (Lp t) (Cp t)
        + (1 - e.δ)
          * PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
              (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
              Cp t ∧
    IssuanceSettlement.settled e K xsh t
      = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
    PricedVote.pricedIssue (γpath t) 1
        (ConstrainedShares.saveStep par.βi (xsh t))
        (IssuanceSettlement.bid e K xsh t)
      = xsh (t + 1) ∧
    IssuanceSettlement.settled e K xsh t
      = PartialDepreciationHouseholdSaving.saveShare e.α
          (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ
          (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
            (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
            Cp t)
          (ComputeAugmentedProduction.Y e.A e.α γc
            (PartialDepreciationHouseholdSaving.policyWealth e.A e.α γc
              (UnequalPatienceComputeGE.aggPatience βi xdist) e.δ a0 Lp
              Cp t)
            (Lp t) (Cp t))
        * FactorPrices.output e.A e.α (K t) (L t) ∧
    0 < IssuanceSettlement.settled e K xsh t ∧
    par.κ = par.βi ∧
    (∀ i : I,
      HouseholdBestResponseCorrespondence.savingBR par.σ
          (par.βi i)
          (EndogenousDateConsistency.goodsReturn par (eq.state t)
            (eq.sel t).L)
        = {par.βi i}) ∧
    ComputeEquityIssueClearing.issuePrice issue
      = NoArbitrageIssue.pstar issue.V0 issue.gi issue.lam ∧
    qunit = UnequalPatienceComputeGE.aggPatience βi xdist * d
      / (1 + g) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  obtain ⟨hinvest, -, hnext⟩ :=
    IssuanceSettlement.settled_is_invest V hl E t
  obtain ⟨-, hshare, hpos⟩ :=
    IssuanceSettlement.settlement_derived V hl E t
  obtain ⟨-, hsavingBR, -, hκβ⟩ :=
    HouseholdOptimalityBinding.kappa_pinned par Vpar menu bnd T eq
      hbK t ht hσ hκpar hlam
  obtain ⟨hissuePrice, -, -, -⟩ :=
    ComputeEquityIssueClearing.issue_clears_at_pstar issue hgi hlamI
      hlam1 hcash
  have hnext' : PricedVote.pricedIssue (γpath t) 1
        (ConstrainedShares.saveStep par.βi (xsh t))
        (IssuanceSettlement.bid e K xsh t)
      = xsh (t + 1) := by
    rw [← hκid]
    exact hnext
  refine ⟨hagg.2.1 xdist hx b hb, hagg.1 xdist hx B hB,
    PartialDepreciationHouseholdSaving.saving_share_partial hA hKpol
      hLp hCp t,
    hinvest, hnext', ?_, hpos, hκβ, hsavingBR, hissuePrice,
    EquilibriumIssuance.equilibrium_price
      (UnequalPatienceComputeGE.aggPatience βi xdist) d g Kstock qunit
      hKstock hg hclear⟩
  rw [hshare, hsid]

/-- **NEGATIVE: the grant boundary.** With `0 < e.lam < 1` the
clearing bids settle only `e.lam` times investment, strictly
below investment, even though the priced issue still delivers
next shares. -/
theorem grant_regime_settlement_shortfall_NEGATIVE
    {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl0 : 0 < e.lam) (hl : e.lam < 1)
    {K L w r γpath : ℕ → ℝ} {ell xsh : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γpath ell xsh) (t : ℕ) :
    (∑ j, e.lam * γpath t * IntegratedIssuance.price e.δ (K t)
        * ConstrainedShares.saveStep e.κ (xsh t) j)
      = e.lam * EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
    (∑ j, e.lam * γpath t * IntegratedIssuance.price e.δ (K t)
        * ConstrainedShares.saveStep e.κ (xsh t) j)
      < EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
    xsh (t + 1) = PricedVote.pricedIssue (γpath t) e.lam
      (ConstrainedShares.saveStep e.κ (xsh t))
      (fun j => e.lam * γpath t * IntegratedIssuance.price e.δ (K t)
        * ConstrainedShares.saveStep e.κ (xsh t) j) := by
  have h := IssuanceSettlement.grant_shortfall V hl0 hl E t
  exact ⟨h.2.1, h.2.2, h.1⟩

/-- **Non-vacuity witness.** Aggregate patience `5/8`, derived
share `1/8`, Stage 253 pin inhabited at patience `1/2`. -/
theorem witness_concrete :
    UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 ∧
    PartialDepreciationHouseholdSaving.saveShare (1 / 2)
        (UnequalPatienceComputeGE.aggPatience
          (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (1 / 2) 1 1 = 1 / 8 ∧
    (1 : ℝ) = (1 / 2) * 2 / (1 + 0) := by
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨hagg, ?_, ?_⟩
  · rw [hagg]
    norm_num [PartialDepreciationHouseholdSaving.saveShare]
  · exact EquilibriumIssuance.equilibrium_price (1 / 2) 2 0 1 1
      one_pos (by norm_num) (by norm_num)

end IssuanceFedByDerivedSaving

#print axioms IssuanceFedByDerivedSaving.issuance_fed_by_derived_saving_PARTIAL
#print axioms
  IssuanceFedByDerivedSaving.grant_regime_settlement_shortfall_NEGATIVE
#print axioms IssuanceFedByDerivedSaving.witness_concrete
