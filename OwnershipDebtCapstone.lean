/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtContractPrimitive
import DebtRegimeEquilibrium
import RegimeComparisonFrame
import InvestmentEquivalence
import CollateralConstraint
import LossIncidenceRegimes
import OwnershipDynamicsRegimes
import DefaultFragility
import WelfareComparison
import R0DominanceConditions
import EvidenceLayerLink
import ShockSharing

/-!
# Ownership versus debt capstone (Stage 1302)

Milestone 8 assembly (Stages 1291–1301): the same restricted
economy in two regimes, R0 (interest-bearing debt banned,
ownership and profit-sharing only) and R1 (debt allowed at a
quoted rate), with the differences proved rather than asserted.
Assembly only: no leg is proved here that an earlier stage did
not prove.

**One statement.** In the restricted model, debt versus
ownership differs exactly through three channels, each named
by the stage that isolates it: collateral (Stage 1295: a
zero-land, zero-own-funds operator invests zero in R1 and
positively in R0 under a clearing subscription), default
(Stages 1296 and 1298: losses are shared pro rata in R0 and
borne borrower-first in R1, and default cascades exist in R1
while no default state exists in R0), and verification
(Stage 1301: profit-sharing needs an audit rate at or above
`price / F`, debt verifies only on default). When none of the
three binds — rate equal to return, no default, collateral
slack — investment coincides (Stage 1294). Under the Stage
1300 conditions (binding collateral, low pledgeability) and
the Stage 1301 audit bound, R0 is weakly better on investment
and on first-loss incidence; that is the headline below, with
every supplied item listed in `OwnershipDebtAssumptions`.

**No general ranking.** The headline is conditional, and the
conditions do real work: Stage 1299 exhibits one economy
where R0 Pareto-dominates and one where debt does, so
"interest-free is better" is not a theorem without conditions.
That NEGATIVE is retained in `boundaries_m8`, together with
underaudited R0 being worse (1301), R0 concentration under
unequal patience (1297, Stage 1181 still applies), R0
viability failure without default (1298), the equity
replacement not being an equilibrium map (1293), rate
formation supplied rather than cleared (1292: participation is
derived at a quoted rate, a cleared rate stays OPEN), and
cascades needing a supplied network (1298).

**Witness panel, no single witness economy.** The Stage 1299
exhibits are incompatible by construction, and the 1292,
1295 and 1299 witnesses sit at different parameter instances,
so acceptance is a panel: one evaluated witness leg per stage
1291–1301, cited in landed form. The hypothesis table is in
the stage note.

**Supplied versus derived.** Supplied, and listed as fields:
the quoted rate regime and cap and collateral share (1292
toggle, present in both arms), pledgeability and sought
investment (1295), equity and face and loss size (1296/1300),
audit technology (1301), and the welfare criterion wherever
a ranking is stated (1299 Pareto form). Derived: the
restriction recovering R0 verbatim at zero debt (1293), the
equivalence and its three failure modes (1294), the
collateral gap (1295), incidence exhaustion in both regimes
(1296), the audit bound (1301). There is no free consistency
field: regime comparison rests on the Stage 1293 restriction
theorem, and the Stage 1256 good-set remnant and Stage 1270
compatibility hypothesis are inherited as named remnants,
listed in the note, not discharged here.

**Results.**
* `OwnershipDebtAssumptions`: every supplied item, one field
  per line.
* `ownership_debt_capstone`: under the Stage 1300 conditions
  and the Stage 1301 audit bound, R1 investment is strictly
  below R0 investment, first loss is strictly lower under
  equity than under debt, and audit leakage is non-positive.
* `channels_exact`: the three channels and the equivalence
  when none binds, as quantified legs.
* `acceptance_tests_m8`: evaluated witness leg per stage
  1291–1301.
* `boundaries_m8` (NEGATIVE bundle) and
  `no_complete_debt_claim` (NEGATIVE).

**Built on.** Stages 1291–1301 as cited per leg; through
them, the Stage 1256 endogenous equilibrium and Stage 1270
governed economy, the Stage 1257–1263 ownership results, and
the ESC contract and settlement layers.

**Status: PARTIAL.** Assembly of PARTIAL stages. A cleared
debt rate, general-equilibrium welfare ranking, and metering
truth remain OPEN.

**Not claimed.** No welfare ranking without criterion and
conditions; no cleared rate; no claim that R0 prevents
concentration or viability failure; no single witness
economy; nothing empirical.
-/

namespace OwnershipDebtCapstone

/-- Every supplied item of the headline, listed. Rate regime,
cap and collateral share enter through the Stage 1292 toggle
present in both arms; audit technology through Stage 1301.
No consistency field: comparison rests on the Stage 1293
restriction theorem. -/
structure OwnershipDebtAssumptions where
  terms : DebtRegimeEquilibrium.DebtTerms
  terms_valid : DebtRegimeEquilibrium.DebtTermsValid terms
  own : ℝ
  pledgeability : ℝ
  land : ℝ
  sought : ℝ
  subscribed : ℝ
  equity : ℝ
  face : ℝ
  loss : ℝ
  land_pos : 0 < land
  sought_pos : 0 < sought
  low_pledgeability :
    R0DominanceConditions.LowPledgeability own pledgeability
      land sought
  subscription_covers : sought ≤ own + subscribed
  equity_pos : 0 < equity
  face_pos : 0 < face
  loss_pos : 0 < loss
  loss_lt : loss < equity + face
  audit_price : ℝ
  audit_rate : ℝ
  audit_penalty : ℝ
  audit_penalty_pos : 0 < audit_penalty
  audit_bound_met :
    EvidenceLayerLink.auditBound audit_price audit_penalty
      ≤ audit_rate

/-- Headline: under the Stage 1300 conditions and the Stage
1301 audit bound, R0 is weakly better on investment and on
first-loss incidence, and audit leakage is non-positive. -/
theorem ownership_debt_capstone
    (h : OwnershipDebtAssumptions) :
    CollateralConstraint.investmentR1At h.own h.pledgeability
        h.land h.sought
      < CollateralConstraint.investmentR0At h.own h.subscribed
          h.sought
      ∧ ShockSharing.eqEntrepreneur h.equity h.face h.loss
          < ShockSharing.debtEntrepreneur h.equity h.loss
      ∧ EvidenceLayerLink.leakage h.audit_price h.audit_rate
          h.audit_penalty ≤ 0 := by
  obtain ⟨hinv, hloss⟩ :=
    R0DominanceConditions.r0_dominance_of_conditions h.own
      h.pledgeability h.land h.sought h.subscribed h.equity
      h.face h.loss h.land_pos h.sought_pos
      h.low_pledgeability h.subscription_covers h.equity_pos
      h.face_pos h.loss_pos h.loss_lt
  refine ⟨hinv, hloss, ?_⟩
  exact (EvidenceLayerLink.deterrence_iff_audit_bound
    h.audit_penalty_pos).mpr h.audit_bound_met

/-- The three channels, and equivalence when none binds, as
quantified legs: collateral (1295), default incidence
exhaustion in both regimes (1296), verification bound
(1301), and the Stage 1294 failure of equivalence under
default. -/
theorem channels_exact :
    (∀ (terms : DebtRegimeEquilibrium.DebtTerms)
        {ι : Type*} [Fintype ι]
        (op : CollateralConstraint.OperatorFunds ι) (i : ι),
        op.landValue i = 0 → op.ownFunds i = 0 →
        0 ≤ op.sought i →
        CollateralConstraint.investmentR1 terms op i = 0)
      ∧ (∀ {S κ : Type*} [Fintype S] [Fintype κ]
          (w : κ → ℝ), (∑ k, w k = 1) → (∀ k, 0 ≤ w k) →
          ∀ (F E : ℝ), 0 ≤ E → ∀ (R : S → ℝ) (π : S → ℝ),
          (∀ s, ∑ k, LossIncidenceRegimes.r0Incidence w F E R k s
            = ∑ k, LossIncidenceRegimes.r1Incidence F E R k s)
            ∧ (∑ k, ∑ s, π s
                * LossIncidenceRegimes.r0Incidence w F E R k s
              = ∑ s, π s * LossIncidenceRegimes.lossOf F E R s)
            ∧ (∑ k, ∑ s, π s
                * LossIncidenceRegimes.r1Incidence F E R k s
              = ∑ s, π s * LossIncidenceRegimes.lossOf F E R s))
      ∧ (∀ {price a F : ℝ}, 0 < F →
          (EvidenceLayerLink.leakage price a F ≤ 0
            ↔ EvidenceLayerLink.auditBound price F ≤ a))
      ∧ (∀ (ph funds alloc face receipts : ℝ), 0 < ph →
          DebtContractPrimitive.DebtDefault face receipts →
          DebtContractPrimitive.debtPayoff face receipts
            = face - (face - receipts)
            ∧ 0 < face - receipts
            ∧ FundingPortfolioAndGoodsClosure.invCOf ph
                (funds - (face - receipts)) alloc
              = FundingPortfolioAndGoodsClosure.invCOf ph funds
                  alloc - (face - receipts) / ph
            ∧ FundingPortfolioAndGoodsClosure.invCOf ph
                (funds - (face - receipts)) alloc
              < FundingPortfolioAndGoodsClosure.invCOf ph funds
                  alloc) :=
  ⟨by
      intro terms ι _ op i hland hown hsought
      exact CollateralConstraint.zero_land_investment_r1_zero terms
        op i hland hown hsought,
    by
      intro S κ _ _ w hw1 hw0 F E hE R π
      exact LossIncidenceRegimes.both_exhaust_same_loss w hw1 hw0
        F E hE R π,
    by
      intro price a F hF
      exact EvidenceLayerLink.deterrence_iff_audit_bound hF,
    by
      intro ph funds alloc face receipts hph hdefault
      exact InvestmentEquivalence.equivalence_fails_default ph funds
        alloc face receipts hph hdefault⟩

/-- Acceptance: one evaluated witness leg per stage
1291–1301, cited in landed form. A panel, not one economy:
the Stage 1299 exhibits are incompatible by construction. -/
theorem acceptance_tests_m8 :
    -- Stage 1291
    (DebtContractPrimitive.face DebtContractPrimitive.witnessContract = 3 / 2 ∧ DebtContractPrimitive.premium DebtContractPrimitive.witnessContract = 1 / 2 ∧
      DebtContractPrimitive.DebtDefault (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 1 ∧
      DebtContractPrimitive.debtPayoff (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 1 = 1 ∧
      DebtContractPrimitive.residual (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 1 = 0 ∧
      ¬ DebtContractPrimitive.DebtDefault (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 2 ∧
      DebtContractPrimitive.debtPayoff (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 2 = 3 / 2 ∧
      DebtContractPrimitive.residual (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 2 = 1 / 2 ∧
      DebtContractPrimitive.debtPayoff (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 3 = 3 / 2 ∧
      DebtContractPrimitive.residual (DebtContractPrimitive.face DebtContractPrimitive.witnessContract) 3 = 3 / 2 ∧
      (∀ s : Fin 2, DebtContractPrimitive.debtPayoff (DebtContractPrimitive.face DebtContractPrimitive.witnessContract)
        (![2, 3] s) = DebtContractPrimitive.face DebtContractPrimitive.witnessContract))
      ∧
    -- Stage 1292
    (DebtRegimeEquilibrium.DebtTermsValid DebtRegimeEquilibrium.witnessTerms ∧
    DebtRegimeEquilibrium.DebtPathValid (I := Fin 2) DebtRegimeEquilibrium.witnessTerms 2 DebtRegimeEquilibrium.witnessDebt
      (fun _ t => DebtRegimeEquilibrium.witnessDebt t / 2) DebtRegimeEquilibrium.witnessNetBorrowing ∧
    DebtRegimeEquilibrium.witnessDebt 1 = 1 / 4 ∧ DebtRegimeEquilibrium.witnessDebt 2 = 0 ∧
    DebtRegimeEquilibrium.interestOn DebtRegimeEquilibrium.witnessTerms (DebtRegimeEquilibrium.witnessDebt 1) = 1 / 8 ∧
    DebtRegimeEquilibrium.retainedAfterInterest DebtRegimeEquilibrium.witnessTerms 1 (DebtRegimeEquilibrium.witnessDebt 1) = 7 / 8 ∧
    DebtRegimeEquilibrium.fundsWithDebt DebtRegimeEquilibrium.witnessTerms 0 1 (DebtRegimeEquilibrium.witnessDebt 0)
        (DebtRegimeEquilibrium.witnessNetBorrowing 0)
      = FundingPortfolioAndGoodsClosure.fundsOf 0 1 + 1 / 4 ∧
    ¬ DebtRegimeEquilibrium.Participates (1 / 2) DebtRegimeEquilibrium.witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.Participates (5 / 6) DebtRegimeEquilibrium.witnessTerms.grossRate ∧
    (∃ (par :
        DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds),
      ∃ eq : DebtRegimeEquilibrium.DebtEquilibrium (P := Unit) par menu b 2 DebtRegimeEquilibrium.witnessTerms,
        eq.debt = DebtRegimeEquilibrium.witnessDebt ∧ eq.debt 1 = 1 / 4 ∧
          eq.debt 2 ≤ eq.debt 0))
      ∧
    -- Stage 1293
    ((∃ (P : Type)
      (par :
        DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds),
      RegimeComparisonFrame.SameEconomy par menu b 2
          (RegimeComparisonFrame.bannedTerms DebtRegimeEquilibrium.witnessTerms)
          DebtRegimeEquilibrium.witnessTerms ∧
      ∃ eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu
          b 2 DebtRegimeEquilibrium.witnessTerms,
        eq.debt = DebtRegimeEquilibrium.witnessDebt ∧
        ∃ hcap : (0 : ℝ)
            ≤ DebtRegimeEquilibrium.witnessTerms.cap,
          (∀ t, (RegimeComparisonFrame.equityReplacement par menu b 2
              DebtRegimeEquilibrium.witnessTerms hcap
              eq).debt t = 0) ∧
          (RegimeComparisonFrame.equityReplacement par menu b 2
              DebtRegimeEquilibrium.witnessTerms hcap
              eq).base = eq.base ∧
          eq.invComputeCash 0
            - (RegimeComparisonFrame.equityReplacement par menu b 2
                DebtRegimeEquilibrium.witnessTerms hcap
                eq).invComputeCash 0 = 1 / 4) ∧
    RegimeComparisonFrame.replacementShare ![1 / 2, 1 / 2] ![1, 2] (3 / 2) = 5 / 6 ∧
    (5 / 6 : ℝ) * 1 ≠ min (3 / 2) 1 ∧
    (5 / 6 : ℝ) * 2 ≠ min (3 / 2) 2)
      ∧
    -- Stage 1294
    (FundingPortfolioAndGoodsClosure.allocRequired
        (2 / 7) 4 (7 / 2) 1 = 1 / 2 ∧
    InvestmentEquivalence.armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩ = 1 ∧
    InvestmentEquivalence.armFunds ⟨0, 7 / 8, 0, 1 / 4, 1 / 8⟩ = 1 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (InvestmentEquivalence.armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩) (1 / 2) = 1 / 2 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (InvestmentEquivalence.armFunds ⟨0, 7 / 8, 0, 1 / 4, 1 / 8⟩) (1 / 2)
      = 1 / 2 ∧
    DebtContractPrimitive.debtPayoff (3 / 2) 1 = 1 ∧
    (3 / 2 : ℝ) - 1 = 1 / 2 ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (1 - (3 / 2 - 1)) (1 / 2) = 0 ∧
    InvestmentEquivalence.armFunds ⟨0, 7 / 8, 0, 1 / 8, 1 / 8⟩ = 7 / 8)
      ∧
    -- Stage 1295
    (DebtRegimeEquilibrium.DebtTermsValid CollateralConstraint.witnessTerms ∧
    CollateralConstraint.borrowingBound CollateralConstraint.witnessTerms CollateralConstraint.witnessOp 0 = 0 ∧
    CollateralConstraint.borrowingBound CollateralConstraint.witnessTerms CollateralConstraint.witnessOp 1 = 1 ∧
    CollateralConstraint.investmentR1 CollateralConstraint.witnessTerms CollateralConstraint.witnessOp 0 = 0 ∧
    CollateralConstraint.investmentR1 CollateralConstraint.witnessTerms CollateralConstraint.witnessOp 1 = 1 / 2 ∧
    CollateralConstraint.witnessOp.grossReturn 0 = CollateralConstraint.witnessOp.grossReturn 1 ∧
    EndogenousComputeSubscriptions.subscribed CollateralConstraint.witnessMarket
      = 1 / 2 ∧
    EndogenousComputeSubscriptions.Clears CollateralConstraint.witnessMarket ∧
    CollateralConstraint.investmentR0
        (EndogenousComputeSubscriptions.subscribed CollateralConstraint.witnessMarket)
        CollateralConstraint.witnessOp 0
      = 1 / 2 ∧
    CollateralConstraint.investmentR0
          (EndogenousComputeSubscriptions.subscribed
            CollateralConstraint.witnessMarket)
          CollateralConstraint.witnessOp 0
        - CollateralConstraint.investmentR1 CollateralConstraint.witnessTerms CollateralConstraint.witnessOp 0
      = 1 / 2)
      ∧
    -- Stage 1296
    (LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1 / 2, 2] 0 = 3 / 2 ∧
    LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1 / 2, 2] 1 = 0 ∧
    LossIncidenceRegimes.r0Incidence ![1 / 2, 1 / 2] (3 / 2) (1 / 2) ![1 / 2, 2] 0 0
      = 3 / 4 ∧
    LossIncidenceRegimes.r0Incidence ![1 / 2, 1 / 2] (3 / 2) (1 / 2) ![1 / 2, 2] 1 0
      = 3 / 4 ∧
    LossIncidenceRegimes.r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 0 0 = 1 / 2 ∧
    LossIncidenceRegimes.r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 1 0 = 1 ∧
    LossIncidenceRegimes.r1Incidence (3 / 2) (1 / 2) ![1 / 2, 2] 1 1 = 0 ∧
    (0 : Fin 2) ∈ ShockIncidence.defaults (3 / 2) ![1 / 2, 2] ∧
    (1 : Fin 2) ∉ ShockIncidence.defaults (3 / 2) ![1 / 2, 2] ∧
    (3 / 4 : ℝ) < 1 ∧
    (∑ s, (1 / 2 : ℝ) * LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1 / 2, 2] s)
      = 3 / 4)
      ∧
    -- Stage 1297
    (DebtRegimeEquilibrium.DebtTermsValid OwnershipDynamicsRegimes.witnessTerms ∧
    (1 / 4 : ℝ) ≤ OwnershipDynamicsRegimes.witnessTerms.cap ∧
    (3 / 2 : ℝ) < OwnershipDynamicsRegimes.witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.Participates (5 / 6)
      OwnershipDynamicsRegimes.witnessTerms.grossRate ∧
    DebtRegimeEquilibrium.interestOn OwnershipDynamicsRegimes.witnessTerms (1 / 4)
      = 1 / 4 ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    OwnershipDynamicsRegimes.regimeSuccessor (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4) (1 / 4) 1
        ![1 / 2, 1 / 2] = ![2 / 7, 5 / 7] ∧
    (5 / 8 : ℝ) < 5 / 7 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      = 17 / 32 ∧
    CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ)
      = 29 / 49 ∧
    CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
      < CaptureConcentration.herf (![2 / 7, 5 / 7] : Fin 2 → ℝ))
      ∧
    -- Stage 1298
    (DefaultFragility.shockThreshold DefaultFragility.baseChain = 1 / 2 ∧
    DefaultFragility.defaultsAt (DefaultFragility.shockedAtZero DefaultFragility.baseChain 1) 0 ∧
    ¬ DefaultFragility.defaultsAt (DefaultFragility.shockedAtZero DefaultFragility.baseChain (1 / 2)) 0 ∧
    DefaultFragility.payment DefaultFragility.witnessChain 1 = 1 ∧
    DefaultFragility.payment DefaultFragility.witnessChain 2 = 5 / 4 ∧
    DefaultFragility.payment DefaultFragility.witnessChain 3 = 3 / 2 ∧
    DefaultFragility.defaultsAt DefaultFragility.witnessChain 0 ∧
    DefaultFragility.defaultsAt DefaultFragility.witnessChain 1 ∧
    ¬ DefaultFragility.defaultsAt DefaultFragility.witnessChain 2 ∧
    DefaultFragility.payment DefaultFragility.witnessChain 1 < DefaultFragility.witnessFaces 0 ∧
    DefaultFragility.settlementAmount DefaultFragility.witnessChain 0 = 1 ∧
    DefaultFragility.settlementAmount DefaultFragility.witnessChain 0 < DefaultFragility.witnessChain.faces 0 ∧
    (∀ k, DebtCascade.pO DefaultFragility.witnessReceipts (fun _ => 1 / 2)
        (k + 1)
      ≤ DefaultFragility.witnessReceipts k
        + DebtCascade.pO DefaultFragility.witnessReceipts (fun _ => 1 / 2) k) ∧
    ViabilityForever.ViableForever
        ViabilityForever.witnessBudget (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 (2 + T)))
      ∧
    -- Stage 1299
    (WelfareComparison.exhibitR0Consumption 0 = 5 / 4 ∧
    WelfareComparison.exhibitR0Consumption 1 = 1 ∧
    WelfareComparison.exhibitR1Consumption = ![1, 1] ∧
    WelfareComparison.exhibitDebtConsumption 0 = 9 / 8 ∧
    WelfareComparison.exhibitDebtConsumption 1 = 9 / 8 ∧
    WelfareComparison.exhibitNoSubscriptionConsumption = ![1, 1] ∧
    WelfareComparison.ParetoDominates WelfareComparison.exhibitR0Consumption
      WelfareComparison.exhibitR1Consumption ∧
    WelfareComparison.ParetoDominates WelfareComparison.exhibitDebtConsumption
      WelfareComparison.exhibitNoSubscriptionConsumption)
      ∧
    -- Stage 1300
    (R0DominanceConditions.LowPledgeability 0 (1 / 4) 2 1 ∧
    R0DominanceConditions.pledgeabilityThreshold 0 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR1At 0 (1 / 4) 2 1 = 1 / 2 ∧
    CollateralConstraint.investmentR0At 0 1 1 = 1 ∧
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1 = 1 / 4 ∧
    ShockSharing.debtEntrepreneur (1 / 2) 1 = 1 / 2 ∧
    ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 0
      = ShockSharing.debtEntrepreneur (1 / 2) 0 ∧
    0 < ∑ t, (![1 / 2, 1 / 2] : Fin 2 → ℝ) t
      * LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1, 2] t)
      ∧
    -- Stage 1301
    (EvidenceLayerLink.auditBound 1 4 = 1 / 4 ∧
      EvidenceLayerLink.leakage 1 (1 / 4) 4 = 0 ∧
      EvidenceLayerLink.leakage 1 (1 / 8) 4 = 1 / 2 ∧
      (2 : ℝ) - 8 * EvidenceLayerLink.leakage 1 (1 / 8) 4 = -2 ∧
      (2 : ℝ) - 8 * EvidenceLayerLink.leakage 1 (1 / 8) 4 < 1 ∧
      ∃ m : ℕ, (2 : ℝ) - m * EvidenceLayerLink.leakage 1 (1 / 8) 4 < 1) :=
  ⟨DebtContractPrimitive.debt_contract_witness, DebtRegimeEquilibrium.debt_regime_witness, RegimeComparisonFrame.regime_comparison_witness, InvestmentEquivalence.investment_equivalence_witness, CollateralConstraint.collateral_witness, LossIncidenceRegimes.loss_incidence_witness, OwnershipDynamicsRegimes.ownership_dynamics_witness, DefaultFragility.default_fragility_witness, WelfareComparison.welfare_comparison_witness, R0DominanceConditions.r0_dominance_witness, EvidenceLayerLink.evidence_witness⟩

/-- NEGATIVE bundle: no general ranking (1299), underaudited
R0 worse (1301), R0 viability failure without default and
cascade needing links (1298), replacement not an equilibrium
map (1293), dominance not welfare (1300). Rate formation
supplied rather than cleared (1292) and R0 concentration
under unequal patience (1297) are retained in the header and
note as quantified legs of their stages. -/
theorem boundaries_m8 :
    (WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption
      ∧ WelfareComparison.ParetoDominates
          WelfareComparison.exhibitDebtConsumption
          WelfareComparison.exhibitNoSubscriptionConsumption)
      ∧ (0 < EvidenceLayerLink.leakage 1 (1 / 8) 4
          ∧ ∃ m : ℕ, (2 : ℝ)
              - m * EvidenceLayerLink.leakage 1 (1 / 8) 4 < 1)
      ∧ (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
            ViabilityForever.witnessBudgetShocked (fun _ => 4)
            (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
            (fun _ => 0) (fun _ => True) 4 (2 + T))
      ∧ (∃ Y P : ℕ → ℝ, Y 0 + DebtCascade.pD Y P 0 < P 0
          ∧ ¬ (Y 1 + DebtCascade.pD Y P 1 < P 1)
          ∧ DebtCascade.pD Y P 2 = P 1)
      ∧ (CollateralConstraint.investmentR1At 0 (1 / 4) 2 1
            < CollateralConstraint.investmentR0At 0 1 1
          ∧ ShockSharing.eqEntrepreneur (1 / 2) (3 / 2) 1
              < ShockSharing.debtEntrepreneur (1 / 2) 1
          ∧ (1 : ℝ) - 1 < 1 - 1 / 2) :=
  ⟨⟨WelfareComparison.no_general_ranking.1,
      WelfareComparison.no_general_ranking.2.1⟩,
    EvidenceLayerLink.underaudited_r0_worse
      (by norm_num : (1 / 8 : ℝ) * 4 < 1) 2 1,
    DefaultFragility.no_default_not_no_failure.2.1,
    DefaultFragility.cascade_needs_links,
    R0DominanceConditions.dominance_not_welfare⟩

/-- NEGATIVE: no complete debt-versus-ownership claim. The
conditional headline coexists with both Pareto directions,
so any unconditional ranking statement is false in this
model class. -/
theorem no_complete_debt_claim :
    ¬ (∀ c d : Fin 2 → ℝ,
        ¬ WelfareComparison.ParetoDominates d c) ∧
    WelfareComparison.ParetoDominates
      WelfareComparison.exhibitR0Consumption
      WelfareComparison.exhibitR1Consumption ∧
    WelfareComparison.ParetoDominates
      WelfareComparison.exhibitDebtConsumption
      WelfareComparison.exhibitNoSubscriptionConsumption := by
  refine ⟨?_, WelfareComparison.no_general_ranking.1,
    WelfareComparison.no_general_ranking.2.1⟩
  intro h
  exact h WelfareComparison.exhibitR1Consumption
    WelfareComparison.exhibitR0Consumption
    WelfareComparison.no_general_ranking.1

/-- Witness panel evaluated: the headline hypotheses hold at
the Stage 1300/1301 witness numbers, and the headline legs
evaluate there. -/
theorem capstone_witness :
    ∃ h : OwnershipDebtAssumptions,
      CollateralConstraint.investmentR1At h.own h.pledgeability
          h.land h.sought = 1 / 2
        ∧ CollateralConstraint.investmentR0At h.own h.subscribed
            h.sought = 1
        ∧ EvidenceLayerLink.leakage h.audit_price h.audit_rate
            h.audit_penalty = 0 := by
  refine ⟨⟨CollateralConstraint.witnessTerms,
    CollateralConstraint.collateral_witness.1,
    0, 1 / 4, 2, 1, 1, 1 / 2, 3 / 2, 1,
    by norm_num, by norm_num,
    R0DominanceConditions.r0_dominance_witness.1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, 1, 1 / 4, 4, by norm_num, by
      simp [EvidenceLayerLink.auditBound]⟩, ?_, ?_, ?_⟩
  · exact R0DominanceConditions.r0_dominance_witness.2.2.1
  · exact R0DominanceConditions.r0_dominance_witness.2.2.2.1
  · exact EvidenceLayerLink.evidence_witness.2.1

#print axioms OwnershipDebtCapstone.OwnershipDebtAssumptions
#print axioms OwnershipDebtCapstone.ownership_debt_capstone
#print axioms OwnershipDebtCapstone.channels_exact
#print axioms OwnershipDebtCapstone.acceptance_tests_m8
#print axioms OwnershipDebtCapstone.boundaries_m8
#print axioms OwnershipDebtCapstone.no_complete_debt_claim
#print axioms OwnershipDebtCapstone.capstone_witness

end OwnershipDebtCapstone
