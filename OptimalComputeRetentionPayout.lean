/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SustainablePayout
import EscReplacementAndDistribution
import FirmComputeInvestmentFunding
import HouseholdPortfolioComputeEquilibrium
import ComputeReserveOptimization
import ComputeReplacementPolicy
import ComputeTechnologyMarkovShocks
import RetentionVote
import PayoutVote
import UnequalPatienceComputeGE
import EndogenousComputeSubscriptions

/-!
# Optimal compute retention and payout (Stage 1212)

Through Stage 1207 subscriptions clear and retained cash enters the funding
identity as a derived term (Stage 1173), but the retention/payout margin
itself was supplied: nobody chose how much of compute receipts to retain for
replacement and growth against paying owners, who consume the payout. This
stage optimises that margin. The channel is named throughout, per the wave
discipline: retained cash never leaves the firm. It is not a subscription
(new cash from households, Stage 1207), not a secondary trade (cash between
households), and not a capital call. Retention and subscription substitute
in funds and differ in ownership incidence, and that difference is proved,
not asserted.

The abstract fund is `SustainablePayout`: inflow `I` per date, claims share
`κ`, payout share `ρ = 1 - r` at retention rate `r`, steady fund
`I / (κ + ρ (1 - κ))`. On compute receipts the target `T` is the reserve
stock the enterprise must hold against replacement (Stages 1150, 1199);
the reserve-first rule of Stage B3 bounds feasible payouts by free cash
before any optimum is reached.

**Supplied:** the objective (welfare target `T` against median-owner vote),
the receipts process behind `I`, the reserve target, ideal retention rates
and vote weights. **Derived:** the optimal retention rate and its
uniqueness, the reserve-first feasibility bound, the one-for-one crowding
of investment by payout, the sustainable payout path and its trichotomy,
the signed median-versus-optimal gap, and the joint reserve/retention
pair.

* `optimal_retention_exists`: an optimal retention policy exists — the
  least retention that holds the target fund, paying the most among
  target-meeting policies, uniquely; retention below it misses the target.
  The interior margin condition is Stage 1182 return equalisation: an
  interior funded split is optimal exactly when the goods gross return
  equals the compute gross return, so at an interior optimum the marginal
  consumption value of payout equals the marginal value of funded
  replacement.
* `reserve_first_constrains`: feasible distributions are bounded by free
  cash after the reserve earmarking, split by shares, and leave every
  later bill affordable (Stage B3 `distributions_only_free`); the top-up
  rule earmarks no more than free cash or the uncovered obligation; under
  the reserve-first policy the reserve is earmarked exactly the required
  replacement spend and no finance arrives; paying the whole operating
  surplus out while replacement capex recurs unfunds the path in finite
  time. The constraint binds before the optimum in shortfall states.
* `payout_crowds_investment`: raising distributions by `Δ` lowers retained
  cash and funded compute investment by exactly `Δ` (Stages 1173, 1182).
  Retention and subscription substitute one-for-one in subscribed funds
  (Stage 1207), but a non-subscribing owner ends with zero post-subscription
  share while post shares still sum to one: subscription dilutes
  non-subscribers, retention preserves shares.
* `sustainable_payout_path`: the steady fund is the unique fixed point of
  the fund recursion, the path converges to it from any opening balance
  with the exact geometric gap, and payout shares trichotomise against
  the sustainable share: below it the fund exceeds target, at it the
  target is met with maximal payout, above it the fund misses target.
* `median_vs_optimal`: the weighted-median retention rate lies in `[0, 1]`
  and is beaten by no alternative under single-peaked preferences; if
  every ideal rate is at or below a bound the median is too, and if every
  ideal rate is at or above a bound with positive total weight the median
  is too — the gap to any welfare bound is signed by the ideal rates.
  Under unanimity every owner with a positive share ranks the optimal
  payout strictly first; growth-maximal retention is not what owners
  choose (`PayoutVote.growth_not_chosen`); and vote weights follow shares,
  so patience concentration (Stage 1181) moves weight toward the most
  patient owner over time. Rule governance across dates is Wave 9.
* `retention_reserve_joint`: a jointly optimal pair exists — the reserve
  stock minimises holding plus expected-shortfall cost at the Stage 1199
  quantile bracket, retention funds the top-up flow bounded by the
  uncovered obligation, and the flow retention rate is feasible exactly
  when the obsolescence bound is below yield: the stock-reserve condition
  in flow form.
* `full_payout_unfunds_replacement` (NEGATIVE): retention rate zero —
  distributing the whole operating surplus while replacement recurs —
  drives cash down by at least the capex floor per date, breaks solvency
  in finite time, and with no investment bought the capacity shortfall
  exhausts the stock below any level. Distribution policy can liquidate
  the enterprise slowly while every date's payout looks like income.
* `retention_not_rescue` (NEGATIVE): no retention rate at most one funds
  persistent negative net cash flow. If required replacement spend exceeds
  even full-retention receipts by a floor every date, every finite reserve
  is exhausted in finite time. Retention reallocates receipts across
  dates; it does not create them.

**Built on.** `SustainablePayout` (`fund`, `pay`, `best`, `best_payout`,
`feasible_iff`, `fund_unique`, `path_gap`, `path_tendsto`, `fund_anti`,
`unanimous`), Stage B3 `EscReplacementAndDistribution` (`ReserveFirst`,
`topUp_bounds`, `distributions_only_free`,
`payout_before_reserve_unfunds`), Stage 1173
`FirmComputeInvestmentFunding` (`distribution_crowds_out`, `retainedOf`,
`Funding`), Stage 1182 `HouseholdPortfolioComputeEquilibrium`
(`payout_shrinks_compute_allocation`, `portfolio_optimal`,
`computeReturn`), Stage 1199 `ComputeReserveOptimization`
(`optimal_reserve_exists`, `quantile_rule`, `obsolescence_reserve_leg`),
Stage 1150 `ComputeReplacementPolicy` (`required`, `shortfall`,
`persistent_shortfall_exhausts_capacity`,
`reserve_cannot_fund_persistent_shortfall`), `RetentionVote` (`rmed`,
`rmed_mem`, `rmed_low`, `rmed_undefeated`), `PayoutVote`
(`growth_not_chosen`), Stage 1181 `UnequalPatienceComputeGE`
(`patient_concentration`, `sharePath`), Stage 1207
`EndogenousComputeSubscriptions` (`subscribed`, `post_subscription_shares`).

**Status: PARTIAL.** The retention/payout margin is optimised given
receipts, a supplied target and a supplied objective; receipts
endogeneity through investment funding clearing is Stage 1209, the issue
price at which subscription substitutes for retention is Stage 1208, and
governance of the retention rule across dates is Wave 9. No debt
instrument and no interest payment appears: retention is owners leaving
their own cash in the enterprise.

**Not claimed.** Any number about a real enterprise, or that the
welfare-optimal retention rate is the one owners will vote for — the gap
between the two is a result above, not an assumption.
-/

namespace OptimalComputeRetentionPayout

open Finset

/-- The retention rate implied by a payout out of receipts: the share of
receipts that never leaves the firm. -/
noncomputable def retentionRate (receipts payout : ℝ) : ℝ := 1 - payout / receipts

/-- A retention policy: a retention rate in `[0, 1]`. Feasibility against
the reserve-first rule and the replacement requirement is stated in
`reserve_first_constrains`; the rate itself is the choice variable. -/
structure RetentionPolicy where
  r : ℝ
  hr0 : 0 ≤ r
  hr1 : r ≤ 1

/-- The payout share of a retention policy. -/
def payoutShare (pol : RetentionPolicy) : ℝ := 1 - pol.r

/-- **An optimal retention policy exists.** At claims share `κ`, inflow
`I` and target fund `T` with `T * κ ≤ I`, the least retention that holds
the target pays the most among target-meeting policies, is the unique
policy attaining that payout, and any retention below it misses the
target. The interior margin condition is Stage 1182 return equalisation. -/
theorem optimal_retention_exists {κ I T : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hI : 0 < I) (hT : 0 < T) (hTI : T * κ ≤ I) :
    ∃ pol : RetentionPolicy,
      payoutShare pol = SustainablePayout.best κ I T ∧
      T ≤ SustainablePayout.fund κ I (payoutShare pol) ∧
      (∀ pol' : RetentionPolicy,
        T ≤ SustainablePayout.fund κ I (payoutShare pol') →
        pol.r ≤ pol'.r ∧
        SustainablePayout.pay κ I (payoutShare pol')
          ≤ SustainablePayout.pay κ I (payoutShare pol)) ∧
      (∀ pol' : RetentionPolicy,
        T ≤ SustainablePayout.fund κ I (payoutShare pol') →
        SustainablePayout.pay κ I (payoutShare pol')
          = SustainablePayout.pay κ I (payoutShare pol) →
        pol'.r = pol.r) ∧
      (∀ r : ℝ, 0 ≤ r → r < pol.r → r ≤ 1 →
        SustainablePayout.fund κ I (1 - r) < T) ∧
      (∀ (A α γ δ K L C δc p q F : ℝ), 0 < F →
        ((∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
            HouseholdPortfolioComputeEquilibrium.portfolioValue
                (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
                (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
                F y
              ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
                (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
                (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
                F x)
          ↔ PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
              = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)) := by
  obtain ⟨hbest0, hbest1⟩ :=
    SustainablePayout.best_mem (κ := κ) (I := I) (T := T) hκ1 hT hTI
  obtain ⟨htarget, hpay, huniq, hmiss⟩ :=
    SustainablePayout.best_payout (κ := κ) (I := I) (T := T)
      hκ0 hκ1 hI hT hTI
  let pol : RetentionPolicy :=
    ⟨1 - SustainablePayout.best κ I T, by linarith, by linarith⟩
  have hpolr : pol.r = 1 - SustainablePayout.best κ I T := rfl
  have hpolshare : payoutShare pol = SustainablePayout.best κ I T := by
    unfold payoutShare
    rw [hpolr]
    ring
  have hport : ∀ (A α γ δ K L C δc p q F : ℝ), 0 < F →
      ((∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              F y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              F x)
        ↔ PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
            = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) :=
    fun A α γ δ K L C δc p q F hF =>
      HouseholdPortfolioComputeEquilibrium.portfolio_optimal
        A α γ δ K L C δc p q F hF
  refine ⟨pol, hpolshare, ?_, ?_, ?_, ?_, hport⟩
  · rw [hpolshare]
    exact htarget
  · intro pol' hfeas
    have hshare0 : 0 ≤ payoutShare pol' := by
      unfold payoutShare; linarith [pol'.hr1]
    have hshare1 : payoutShare pol' ≤ 1 := by
      unfold payoutShare; linarith [pol'.hr0]
    have hle : payoutShare pol' ≤ SustainablePayout.best κ I T :=
      (SustainablePayout.feasible_iff (κ := κ) (I := I)
        (ρ := payoutShare pol') (T := T) hκ0 hκ1 hT hshare0 hshare1).mp hfeas
    constructor
    · rw [hpolr]
      unfold payoutShare at hle
      linarith
    · rw [hpolshare]
      exact hpay (payoutShare pol') hshare0 hshare1 hfeas
  · intro pol' hfeas hpayeq
    have hshare0 : 0 ≤ payoutShare pol' := by
      unfold payoutShare; linarith [pol'.hr1]
    have hshare1 : payoutShare pol' ≤ 1 := by
      unfold payoutShare; linarith [pol'.hr0]
    have hshare : payoutShare pol' = SustainablePayout.best κ I T := by
      apply huniq (payoutShare pol') hshare0 hshare1 hfeas
      rw [hpolshare] at hpayeq
      exact hpayeq
    rw [hpolr]
    unfold payoutShare at hshare
    linarith
  · intro r hr0 hr hr1
    apply hmiss (1 - r) _ (by linarith)
    rw [hpolr] at hr
    linarith

/-- **The reserve-first constraint binds before the optimum.** Feasible
distributions are bounded by free cash after the reserve earmarking and
split by shares (Stage B3); the top-up earmarks no more than free cash or
the uncovered obligation; under reserve-first the reserve is earmarked
exactly required replacement spend with no finance in; paying the whole
operating surplus out while capex recurs unfunds the path. -/
theorem reserve_first_constrains {P H : Type*} [Fintype H]
    {b : RecognisedReceipts.DatedBook P}
    {lines : ComputeFirmBudgetPath.Budget}
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (t : ℕ)
    (xs : List ℝ) (hd0 : 0 ≤ lines.distributions t)
    (hd : lines.distributions t
      ≤ (EscFinancedProject.escBudget b lines).freeCash t
        - FormationLedgerCore.bufferNeeded xs) :
    lines.distributions t
        ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
      FormationLedgerCore.CashSafe
        ((EscFinancedProject.escBudget b lines).freeCash t
          - lines.distributions t) xs ∧
      (∑ i, α i * lines.distributions t) = lines.distributions t ∧
      (∀ i, 0 ≤ α i * lines.distributions t) ∧
      (∀ freeCash obligation reserve : ℝ,
        0 ≤ EscReplacementAndDistribution.topUp freeCash obligation reserve ∧
        EscReplacementAndDistribution.topUp freeCash obligation reserve
          ≤ max freeCash 0 ∧
        EscReplacementAndDistribution.topUp freeCash obligation reserve
          ≤ max (obligation - reserve) 0) ∧
      (∀ (q : ℝ) (Kc δw δr δo : ℕ → ℝ),
        EscReplacementAndDistribution.ReserveFirst lines q Kc δw δr δo →
        lines.reserveIn t
          = EscReplacementAndDistribution.replacementSpend q Kc δw δr δo t ∧
        lines.capex t
          = EscReplacementAndDistribution.replacementSpend q Kc δw δr δo t ∧
        lines.financeIn t = 0) ∧
      (∀ {c Q : ℝ}, 0 < c → 0 ≤ Q → ∀ k n : ℕ,
        (∀ s, lines.distributions s
          = EscReplacementAndDistribution.operatingSurplus b lines s) →
        (∀ s, c ≤ lines.capex s) →
        (∀ s, lines.financeIn s = 0) →
        (∀ s, lines.resaleProceeds s = 0) →
        (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
            ≤ lines.cash0 - T * c) ∧
        (∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T) ∧
        FormationLedgerCore.bufferNeeded
            (ComputeLifecycleFinance.life k 0 Q n) = n * Q) := by
  obtain ⟨hfree, hsafe, hsplit, hnonneg⟩ :=
    EscReplacementAndDistribution.distributions_only_free
      (P := P) (b := b) (lines := lines) (H := H)
      α hα hsum t xs hd0 hd
  refine ⟨hfree, hsafe, hsplit, hnonneg, fun freeCash obligation reserve =>
    ⟨(EscReplacementAndDistribution.topUp_bounds
        freeCash obligation reserve).1,
      (EscReplacementAndDistribution.topUp_bounds
        freeCash obligation reserve).2.1,
      (EscReplacementAndDistribution.topUp_bounds
        freeCash obligation reserve).2.2.1⟩,
    fun q Kc δw δr δo hrf =>
      ⟨(hrf t).1, (hrf t).2.2.1, (hrf t).2.2.2⟩,
    fun {c Q} hc hQ k n hdist hcapex hfin hresale =>
      EscReplacementAndDistribution.payout_before_reserve_unfunds
        (P := P) (b := b) (lines := lines) (c := c) (Q := Q)
        hc hQ k n hdist hcapex hfin hresale⟩

/-- **Payout crowds out investment one for one; retention and subscription
substitute in funds, differ in incidence.** Raising distributions by `Δ`
lowers retained cash and funded compute investment by exactly `Δ`
(Stages 1173, 1182). The same money arriving as subscription instead of
retention raises subscribed funds one-for-one (Stage 1207) but leaves a
non-subscribing owner with zero post share, post shares summing to one. -/
theorem payout_crowds_investment
    {b b' : ComputeFirmBudgetPath.Budget}
    {savings invGoods c c' Δ : ℝ} (t : ℕ)
    (hrec : b'.receipts t = b.receipts t)
    (hresale : b'.resaleProceeds t = b.resaleProceeds t)
    (hin : b'.inputCost t = b.inputCost t)
    (hwages : b'.wages t = b.wages t)
    (hmaint : b'.maintenance t = b.maintenance t)
    (hdist : b'.distributions t = b.distributions t + Δ)
    (hfund : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b t) invGoods c)
    (hfund' : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b' t) invGoods c') :
    FirmComputeInvestmentFunding.retainedOf b' t
        = FirmComputeInvestmentFunding.retainedOf b t - Δ ∧
      c' = c - Δ ∧
      (∀ {ι : Type*} [Fintype ι]
        (m : EndogenousComputeSubscriptions.SubscriptionMarket ι) (Δr : ℝ),
        (∑ i, m.alloc i * m.saving i) + (m.retained + Δr)
          = EndogenousComputeSubscriptions.subscribed m + Δr ∧
        (0 < ∑ i, m.alloc i * m.saving i →
          (∑ i, HeterogeneousIssuance.post m.alloc m.saving i) = 1 ∧
          ∀ i, m.alloc i * m.saving i = 0 →
            HeterogeneousIssuance.post m.alloc m.saving i = 0)) := by
  obtain ⟨hret, hc⟩ := FirmComputeInvestmentFunding.distribution_crowds_out
    (b := b) (b' := b') (savings := savings) (invGoods := invGoods)
    (c := c) (c' := c') (Δ := Δ) t hrec hresale hin hwages hmaint hdist
    hfund hfund'
  obtain ⟨hc2, -⟩ :=
    HouseholdPortfolioComputeEquilibrium.payout_shrinks_compute_allocation
      (b := b) (b' := b') (savings := savings) (invGoods := invGoods)
      (c := c) (c' := c') (Δ := Δ) t hrec hresale hin hwages hmaint hdist
      hfund hfund'
  refine ⟨hret, hc2, fun {ι} [Fintype ι] m Δr =>
    ⟨?_, fun hB => ⟨?_, fun i hi => ?_⟩⟩⟩
  · unfold EndogenousComputeSubscriptions.subscribed
    ring
  · exact (EndogenousComputeSubscriptions.post_subscription_shares
      (ι := ι) m hB).1
  · unfold HeterogeneousIssuance.post
    rw [hi, zero_div]

/-- **The sustainable payout path.** The steady fund is the unique fixed
point of the fund recursion; the path converges to it from any opening
balance with the exact geometric gap; payout shares trichotomise against
the sustainable share for target `T`. -/
theorem sustainable_payout_path {κ I ρ T : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hI : 0 < I) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hT : 0 < T)
    (hTI : T * κ ≤ I) :
    (∀ B : ℝ, (1 - ρ) * (1 - κ) * B + I = B →
      B = SustainablePayout.fund κ I ρ) ∧
    (∀ B₀ : ℝ, Filter.Tendsto (SustainablePayout.path κ I ρ B₀)
      Filter.atTop (nhds (SustainablePayout.fund κ I ρ))) ∧
    (∀ (B₀ : ℝ) (n : ℕ),
      SustainablePayout.path κ I ρ B₀ n - SustainablePayout.fund κ I ρ
        = ((1 - ρ) * (1 - κ)) ^ n
          * (B₀ - SustainablePayout.fund κ I ρ)) ∧
    (ρ < SustainablePayout.best κ I T →
      T < SustainablePayout.fund κ I ρ) ∧
    (ρ = SustainablePayout.best κ I T →
      T ≤ SustainablePayout.fund κ I ρ ∧
      ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ 1 → T ≤ SustainablePayout.fund κ I ρ' →
        SustainablePayout.pay κ I ρ' ≤ SustainablePayout.pay κ I ρ) ∧
    (SustainablePayout.best κ I T < ρ →
      SustainablePayout.fund κ I ρ < T) := by
  obtain ⟨htarget, hpay, -, hmiss⟩ :=
    SustainablePayout.best_payout (κ := κ) (I := I) (T := T)
      hκ0 hκ1 hI hT hTI
  refine ⟨fun B hB => SustainablePayout.fund_unique (κ := κ) (I := I)
      (ρ := ρ) hκ0 hκ1 hρ0 hB,
    fun B₀ => SustainablePayout.path_tendsto (κ := κ) (I := I) (ρ := ρ)
      hκ0 hκ1 hρ0 hρ1 B₀,
    fun B₀ n => SustainablePayout.path_gap (κ := κ) (I := I) (ρ := ρ)
      hκ0 hκ1 hρ0 B₀ n,
    fun hlt => ?_, fun heq => ⟨?_, ?_⟩, fun hgt => hmiss ρ hgt hρ1⟩
  · have hanti := SustainablePayout.fund_anti (κ := κ) (I := I)
      hκ0 hκ1 hI hρ0 hlt
    linarith
  · rw [heq]; exact htarget
  · intro ρ' h0 h1 hfeas
    rw [heq]
    exact hpay ρ' h0 h1 hfeas

/-- **Median-owner retention against the welfare optimum.** The weighted
median ideal rate is in `[0, 1]`, undefeated under single-peaked
preferences, and signed against any bound all ideal rates respect. Under
unanimity every positive-share owner ranks the optimal payout strictly
first; growth-maximal retention is not chosen; vote weight concentrates
on the most patient owner as shares do (Stage 1181). -/
theorem median_vs_optimal {ι : Type*} [Fintype ι] {w t : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1)
    {U : ι → ℝ → ℝ}
    (hsp : ∀ k a b, (t k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t k) →
      U k b ≤ U k a) :
    RetentionVote.rmed w t ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ x : ℝ, ∑ k, w k
      ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => U k x ≤ U k (RetentionVote.rmed w t)), w k) ∧
    (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → (∀ k, t k ≤ a) →
      RetentionVote.rmed w t ≤ a) ∧
    (∀ a : ℝ, 0 < ∑ k, w k → (∀ k, a ≤ t k) →
      a ≤ RetentionVote.rmed w t) ∧
    (∀ {Hh : Type*} (ω : Hh → ℝ) {κ I T : ℝ}, 0 < κ → κ < 1 → 0 < I →
      0 < T → T * κ ≤ I → ∀ (h : Hh), 0 < ω h → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      T ≤ SustainablePayout.fund κ I ρ →
      ρ ≠ SustainablePayout.best κ I T →
      ω h * SustainablePayout.pay κ I ρ
        < ω h * SustainablePayout.pay κ I
            (SustainablePayout.best κ I T)) ∧
    ((∀ σ ∈ Set.Icc (0 : ℝ) 1,
        PayoutVote.φ σ ≤ PayoutVote.φ (1 / 2)) ∧
      2 * (1 - 1 / 2) + PayoutVote.φ (1 / 2)
        < 2 * (1 - 0) + PayoutVote.φ 0) ∧
    (∀ {γ : ℝ} {β x0 : ι → ℝ} {i : ι}, 0 ≤ γ → (∀ j, 0 < β j) →
      VotedOwnership.Simplex x0 → 0 < x0 i →
      (∀ j, j ≠ i → β j < β i) →
      Monotone (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s i) ∧
      Filter.Tendsto
        (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s i)
        Filter.atTop (nhds 1) ∧
      ∀ j, j ≠ i → Filter.Tendsto
        (fun s => UnequalPatienceComputeGE.sharePath γ 1 β x0 s j)
        Filter.atTop (nhds 0)) := by
  refine ⟨RetentionVote.rmed_mem (w := w) (t := t) hw ht,
    fun x => RetentionVote.rmed_undefeated (w := w) (t := t) hw ht hsp x,
    fun a ha hle => ?_, fun a hpos hge => ?_,
    fun {Hh} ω {κ I T} hκ0 hκ1 hI hT hTI h hω ρ h0 h1 hf hne =>
      SustainablePayout.unanimous (κ := κ) (I := I) (T := T)
        ω hκ0 hκ1 hI hT hTI h hω ρ h0 h1 hf hne,
    PayoutVote.growth_not_chosen,
    fun {γ β x0 i} hγ hβ hx0 hi0 hmax => ?_⟩
  · unfold RetentionVote.rmed
    apply csInf_le (RetentionVote.bdd (w := w) (t := t))
    refine ⟨ha, ?_⟩
    unfold ControlVotesForeseen.Low
    rw [Finset.filter_true_of_mem (fun k _ => hle k)]
    have hnn : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ => hw k
    linarith
  · by_contra hcon
    push Not at hcon
    have hlow := RetentionVote.rmed_low (w := w) (t := t) hw ht
    unfold ControlVotesForeseen.Low at hlow
    have hempty : ∑ k ∈ Finset.univ.filter
        (fun k => t k ≤ RetentionVote.rmed w t), w k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : t k ≤ RetentionVote.rmed w t :=
        (Finset.mem_filter.mp hk).2
      have : a ≤ RetentionVote.rmed w t := le_trans (hge k) hk'
      linarith
    rw [hempty] at hlow
    linarith
  · have : Nonempty ι := ⟨i⟩
    obtain ⟨hmono, hvanish, hone⟩ :=
      UnequalPatienceComputeGE.patient_concentration (I := ι) (γ := γ)
        (β := β) (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax
    exact ⟨hmono, hone, hvanish⟩

/-- **Jointly optimal reserve and retention.** A reserve stock exists
minimising holding plus expected-shortfall cost, characterised by the
Stage 1199 quantile bracket; retention funds the top-up flow, bounded by
the uncovered obligation; the flow retention rate is feasible exactly
when the obsolescence bound is below yield, and the obsolescence
component of required replacement sits inside the requirement. -/
theorem retention_reserve_joint {S : Type*} [Fintype S] [Nonempty S]
    {μ L : S → ℝ} (hμ : MarkovStationary.Law μ) {κ B : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hL0 : ∀ s, 0 ≤ L s)
    (hLB : ∀ s, L s ≤ B) (hB : 0 ≤ B) :
    ∃ Rstar : ℝ, 0 ≤ Rstar ∧ Rstar ≤ B ∧
      (∀ R : ℝ, ComputeReserveOptimization.reserveCost μ L κ Rstar
        ≤ ComputeReserveOptimization.reserveCost μ L κ R) ∧
      (0 < Rstar → LossReserve.tailp μ L Rstar ≤ κ) ∧
      (∀ R1 : ℝ, R1 < Rstar → κ ≤ LossReserve.tailp μ L R1) ∧
      (∀ freeCash obligation : ℝ,
        EscReplacementAndDistribution.topUp freeCash obligation Rstar
          ≤ max (obligation - Rstar) 0 ∧
        EscReplacementAndDistribution.topUp freeCash obligation Rstar
          ≤ max freeCash 0) ∧
      (∀ (tech : ComputeTechnologyMarkovShocks.TechShock S)
        (_μ' : S → ℝ) {Kc : ℝ}, 0 ≤ Kc → ∀ s : S,
        tech.δo s * Kc
          ≤ ComputeTechnologyMarkovShocks.requiredS tech Kc s ∧
        ∀ {y δb : ℝ}, 0 < y → (δb / y ≤ 1 ↔ δb ≤ y)) := by
  obtain ⟨Rstar, hR0, hRB, hmin⟩ :=
    ComputeReserveOptimization.optimal_reserve_exists (S := S) (μ := μ)
      (L := L) (κ := κ) (B := B) hμ hκ0 hκ1 hL0 hLB hB
  obtain ⟨hq1, hq2, -, -, -, -⟩ :=
    ComputeReserveOptimization.quantile_rule (S := S) (μ := μ) (L := L)
      (κ := κ) (B := B) (Rstar := Rstar) hμ hL0 hLB hmin
  refine ⟨Rstar, hR0, hRB, hmin, hq1, hq2,
    fun freeCash obligation =>
      ⟨(EscReplacementAndDistribution.topUp_bounds
          freeCash obligation Rstar).2.2.1,
        (EscReplacementAndDistribution.topUp_bounds
          freeCash obligation Rstar).2.1⟩,
    fun tech μ' {Kc} hKc s => ?_⟩
  obtain ⟨hobs, -, -, hflow, -⟩ :=
    ComputeReserveOptimization.obsolescence_reserve_leg (S := S)
      tech μ' hKc s
  exact ⟨hobs, hflow⟩

/-- **NEGATIVE: full payout unfunds replacement.** Retention rate zero —
distributing the whole operating surplus while replacement capex of at
least `c > 0` recurs — drives cash down by at least `c` per date, breaks
solvency in finite time, and with nothing bought the capacity shortfall
exhausts the stock below any level. Every date's payout looks like
income; the enterprise is being liquidated. -/
theorem full_payout_unfunds_replacement {P : Type*}
    {b : RecognisedReceipts.DatedBook P}
    {lines : ComputeFirmBudgetPath.Budget} {c Q : ℝ}
    (hc : 0 < c) (hQ : 0 ≤ Q) (k n : ℕ)
    (hdist : ∀ t, lines.distributions t
      = EscReplacementAndDistribution.operatingSurplus b lines t)
    (hcapex : ∀ t, c ≤ lines.capex t)
    (hfin : ∀ t, lines.financeIn t = 0)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    {Kc I δw δr δo : ℕ → ℝ}
    (hKc : ∀ t, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    {s : ℝ} (hs : 0 < s)
    (hreq : ∀ t, s ≤ ComputeReplacementPolicy.required Kc δw δr δo t)
    (hI0 : ∀ t, I t = 0) (L : ℝ) :
    (∀ R : ℝ, R ≠ 0 → retentionRate R R = 0) ∧
    (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
        ≤ lines.cash0 - T * c) ∧
    (∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T) ∧
    FormationLedgerCore.bufferNeeded
        (ComputeLifecycleFinance.life k 0 Q n) = n * Q ∧
    ∃ T : ℕ, Kc T ≤ L := by
  obtain ⟨hbound, hfail, hbuffer⟩ :=
    EscReplacementAndDistribution.payout_before_reserve_unfunds
      (P := P) (b := b) (lines := lines) (c := c) (Q := Q)
      hc hQ k n hdist hcapex hfin hresale
  have hshort : ∀ t, s
      ≤ ComputeReplacementPolicy.shortfall Kc I δw δr δo t := by
    intro t
    unfold ComputeReplacementPolicy.shortfall
    rw [hI0 t]
    linarith [hreq t]
  exact ⟨fun R hR => by unfold retentionRate; rw [div_self hR]; norm_num,
    hbound, hfail, hbuffer,
    ComputeReplacementPolicy.persistent_shortfall_exhausts_capacity
      (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
      hKc hs hshort L⟩

/-- **NEGATIVE: retention does not rescue persistent negative net cash
flow.** Any retention rate at most one retains at most receipts; if
required replacement spend exceeds even full-retention receipts by a
floor `s > 0` every date, every finite reserve is exhausted in finite
time. Retention reallocates receipts across dates; it does not create
them. -/
theorem retention_not_rescue {F g I δw δr δo receipts : ℕ → ℝ}
    {q B s : ℝ}
    (hF : ∀ t, F (t + 1) = F t + g t - q * I t)
    (hpreserve : ∀ t, I t = (δw t + δr t + δo t) * B)
    (hs : 0 < s)
    (hg : ∀ t, g t ≤ receipts t)
    (hgap : ∀ t, s ≤ q * (δw t + δr t + δo t) * B - receipts t) :
    (∀ r : ℝ, r ≤ 1 → ∀ t, 0 ≤ receipts t → r * receipts t ≤ receipts t) ∧
    ∃ T : ℕ, F T < 0 := by
  refine ⟨fun r hr t hrec => ?_,
    ComputeReplacementPolicy.reserve_cannot_fund_persistent_shortfall
      (F := F) (g := g) (I := I) (δw := δw) (δr := δr) (δo := δo)
      (q := q) (B := B) (s := s) hF hpreserve hs
      (fun t => by linarith [hgap t, hg t])⟩
  have h : 0 ≤ (1 - r) * receipts t :=
    mul_nonneg (by linarith) hrec
  linarith

end OptimalComputeRetentionPayout

#print axioms OptimalComputeRetentionPayout.retentionRate
#print axioms OptimalComputeRetentionPayout.RetentionPolicy
#print axioms OptimalComputeRetentionPayout.payoutShare
#print axioms OptimalComputeRetentionPayout.optimal_retention_exists
#print axioms OptimalComputeRetentionPayout.reserve_first_constrains
#print axioms OptimalComputeRetentionPayout.payout_crowds_investment
#print axioms OptimalComputeRetentionPayout.sustainable_payout_path
#print axioms OptimalComputeRetentionPayout.median_vs_optimal
#print axioms OptimalComputeRetentionPayout.retention_reserve_joint
#print axioms OptimalComputeRetentionPayout.full_payout_unfunds_replacement
#print axioms OptimalComputeRetentionPayout.retention_not_rescue
