/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AccessFinance
import CRRAComputeHouseholds
import ComputeProjectFinanceability
import EscFinancedProject
import FirmComputeInvestmentFunding
import HeterogeneousIssuance
import HouseholdPortfolioComputeEquilibrium

/-!
# Endogenous compute subscriptions (Stage 1207)

Stage 1173 defined subscriptions as an identity, allocated household saving
plus retained reserve, and deferred the market: who subscribes, at what
terms, and what happens when the amount subscribed is not the amount
sought. This stage closes that deferral for one project at one date.
Households subscribe out of saving whose expenditure leg is derived in
Stage 1178 (CRRA curvature `σ`; the log case recovers the constant share
`θ`) and whose allocation between goods capital and compute claims is
derived in Stage 1182 at equalised returns, with corners characterised
when one return dominates. The firm's retained reserve is the second,
firm-side leg of Stage 1173. Subscribed quantity is therefore derived,
not supplied; the subscription market clears when it equals the issue
size sought.

This is the primary channel only: new subscription cash reaches the firm.
Retained cash never leaves it (the retention margin is Stage 1212),
secondary trades move cash between households and fund nothing at the
firm (Stage 1213), and capital calls reach the firm under a prior
commitment (Stage 1211). Clearing here is quantity clearing at stated
terms; the issue price is Stage 1208, and neither a clearing quantity nor
a clearing price creates saving or capacity.

**Supplied:** the issue size sought, the rationing rule under
oversubscription, the unit size (fractional or whole), prices behind the
Stage 1182 returns, and parameters. Here `γ` is the compute exponent of
Stage 1167 inside Stage 1177's `grossReturn`, and `σ` is Stage 1178's
CRRA curvature; neither is an issuance parameter. **Derived:** subscribed
quantity, clearing terms and their uniqueness, post-subscription shares
and entry into ownership, the financeability equivalence with its signed
gap, rationing incidence, and the access boundary.

* `subscriptions_endogenous`: subscribed funds are Stage 1173's derived
  `S`, allocated saving plus retained reserve, and solvency is exactly
  construction, outside option and buffer fitting inside them
  (`subscriptions_defined_from_supplied_parts`). An interior funded split forces return
  equalisation and exhausts saving plus retained with shares summing to
  one (Stage 1182 `allocation_derived`); at equalised returns an interior
  optimum exists (Stage 1182 `portfolio_optimal`), and when the compute
  return strictly dominates the optimum is the zero-goods corner
  (Stage 1182 `corner_characterisation`). The Stage 1178 saving leg is
  restated as a regression: CRRA demand exhausts the budget at the
  derived share (`crra_demand`), and at `σ = 1` the share is `θ`
  (`log_recovers`).
* `subscription_clearing_exists`: a common allocation rate in `[0, 1]`
  clearing the issue exists exactly when the amount sought lies between
  retained cash and retained cash plus aggregate saving, and the
  clearing rate is unique when aggregate saving is positive. The
  abstract saving-share form is Stage `HeterogeneousIssuance`
  `clearing_exists`/`clearing_unique`: at aggregate rate `b < 1` the
  clearing issue against existing value `D` is `b * D / (1 - b)`, and
  no other issue clears.
* `post_subscription_shares`: post-subscription ownership shares are the
  `HeterogeneousIssuance.post` simplex (`post_sum`); each share times
  aggregate household subscriptions returns that household's subscribed
  amount, and a household holds a positive post share exactly when it
  subscribes a positive amount. Entry into ownership through
  subscription is quantified: a previous non-owner enters with positive
  share if and only if their subscription is positive (compare Stage A2
  `no_wage_only_type`, where wage income alone never enters ownership).
* `financeable_iff_subscribed`: the project is financeable (Stage 1140
  `financeable_iff`) exactly when subscribed funds cover construction,
  the outside option and the buffer; the undersubscription gap is the
  financeability shortfall, signed, decomposed into the gap against the
  amount sought plus the undersubscription itself. At clearing the
  criterion reads against the amount sought. The recognised-activity
  form is Stage B2 `financeable_from_activity`: with receipts replaced
  by settled recognised receipts, solvency over the horizon is the same
  inequality against subscribed funds.
* `rationing_rule_incidence`: under oversubscription the rationing rule
  is supplied and its incidence is derived. Pro-rata rationing and
  priority-to-existing-owners both allocate exactly the household cap,
  but a subscribing non-owner receives a positive allocation under
  pro-rata and zero under priority, so post shares differ at equal total
  subscribed. Pro-rata preserves relative shares among subscribers.
* `fractional_access_leg`: with fractional units every positive saving
  subscribes a positive number of units and spends exactly its saving
  (`fractional_access`); with a whole-unit minimum above a household's
  saving that household subscribes zero units (`whole_unit_excludes`)
  unless savings are pooled, pooled shares summing to one
  (`pooled_access`). Access is a design parameter with incidence.
* `subscriptions_cannot_exceed_saving` (NEGATIVE): with allocation
  shares at most one, subscribed funds never exceed aggregate saving
  plus retained cash, so no terms clear an issue above that bound.
  Funded investment is bounded by the same total (Stage 1173
  `no_external_funds`), and a plan above it satisfies no funding
  identity while ownership claims on the available funds sum to exactly
  those funds, still below the plan (Stage 1173
  `unfunded_investment_impossible`). Pledges without saving behind them
  fund nothing.
* `supplied_S_overstates` (NEGATIVE): treating Stage 1140's `S` as a
  free parameter admits projects no subscription market funds. If a
  supplied `S` covers construction, outside option and buffer while
  subscribed funds fall short, the project is financeable at `S` and
  not financeable at subscribed funds, and the overstatement is at
  least the signed shortfall. At clearing, the amount sought itself is
  below the financeability requirement.

**Built on.** Stage 1173 (`Funding`, `subscriptions_defined_from_supplied_parts`,
`no_external_funds`, `unfunded_investment_impossible`), Stage 1182
(`allocation_derived`, `portfolio_optimal`, `corner_characterisation`),
Stage 1178 (`crra_demand`, `log_recovers`), Stage 1140
(`financeable_iff`), Stage B2 (`financeable_from_activity`),
`HeterogeneousIssuance` (`clearing_exists`, `clearing_unique`, `post`,
`post_sum`), `AccessFinance` (`fractional_access`,
`whole_unit_excludes`, `pooled_access`).

**Status: PARTIAL.** One project, one date. The issue price at which
subscriptions are taken up is Stage 1208, joint funding clearing is
Stage 1209, multi-project subscription competition is Stage 1216, and
repeated subscription rounds are named open. Allocation optimality is a
hypothesis at the Stage 1182 margin, not re-derived here; recognition
quality behind the B2 leg is supplied (Wave 8).

**Not claimed.** Any equilibrium beyond the stated clearing, any number
about a real economy.
-/

namespace EndogenousComputeSubscriptions

open Finset

variable {ι : Type*} [Fintype ι]

/-- One project's subscription market at one date: derived household
saving, the share of each household's saving allocated to compute claims
(Stage 1182 margin), the firm's retained reserve leg (Stage 1173), and
the issue size sought by the project. -/
structure SubscriptionMarket (ι : Type*) [Fintype ι] where
  saving : ι → ℝ
  alloc : ι → ℝ
  retained : ℝ
  sought : ℝ

/-- Funds actually subscribed: allocated household saving plus the
retained reserve leg. This is Stage 1173's derived `S`, not a supplied
parameter. -/
def subscribed (m : SubscriptionMarket ι) : ℝ :=
  (∑ i, m.alloc i * m.saving i) + m.retained

/-- The subscription market clears when subscribed funds equal the issue
size sought. Quantity clearing only; the issue price is Stage 1208. -/
def Clears (m : SubscriptionMarket ι) : Prop :=
  subscribed m = m.sought

/-- **Subscriptions are endogenous.** Subscribed funds are Stage 1173's
derived `S` (allocated saving plus retained reserve) and solvency is
exactly construction, outside option and buffer fitting inside them. An
interior funded split forces Stage 1182 return equalisation, exhausts
saving plus retained cash with shares summing to one, and admits an
interior optimum; a strictly dominating compute return drives the
optimum to the zero-goods corner. The Stage 1178 expenditure leg behind
saving is derived CRRA demand, recovering the constant share `θ` at
`σ = 1`. -/
theorem subscriptions_endogenous (m : SubscriptionMarket ι)
    (bgt : ComputeFirmBudgetPath.Budget) (K R : ℝ) (T : ℕ)
    (hcash : bgt.cash0 = subscribed m - (K + R))
    (A α γ δ Kc L C δc p q g c : ℝ) (hg : 0 < g) (hc : 0 < c)
    (hden : (∑ i, m.saving i) + m.retained ≠ 0)
    (hfund : FirmComputeInvestmentFunding.Funding
      (∑ i, m.saving i) m.retained g c)
    (hopt : ∀ y, 0 ≤ y → y ≤ g + c →
      HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
          (g + c) y
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
          (g + c) g) :
    (∃ S, S = subscribed m ∧
      (bgt.Solvent T ↔ K + R
        + FormationLedgerCore.bufferNeeded ((List.range T).map bgt.net)
        ≤ S)) ∧
    PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q ∧
    g + c = (∑ i, m.saving i) + m.retained ∧
    g / ((∑ i, m.saving i) + m.retained)
      + c / ((∑ i, m.saving i) + m.retained) = 1 ∧
    (∃ x, 0 < x ∧ x < g + c ∧ ∀ y, 0 ≤ y → y ≤ g + c →
      HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
          (g + c) y
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
          (g + c) x) ∧
    (∀ (F x : ℝ),
      HouseholdPortfolioComputeEquilibrium.computeReturn δc p q
        > PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C →
      0 ≤ x → x ≤ F →
      HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F x
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F 0 ∧
      (HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F x
        = HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F 0 →
        x = 0)) ∧
    (∀ (σ θ pp e : ℝ), 0 < σ → σ ≠ 1 → 0 < θ → θ < 1 → 0 < pp → 0 < e →
      CRRAComputeHouseholds.goodsDemand σ θ pp e
          + pp * CRRAComputeHouseholds.computeDemand σ θ pp e = e ∧
        pp * CRRAComputeHouseholds.computeDemand σ θ pp e
          = CRRAComputeHouseholds.share σ θ pp * e) ∧
    (∀ (θ pp e : ℝ), 0 < θ → θ < 1 → 0 < pp → 0 < e →
      CRRAComputeHouseholds.share 1 θ pp = θ) := by
  have hcash' : bgt.cash0
      = ((∑ i, m.alloc i * m.saving i) + m.retained) - (K + R) := hcash
  obtain ⟨S, hS, hsolv⟩ :=
    FirmComputeInvestmentFunding.subscriptions_defined_from_supplied_parts bgt
      (∑ i, m.alloc i * m.saving i) m.retained K R T hcash'
  obtain ⟨heq, hgc, hshares, -⟩ :=
    HouseholdPortfolioComputeEquilibrium.allocation_derived
      (Rg := PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
      (Rc := HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
      (savings := ∑ i, m.saving i) (retained := m.retained)
      (g := g) (c := c) hfund hg hc hden hopt
  have hinterior :=
    (HouseholdPortfolioComputeEquilibrium.portfolio_optimal
      A α γ δ Kc L C δc p q (g + c) (by linarith)).mpr heq
  have hcorner : ∀ (F x : ℝ),
      HouseholdPortfolioComputeEquilibrium.computeReturn δc p q
        > PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C →
      0 ≤ x → x ≤ F →
      HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F x
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F 0 ∧
      (HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F x
        = HouseholdPortfolioComputeEquilibrium.portfolioValue
          (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
          (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) F 0 →
        x = 0) :=
    fun F x hdom hx0 hxF =>
      (HouseholdPortfolioComputeEquilibrium.corner_characterisation
        (PartialDepreciationHouseholdSaving.grossReturn A α γ δ Kc L C)
        (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
        F 0 0).1 hdom x hx0 hxF
  have hcrra : ∀ (σ θ pp e : ℝ), 0 < σ → σ ≠ 1 → 0 < θ → θ < 1 →
      0 < pp → 0 < e →
      CRRAComputeHouseholds.goodsDemand σ θ pp e
          + pp * CRRAComputeHouseholds.computeDemand σ θ pp e = e ∧
        pp * CRRAComputeHouseholds.computeDemand σ θ pp e
          = CRRAComputeHouseholds.share σ θ pp * e := by
    intro σ θ pp e hσ hσ1 hθ0 hθ1 hp he
    have h := CRRAComputeHouseholds.crra_demand (σ := σ) (θ := θ)
      (p := pp) (e := e) hσ hσ1 hθ0 hθ1 hp he
    exact ⟨h.1, h.2.2.2.1⟩
  have hlog : ∀ (θ pp e : ℝ), 0 < θ → θ < 1 → 0 < pp → 0 < e →
      CRRAComputeHouseholds.share 1 θ pp = θ :=
    fun θ pp e hθ0 hθ1 hp he =>
      (CRRAComputeHouseholds.log_recovers (θ := θ) (p := pp) (e := e)
        hθ0 hθ1 hp he).1
  exact ⟨⟨S, hS, hsolv⟩, heq, hgc, hshares, hinterior, hcorner, hcrra,
    hlog⟩

/-- **Subscription clearing exists exactly inside the saving bound, and
the clearing rate is unique.** A common allocation rate in `[0, 1]`
clears the issue if and only if the amount sought lies between retained
cash and retained cash plus aggregate saving. The abstract saving-share
regression is `HeterogeneousIssuance.clearing_exists` and
`clearing_unique`. -/
theorem subscription_clearing_exists (m : SubscriptionMarket ι)
    (hagg : 0 < ∑ i, m.saving i) :
    ((∃ b, 0 ≤ b ∧ b ≤ 1 ∧
        Clears ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
      ↔ m.retained ≤ m.sought
        ∧ m.sought ≤ m.retained + ∑ i, m.saving i) ∧
    (∀ b₁ b₂,
      Clears ⟨m.saving, fun _ => b₁, m.retained, m.sought⟩ →
      Clears ⟨m.saving, fun _ => b₂, m.retained, m.sought⟩ → b₁ = b₂) ∧
    (∀ (b D : ℝ), b < 1 → b * (b * D / (1 - b) + D) = b * D / (1 - b) ∧
      ∀ (Q : ℝ), b * (Q + D) = Q → Q = b * D / (1 - b)) := by
  have hsub : ∀ b : ℝ,
      subscribed ⟨m.saving, fun _ => b, m.retained, m.sought⟩
        = b * (∑ i, m.saving i) + m.retained := by
    intro b
    show (∑ i, b * m.saving i) + m.retained
      = b * (∑ i, m.saving i) + m.retained
    rw [← Finset.mul_sum]
  have hclear : ∀ b : ℝ,
      Clears ⟨m.saving, fun _ => b, m.retained, m.sought⟩
        ↔ b * (∑ i, m.saving i) + m.retained = m.sought := by
    intro b
    unfold Clears
    rw [hsub b]
  refine ⟨⟨?_, ?_⟩, ?_, fun b D hb =>
    ⟨HeterogeneousIssuance.clearing_exists b D hb,
      fun Q hQ => HeterogeneousIssuance.clearing_unique b Q D hb hQ⟩⟩
  · rintro ⟨b, hb0, hb1, hbclear⟩
    have heq : b * (∑ i, m.saving i) + m.retained = m.sought :=
      (hclear b).mp hbclear
    have hnonneg : 0 ≤ b * (∑ i, m.saving i) :=
      mul_nonneg hb0 hagg.le
    have hle : b * (∑ i, m.saving i) ≤ ∑ i, m.saving i :=
      mul_le_of_le_one_left hagg.le hb1
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨(m.sought - m.retained) / (∑ i, m.saving i),
      div_nonneg (by linarith) hagg.le, ?_, ?_⟩
    · rw [div_le_iff₀ hagg]
      linarith
    · rw [hclear, div_mul_cancel₀ _ hagg.ne']
      ring
  · intro b₁ b₂ h₁ h₂
    have heq₁ : b₁ * (∑ i, m.saving i) + m.retained = m.sought :=
      (hclear b₁).mp h₁
    have heq₂ : b₂ * (∑ i, m.saving i) + m.retained = m.sought :=
      (hclear b₂).mp h₂
    exact mul_right_cancel₀ hagg.ne' (by linarith)

/-- **Post-subscription shares are the post simplex, and entry is
quantified.** Shares sum to one (`HeterogeneousIssuance.post_sum`), each
share times aggregate household subscriptions is that household's
subscribed amount, and a household's post share is positive exactly when
its subscription is positive. -/
theorem post_subscription_shares (m : SubscriptionMarket ι)
    (hB : 0 < ∑ i, m.alloc i * m.saving i) :
    (∑ i, HeterogeneousIssuance.post m.alloc m.saving i) = 1 ∧
    (∀ i, HeterogeneousIssuance.post m.alloc m.saving i
        * (∑ j, m.alloc j * m.saving j) = m.alloc i * m.saving i) ∧
    (∀ i, 0 < HeterogeneousIssuance.post m.alloc m.saving i
        ↔ 0 < m.alloc i * m.saving i) ∧
    subscribed m = (∑ i, m.alloc i * m.saving i) + m.retained := by
  have hpost : ∀ i, HeterogeneousIssuance.post m.alloc m.saving i
      = (m.alloc i * m.saving i) / (∑ j, m.alloc j * m.saving j) :=
    fun _ => rfl
  refine ⟨?_, fun i => ?_, fun i => ?_, rfl⟩
  · exact HeterogeneousIssuance.post_sum m.alloc m.saving
      (show HeterogeneousIssuance.B m.alloc m.saving ≠ 0 from
        ne_of_gt hB)
  · rw [hpost i]
    exact div_mul_cancel₀ _ hB.ne'
  · rw [hpost i]
    constructor
    · intro hpos
      rcases lt_trichotomy (m.alloc i * m.saving i) 0 with hlt | heq | hgt
      · have hneg : (m.alloc i * m.saving i)
            / (∑ j, m.alloc j * m.saving j) < 0 :=
          div_neg_of_neg_of_pos hlt hB
        linarith
      · rw [heq, zero_div] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact hgt
    · intro hpos
      exact div_pos hpos hB

/-- **Financeable exactly when subscriptions cover the requirement.**
Stage 1140's criterion at subscribed funds, the signed gap decomposed
into the gap against the amount sought plus undersubscription, the
clearing form against the amount sought, and Stage B2's
recognised-activity form at the same subscribed total. -/
theorem financeable_iff_subscribed (m : SubscriptionMarket ι)
    (K R : ℝ) (xs : List ℝ) :
    (FormationLedgerCore.CashSafe (subscribed m - (K + R)) xs
      ↔ K + R + FormationLedgerCore.bufferNeeded xs ≤ subscribed m) ∧
    ((K + R + FormationLedgerCore.bufferNeeded xs) - subscribed m
      = ((K + R + FormationLedgerCore.bufferNeeded xs) - m.sought)
        + (m.sought - subscribed m)) ∧
    (Clears m →
      (FormationLedgerCore.CashSafe (subscribed m - (K + R)) xs
        ↔ K + R + FormationLedgerCore.bufferNeeded xs ≤ m.sought)) ∧
    (∀ (P : Type*) (bk : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (T : ℕ),
      lines.cash0 = subscribed m - (K + R) →
      (∀ t, lines.financeIn t = 0) →
      ((EscFinancedProject.escBudget bk lines).Solvent T
        ↔ K + R + FormationLedgerCore.bufferNeeded
            ((List.range T).map
              (EscFinancedProject.escBudget bk lines).net)
          ≤ subscribed m)) := by
  refine ⟨ComputeProjectFinanceability.financeable_iff
      (subscribed m) K R xs, by ring, fun hclear => ?_,
    fun P bk lines T hcash hfin =>
      EscFinancedProject.financeable_from_activity (b := bk)
        (lines := lines) (subscribed m) K R T hcash hfin⟩
  have heq : subscribed m = m.sought := hclear
  rw [heq]
  exact ComputeProjectFinanceability.financeable_iff m.sought K R xs

open scoped Classical in
/-- **Rationing incidence.** Oversubscription demand `d` rationed to the
household cap `cap` (the amount sought less retained cash): pro-rata and
priority-to-existing-owners both allocate exactly `cap` in total, but a
subscribing non-owner `j` receives a positive pro-rata allocation and
zero under priority, so post shares differ at equal total subscribed.
Pro-rata preserves relative shares among subscribers. The rule is
supplied; the incidence is derived. -/
theorem rationing_rule_incidence {cap : ℝ} (d : ι → ℝ) (A : Finset ι)
    (hcap : 0 < cap) (hD : 0 < ∑ i, d i) (hDA : 0 < ∑ i ∈ A, d i)
    (j : ι) (hjA : j ∉ A) (hjd : 0 < d j) :
    (∑ i, cap * d i / (∑ k, d k)) = cap ∧
    (∑ i, if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0) = cap ∧
    (∀ i k, (cap * d i / (∑ t, d t)) * d k
      = (cap * d k / (∑ t, d t)) * d i) ∧
    0 < cap * d j / (∑ k, d k) ∧
    (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0 ∧
    cap * d j / (∑ k, d k)
      ≠ (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) := by
  have hprorata : (∑ i, cap * d i / (∑ k, d k)) = cap := by
    rw [← Finset.sum_div, ← Finset.mul_sum, div_eq_iff hD.ne']
  have hpriority :
      (∑ i, if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0) = cap := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
      ← Finset.mul_sum, div_eq_iff hDA.ne']
  have hpos : 0 < cap * d j / (∑ k, d k) :=
    div_pos (mul_pos hcap hjd) hD
  have hzero : (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0 :=
    ite_eq_right hjA
  refine ⟨hprorata, hpriority, fun i k => ?_, hpos, hzero, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    ring
  · rw [hzero]
    exact ne_of_gt hpos

/-- **Access is a design parameter with incidence.** Fractional units:
every positive saving subscribes positively and spends exactly its
saving. A whole-unit minimum above a household's saving excludes it
entirely. Pooled saving subscribes with shares summing to one, and a
pool covering the unit price buys at least one whole unit. -/
theorem fractional_access_leg (m : SubscriptionMarket ι) {P : ℝ}
    (hP : 0 < P) (hsav : ∀ i, 0 < m.saving i)
    (hagg : 0 < ∑ i, m.saving i) :
    (∀ i, 0 < m.saving i / P ∧ m.saving i / P * P = m.saving i) ∧
    (∀ i, m.saving i < P → ∀ k : ℕ, (k : ℝ) * P ≤ m.saving i → k = 0) ∧
    (∑ i, m.saving i / (∑ j, m.saving j)) = 1 ∧
    (P ≤ ∑ i, m.saving i → 1 ≤ (∑ i, m.saving i) / P) := by
  refine ⟨fun i => AccessFinance.fractional_access (P := P)
      (m := m.saving i) hP (hsav i),
    fun i hlt k hk => AccessFinance.whole_unit_excludes (P := P)
      (m := m.saving i) hlt (k := k) hk (hsav i).le,
    AccessFinance.pooled_access (ι := ι) (m := m.saving) hagg,
    fun hPle => ?_⟩
  rw [le_div_iff₀ hP]
  simpa using hPle

/-- **NEGATIVE: subscriptions cannot exceed saving.** With allocation
shares at most one, subscribed funds are bounded by aggregate saving
plus retained cash and no terms clear an issue above that bound. Funded
investment obeys the same bound (Stage 1173 `no_external_funds`), and a
plan above it satisfies no funding identity while claims on the
available funds sum to exactly those funds, still below the plan
(Stage 1173 `unfunded_investment_impossible`). -/
theorem subscriptions_cannot_exceed_saving (m : SubscriptionMarket ι)
    (hsav : ∀ i, 0 ≤ m.saving i) (halloc : ∀ i, m.alloc i ≤ 1)
    (α : ι → ℝ) (hα : ∑ i, α i = 1) :
    subscribed m ≤ (∑ i, m.saving i) + m.retained ∧
    ((∑ i, m.saving i) + m.retained < m.sought → ¬ Clears m) ∧
    (∀ g c, 0 ≤ g → 0 ≤ c →
      FirmComputeInvestmentFunding.Funding
          (∑ i, m.saving i) m.retained g c →
        g + c ≤ (∑ i, m.saving i) + m.retained) ∧
    (∀ g c, (∑ i, m.saving i) + m.retained < g + c →
      ¬ FirmComputeInvestmentFunding.Funding
          (∑ i, m.saving i) m.retained g c ∧
        (∑ i, α i * ((∑ j, m.saving j) + m.retained))
          = (∑ i, m.saving i) + m.retained ∧
        (∑ i, α i * ((∑ j, m.saving j) + m.retained)) < g + c) := by
  have hbound : subscribed m ≤ (∑ i, m.saving i) + m.retained := by
    unfold subscribed
    exact add_le_add_left
      (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (hsav i) (halloc i)) m.retained
  refine ⟨hbound, fun hgt hclear => ?_, fun g c hg hc hfund => ?_,
    fun g c hgt => ?_⟩
  · have heq : subscribed m = m.sought := hclear
    linarith
  · exact (FirmComputeInvestmentFunding.no_external_funds
      (savings := ∑ i, m.saving i) (retained := m.retained)
      (invGoods := g) (invComputeCash := c) hfund hg hc).1
  · exact FirmComputeInvestmentFunding.unfunded_investment_impossible
      (H := ι) α hα (savings := ∑ i, m.saving i)
      (retained := m.retained) (invGoods := g) (invComputeCash := c) hgt

/-- **NEGATIVE: a supplied `S` overstates financeability.** If a supplied
subscription total covers construction, outside option and buffer while
actually subscribed funds fall short, the project is financeable at the
supplied total and not at subscribed funds; the overstatement is at
least the signed shortfall, and at clearing the amount sought itself is
below the requirement. -/
theorem supplied_S_overstates (m : SubscriptionMarket ι) (S K R : ℝ)
    (xs : List ℝ)
    (hreq : K + R + FormationLedgerCore.bufferNeeded xs ≤ S)
    (hshort : subscribed m
      < K + R + FormationLedgerCore.bufferNeeded xs) :
    FormationLedgerCore.CashSafe (S - (K + R)) xs ∧
    ¬ FormationLedgerCore.CashSafe (subscribed m - (K + R)) xs ∧
    0 < (K + R + FormationLedgerCore.bufferNeeded xs) - subscribed m ∧
    (K + R + FormationLedgerCore.bufferNeeded xs) - subscribed m
      ≤ S - subscribed m ∧
    (Clears m
      → m.sought < K + R + FormationLedgerCore.bufferNeeded xs) := by
  refine ⟨(ComputeProjectFinanceability.financeable_iff S K R xs).mpr
      hreq, fun hsafe => ?_, by linarith, by linarith,
    fun hclear => ?_⟩
  · have hle := (ComputeProjectFinanceability.financeable_iff
      (subscribed m) K R xs).mp hsafe
    linarith
  · have heq : subscribed m = m.sought := hclear
    linarith

end EndogenousComputeSubscriptions

#print axioms EndogenousComputeSubscriptions.SubscriptionMarket
#print axioms EndogenousComputeSubscriptions.subscribed
#print axioms EndogenousComputeSubscriptions.Clears
#print axioms EndogenousComputeSubscriptions.subscriptions_endogenous
#print axioms EndogenousComputeSubscriptions.subscription_clearing_exists
#print axioms EndogenousComputeSubscriptions.post_subscription_shares
#print axioms EndogenousComputeSubscriptions.financeable_iff_subscribed
#print axioms EndogenousComputeSubscriptions.rationing_rule_incidence
#print axioms EndogenousComputeSubscriptions.fractional_access_leg
#print axioms EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
#print axioms EndogenousComputeSubscriptions.supplied_S_overstates
