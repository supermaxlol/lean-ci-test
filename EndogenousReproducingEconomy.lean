/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL assembly. Wealth and wedge are supplied KKT data carried as structure fields, not returned as headline conclusions and not derived from Stage 1183 plans at these prices. Distribution, hours and price consistency are supplied. Worked example applies the headline at concrete parameters. Equal unequal-patience shares in that example are a supplied one-date tuple, not an invariant distribution.

-/
import StationaryPartialDepreciationComputeGE
import ComputeTransitionStability
import ProductiveComputeEquilibrium
import WorkerSavingPartialDepreciation
import NoBorrowingComputeEquilibrium

/-!
# Endogenous reproducing economy (Stage 1186, capstone)

Assembly stage: the first complete endogenous reproducing economy, the
target stopping point of the programme. Wave 4 removed the restrictions
Stage 1176 (first working model) left open — log utility (1178), full
goods depreciation (1177), common patience (1181), fixed labour (1179),
supplied saving allocation (1182) — and Stage 1184 assembled the
positive stationary state at which both capital stocks reproduce
themselves from saving plus retained cash, with Stage 1185 giving the
transition legs and their convergence. This stage joins those objects
into one economy, scores it against the acceptance table, verifies a
worked example with explicit rational parameters, and bundles the
NEGATIVE boundaries. No new analysis: every arrow is cited by name.

**Supplied:** parameters; the distribution, hours, claim-price and
input-price consistency Stage 1184 requires (mass, disutility,
patience types, ownership shares, chosen hours, non-labour income with
share-weighted patience equal to aggregate `β`, hours aggregating to
unit labour, compute-claim return `1 / β`, input prices pricing the
compute unit cost); and the no-borrowing KKT data `wealth`, `wedge`
(non-negative wealth, non-negative wedge, complementary slackness).
Stage 1183 (`NoBorrowingComputeEquilibrium`) has landed: its
`kkt_of_supplied_clearing` gives constrained and unconstrained households
coexisting at clearing prices, and `no_borrowing_boundary` below
cites its NEGATIVE leg by name. What remains supplied here is the
binding of that equilibrium KKT data to this stage's stationary
tuple: the `wealth`/`wedge` fields are named hypotheses, not yet
derived from Stage 1183's plans at the Stage 1184 prices. The
single-agent KKT optimality behind it is Stage 1180
`worker_policy`. **Derived:** the economy itself, its reproduction
identities, acceptance properties, transition legs, worked-example
tuple, and boundaries.

* `endogenous_reproduction` (headline): in the Stage 1184 parameter
  region, with the supplied consistency above, a `ReproducingEconomy`
  exists at the closed-form stationary state: joint goods/labour/compute
  clearing with the resource cost deducted once (1171/1174), both
  replacements funded from saving plus retained cash with no external
  inflow and no interest-bearing debt (1173/1182/1184), the
  partial-depreciation Euler equation (1177), portfolio return
  equalisation with an interior optimum (1182), CRRA-optimal spending
  of the compute bill (1178), chosen hours on dividend income
  aggregating to unit labour (1179), simplex ownership shares with
  unequal patience aggregating to `β` (1181), zero compute replacement
  shortfall (1150/1184), and the supplied no-borrowing KKT data.
* `acceptance_tests`: the acceptance-table properties of any such
  economy, each discharged by field or named citation — closed
  production, capital reproduction of both stocks, endogenous
  households and firms, ownership reconciliation at the aggregate
  level, financing from actual saving plus retained, joint clearing.
  The dynamic rows are `dynamic_leg` and `convergence_leg`; the worked
  example row is `worked_example_wave4`; the verification row (joint
  compile, axiom audit, fresh full build, manifest) is the release
  gate, not a theorem.
* `dynamic_leg`: dated dynamic consistency of the landed margins
  (1185 `dynamic_consistency`): Euler, portfolio optimality exactly at
  return equalisation, funding identity with no external term, every
  date. The Stage 1183 borrowing wedge is cited in
  `no_borrowing_boundary`; binding it into this dated leg at the
  stationary prices remains supplied, as above.
* `convergence_leg`: convergence of the landed transition legs (1185
  `convergence`) — goods capital to Stage 1131's `Ks`, compute capital
  to investment over outflow, ownership concentrating on a unique most
  patient type. Binding these limits to the Stage 1184 tuple is
  deferred, exactly as Stage 1185 states; it is not asserted here.
* `worked_example_wave4`: explicit parameters extending Stage 1176's
  example — `A = 4, α = 1/2, γ = 1/4, β = 2/3, uc = 1`, now with
  `δ = δc = 1/2`, two household types of unequal patience
  (`1/2` and `5/6`, equal shares, aggregate `2/3`), one of them
  constrained (`wealth = 0`, `wedge = 1/4`), chosen hours `1/2`
  aggregating to unit labour, `σ = 2`, `θ = 1/4`, `lam = 1/2`,
  `ph = p = 1`. The stationary tuple is `K = 8, C = 4, Kc = 4`,
  output `16`, consumption `8`, replacement funding `6`. Every number
  is compiler-checked, none asserted.
* `welfare`: intratemporal welfare optimality of the compute bundle
  (1178, via the economy's CRRA field) and the constrained-household
  wedge accounting: a positive wedge forces zero wealth. Intertemporal
  welfare along the transition against the stationary state is not
  claimed; it binds with Stage 1183.
* `boundaries` (NEGATIVE bundle, by citation): fixed saving share
  suboptimal (1177), log not generic (1178), fixed labour overstates
  (1179), ownership is not insurance (1180), no interior stationary
  distribution under unequal patience (1181), supplied allocation
  suboptimal (1182), stationary reproduction is not free (1184),
  clearing is not stability (1185), owners are not pinned (1146). The
  Stage 1183 boundary (unconstrained Euler false under a binding
  constraint) is `no_borrowing_boundary` below, by citation.
  Boundaries are part of the milestone.
* `regressions`: full depreciation, log utility and no productive
  compute recover the predecessor forms (1184 `regressions`); `γ = 0`
  recovers Stage 1131's stationary capital and `C = 0` with `γ > 0`
  does not recover the two-factor economy (1176 `regressions`) — the
  exact difference from Stage 1146, where compute was a consumption
  good with its resource cost carried undeducted.

**Status: PARTIAL** as a model — Cobb-Douglas, deterministic,
conditional parameter region, unit-labour normalisation,
distribution/hours/price consistency supplied, no-borrowing KKT leg
supplied pending binding to Stage 1183's equilibrium plans,
transition limits not yet bound to the
stationary tuple — and complete against the acceptance table subject
to those supplied and deferred rows, which the stage note scores
explicitly. In that order.

**Not claimed:** stochastic risk (Wave 5), incomplete markets
(Wave 6), subscription-market clearing (Wave 7; funding identity plus
portfolio allocation is the Stage 1186 standard), ESC settlement
generality (Wave 8; the B1–B3 compute instance stands separately),
governance dynamics (Wave 9), general existence (Stage 1244),
endogenous growth (Stage 1022 boundary: endogenous reproduction is
the claim, not growth).
-/

namespace EndogenousReproducingEconomy

open Finset Filter Topology
open ComputeAugmentedProduction StationaryProductiveComputePath
  StationaryPartialDepreciationComputeGE

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- One endogenous reproducing economy: a Stage 1184 Wave 4 stationary
equilibrium (joint clearing, both replacements funded from saving plus
retained cash, Euler equation, portfolio equalisation, chosen hours,
simplex shares with aggregate patience, CRRA-optimal compute spending,
zero replacement shortfall) together with no-borrowing KKT data —
non-negative household wealth, a non-negative constraint wedge, and
complementary slackness. The KKT fields are supplied pending Stage
1183's equilibrium plans; everything else is the Stage 1184 object. (The design sketched
extending Stage 1176's `ProductiveComputeEq`; the landed Stage 1184
`Wave4Eq` is the richer object and is what is wrapped — recorded as a
design correction in the stage note.) -/
structure ReproducingEconomy (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) where
  eq : Wave4Eq A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a
  wealth : I → ℝ
  wedge : I → ℝ
  wealth_nonneg : ∀ i, 0 ≤ wealth i
  wedge_nonneg : ∀ i, 0 ≤ wedge i
  kkt_compl : ∀ i, wedge i * wealth i = 0

/-- **Headline: an endogenous reproducing economy exists.** In the
Stage 1184 parameter region, given distribution, hours, claim-price
and input-price consistency and supplied no-borrowing KKT data, the
closed-form stationary state is a `ReproducingEconomy`: both
replacement bills are funded from saving plus retained cash,
consumption plus goods replacement plus the compute bill exhausts
output with the resource cost deducted once, factor incomes are the
`1 - γ` share, compute replacement shortfall is zero, and an interior
portfolio allocation of the funds is optimal. Assembly of Stages 1177–
1184; no new analysis. -/
theorem endogenous_reproduction [Nonempty I]
    (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (wealth wedge : I → ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc)
    (hδc : 0 < δc) (hδc1 : δc < 1) (hlam : 0 < lam) (hph : 0 < ph)
    (hqa : JointComputeFactorChoice.unitCost q a = uc)
    (hcons_region : δ * kappa α β δ < 1 - γ)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hm : ∀ i, 0 ≤ m i)
    (hℓ : ∀ i, ℓ i = LabourAllTypes.lopt
      (wageC A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ))
      (m i) (φ i))
    (hlab : ∑ i, μ i * ℓ i = 1)
    (hx : VotedOwnership.Simplex x)
    (hagg : UnequalPatienceComputeGE.aggPatience βi x = β)
    (hprice : HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph
      = 1 / β)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hwealth : ∀ i, 0 ≤ wealth i) (hwedge : ∀ i, 0 ≤ wedge i)
    (hcompl : ∀ i, wedge i * wealth i = 0) :
    ∃ econ : ReproducingEconomy A α γ uc β δ δc lam ph p σ θ
        μ φ βi x ℓ m q a,
      econ.eq.K = Kstar A α γ uc β δ ∧
      econ.eq.C = Cstar A α γ uc β δ ∧
      econ.eq.Kc = Kcstar A α γ uc β δ lam ph δc ∧
      δ * econ.eq.K + ph * δc * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      econ.eq.cons + δ * econ.eq.K + uc * econ.eq.C
        = Y A α γ econ.eq.K 1 econ.eq.C ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - γ) * Y A α γ econ.eq.K 1 econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => lam * (γ * Y A α γ econ.eq.K 1 econ.eq.C) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      ∃ x0 : ℝ, 0 < x0 ∧ x0 < econ.eq.savings + econ.eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ econ.eq.savings + econ.eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                econ.eq.K 1 econ.eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (econ.eq.savings + econ.eq.retained) x0 := by
  obtain ⟨eq, hK, hC, hKc, hport⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_exists
      A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hδc hδc1 hlam hph hqa
      hcons_region hμ hφ hm hℓ hlab hx hagg hprice hσ hσ1 hθ0 hθ1
  obtain ⟨hfund, hres, hfactor, hshort⟩ :=
    StationaryPartialDepreciationComputeGE.reproduction_exact_wave4
      A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a hA hγ hγ1 huc eq
  exact ⟨⟨eq, wealth, wedge, hwealth, hwedge, hcompl⟩,
    hK, hC, hKc, hfund, hres, hfactor, hshort, hport⟩

/-- **Acceptance tests.** The stationary acceptance-table rows as
properties of any reproducing economy: positive stocks and
consumption; closed production with the resource cost deducted once;
both capital stocks reproduced from saving plus retained cash, no
external term; factor incomes the `1 - γ` share; zero compute
replacement shortfall; joint clearing with household compute spending
equal to compute's Euler share and firm-optimal compute demand; the
Euler equation; portfolio return equalisation; chosen hours in
`[0, 1)` aggregating to unit labour; simplex ownership shares with
aggregate patience `β`; CRRA-optimal spending of the compute bill; and
the supplied no-borrowing KKT conditions. Dynamic consistency,
convergence and the worked example are the following theorems; joint
compile, axiom audit, fresh full build and manifest are the release
gate. -/
theorem acceptance_tests (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ < 1) (huc : 0 < uc)
    (econ : ReproducingEconomy A α γ uc β δ δc lam ph p σ θ
      μ φ βi x ℓ m q a) :
    0 < econ.eq.K ∧ 0 < econ.eq.Kc ∧ 0 < econ.eq.C ∧ 0 < econ.eq.cons ∧
      econ.eq.cons + δ * econ.eq.K + uc * econ.eq.C
        = Y A α γ econ.eq.K 1 econ.eq.C ∧
      δ * econ.eq.K + ph * δc * econ.eq.Kc
        = econ.eq.savings + econ.eq.retained ∧
      0 ≤ econ.eq.savings ∧ 0 ≤ econ.eq.retained ∧
      econ.eq.w * 1 + econ.eq.r * econ.eq.K
        = (1 - γ) * Y A α γ econ.eq.K 1 econ.eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => econ.eq.Kc)
        (fun _ => lam * (γ * Y A α γ econ.eq.K 1 econ.eq.C) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 ∧
      JointGoodsLabourComputeClearing.JointClearing A α γ econ.eq.K 1
        econ.eq.C econ.eq.w econ.eq.r uc econ.eq.cons (δ * econ.eq.K)
        (γ * Y A α γ econ.eq.K 1 econ.eq.C) q a ∧
      uc * econ.eq.C = γ * Y A α γ econ.eq.K 1 econ.eq.C ∧
      econ.eq.C = FirmOptimalComputeDemand.Cstar A α γ econ.eq.K 1 uc ∧
      β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          econ.eq.K 1 econ.eq.C = 1 ∧
      PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          econ.eq.K 1 econ.eq.C
        = HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph ∧
      (∀ i, ℓ i = LabourAllTypes.lopt econ.eq.w (m i) (φ i)) ∧
      (∀ i, 0 ≤ ℓ i ∧ ℓ i < 1) ∧
      (∑ i, μ i * ℓ i = 1) ∧
      VotedOwnership.Simplex x ∧
      UnequalPatienceComputeGE.aggPatience βi x = β ∧
      (∃ e : ℝ, 0 < e ∧
        uc * CRRAComputeHouseholds.computeDemand σ θ uc e
          = uc * econ.eq.C ∧
        ∀ g' c', 0 < g' → 0 < c' → g' + uc * c' = e →
          CRRAComputeHouseholds.utility σ θ g' c' ≤
            CRRAComputeHouseholds.utility σ θ
              (CRRAComputeHouseholds.goodsDemand σ θ uc e)
              (CRRAComputeHouseholds.computeDemand σ θ uc e)) ∧
      (∀ i, 0 ≤ econ.wealth i) ∧ (∀ i, 0 ≤ econ.wedge i) ∧
      (∀ i, econ.wedge i * econ.wealth i = 0) := by
  obtain ⟨hfund, hres, hfactor, hshort⟩ :=
    StationaryPartialDepreciationComputeGE.reproduction_exact_wave4
      A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a hA hγ hγ1 huc
      econ.eq
  exact ⟨econ.eq.K_pos, econ.eq.Kc_pos, econ.eq.C_pos, econ.eq.cons_pos,
    hres, hfund, econ.eq.funding.savings_nonneg,
    econ.eq.funding.retained_nonneg, hfactor, hshort, econ.eq.clearing,
    econ.eq.clearing.household_demand, econ.eq.clearing.firm_optimal,
    econ.eq.euler, econ.eq.portfolio, econ.eq.hours_eq,
    econ.eq.hours_mem, econ.eq.labour_agg, econ.eq.simplex,
    econ.eq.agg_patience, econ.eq.crra, econ.wealth_nonneg,
    econ.wedge_nonneg, econ.kkt_compl⟩

/-- **Dynamic consistency leg (Stage 1185).** At every date,
consumption growth satisfies the partial-depreciation Euler equation,
an interior portfolio split is optimal exactly at return equalisation,
and investment is funded from saving plus retained cash with no
external term. The Stage 1183 borrowing wedge is cited separately
in `no_borrowing_boundary`, not part of this
statement. -/
theorem dynamic_leg {A α β : ℝ} (γ δ a0 : ℝ) (L C : ℕ → ℝ)
    (δc p q : ℝ) {savings retained : ℕ → ℝ}
    {invGoods invComputeCash : ℕ → ℝ}
    (hfund : ∀ t, FirmComputeInvestmentFunding.Funding
      (savings t) (retained t) (invGoods t) (invComputeCash t))
    (hF : ∀ t, 0 < savings t + retained t) (t : ℕ) :
    PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0 L C (t + 1)
        = β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
            (PartialDepreciationHouseholdSaving.policyWealth
              A α γ β δ a0 L C t) (L t) (C t)
          * PartialDepreciationHouseholdSaving.policyCons
              A α γ β δ a0 L C t
      ∧ ((∃ x, 0 < x ∧ x < savings t + retained t
            ∧ ∀ y, 0 ≤ y → y ≤ savings t + retained t →
              HouseholdPortfolioComputeEquilibrium.portfolioValue
                  (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                    (PartialDepreciationHouseholdSaving.policyWealth
                      A α γ β δ a0 L C t) (L t) (C t))
                  (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
                  (savings t + retained t) y
                ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
                    (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                      (PartialDepreciationHouseholdSaving.policyWealth
                        A α γ β δ a0 L C t) (L t) (C t))
                    (HouseholdPortfolioComputeEquilibrium.computeReturn
                      δc p q)
                    (savings t + retained t) x)
          ↔ PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                (PartialDepreciationHouseholdSaving.policyWealth
                  A α γ β δ a0 L C t) (L t) (C t)
              = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
      ∧ invGoods t + invComputeCash t = savings t + retained t :=
  ComputeTransitionStability.dynamic_consistency (A := A) (α := α)
    (β := β) γ δ a0 L C δc p q hfund hF t

/-- **Convergence leg (Stage 1185).** Goods capital tends to Stage
1131's stationary stock, compute capital to investment over outflow,
and under a unique most patient type ownership concentrates on it — a
boundary limit, as Stage 1181 requires. Binding these limits to the
Stage 1184 stationary tuple is deferred, not asserted. -/
theorem convergence_leg {A α β K0 : ℝ} [Nonempty I]
    (θ lam ph Kc0 δstar : ℝ) (δw δr δo : ℕ → ℝ)
    (h : JointHouseholdSaving.Households I K0)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (hph : ph ≠ 0)
    (hδlim : Tendsto (ComputeCapitalTransition.δc δw δr δo) atTop
      (𝓝 δstar))
    (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, ComputeCapitalTransition.δc δw δr δo t ≤ 1)
    {γg : ℝ} {βs x0 : I → ℝ} {i : I}
    (hγg : 0 ≤ γg) (hβs : ∀ j, 0 < βs j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → βs j < βs i) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β))
      ∧ Tendsto (ComputeCapitalTransition.Kc A α β K0 θ lam ph Kc0
            δw δr δo h) atTop
          (𝓝 (lam * (θ * (1 - α * β)
            * (A * EndogenousStationaryGE.Ks A α β ^ α)) / ph / δstar))
      ∧ Tendsto (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t i)
          atTop (𝓝 1)
      ∧ ∀ j, j ≠ i → Tendsto
          (fun t => UnequalPatienceComputeGE.sharePath γg 1 βs x0 t j)
          atTop (𝓝 0) :=
  ComputeTransitionStability.convergence (ι := I) (A := A) (α := α)
    (β := β) (K0 := K0) θ lam ph Kc0 δstar δw δr δo h hA hα hα1 hβ hK0
    hph hδlim hδ0 hδ1 hδle hγg hβs hx0 hi0 hmax

/-- **Worked example, verified by the compiler.** Stage 1176's base
parameters `A = 4, α = 1/2, γ = 1/4, β = 2/3, uc = 1` with partial
depreciation `δ = δc = 1/2`, two household types of unequal patience
`1/2` and `5/6` holding equal shares (aggregate patience `2/3`), the
impatient type constrained at zero wealth with wedge `1/4`, chosen
hours `1/2` at wage `4` aggregating to unit labour, CRRA curvature
`σ = 2`, taste `θ = 1/4`, investment share `lam = 1/2`, hardware and
claim prices `ph = p = 1`. The stationary tuple is `K = 8, C = 4,
Kc = 4`, output `16`, consumption `8`, and replacement of both stocks
funded by `6` of saving plus retained cash. Every number is checked,
none asserted. -/
theorem worked_example_wave4 :
    kappa (1 / 2) (2 / 3) (1 / 2) = 1 / 2 ∧
      betaEff (1 / 2) (1 / 4) (2 / 3) (1 / 2) = 4 / 3 ∧
      Kstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 8 ∧
      Cstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 4 ∧
      Ystar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 16 ∧
      Kcstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) 1 (1 / 2) = 4 ∧
      ∃ econ : ReproducingEconomy 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2)
          (1 / 2) (1 / 2) 1 1 2 (1 / 4)
          (fun _ => 1) (fun _ => 1)
          (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
          (fun _ => 1 / 2) (fun _ => 0)
          (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
        econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
          econ.eq.cons = 8 ∧
          econ.eq.savings + econ.eq.retained = 6 ∧
          econ.wealth false = 0 ∧ econ.wedge false = 1 / 4 ∧
          econ.wealth true = 1 ∧ econ.wedge true = 0 := by
  have hk : kappa (1 / 2) (2 / 3) (1 / 2) = 1 / 2 := by
    unfold kappa LabourConverge.sstar
    norm_num
  have hbe : betaEff (1 / 2) (1 / 4) (2 / 3) (1 / 2) = 4 / 3 := by
    unfold betaEff
    rw [hk]
    norm_num
  have hratio : ratio (1 / 2) (4 / 3) (1 / 4) 1 = 2 := by
    unfold ratio
    norm_num
  have hprod : (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4) = 4 := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h8, h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((3 : ℝ) / 2 + 1 / 2) = 2 by norm_num,
      show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hCs : Cs 4 (1 / 2) (4 / 3) (1 / 4) 1 = 4 := by
    unfold Cs
    rw [hratio, show (1 : ℝ) / (1 - 1 / 2 - 1 / 4) = 4 by norm_num,
      show (1 / 4 : ℝ) * 4 * (2 : ℝ) ^ ((1 : ℝ) / 2) / 1
        = (2 : ℝ) ^ ((1 : ℝ) / 2) by ring,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((1 : ℝ) / 2 * 4) = 2 by norm_num,
      show ((2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hKsC : KsC 4 (1 / 2) (4 / 3) (1 / 4) 1 = 8 := by
    unfold KsC
    rw [hratio, hCs]
    norm_num
  have hYs : Ys 4 (1 / 2) (4 / 3) (1 / 4) 1 = 16 := by
    unfold Ys Y
    rw [hKsC, hCs, Real.one_rpow,
      show (4 : ℝ) * (8 : ℝ) ^ ((1 : ℝ) / 2) * 1
          * (4 : ℝ) ^ ((1 : ℝ) / 4)
        = 4 * ((8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4)) by ring,
      hprod]
    norm_num
  have hKstar : Kstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 8 := by
    unfold Kstar
    rw [hbe]
    exact hKsC
  have hCstar : Cstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 4 := by
    unfold Cstar
    rw [hbe]
    exact hCs
  have hYstar : Ystar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 16 := by
    unfold Ystar
    rw [hbe]
    exact hYs
  have hKcstar :
      Kcstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) 1 (1 / 2) = 4 := by
    unfold Kcstar Kcs
    rw [hbe, hYs]
    norm_num
  have hwage : wageC 4 (1 / 2) (1 / 4) 8 1 4 = 4 := by
    unfold wageC
    rw [Real.one_rpow,
      show (1 - 1 / 2 - 1 / 4 : ℝ) * 4 * (8 : ℝ) ^ ((1 : ℝ) / 2) * 1
          * (4 : ℝ) ^ ((1 : ℝ) / 4)
        = (8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4) by ring]
    exact hprod
  obtain ⟨eq, hK, hC, hKc, -⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_exists (I := Bool) (κ := Fin 1)
      4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2 (1 / 4)
      (fun _ => 1) (fun _ => 1)
      (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1 / 2) (fun _ => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by simp [JointComputeFactorChoice.unitCost])
      (by rw [hk]; norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun i => by
        rw [hKstar, hCstar, hwage]
        show (1 / 2 : ℝ) = LabourAllTypes.lopt 4 0 1
        norm_num [LabourAllTypes.lopt, LabourChoice.lstar])
      (by rw [Fintype.sum_bool]; norm_num)
      ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      (by
        simp only [UnequalPatienceComputeGE.aggPatience, Fintype.sum_bool,
          ite_true]
        norm_num)
      (by
        unfold HouseholdPortfolioComputeEquilibrium.computeReturn
        norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hfund, hres, -, -⟩ :=
    StationaryPartialDepreciationComputeGE.reproduction_exact_wave4
      4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2 (1 / 4)
      (fun _ => 1) (fun _ => 1)
      (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1 / 2) (fun _ => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) eq
  let econ : ReproducingEconomy 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2)
      (1 / 2) (1 / 2) 1 1 2 (1 / 4)
      (fun _ => 1) (fun _ => 1)
      (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
      (fun _ => 1 / 2) (fun _ => 0)
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) :=
    ⟨eq, (fun b : Bool => if b then 1 else 0),
      (fun b : Bool => if b then 0 else 1 / 4),
      (fun b => by cases b <;> simp), (fun b => by cases b <;> simp),
      (fun b => by cases b <;> simp)⟩
  have hwealth : econ.wealth = (fun b : Bool => if b then 1 else 0) := rfl
  have hwedge : econ.wedge = (fun b : Bool => if b then 0 else 1 / 4) := rfl
  rw [hKstar] at hK
  rw [hCstar] at hC
  rw [hKcstar] at hKc
  have hYeq : Y 4 (1 / 2) (1 / 4) econ.eq.K 1 econ.eq.C = 16 := by
    rw [hK, hC]
    unfold Y
    rw [Real.one_rpow,
      show (4 : ℝ) * (8 : ℝ) ^ ((1 : ℝ) / 2) * 1
          * (4 : ℝ) ^ ((1 : ℝ) / 4)
        = 4 * ((8 : ℝ) ^ ((1 : ℝ) / 2) * (4 : ℝ) ^ ((1 : ℝ) / 4)) by ring,
      hprod]
    norm_num
  refine ⟨hk, hbe, hKstar, hCstar, hYstar, hKcstar, econ, hK, hC, hKc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hYeq, hK, hC] at hres
    linarith
  · rw [hK, hKc] at hfund
    linarith
  · rw [hwealth]
    norm_num
  · rw [hwedge]
    norm_num
  · rw [hwealth]
    norm_num
  · rw [hwedge]
    norm_num

/-- **Welfare, stated at its landed strength.** The compute bundle is
intratemporally welfare-optimal among feasible bundles at its
expenditure (Stage 1178, via the economy's CRRA field), and the
no-borrowing wedge accounting holds: wedges are non-negative and a
positive wedge forces zero wealth — the constrained household is
exactly the one at the borrowing bound. Intertemporal welfare along
the transition against the stationary state, and the wedge's utility
loss term, bind with Stage 1183's plans and are not claimed. -/
theorem welfare (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (econ : ReproducingEconomy A α γ uc β δ δc lam ph p σ θ
      μ φ βi x ℓ m q a) :
    (∃ e : ℝ, 0 < e ∧
      uc * CRRAComputeHouseholds.computeDemand σ θ uc e = uc * econ.eq.C ∧
      ∀ g' c', 0 < g' → 0 < c' → g' + uc * c' = e →
        CRRAComputeHouseholds.utility σ θ g' c' ≤
          CRRAComputeHouseholds.utility σ θ
            (CRRAComputeHouseholds.goodsDemand σ θ uc e)
            (CRRAComputeHouseholds.computeDemand σ θ uc e))
    ∧ (∀ i, 0 ≤ econ.wedge i)
    ∧ (∀ i, econ.wedge i ≠ 0 → econ.wealth i = 0) := by
  refine ⟨econ.eq.crra, econ.wedge_nonneg, fun i hi => ?_⟩
  have h := econ.kkt_compl i
  exact (mul_eq_zero.mp h).resolve_left hi

/-- **Boundaries (NEGATIVE bundle, by citation).** The milestone's
limits are part of the milestone: a fixed saving share is suboptimal
off the partial-depreciation policy (1177); log utility's constant
share is not generic (1178); fixed labour overstates when dividend
income idles every type (1179); ownership does not insure wage risk
and the unconstrained optimum may need debt this economy does not
supply (1180); unequal patience admits no interior stationary
ownership distribution under full sale (1181); a supplied fixed
allocation is suboptimal when returns differ (1182); stationary
reproduction above available funds is not fundable from inside (1184);
dated clearing does not imply convergence (1185); and the ownership
split is not pinned by aggregates (1146). The Stage 1183 boundary
is `no_borrowing_boundary` below. -/
theorem boundaries [Nonempty I]
    {A α γ s β δ K L C : ℝ} {σ θ e : ℝ}
    {μ φ : I → ℝ} {w : ℕ → ℝ} {m : ℕ → I → ℝ}
    {βw wH H : ℝ} {cw cc : ℕ → ℝ} {s' t' : ℕ}
    {γi : ℝ} {βi x : I → ℝ}
    {Rg Rc F salloc : ℝ}
    {uc δc lam ph savings retained : ℝ}
    {Kcst Kc0 M : ℝ}
    {q a : κ → ℝ} {σo σo' : J → ℝ} {Mt : ℝ} {k : κ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ1 : δ < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (he : 0 < e)
    (hw : ∀ t, 0 < w t) (hφ : ∀ i, 0 < φ i) (hαγ : α + γ < 1)
    (t : ℕ) (hidle : ∀ i, w t ≤ φ i * m t i)
    (hbelow : βw * wH < (1 - βw) * H)
    (hhtm : ∀ u, cc u = cw u) (hmove : cw s' ≠ cw t')
    (hγi : 0 ≤ γi) (hβi : ∀ i, 0 < βi i)
    (hx : VotedOwnership.Simplex x) (hxpos : ∀ i, 0 < x i)
    (hF : 0 < F) (hs0 : 0 < salloc) (hs1 : salloc < 1) (hne : Rg ≠ Rc)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (hbill : savings + retained
      < δ * Kstar A α γ uc β δ
        + ph * δc * Kcstar A α γ uc β δ lam ph δc)
    (hd : Kc0 ≠ Kcst)
    (hσo : ∑ j, σo j = 1) (hσo' : ∑ j, σo' j = 1) :
    ((s ≠ PartialDepreciationHouseholdSaving.saveShare α β δ K
          (Y A α γ K L C)
        → s * Y A α γ K L C + (1 - δ) * K
          ≠ β * PartialDepreciationHouseholdSaving.grossReturn
              A α γ δ K L C * K)
      ∧ PartialDepreciationHouseholdSaving.saveShare α β δ K
          (Y A α γ K L C) < α * β)
    ∧ (∃ p : ℝ, 0 < p ∧ CRRAComputeHouseholds.share σ θ p ≠ θ ∧
        CRRAComputeHouseholds.computeDemand σ θ p e ≠ θ * e / p)
    ∧ ((∀ i, TransitionDividendLabour.hours w m φ i t = 0)
        ∧ TransitionDividendLabour.labourAgg μ w m φ t = 0
        ∧ (1 : ℝ) - TransitionDividendLabour.labourAgg μ w m φ t = 1
        ∧ Y A α γ K 0 C = 0 ∧ 0 < Y A α γ K 1 C)
    ∧ (wH - (1 - βw) * (wH + H) < 0
        ∧ (1 - βw) * (wH + H) - wH = (1 - βw) * H - βw * wH
        ∧ 0 < (1 - βw) * H - βw * wH ∧ cc s' ≠ cc t')
    ∧ ((∀ i j, βi i ≠ βi j
          → ConstrainedShares.stepK γi 1 βi x ≠ x)
        ∧ (∀ i, UnequalPatienceComputeGE.aggPatience βi x < βi i
          → x i < ConstrainedShares.stepK γi 1 βi x i))
    ∧ ((∃ y, 0 ≤ y ∧ y ≤ F ∧
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F
              (salloc * F)
            < HouseholdPortfolioComputeEquilibrium.portfolioValue
              Rg Rc F y)
        ∧ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F F
            - HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F
              (salloc * F)
          = (Rg - Rc) * (1 - salloc) * F
        ∧ HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F 0
            - HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F
              (salloc * F)
          = (Rc - Rg) * salloc * F)
    ∧ ¬ FirmComputeInvestmentFunding.Funding savings retained
        (δ * Kstar A α γ uc β δ)
        (ph * δc * Kcstar A α γ uc β δ lam ph δc)
    ∧ ((∀ t, ComputeCapacityCycles.cycleK δc (2 - δc) Kcst Kc0 (t + 1)
          = (1 - δc)
              * ComputeCapacityCycles.cycleK δc (2 - δc) Kcst Kc0 t
            + ComputeCapacityCycles.cycleI δc (2 - δc) Kcst Kc0 t)
        ∧ ¬ Tendsto
            (fun t => ComputeCapacityCycles.cycleK δc (2 - δc) Kcst Kc0 t)
            atTop (𝓝 Kcst))
    ∧ (∑ j, ComputeIndustryGE.out q a Mt σo j
        = ∑ j, ComputeIndustryGE.out q a Mt σo' j) := by
  have h1177 := PartialDepreciationHouseholdSaving.fixed_share_suboptimal
    (A := A) (α := α) (γ := γ) (s := s) (β := β) (δ := δ) (K := K)
    (L := L) (C := C) hβ hβ1 hδ1 hA hK hL hC
  have h1178 := CRRAComputeHouseholds.log_not_generic (σ := σ) (θ := θ)
    (e := e) hσ hσ1 hθ0 hθ1 he
  have h1179 := TransitionDividendLabour.fixed_labour_overstates
    (μ := μ) (φ := φ) (w := w) (m := m) (A := A) (α := α) (γ := γ)
    (K := K) (C := C) hw hφ hA hK hC hαγ t hidle
  have h1180 := WorkerSavingPartialDepreciation.ownership_not_insurance
    (β := βw) (w := wH) (H := H) (cw := cw) (cc := cc) (s := s')
    (t := t') hbelow hhtm hmove
  have h1181 := UnequalPatienceComputeGE.no_interior_stationary_unequal
    (γ := γi) (β := βi) (x := x) hγi hβi hx hxpos
  have h1182 :=
    HouseholdPortfolioComputeEquilibrium.supplied_allocation_suboptimal
      (Rg := Rg) (Rc := Rc) (F := F) (s := salloc) hF hs0 hs1 hne
  have h1184 :=
    StationaryPartialDepreciationComputeGE.stationary_not_free_wave4
      A α γ uc β δ δc lam ph savings retained hsav hret hbill
  have h1185 := ComputeTransitionStability.clearing_not_stability
    (δc := δc) (Kcstar := Kcst) (Kc0 := Kc0) (M := M) hd
  have h1146 := (ComputationalOwnershipEquilibrium.owners_not_pinned
    (κ := κ) (J := J) (a := a) (q := q) (σ := σo) (σ' := σo')
    hσo hσo' Mt k).1
  exact ⟨⟨h1177.2.1, h1177.2.2⟩, h1178, h1179, h1180, h1181, h1182,
    h1184, h1185, h1146⟩

/-- **Regressions.** Full depreciation recovers Stage 1175's form at
effective patience `β / (1 - γ)`, log utility recovers the constant
share `θ`, and `γ = 0` recovers two-factor output (Stage 1184); at
`γ = 0` stationary capital is Stage 1131's `Ks`, while `C = 0` with
`γ > 0` does not recover the two-factor economy (Stage 1176) —
productive compute is essential, the exact difference from Stage
1146's undeducted accounting. -/
theorem regressions (A α β γ θ uc K C : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K) (hC : 0 < C)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (huc : 0 < uc)
    (hKeq : K = α * β * Y A α 0 K 1 C) :
    (kappa α β 1 = α * β ∧ betaEff α γ β 1 = β / (1 - γ) ∧
      CRRAComputeHouseholds.share 1 θ uc = θ ∧
      Y A α 0 K 1 C = FactorPrices.output A α K 1)
    ∧ ((Y A α 0 K 1 C = FactorPrices.output A α K 1 ∧
          K = EndogenousStationaryGE.Ks A α β)
        ∧ (Y A α γ K 1 0 = 0 ∧
            Y A α γ K 1 0 ≠ FactorPrices.output A α K 1)) :=
  ⟨StationaryPartialDepreciationComputeGE.regressions α γ β θ uc A K C
      hα hγ1 hβ hθ0 hθ1 huc hC,
    ProductiveComputeEquilibrium.regressions A α β γ K C
      hA hα hα1 hβ hK hC hγ hKeq⟩

/-- **No-borrowing boundary (Stage 1183, by citation).** The
borrowing-constraint leg this capstone carries as supplied
`wealth`/`wedge` fields: at a binding constraint the unconstrained
Euler equality is false and its plan borrows (Stage 1183
`unconstrained_euler_false`, NEGATIVE), and aggregate constrained
saving exceeds desired saving by exactly the wedge-weighted gap
(Stage 1183 `constraint_wedge`). Binding Stage 1183's equilibrium
plans to the stationary tuple above remains the named supplied
step; this theorem closes the citation, not that binding. -/
theorem no_borrowing_boundary {H : Type*} [Fintype H]
    (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (W y : H → ℝ)
    (hW : ∀ i, 0 < W i) (hy : ∀ i, 0 < y i)
    (c₀ c₁ a : ℝ) (i : H) (hbind : β * R * W i < y i) :
    (NoBorrowingComputeEquilibrium.desiredSaving β R (W i) (y i) < 0
      ∧ W i < W i
          - NoBorrowingComputeEquilibrium.desiredSaving β R (W i) (y i)
      ∧ ¬ (c₀ + a = W i ∧ c₁ = R * a + y i ∧ 0 ≤ a
          ∧ c₁ = β * R * c₀))
    ∧ ((∑ j, max 0
          (NoBorrowingComputeEquilibrium.desiredSaving β R (W j) (y j)))
        = (∑ j, NoBorrowingComputeEquilibrium.desiredSaving β R
            (W j) (y j))
          + ∑ j, max 0
            (-NoBorrowingComputeEquilibrium.desiredSaving β R
              (W j) (y j))) :=
  ⟨NoBorrowingComputeEquilibrium.unconstrained_euler_false β R
      (W i) (y i) c₀ c₁ a hβ hR (hW i) (hy i) hbind,
    (NoBorrowingComputeEquilibrium.constraint_wedge β R hβ hR W y
      hW hy).1⟩

end EndogenousReproducingEconomy

#print axioms EndogenousReproducingEconomy.endogenous_reproduction
#print axioms EndogenousReproducingEconomy.acceptance_tests
#print axioms EndogenousReproducingEconomy.dynamic_leg
#print axioms EndogenousReproducingEconomy.convergence_leg
#print axioms EndogenousReproducingEconomy.worked_example_wave4
#print axioms EndogenousReproducingEconomy.welfare
#print axioms EndogenousReproducingEconomy.boundaries
#print axioms EndogenousReproducingEconomy.regressions
#print axioms EndogenousReproducingEconomy.no_borrowing_boundary
