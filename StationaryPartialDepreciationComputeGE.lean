/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL stationary assembly. Distribution, hours and claim-price consistency are supplied. Aggregates are closed form in the parameter region. General existence and transition binding are OPEN here.
 Exact construction: savings is the goods replacement bill and retained is the compute replacement bill. Funding identity is rfl. Hours, labour aggregate, simplex and aggregate patience legs are copied from hypotheses. Budget derivation is OPEN. Joint inhabitation witness is OPEN.

-/
import StationaryProductiveComputePath
import PartialDepreciationHouseholdSaving
import CRRAComputeHouseholds
import TransitionDividendLabour
import UnequalPatienceComputeGE
import HouseholdPortfolioComputeEquilibrium

/-!
# Stationary partial-depreciation compute general equilibrium (Stage 1184)

The Wave 4 stationary state: partial depreciation of both stocks, CRRA
households, chosen labour, an unequal-patience ownership distribution,
portfolio allocation between goods capital and compute claims, and joint
clearing, all holding at one positive tuple. This is the state Stage 1185
converges to and Stage 1186 reproduces.

The aggregates are closed form. Partial depreciation changes the stationary
capital-output ratio: the Euler equation `β * (1 - δ + rent) = 1` with rent
share `α` pins `K / Y = sstar α β δ / δ` (Stage 1177 `stationary_share`),
not Stage 1175's `α * β * (1 - γ)`. Writing `kappa` for that ratio, the
Stage 1175 closed form at the *effective patience*
`betaEff = kappa / (α * (1 - γ))` has exactly `K = kappa * Y` and the
compute bill `uc * C = γ * Y`, so existence and aggregate uniqueness are
Stage 1175's, read at `betaEff`. The remaining legs are assembled, not
re-proved: joint clearing with goods investment `δ * K` (Stage 1174 form),
funding of both replacements from saving plus retained cash (Stages 1173,
1182), return equalisation (Stage 1182 `portfolio_optimal`), CRRA demand
spending the compute bill (Stage 1178 `crra_demand`), chosen hours on
dividend income aggregating to unit labour (Stage 1179 `hours_path`), and
the ownership distribution with share-weighted patience `β` (Stage 1181).

**Supplied:** parameters; the distribution primitives `μ, φ, βi, x, m, ℓ`
with chosen hours aggregating to `L = 1` (mass units) and share-weighted
patience `aggPatience βi x = β`; the compute-claim price condition
`computeReturn δc p ph = 1 / β`; input prices with `unitCost q a = uc`.
**Derived:** the full stationary tuple `(K, Kc, C, w, r, cons, savings,
retained)` and every leg below. Stages 1180 (worker saving feedback) and
1183 (borrowing constraints) are integrated but not imported here; binding is OPEN, so their legs enter only
through the supplied distribution and hours consistency, stated as
hypotheses; binding them is deferred, not claimed.

* `stationary_aggregates`: in the region `α + γ < 1`, `β ∈ (0, 1)`,
  `δ ∈ (0, 1)`, the closed form is positive, pays the compute bill, has
  `K = kappa * Y`, is firm-optimal, and satisfies the partial-depreciation
  Euler equation exactly.
* `stationary_exists` (headline): with the supplied distribution, hours,
  price and funding consistency above and `δ * kappa < 1 - γ`, a
  `Wave4Eq` exists at the closed form: joint clearing, both replacements
  funded from inside, Euler, portfolio equalisation with an interior
  optimum, CRRA-optimal spending of the compute bill, chosen hours in
  `[0, 1)` aggregating to one, simplex shares with aggregate patience
  `β`, and zero compute replacement shortfall.
* `stationary_unique_aggregates`: any positive state paying the compute
  bill with `K = kappa * Y` is the closed form. Aggregates are unique;
  the distribution is not pinned by aggregates (Stage 1181).
* `distribution_leg`: Stage 1181 at the stationary shares: an interior
  stationary distribution under full sale forces equal patience; with an
  issuance floor every stationary share is held above the floor.
* `reproduction_exact_wave4`: on any `Wave4Eq`, replacement of both
  stocks is funded from saving plus retained, consumption plus goods
  replacement plus the compute bill exhausts output (resource cost
  deducted once), factor incomes are the `1 - γ` share, and the compute
  shortfall is zero. Zero external inflow.
* `regressions`: `δ = 1` gives `kappa = α * β` and effective patience
  `β / (1 - γ)`: Stage 1175's form at that patience, *not* at `β`,
  because Stage 1175 saves out of net output and the Euler ratio is
  against gross output; `σ = 1` recovers the constant share `θ`
  (Stage 1178); `γ = 0` recovers two-factor output.
* `parameter_region_boundary`: outside the region the state fails in
  named ways: `α + γ ≥ 1` makes the wage non-positive, a replacement
  bill `δ * kappa ≥ 1 - γ` leaves no positive consumption, and any
  capital-output ratio other than `kappa` breaks the Euler equation.
* `stationary_not_free_wave4` (NEGATIVE): if saving plus retained cash
  falls short of the two replacement bills at the closed form, the state
  is not fundable from inside; scarcity of funds does not stabilise
  either stock.

* `shares_above_one_no_positive_wage_NEGATIVE` (NEGATIVE):
  dropping `α + γ < 1` kills the positive-wage leg at the
  closed-form stocks. Every other parameter hypothesis stays.

**Status: PARTIAL.** Cobb-Douglas, deterministic, conditional parameter
region, unit-labour normalisation, distribution/hours/price consistency
supplied, Stages 1180/1183 legs deferred as hypotheses. General
existence remains Stage 1244. Transition and stability are Stage 1185.

**Not claimed:** derivation of the distribution, hours aggregate or claim
price from primitives; borrowing-constraint wedges; stochastic or
growth paths; welfare optimality of the stationary state.
-/

namespace StationaryPartialDepreciationComputeGE

open Finset
open ComputeAugmentedProduction StationaryProductiveComputePath
  JointComputeFactorChoice GoodsComputeResourceConstraint
  JointGoodsLabourComputeClearing

variable {I κ : Type*} [Fintype I] [Fintype κ]

/-- The stationary capital-output ratio under partial depreciation: Stage
1177's `sstar α β δ / δ`, the ratio at which the Euler equation holds. -/
noncomputable def kappa (α β δ : ℝ) : ℝ :=
  LabourConverge.sstar α β δ / δ

/-- Effective patience: the Stage 1175 patience whose closed form has
capital-output ratio `kappa α β δ`. -/
noncomputable def betaEff (α γ β δ : ℝ) : ℝ :=
  kappa α β δ / (α * (1 - γ))

/-- Stationary goods capital, Stage 1175 closed form at `betaEff`. -/
noncomputable def Kstar (A α γ uc β δ : ℝ) : ℝ :=
  KsC A α (betaEff α γ β δ) γ uc

/-- Stationary compute services. -/
noncomputable def Cstar (A α γ uc β δ : ℝ) : ℝ :=
  Cs A α (betaEff α γ β δ) γ uc

/-- Stationary gross output at unit labour. -/
noncomputable def Ystar (A α γ uc β δ : ℝ) : ℝ :=
  Ys A α (betaEff α γ β δ) γ uc

/-- Stationary compute stock: hardware investment over total outflow `δc`. -/
noncomputable def Kcstar (A α γ uc β δ lam ph δc : ℝ) : ℝ :=
  Kcs A α (betaEff α γ β δ) γ uc lam ph δc

/-- One Wave 4 stationary equilibrium: joint clearing with goods
investment `δ * K`, both replacements funded from saving plus retained
cash, the partial-depreciation Euler equation, portfolio return
equalisation, chosen hours aggregating to unit labour, simplex ownership
shares with aggregate patience `β`, CRRA-optimal spending of the compute
bill, and zero compute replacement shortfall. -/
structure Wave4Eq (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ) where
  K : ℝ
  Kc : ℝ
  C : ℝ
  w : ℝ
  r : ℝ
  cons : ℝ
  savings : ℝ
  retained : ℝ
  K_pos : 0 < K
  Kc_pos : 0 < Kc
  C_pos : 0 < C
  cons_pos : 0 < cons
  clearing : JointClearing A α γ K 1 C w r uc cons (δ * K)
    (γ * Y A α γ K 1 C) q a
  funding : FirmComputeInvestmentFunding.Funding savings retained (δ * K)
    (ph * δc * Kc)
  euler : β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ K 1 C
    = 1
  portfolio : PartialDepreciationHouseholdSaving.grossReturn A α γ δ K 1 C
    = HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph
  hours_eq : ∀ i, ℓ i = LabourAllTypes.lopt w (m i) (φ i)
  hours_mem : ∀ i, 0 ≤ ℓ i ∧ ℓ i < 1
  labour_agg : ∑ i, μ i * ℓ i = 1
  simplex : VotedOwnership.Simplex x
  agg_patience : UnequalPatienceComputeGE.aggPatience βi x = β
  crra : ∃ e : ℝ, 0 < e ∧
    uc * CRRAComputeHouseholds.computeDemand σ θ uc e = uc * C ∧
    ∀ g' c', 0 < g' → 0 < c' → g' + uc * c' = e →
      CRRAComputeHouseholds.utility σ θ g' c' ≤
        CRRAComputeHouseholds.utility σ θ
          (CRRAComputeHouseholds.goodsDemand σ θ uc e)
          (CRRAComputeHouseholds.computeDemand σ θ uc e)
  shortfall_zero :
    ComputeReplacementPolicy.shortfall (fun _ => Kc)
      (fun _ => lam * (γ * Y A α γ K 1 C) / ph)
      (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0

/-- **The stationary aggregates.** In the parameter region the closed form
is positive, pays compute's Euler share, sits at the Euler
capital-output ratio, is firm-optimal, and satisfies
`β * (1 - δ + rent) = 1` exactly. -/
theorem stationary_aggregates (A α γ uc β δ : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc) :
    0 < Cstar A α γ uc β δ ∧ 0 < Kstar A α γ uc β δ ∧
      0 < Ystar A α γ uc β δ ∧
      uc * Cstar A α γ uc β δ = γ * Ystar A α γ uc β δ ∧
      Kstar A α γ uc β δ = kappa α β δ * Ystar A α γ uc β δ ∧
      Cstar A α γ uc β δ
        = FirmOptimalComputeDemand.Cstar A α γ (Kstar A α γ uc β δ) 1 uc ∧
      β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ) = 1 ∧
      0 < wageC A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ) ∧
      0 < rentC A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ) := by
  have hk : 0 < kappa α β δ := by
    unfold kappa
    exact div_pos (LabourConverge.sstar_pos hα hβ hβ1 hδ) hδ
  have hbe : 0 < betaEff α γ β δ := by
    unfold betaEff
    exact div_pos hk (mul_pos hα (by linarith))
  obtain ⟨hC, hK, hY, hbill, hKeq, hCstar⟩ :=
    stationary_equations A α (betaEff α γ β δ) γ uc
      hA hα hbe hγ hγ1 hαγ huc
  have hKkappa : Kstar A α γ uc β δ = kappa α β δ * Ystar A α γ uc β δ := by
    have h : α * betaEff α γ β δ * (1 - γ) = kappa α β δ := by
      unfold betaEff
      field_simp
    rw [show Kstar A α γ uc β δ
        = α * betaEff α γ β δ * (1 - γ) * Ystar A α γ uc β δ from hKeq, h]
  have heuler : β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
        (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ) = 1 := by
    have hratio : Kstar A α γ uc β δ
          / Y A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ)
        = LabourConverge.sstar α β δ / δ := by
      rw [show Y A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ)
          = Ystar A α γ uc β δ from rfl, hKkappa]
      exact mul_div_cancel_right₀ _ hY.ne'
    exact (PartialDepreciationHouseholdSaving.stationary_share
      (A := A) (α := α) (γ := γ) (β := β) (δ := δ)
      (K := Kstar A α γ uc β δ) (L := 1) (C := Cstar A α γ uc β δ)
      hβ hβ1 hδ hδ1 hA hα hK one_pos hC).2.mpr hratio
  obtain ⟨hrent, hwage, -⟩ :=
    prices_pos A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ)
      hα hγ hαγ hA hK one_pos hC
  exact ⟨hC, hK, hY, hbill, hKkappa, hCstar, heuler, hwage, hrent⟩

/-- **Headline: a Wave 4 stationary equilibrium exists** at the closed
form, given distribution, hours, claim-price and input-price consistency
and the consumption region `δ * kappa < 1 - γ`. Every leg holds
simultaneously. Several legs are copied from supplied consistency hypotheses, and funding amounts are set equal to replacement bills. -/
theorem stationary_exists [Nonempty I] (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc)
    (hδc : 0 < δc) (_hδc1 : δc < 1) (hlam : 0 < lam) (hph : 0 < ph)
    (hqa : unitCost q a = uc)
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
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ eq : Wave4Eq A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a,
      eq.K = Kstar A α γ uc β δ ∧ eq.C = Cstar A α γ uc β δ ∧
      eq.Kc = Kcstar A α γ uc β δ lam ph δc ∧
      ∃ x0 : ℝ, 0 < x0 ∧ x0 < eq.savings + eq.retained ∧
        ∀ y, 0 ≤ y → y ≤ eq.savings + eq.retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                eq.K 1 eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (eq.savings + eq.retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn A α γ δ
                eq.K 1 eq.C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph)
              (eq.savings + eq.retained) x0 := by
  obtain ⟨hC, hK, hY, hbill, hKkappa, hCstar, heuler, hwage, -⟩ :=
    stationary_aggregates A α γ uc β δ hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc
  set K := Kstar A α γ uc β δ with hKdef
  set C := Cstar A α γ uc β δ with hCdef
  set Yv := Ystar A α γ uc β δ with hYdef
  have hYeq : Yv = Y A α γ K 1 C := rfl
  have hKc : 0 < Kcstar A α γ uc β δ lam ph δc := by
    unfold Kcstar Kcs
    exact div_pos (div_pos (mul_pos hlam (mul_pos hγ hY)) hph) hδc
  have hcons : 0 < (1 - γ) * Yv - δ * K := by
    rw [hKkappa]
    have h := mul_lt_mul_of_pos_right hcons_region hY
    nlinarith [h]
  have hclear : JointClearing A α γ K 1 C
      (wageC A α γ K 1 C) (rentC A α γ K 1 C) uc
      ((1 - γ) * Yv - δ * K) (δ * K) (γ * Y A α γ K 1 C) q a := by
    refine ⟨⟨hcons.le, by positivity, ?_⟩, rfl, rfl, hqa.symm, ?_, hCstar⟩
    · unfold resourceCostOf
      rw [hqa]
      show (1 - γ) * Yv - δ * K + δ * K + uc * C = Y A α γ K 1 C
      rw [← hYeq]
      linarith [hbill]
    · rw [← hYeq]
      exact hbill
  have hfund : FirmComputeInvestmentFunding.Funding (δ * K)
      (ph * δc * Kcstar A α γ uc β δ lam ph δc) (δ * K)
      (ph * δc * Kcstar A α γ uc β δ lam ph δc) :=
    ⟨rfl, by positivity, by positivity⟩
  have hport : PartialDepreciationHouseholdSaving.grossReturn A α γ δ K 1 C
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc p ph := by
    rw [hprice]
    field_simp
    linarith [heuler]
  have hhours_mem : ∀ i, 0 ≤ ℓ i ∧ ℓ i < 1 := by
    intro i
    have h := (TransitionDividendLabour.hours_path
      (μ := μ) (φ := φ)
      (w := fun _ => wageC A α γ K 1 C) (m := fun _ i => m i)
      (fun _ => hwage) (fun _ i => hm i) hφ (fun i => (hμ i).le) 0).2.1 i
    rwa [show TransitionDividendLabour.hours
        (fun _ => wageC A α γ K 1 C) (fun _ i => m i) φ i 0 = ℓ i from
      (hℓ i).symm] at h
  have hshare : 0 < CRRAComputeHouseholds.share σ θ uc := by
    unfold CRRAComputeHouseholds.share CRRAComputeHouseholds.denom
    positivity
  have hcrra : ∃ e : ℝ, 0 < e ∧
      uc * CRRAComputeHouseholds.computeDemand σ θ uc e = uc * C ∧
      ∀ g' c', 0 < g' → 0 < c' → g' + uc * c' = e →
        CRRAComputeHouseholds.utility σ θ g' c' ≤
          CRRAComputeHouseholds.utility σ θ
            (CRRAComputeHouseholds.goodsDemand σ θ uc e)
            (CRRAComputeHouseholds.computeDemand σ θ uc e) := by
    refine ⟨uc * C / CRRAComputeHouseholds.share σ θ uc,
      div_pos (mul_pos huc hC) hshare, ?_, ?_⟩
    · have h := (CRRAComputeHouseholds.crra_demand (σ := σ) (θ := θ)
        (p := uc) (e := uc * C / CRRAComputeHouseholds.share σ θ uc)
        hσ hσ1 hθ0 hθ1 huc (div_pos (mul_pos huc hC) hshare)).2.2.2.1
      rw [h]
      field_simp
    · exact (CRRAComputeHouseholds.crra_demand (σ := σ) (θ := θ)
        (p := uc) (e := uc * C / CRRAComputeHouseholds.share σ θ uc)
        hσ hσ1 hθ0 hθ1 huc (div_pos (mul_pos huc hC) hshare)).2.2.2.2
  have hshort : ComputeReplacementPolicy.shortfall
      (fun _ => Kcstar A α γ uc β δ lam ph δc)
      (fun _ => lam * (γ * Y A α γ K 1 C) / ph)
      (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 := by
    have h := (compute_reproduction A α (betaEff α γ β δ) γ uc lam ph
      δc 0 0 hph (by simpa using hδc) 0).2.1
    have h2 : ComputeReplacementPolicy.shortfall
        (fun _ => Kcstar A α γ uc β δ lam ph δc)
        (fun _ => lam * (γ * Ystar A α γ uc β δ) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 := by
      simpa only [Kcstar, Ystar, add_zero] using h
    exact h2
  refine ⟨⟨K, Kcstar A α γ uc β δ lam ph δc, C,
    wageC A α γ K 1 C, rentC A α γ K 1 C, (1 - γ) * Yv - δ * K,
    δ * K, ph * δc * Kcstar A α γ uc β δ lam ph δc,
    hK, hKc, hC, hcons, hclear, hfund, heuler, hport,
    hℓ, hhours_mem, hlab, hx, hagg, hcrra, hshort⟩,
    rfl, rfl, rfl, ?_⟩
  have hF : 0 < δ * K + ph * δc * Kcstar A α γ uc β δ lam ph δc := by
    positivity
  exact (HouseholdPortfolioComputeEquilibrium.portfolio_optimal
    A α γ δ K 1 C δc p ph
    (δ * K + ph * δc * Kcstar A α γ uc β δ lam ph δc) hF).2 hport

/-- **Stationary aggregates are unique.** Any positive state paying the
compute bill at the Euler capital-output ratio is the closed form. The
distribution is not pinned by this: see `distribution_leg`. -/
theorem stationary_unique_aggregates (A α γ uc β δ K C : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (_hδ1 : δ < 1) (huc : 0 < uc)
    (hK : 0 < K) (hC : 0 < C)
    (hbill : uc * C = γ * Y A α γ K 1 C)
    (hKeq : K = kappa α β δ * Y A α γ K 1 C) :
    K = Kstar A α γ uc β δ ∧ C = Cstar A α γ uc β δ := by
  have hk : 0 < kappa α β δ := by
    unfold kappa
    exact div_pos (LabourConverge.sstar_pos hα hβ hβ1 hδ) hδ
  have hbe : 0 < betaEff α γ β δ := by
    unfold betaEff
    exact div_pos hk (mul_pos hα (by linarith))
  have hKeq' : K = α * betaEff α γ β δ * (1 - γ) * Y A α γ K 1 C := by
    have h : α * betaEff α γ β δ * (1 - γ) = kappa α β δ := by
      unfold betaEff
      field_simp
    rw [h]
    exact hKeq
  exact stationary_unique A α (betaEff α γ β δ) γ uc K C
    hA hα hbe hγ hγ1 hαγ huc hK hC hbill hKeq'

/-- **The distribution leg (Stage 1181).** Under full sale an interior
stationary ownership distribution forces equal patience; with an issuance
floor every stationary share sits above the floor. Aggregates do not
choose between these: the issuance rule does. -/
theorem distribution_leg [Nonempty I] {γi lamI : ℝ} {βi x : I → ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lamI) (hl1 : lamI ≤ 1)
    (hβi : ∀ i, 0 < βi i) (hx : VotedOwnership.Simplex x) :
    (lamI = 1 → (∀ i, 0 < x i) →
        (ConstrainedShares.stepK γi lamI βi x = x ↔ ∀ i j, βi i = βi j)) ∧
      (ConstrainedShares.stepK γi lamI βi x = x → 0 < γi → lamI < 1 →
        ∀ i, (1 - lamI) * γi / (Fintype.card I : ℝ) / (1 + γi) ≤ x i ∧
          0 < x i) := by
  obtain ⟨h1, -, h3⟩ := UnequalPatienceComputeGE.stationary_distribution
    (γ := γi) (lam := lamI) (β := βi) (x := x) hγi hl0 hl1 hβi hx
  exact ⟨h1, h3⟩

/-- **Reproduction identities at stated funding fields.** On any Wave 4
equilibrium both replacement bills equal saving plus retained cash,
consumption plus goods replacement plus the compute bill exhausts output
with the resource cost deducted once, factor incomes are the `1 - γ`
share of output, and compute replacement shortfall is zero. -/
theorem reproduction_exact_wave4 (A α γ uc β δ δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ < 1) (huc : 0 < uc)
    (eq : Wave4Eq A α γ uc β δ δc lam ph p σ θ μ φ βi x ℓ m q a) :
    δ * eq.K + ph * δc * eq.Kc = eq.savings + eq.retained ∧
      eq.cons + δ * eq.K + uc * eq.C = Y A α γ eq.K 1 eq.C ∧
      eq.w * 1 + eq.r * eq.K = (1 - γ) * Y A α γ eq.K 1 eq.C ∧
      ComputeReplacementPolicy.shortfall (fun _ => eq.Kc)
        (fun _ => lam * (γ * Y A α γ eq.K 1 eq.C) / ph)
        (fun _ => δc) (fun _ => 0) (fun _ => 0) 0 = 0 := by
  obtain ⟨-, hnet, -, -, -⟩ :=
    joint_clearing_consistent A α γ eq.K 1 eq.C eq.w eq.r uc eq.cons
      (δ * eq.K) (γ * Y A α γ eq.K 1 eq.C) q a
      hA eq.K_pos one_pos hγ hγ1 huc eq.clearing
  have hexh := eq.clearing.goods.exhausts
  unfold resourceCostOf at hexh
  rw [← eq.clearing.price_cost] at hexh
  have hfactor : eq.w * 1 + eq.r * eq.K
      = (1 - γ) * Y A α γ eq.K 1 eq.C := by
    obtain ⟨h1, h2, -⟩ :=
      factor_shares A α γ eq.K 1 eq.C eq.K_pos one_pos eq.C_pos
    rw [eq.clearing.labour, eq.clearing.capital]
    linarith [h1, h2]
  exact ⟨eq.funding.identity, by linarith [hexh], hfactor,
    eq.shortfall_zero⟩

/-- **Regressions.** Full depreciation: `kappa = α * β`, effective
patience `β / (1 - γ)` (Stage 1175's form at that patience; the ratio
differs from Stage 1175's because that stage saves out of net output).
Log utility: the CRRA share is the constant `θ`. No productive compute:
output is the two-factor form behind Stage A1's resources identity. -/
theorem regressions (α γ β θ uc A K C : ℝ)
    (hα : 0 < α) (hγ1 : γ < 1) (hβ : 0 < β)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (huc : 0 < uc) (hC : 0 < C) :
    kappa α β 1 = α * β ∧ betaEff α γ β 1 = β / (1 - γ) ∧
      CRRAComputeHouseholds.share 1 θ uc = θ ∧
      Y A α 0 K 1 C = FactorPrices.output A α K 1 := by
  have hk : kappa α β 1 = α * β := by
    unfold kappa LabourConverge.sstar
    field_simp
    ring
  refine ⟨hk, ?_, (CRRAComputeHouseholds.log_recovers (θ := θ) (p := uc)
    (e := 1) hθ0 hθ1 huc one_pos).1,
    recovers_factor_prices A α K 1 C hC⟩
  unfold betaEff
  rw [hk]
  field_simp

/-- **The parameter-region boundary.** Each region condition is necessary
in a named way: `α + γ ≥ 1` kills the wage; a goods replacement bill at
or above the net-of-compute share leaves no positive consumption; and
the Euler equation holds only at the ratio `kappa`. -/
theorem parameter_region_boundary (A α γ β δ K C cons : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hK : 0 < K) (hC : 0 < C) :
    (1 ≤ α + γ → wageC A α γ K 1 C ≤ 0) ∧
      (cons + δ * K + γ * Y A α γ K 1 C = Y A α γ K 1 C →
        K = kappa α β δ * Y A α γ K 1 C →
        1 - γ ≤ δ * kappa α β δ → cons ≤ 0) ∧
      (β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ K 1 C
          = 1 → K = kappa α β δ * Y A α γ K 1 C) := by
  have hY : 0 < Y A α γ K 1 C := output_pos A α γ K 1 C hA hK one_pos hC
  refine ⟨fun hαγ =>
    (wage_share_boundary A α γ K C hK hC hαγ hY).2, ?_, ?_⟩
  · intro hres hKeq hbill
    have h := mul_le_mul_of_nonneg_right hbill hY.le
    nlinarith [h, hres, hKeq]
  · intro heuler
    have hratio := (PartialDepreciationHouseholdSaving.stationary_share
      (A := A) (α := α) (γ := γ) (β := β) (δ := δ)
      (K := K) (L := 1) (C := C)
      hβ hβ1 hδ hδ1 hA hα hK one_pos hC).2.mp heuler
    unfold kappa
    rw [← hratio]
    field_simp

/-- **Stationary is not free (NEGATIVE).** If saving plus retained cash
falls short of the two replacement bills at the closed form, no funding
identity from inside the economy exists at those funds: the state cannot
reproduce itself, however the split between saving and retained is
chosen. -/
theorem stationary_not_free_wave4 (A α γ uc β δ δc lam ph
    savings retained : ℝ)
    (_hsav : 0 ≤ savings) (_hret : 0 ≤ retained)
    (hbill : savings + retained
      < δ * Kstar A α γ uc β δ
        + ph * δc * Kcstar A α γ uc β δ lam ph δc) :
    ¬ FirmComputeInvestmentFunding.Funding savings retained
      (δ * Kstar A α γ uc β δ)
      (ph * δc * Kcstar A α γ uc β δ lam ph δc) := by
  intro hfund
  rw [hfund.identity] at hbill
  exact absurd hbill (not_lt_of_ge le_rfl)

/-- **NEGATIVE: factor shares at or above one kill the wage.**
`stationary_aggregates` needs the share hypothesis
`hαγ : α + γ < 1` for its positive-wage leg. Every other
parameter hypothesis is retained. The closed-form stocks stay
positive. At `1 ≤ α + γ` the wage at those stocks is not
positive. -/
theorem shares_above_one_no_positive_wage_NEGATIVE
    (A α γ uc β δ : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : 1 ≤ α + γ) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc) :
    wageC A α γ (Kstar A α γ uc β δ) 1 (Cstar A α γ uc β δ) ≤ 0 ∧
    ¬ 0 < wageC A α γ (Kstar A α γ uc β δ) 1
      (Cstar A α γ uc β δ) := by
  have hk : 0 < kappa α β δ := by
    unfold kappa
    exact div_pos (LabourConverge.sstar_pos hα hβ hβ1 hδ) hδ
  have hbe : 0 < betaEff α γ β δ := by
    unfold betaEff
    exact div_pos hk (mul_pos hα (by linarith))
  have hratio : 0 < ratio α (betaEff α γ β δ) γ uc := by
    unfold ratio
    exact div_pos
      (mul_pos (mul_pos (mul_pos hα hbe) (by linarith)) huc) hγ
  have hC : 0 < Cstar A α γ uc β δ := by
    unfold Cstar Cs
    apply Real.rpow_pos_of_pos
    exact div_pos
      (mul_pos (mul_pos hγ hA) (Real.rpow_pos_of_pos hratio α)) huc
  have hK : 0 < Kstar A α γ uc β δ := by
    unfold Kstar KsC
    exact mul_pos hratio hC
  have hw := (parameter_region_boundary A α γ β δ
    (Kstar A α γ uc β δ) (Cstar A α γ uc β δ) 0
    hα hβ hβ1 hδ hδ1 hA hK hC).1 hαγ
  exact ⟨hw, not_lt_of_ge hw⟩

end StationaryPartialDepreciationComputeGE

#print axioms StationaryPartialDepreciationComputeGE.stationary_aggregates
#print axioms StationaryPartialDepreciationComputeGE.stationary_exists
#print axioms StationaryPartialDepreciationComputeGE.stationary_unique_aggregates
#print axioms StationaryPartialDepreciationComputeGE.distribution_leg
#print axioms StationaryPartialDepreciationComputeGE.reproduction_exact_wave4
#print axioms StationaryPartialDepreciationComputeGE.regressions
#print axioms StationaryPartialDepreciationComputeGE.parameter_region_boundary
#print axioms StationaryPartialDepreciationComputeGE.stationary_not_free_wave4
#print axioms StationaryPartialDepreciationComputeGE.shares_above_one_no_positive_wage_NEGATIVE
