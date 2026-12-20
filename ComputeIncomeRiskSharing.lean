/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RiskSharingContracts
import ConvexOrderRiskSharing
import StochasticExistence
import ExpectedWelfare
import CorrelatedComputeShockLaw
import StochasticComputeSolvency
import CRRAComputeHouseholds
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Compute income risk sharing (Stage 1194)

Wave 5 puts the Stage 1186 reproducing economy under finite-state shocks.
The retained NEGATIVE line of the wave is that ownership shares do not
insure wage risk: a household paid a state-contingent wage consumes a
state-contingent amount, and linear dividends move with the same shocks
that move wages. This stage proves what *would* share the risk —
state-contingent transfers and nonlinear default-free contracts: and
where the boundary lies: aggregate risk cannot be shared away, and a
guaranteed floor is funded statewise or not at all.

Quantifier discipline (wave rule): contract statements are *statewise*
(every shock state), welfare comparisons are *in expectation* under a
supplied law, and no almost-sure claim is made anywhere; Wave 5 has no
measure on histories. Dividends are never phrased as insurance.

**Supplied:** the household income process (wage plus dividend by
state; the general theorems take it as supplied, and
`wage_bill_risk_sharing_on_stochGE` binds the aggregate wage bill to a
Stage 1193 economy), the law `μ` / state weights `π`, utilities and curvatures,
contract weights, the reserve path. **Derived:** the Borch condition,
nonlinear-over-linear dominance for household income, the insurability
criterion, the convex-order/Jensen welfare ranking, floor capacity, and
the two NEGATIVE boundaries. Nothing about the shock law is derived.

* `borch_compute_income` (statewise): at an interior state of an optimal
  default-free sharing of aggregate compute-economy income, marginal
  utilities are proportional across the two sides of the contract
  (Stage 853 `borch_wilson_default_free_foc`, aggregate income as the
  revenue process).
* `nonlinear_dominates_linear_income` (in expectation): with dispersed
  positive aggregate income and distinct CRRA curvatures, a default-free
  nonlinear contract strictly Pareto-dominates linear equity sharing of
  household income (Stage 853
  `hetero_crra_nonlinear_dominates_linear` instantiated).
* `wage_risk_insurable_only_contingently` (headline, statewise + in
  expectation): wage risk is removed exactly by transfers that move
  against the wage state. The transfer `τ s = c₀ - w s` makes consumption
  constant and covaries non-positively with the wage (Stage 1189 `cov`;
  the covariance is minus the wage variance). Conversely any transfer
  that holds consumption constant across two states must differ across
  them by minus the wage difference, and any state-independent
  (share-only) transfer leaves consumption state-dependent whenever the
  wage is. This is the exact complement of the retained NEGATIVE:
  shares are not insurance, contingent contracts are, within aggregate
  feasibility.
* `convex_order_ranking` (in expectation): a shared allocation whose law
  is convex-order smaller than the unshared law at equal mean is weakly
  preferred by every concave utility (Stage 862
  `concave_utility_prefers_convex_order_smaller`; the convex-order
  relation between the two laws is supplied, not constructed from the
  transfer rule), and the Jensen gap (Stage 450 `expected_jensen`) signs
  the welfare cost of unshared risk for a single household.
* `floor_capacity` (statewise): a guaranteed income floor `F` is
  delivered with zero default exactly within worst-state resources:
  `F ≤ X s + B s` in every state gives exact payout (Stage 853
  `reserve_backed_floor_zero_default`), while `X s₀ + B s₀ < F` in one
  state gives a strict shortfall there (Stage 853
  `reserve_floor_capacity_boundary`). Expected funding does not fund the
  floor: the two-state example is solvent in expectation in the Stage
  1192 sense (`ExpectedSolvent`) and short in the bad state.
* `log_benchmark` (in expectation): with log households and a common
  belief, proportional-to-shares sharing is efficient (Stage 1046
  `equilibrium_efficient`). The proportional rule is the log knife-edge,
  not the general optimum: at curvature `σ ≠ 1` some price already moves
  the optimal share off `θ` (Stage 1178 `log_not_generic`).
* `aggregate_risk_unshareable` (NEGATIVE, statewise): balanced transfers
  reallocate, they do not remove: total consumption equals aggregate
  income in every state, so if aggregate income is lower in one state
  than another, some household consumes less there. Risk sharing is not
  risk removal.
* `linear_equity_not_insurance` (NEGATIVE, in expectation + statewise):
  linear share payouts covary with the dividend pool at rate `β`
  (Stage 1189 `cov` scaling), the signed two-state example has strictly
  positive wage–dividend covariance, and when wages and dividends rise
  together the consumption gap across states strictly exceeds the wage
  gap: equity income amplifies rather than hedges wage risk.
* `wage_bill_risk_sharing_on_stochGE` (composition): the aggregate
  wage bill of a Stage 1193 economy, read at the constant history of
  each state, is the wage share of output by Stage 1193 clearing.
  The headline insurability criterion is then applied to that wage
  bill process. A contingent transfer makes wage bill plus transfer
  constant. A state-independent transfer does not.
* `constant_income_no_risk` (regression): constant income with zero
  transfers gives constant consumption: the deterministic Stage 1186
  economy is the degenerate case of this one.

**Built on.** Stage 853 (`IsDefaultFree`,
`borch_wilson_default_free_foc`, `hetero_crra_nonlinear_dominates_linear`,
`reserve_backed_floor_zero_default`, `reserve_floor_capacity_boundary`),
Stage 862 (`IsConvexOrderLe`,
`concave_utility_prefers_convex_order_smaller`), Stage 1046
(`equilibrium_efficient`), Stage 450 (`expected_jensen`), Stage 1189
(`cov`), Stage 1192 (`ExpectedSolvent`), Stage 1178 (`log_not_generic`),
Stage 1193 (`StochGE`, `outPath`, `clearing_every_history`). The
general insurability criterion is stated for an arbitrary wage
process. The composition theorem instantiates it at the Stage 1193
aggregate wage bill. The household wage and dividend split is not
derived here.

**Status: PARTIAL.** Contract characterisation given the income process:
existence of the optimal contract is assumed in the Borch leg (the
first-order condition at an interior optimum), the convex-order relation
between shared and unshared laws is supplied rather than derived from
the transfer rule, and equilibrium formation of the contract market is
Wave 6. The two-party contract of Stage 853 is applied to aggregate
income; the many-household Borch system is not separately derived.

**Not claimed.** That dividends insure wages (the opposite is proved);
that aggregate risk can be diversified away inside the economy; any
almost-sure statement; any number about a real economy.
-/

namespace ComputeIncomeRiskSharing

open Finset MeasureTheory
open scoped BigOperators

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- Household income by state: wage plus dividend, supplied as a process.
The household split is supplied. The aggregate wage bill is bound to
Stage 1193 in `wage_bill_risk_sharing_on_stochGE`. -/
def Income (S ι : Type*) := ι → S → ℝ

/-- A state-contingent transfer rule. -/
def Transfer (S ι : Type*) := ι → S → ℝ

/-- Budget balance *statewise*: transfers sum to zero in every state, not
merely in expectation. No law enters the definition. -/
def Balanced (τ : Transfer S ι) : Prop :=
  ∀ s, ∑ i, τ i s = 0

/-- **Borch condition for compute-economy income (statewise).** At an
interior state `s` of an optimal default-free sharing `φ` of aggregate
income `Y`, marginal utilities are proportional across the two sides of
the contract, with factor `lw`. Stage 853
`borch_wilson_default_free_foc` with aggregate income as revenue. -/
theorem borch_compute_income [DecidableEq S] (π Y φ : S → ℝ)
    (uI mI uO mO : ℝ → ℝ) (wI wO lw : ℝ)
    (hopt : ∀ φ' : S → ℝ, RiskSharingContracts.IsDefaultFree Finset.univ Y φ' →
      RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ' r)
          + lw * RiskSharingContracts.EU Finset.univ π uO (fun r => wO + Y r - φ' r)
        ≤ RiskSharingContracts.EU Finset.univ π uI (fun r => wI + φ r)
          + lw * RiskSharingContracts.EU Finset.univ π uO (fun r => wO + Y r - φ r))
    (hφ : RiskSharingContracts.IsDefaultFree Finset.univ Y φ)
    {s : S} (hπs : 0 < π s) (hlo : 0 < φ s) (hhi : φ s < Y s)
    (huI : HasDerivAt uI (mI (wI + φ s)) (wI + φ s))
    (huO : HasDerivAt uO (mO (wO + Y s - φ s)) (wO + Y s - φ s)) :
    mI (wI + φ s) = lw * mO (wO + Y s - φ s) :=
  RiskSharingContracts.borch_wilson_default_free_foc (s := Finset.univ)
    (π := π) (X := Y) (φ := φ) (uI := uI) (mI := mI) (uO := uO) (mO := mO)
    (wI := wI) (wO := wO) (lw := lw) hopt hφ (d := s) (Finset.mem_univ s)
    hπs hlo hhi huI huO

/-- **Nonlinear contracts dominate linear equity sharing of household
income (in expectation).** Dispersed positive aggregate income and
distinct CRRA curvatures: some default-free nonlinear contract strictly
Pareto-dominates the linear share rule `(β Y, (1 - β) Y)`. Stage 853
`hetero_crra_nonlinear_dominates_linear` instantiated at aggregate
income. -/
theorem nonlinear_dominates_linear_income [DecidableEq S] (π Y : S → ℝ)
    (hY : ∀ s, 0 ≤ Y s) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hπ₁ : 0 < π s₁) (hπ₂ : 0 < π s₂) (hY₁ : 0 < Y s₁) (hY₂ : 0 < Y s₂)
    (hYne : Y s₁ ≠ Y s₂)
    (uI uO : ℝ → ℝ) (σI σO : ℝ) (hσne : σI ≠ σO)
    (huI : ∀ c : ℝ, 0 < c → HasDerivAt uI (c ^ (-σI)) c)
    (huO : ∀ c : ℝ, 0 < c → HasDerivAt uO (c ^ (-σO)) c) :
    ∃ φ : S → ℝ, RiskSharingContracts.IsDefaultFree Finset.univ Y φ ∧
      RiskSharingContracts.EU Finset.univ π uI (fun s => β * Y s)
        < RiskSharingContracts.EU Finset.univ π uI φ ∧
      RiskSharingContracts.EU Finset.univ π uO (fun s => (1 - β) * Y s)
        < RiskSharingContracts.EU Finset.univ π uO (fun s => Y s - φ s) :=
  RiskSharingContracts.hetero_crra_nonlinear_dominates_linear
    (s := Finset.univ) (π := π) (X := Y) (fun d _ => hY d) (β := β) hβ0 hβ1
    (d₁ := s₁) (d₂ := s₂) (Finset.mem_univ s₁) (Finset.mem_univ s₂) hne
    hπ₁ hπ₂ hY₁ hY₂ hYne uI uO σI σO hσne huI huO

/-- **Wage risk is insurable only contingently (headline).** For a wage
process `w` under a law `μ`:
1. the state-contingent transfer `τ s = c₀ - w s` makes consumption
   constant, and its covariance with the wage is minus the wage variance,
   hence non-positive (Stage 1189 `cov`);
2. any transfer holding consumption constant across two states must
   differ across them by minus the wage difference: contingency is
   necessary, not a design choice;
3. any state-independent (share-only) transfer leaves consumption
   different across states where the wage differs.
Shares are not insurance; contingent contracts are, within aggregate
feasibility (`aggregate_risk_unshareable`). -/
theorem wage_risk_insurable_only_contingently (μ w : S → ℝ)
    (hμ : MarkovStationary.Law μ) (c₀ : ℝ) :
    (∀ s, w s + (c₀ - w s) = c₀) ∧
    CorrelatedComputeShockLaw.cov μ w (fun s => c₀ - w s)
      = (∑ s, μ s * w s) ^ 2 - ∑ s, μ s * w s ^ 2 ∧
    CorrelatedComputeShockLaw.cov μ w (fun s => c₀ - w s) ≤ 0 ∧
    (∀ τ : S → ℝ, ∀ s₁ s₂ : S, w s₁ + τ s₁ = w s₂ + τ s₂ →
      τ s₁ - τ s₂ = w s₂ - w s₁) ∧
    (∀ (τ : S → ℝ) (t : ℝ), (∀ s, τ s = t) →
      ∀ s₁ s₂ : S, w s₁ ≠ w s₂ → w s₁ + τ s₁ ≠ w s₂ + τ s₂) := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hvar : (∑ s, μ s * w s) ^ 2 ≤ ∑ s, μ s * w s ^ 2 := by
    have hnn : 0 ≤ ∑ s, μ s * (w s - ∑ r, μ r * w r) ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hμ0 s) (sq_nonneg _)
    have hexp : ∑ s, μ s * (w s - ∑ r, μ r * w r) ^ 2
        = (∑ s, μ s * w s ^ 2) - (∑ s, μ s * w s) ^ 2 := by
      have hterm : ∀ s : S, μ s * (w s - ∑ r, μ r * w r) ^ 2
          = μ s * w s ^ 2 - (2 * ∑ r, μ r * w r) * (μ s * w s)
            + (∑ r, μ r * w r) ^ 2 * μ s := fun s => by ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1]
      ring
    linarith
  have hcov : CorrelatedComputeShockLaw.cov μ w (fun s => c₀ - w s)
      = (∑ s, μ s * w s) ^ 2 - ∑ s, μ s * w s ^ 2 := by
    have h1 : ∑ s, μ s * w s * (c₀ - w s)
        = c₀ * (∑ s, μ s * w s) - ∑ s, μ s * w s ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h2 : ∑ s, μ s * (c₀ - w s) = c₀ - ∑ s, μ s * w s := by
      have hterm : ∀ s : S, μ s * (c₀ - w s) = c₀ * μ s - μ s * w s :=
        fun s => by ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib,
        ← Finset.mul_sum, hμ1, mul_one]
    unfold CorrelatedComputeShockLaw.cov
    rw [h1, h2]
    ring
  refine ⟨fun s => by ring, hcov, by rw [hcov]; linarith,
    fun τ s₁ s₂ h => by linarith, fun τ t hτ s₁ s₂ hw hcon => ?_⟩
  rw [hτ s₁, hτ s₂] at hcon
  exact hw (by linarith)

/-- **Convex-order ranking and the Jensen cost of unshared risk (in
expectation).** If the shared allocation's law `μs` is convex-order
smaller than the unshared law `μu` (supplied relation), every concave
utility weakly prefers sharing at equal mean (Stage 862); and for one
household, expected utility of state-contingent consumption is at most
utility of mean consumption (Stage 450 `expected_jensen`), so the gap is
the signed welfare cost of bearing the risk unshared. -/
theorem convex_order_ranking {μs μu : MeasureTheory.Measure ℝ}
    (hord : ConvexOrderRiskSharing.IsConvexOrderLe μs μu)
    {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u)
    (huμs : MeasureTheory.Integrable u μs)
    (huμu : MeasureTheory.Integrable u μu)
    (π c : S → ℝ) (hπ0 : ∀ s, 0 ≤ π s) (hπ : ∑ s, π s = 1) :
    ((∫ x, x ∂μs) = ∫ x, x ∂μu) ∧ (∫ x, u x ∂μu ≤ ∫ x, u x ∂μs) ∧
    ∑ s, π s * u (c s) ≤ u (∑ s, π s * c s) := by
  obtain ⟨hmean, hpref⟩ :=
    ConvexOrderRiskSharing.concave_utility_prefers_convex_order_smaller
      (μ := μs) (ν := μu) hord (u := u) hu huμs huμu
  exact ⟨hmean, hpref,
    ExpectedWelfare.expected_jensen (Sh := S) u hu π hπ0 hπ c⟩

/-- **Floor capacity (statewise).** A guaranteed floor `F` against
aggregate income `Y` plus funded reserve `B`:
1. `F ≤ Y s + B s` in every state delivers exact payout `F` with zero
   default (Stage 853 `reserve_backed_floor_zero_default`);
2. `Y s₀ + B s₀ < F` in one state gives a strict shortfall there
   (Stage 853 `reserve_floor_capacity_boundary`);
3. expected funding does not fund the floor: a two-state example solvent
   in expectation (Stage 1192 `ExpectedSolvent`) with a strict shortfall
   in the bad state. The floor is funded statewise or not at all. -/
theorem floor_capacity (Y B : S → ℝ)
    (hY : ∀ s, 0 ≤ Y s) (hB : ∀ s, 0 ≤ B s) {F : ℝ} (hF0 : 0 ≤ F) :
    ((∀ s, F ≤ Y s + B s) →
      (∀ s, min F (Y s + B s) = F) ∧
      (∀ s, 0 ≤ min F (Y s + B s) ∧ min F (Y s + B s) ≤ Y s + B s)) ∧
    (∀ s₀ : S, Y s₀ + B s₀ < F →
      min F (Y s₀ + B s₀) = Y s₀ + B s₀ ∧ 0 < F - min F (Y s₀ + B s₀)) ∧
    (StochasticComputeSolvency.ExpectedSolvent (fun _ : Fin 2 => 1 / 2)
        (fun s => (if s = 0 then (0 : ℝ) else 10) + 0 - 4) ∧
      (if (0 : Fin 2) = 0 then (0 : ℝ) else 10) + 0 < 4) := by
  refine ⟨fun hcov => ?_, fun s₀ hshort => ?_, ?_⟩
  · have h := RiskSharingContracts.reserve_backed_floor_zero_default
      (s := Finset.univ) (X := Y) (B := B)
      (fun s _ => hY s) (fun s _ => hB s) (F := F) hF0
      (fun s _ => hcov s)
    exact ⟨fun s => h.1 s (Finset.mem_univ s),
      fun s => h.2.1 s (Finset.mem_univ s)⟩
  · exact RiskSharingContracts.reserve_floor_capacity_boundary
      (s := Finset.univ) (X := Y) (B := B) (F := F) (d₀ := s₀)
      (Finset.mem_univ s₀) hshort
  · constructor
    · unfold StochasticComputeSolvency.ExpectedSolvent
      norm_num [Fin.sum_univ_two]
    · norm_num

/-- **Log benchmark (in expectation).** Log households with a common
belief: proportional-to-shares sharing of aggregate income is efficient
(Stage 1046 `equilibrium_efficient`). And it is a knife-edge: at CRRA
curvature `σ ≠ 1` some price moves the optimal expenditure share off the
taste share `θ` (Stage 1178 `log_not_generic`), so proportional sharing
is the log case, not the general optimum. -/
theorem log_benchmark {θ : ι → ℝ} {π Y : S → ℝ} {c : S → ι → ℝ}
    (hθ0 : ∀ i, 0 < θ i) (hθ : ∑ i, θ i = 1) (hπ : ∀ s, 0 ≤ π s)
    (hY0 : ∀ s, 0 < Y s) (hc : ∀ s i, 0 < c s i)
    (hY : ∀ s, ∑ i, c s i = Y s)
    {σ θt e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθt0 : 0 < θt)
    (hθt1 : θt < 1) (he : 0 < e) :
    (∑ s, π s * ∑ i, θ i * Real.log (c s i)
      ≤ ∑ s, π s * ∑ i, θ i * Real.log (θ i * Y s)) ∧
    ∃ p : ℝ, 0 < p ∧ CRRAComputeHouseholds.share σ θt p ≠ θt ∧
      CRRAComputeHouseholds.computeDemand σ θt p e ≠ θt * e / p :=
  ⟨StochasticExistence.equilibrium_efficient (θ := θ) (π := π) (Y := Y)
      (c := c) hθ0 hθ hπ hY0 hc hY,
    CRRAComputeHouseholds.log_not_generic (σ := σ) (θ := θt) (e := e)
      hσ hσ1 hθt0 hθt1 he⟩

omit [Fintype S] in
/-- **Aggregate risk is unshareable (NEGATIVE, statewise).** Balanced
transfers reallocate aggregate income, they do not remove its risk:
total consumption equals aggregate income in every state, and if
aggregate income is lower in state `s₁` than in `s₂`, some household
consumes strictly less in `s₁`. -/
theorem aggregate_risk_unshareable (y : Income S ι) (τ : Transfer S ι)
    (hτ : Balanced τ) :
    (∀ s, ∑ i, (y i s + τ i s) = ∑ i, y i s) ∧
    ∀ s₁ s₂ : S, ∑ i, y i s₁ < ∑ i, y i s₂ →
      ∃ i, y i s₁ + τ i s₁ < y i s₂ + τ i s₂ := by
  have htot : ∀ s, ∑ i, (y i s + τ i s) = ∑ i, y i s := by
    intro s
    rw [Finset.sum_add_distrib, hτ s, add_zero]
  refine ⟨htot, fun s₁ s₂ hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsum : ∑ i, (y i s₂ + τ i s₂) ≤ ∑ i, (y i s₁ + τ i s₁) :=
    Finset.sum_le_sum fun i _ => hcon i
  rw [htot s₁, htot s₂] at hsum
  linarith

/-- **Linear equity is not insurance (NEGATIVE).** Linear share payouts
covary with the dividend pool at rate `β` (Stage 1189 `cov` scaling);
the signed two-state example has strictly positive wage–dividend
covariance; and when wages and dividends both rise across states, the
consumption gap strictly exceeds the wage gap. Equity income can
amplify wage risk rather than hedge it. -/
theorem linear_equity_not_insurance (μ w D : S → ℝ) (β : ℝ) :
    CorrelatedComputeShockLaw.cov μ w (fun s => β * D s)
      = β * CorrelatedComputeShockLaw.cov μ w D ∧
    0 < CorrelatedComputeShockLaw.cov (fun _ : Fin 2 => 1 / 2)
      (fun s => if s = 0 then (0 : ℝ) else 2)
      (fun s => if s = 0 then (0 : ℝ) else 2) ∧
    ∀ s₁ s₂ : S, 0 < β → D s₁ < D s₂ →
      w s₂ - w s₁ < (w s₂ + β * D s₂) - (w s₁ + β * D s₁) := by
  have hscale : CorrelatedComputeShockLaw.cov μ w (fun s => β * D s)
      = β * CorrelatedComputeShockLaw.cov μ w D := by
    have h1 : ∑ s, μ s * w s * (β * D s) = β * ∑ s, μ s * w s * D s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h2 : ∑ s, μ s * (β * D s) = β * ∑ s, μ s * D s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    unfold CorrelatedComputeShockLaw.cov
    rw [h1, h2]
    ring
  refine ⟨hscale, ?_, fun s₁ s₂ hβ hD => by nlinarith [mul_pos hβ (sub_pos.2 hD)]⟩
  unfold CorrelatedComputeShockLaw.cov
  norm_num [Fin.sum_univ_two]

omit [Fintype S] in
/-- **Constant income, no risk (regression).** State-independent income
with zero transfers gives state-independent consumption and is balanced:
the deterministic economy is the degenerate case of the sharing problem. -/
theorem constant_income_no_risk (y₀ : ι → ℝ) :
    Balanced (fun _ _ => 0 : Transfer S ι) ∧
    ∀ i s₁ s₂, (fun _ _ => y₀ i : Income S ι) i s₁
      + (fun _ _ => 0 : Transfer S ι) i s₁
      = (fun _ _ => y₀ i : Income S ι) i s₂
        + (fun _ _ => 0 : Transfer S ι) i s₂ := by
  refine ⟨fun s => Finset.sum_eq_zero fun i _ => rfl, fun i s₁ s₂ => rfl⟩

/-- Aggregate wage bill of a Stage 1193 economy in state `s`. The
stocks are read at the constant history of `s` at date zero. -/
noncomputable def wageBillOfStochGE
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    (s : S) : ℝ :=
  ComputeAugmentedProduction.wageC (E.tech.A s) E.α E.γ
      (E.K (fun _ => s) 0) (E.L (fun _ => s) 0) (E.C (fun _ => s) 0)
    * E.L (fun _ => s) 0

/-- **Wage risk sharing on the Stage 1193 wage bill (composition).**
Stage 1193 `clearing_every_history` gives the wage bill as the wage
share of output in each state. The headline
`wage_risk_insurable_only_contingently` is applied to that same wage
bill process. The contingent transfer makes wage bill plus transfer
constant. Its covariance with the wage bill is minus the wage bill
variance, hence non-positive. A state-independent transfer leaves
the sum state-dependent wherever the wage bill differs. -/
theorem wage_bill_risk_sharing_on_stochGE
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ) (c₀ : ℝ) :
    (∀ s, wageBillOfStochGE E s
      = (1 - E.α - E.γ)
          * StochasticWorkerOwnerGEPartialDepreciation.outPath
            E (fun _ => s) 0) ∧
    (∀ s, wageBillOfStochGE E s + (c₀ - wageBillOfStochGE E s) = c₀) ∧
    CorrelatedComputeShockLaw.cov μ (wageBillOfStochGE E)
        (fun s => c₀ - wageBillOfStochGE E s)
      = (∑ s, μ s * wageBillOfStochGE E s) ^ 2
        - ∑ s, μ s * wageBillOfStochGE E s ^ 2 ∧
    CorrelatedComputeShockLaw.cov μ (wageBillOfStochGE E)
        (fun s => c₀ - wageBillOfStochGE E s) ≤ 0 ∧
    ∀ (τ : S → ℝ) (t : ℝ), (∀ s, τ s = t) →
      ∀ s₁ s₂ : S, wageBillOfStochGE E s₁ ≠ wageBillOfStochGE E s₂ →
        wageBillOfStochGE E s₁ + τ s₁
          ≠ wageBillOfStochGE E s₂ + τ s₂ := by
  have hclear :=
    StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
      E hθ0 hθ1 hp hK hL hC
  have hshare :=
    wage_risk_insurable_only_contingently μ (wageBillOfStochGE E) hμ c₀
  exact ⟨fun s => (hclear.1 (fun _ => s) 0).2.1, hshare.1, hshare.2.1,
    hshare.2.2.1, hshare.2.2.2.2⟩

end ComputeIncomeRiskSharing

#print axioms ComputeIncomeRiskSharing.borch_compute_income
#print axioms ComputeIncomeRiskSharing.nonlinear_dominates_linear_income
#print axioms ComputeIncomeRiskSharing.wage_risk_insurable_only_contingently
#print axioms ComputeIncomeRiskSharing.convex_order_ranking
#print axioms ComputeIncomeRiskSharing.floor_capacity
#print axioms ComputeIncomeRiskSharing.log_benchmark
#print axioms ComputeIncomeRiskSharing.aggregate_risk_unshareable
#print axioms ComputeIncomeRiskSharing.linear_equity_not_insurance
#print axioms ComputeIncomeRiskSharing.constant_income_no_risk
#print axioms ComputeIncomeRiskSharing.wageBillOfStochGE
#print axioms ComputeIncomeRiskSharing.wage_bill_risk_sharing_on_stochGE
