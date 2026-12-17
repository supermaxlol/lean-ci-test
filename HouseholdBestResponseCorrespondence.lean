/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdComputeDemand
import CRRAComputeHouseholds
import HouseholdPortfolioComputeEquilibrium
import NoBorrowingComputeEquilibrium
import PartialDepreciationHouseholdSaving
import JointHouseholdSaving
import ComputationalOwnershipEquilibrium
import ComputeFeasibleStateInvariant

/-!
# Household best-response correspondence (Stage 1240)

Wave 10 assembles an existence argument, and existence arguments run
on correspondences: set-valued best responses with proved
nonemptiness, convex values and closed graph on truncated domains.
The household side previously had demand *functions* and optimality
*predicates* — Stage 1172 `HouseholdDemand` with uniqueness in the
log case, Stage 1178 CRRA optimality without uniqueness, Stage 1182
the linear portfolio value whose optimum is a corner or the whole
interval, Stage 1183 the no-borrowing truncation — but no
set-valued household map. This stage builds the four household
correspondences Stage 1242 must assemble and Stage 1244 must solve:
intratemporal demand (log and CRRA), portfolio split, and saving.
Topology is proved directly, in one lineage; no maximum-theorem
machinery is imported, because the explicit forms make the direct
proofs shorter than the citation plumbing.

One encoding correction is forced by the base. Stage 1172
`HouseholdDemand` requires `0 < g` but only `0 ≤ c`, and in Lean
`Real.log 0 = 0`, so the corner bundle `(e, 0)` can satisfy the
predicate: at `θ = 1/2`, `p = e = 1` its utility is `0`, above the
interior optimum's `log (1/2)`. The unrestricted predicate set is
therefore not the singleton the uniqueness leg of `demand_derived`
suggests — uniqueness there is stated only against strictly
positive bundles. `householdDemandBR` is accordingly the
*interior* best-response set, with `0 < c` as an explicit clause;
`demandBR_corner_artefact` exhibits the corner membership that
forces the clause. The corner is a convention artefact, not an
economic optimum, and Stage 1244 needs the interior set: a
two-point value is not convex.

The same honesty applies at `σ = 1` on the CRRA side. Stage 1178
`utility 1 θ g c` divides by `1 - σ = 0`, so it is identically zero
and every positive budget bundle is optimal for it; the CRRA
best-response set at `σ = 1` is the whole budget segment, not the
log singleton. What `log_recovers` proves — the explicit demands
coincide and lie in the log best-response set — is what is stated.
CRRA uniqueness for `σ ≠ 1` is not claimed anywhere in the base
and is not claimed here: membership, budget exhaustion and the
share price-response sign are the proved content, and the missing
strict-concavity uniqueness is named as an open leg.

**Supplied:** taste `θ`, curvature `σ`, patience `β`, expenditure
`e`, returns `Rg`, `Rc`, `R`, funds `F`, and the price box
`Set.Icc pmin pmax` with `0 < pmin`. Stage 1238's `PriceBox` is
imported and bound in `householdDemandBR_on_priceBox`: at one
shared truncation the Stage 1238 stock/share/price projection is
nonempty, compact and convex, and household demand on that same
price box is the singleton with budget exhaustion and continuity.
The binding is proved, not asserted by matching interval shapes.
Expenditure and returns are parameters whose endogeneity Stages
1242/1244 must close — supplied here, never hidden. **Derived:**
the four correspondences, singleton/interval characterisations,
continuity on the truncated domains, closed graph of the portfolio
map, budget exhaustion, and the boundary failures.

**Results.**

* `householdDemandBR_singleton_continuous`: for `0 < θ < 1` and
  price in the box, the interior demand best response is the
  singleton Stage 1172 demand, budget-exhausting with compute
  spending `θ * e`; the selection is continuous in `(p, e)` on
  box × positive expenditure (new proof, `θ * e / p` form); summed
  over Stage 1130 households at expenditure `con i` every household
  bundle lies in its best-response set and aggregate spending is
  Stage 1146's `M t = θ * (1 - α * β) * Yp t` (Stage 1172
  `aggregate_spending` cited).
* `householdDemandBR_on_priceBox` (composition with Stage 1238):
  for a truncation with non-negative stock caps and
  `0 < pmin ≤ pmax` and interior taste, Stage 1238
  `feasible_nonempty_compact_convex`, applied at its concrete
  valid witness parameters, gives the nonempty, compact, convex
  stock/share/price projection ending in `PriceBox tr`; at every
  price in that same `PriceBox tr` and positive expenditure the
  household best response is the singleton Stage 1172 demand,
  budget-exhausting with compute spending `θ * e`, and the demand
  selection is continuous on `PriceBox tr ×ˢ Set.Ioi 0`. One
  shared truncation object carries both conclusions.
* `crraDemandBR_membership`: for `σ ≠ 1` the explicit Stage 1178
  demands lie in the CRRA best-response set, exhaust the budget
  and spend the share `share σ θ p`; the share falls in price iff
  `σ < 1` and rises iff `σ > 1` (Stage 1178
  `compute_share_price_response`); at `σ = 1` the share is `θ` and
  the explicit demand lies in the log best-response set (Stage
  1178 `log_recovers`). Uniqueness is not claimed.
* `portfolioBR_interval`: the portfolio best response is `{F}`,
  `{0}` or the whole `Set.Icc 0 F` according as `Rc ⋚ Rg` (Stage
  1182 `corner_characterisation`); hence nonempty and convex, with
  closed graph in `(Rg, Rc)` proved directly for the
  interval-valued map; an interior split is optimal iff returns
  equalise, which is the equation Stage 1242 must solve.
* `savingBR_continuous`: the CRRA saving share is continuous in
  the gross return on `R ≥ Rmin > 0` (rpow form, new proof); the
  Euler identification in both Stage 1178 (`euler_crra`) and
  Stage 1177 (`euler_partial`, dated gross return) forms; the
  no-borrowing truncation `max 0 (desiredSaving …)` is continuous
  in wealth with the Stage 1183 wedge sign characterisation — the
  constrained saving selection is still a well-behaved
  correspondence, constraint stated.
* `demandBR_empty_full_taste` (NEGATIVE): at `θ = 1` the demand
  best response is empty (Stage 1172 `corner_full_taste`) —
  nonemptiness fails at the taste boundary, so Stage 1244 needs
  `θ < 1` or a corner regime, named.
* `household_demand_no_zero_price_extension` (NEGATIVE): compute
  demand is unbounded as price falls to zero at positive taste and
  expenditure, so no continuous extension to `p = 0` exists; on
  the price box it is bounded by `θ * e / pmin`. The box is
  load-bearing on the household side, mirroring Stage 1239.
* `portfolio_split_unpinned_at_equal_returns` (NEGATIVE): at
  `Rg = Rc` every split is optimal, so funding composition is not
  identified from returns alone (feeds Stage 1245).
* `demandBR_corner_artefact`: the corner bundle `(1, 0)` satisfies
  Stage 1172 `HouseholdDemand` at `θ = 1/2`, `p = e = 1` under the
  `Real.log 0 = 0` convention, is excluded from the interior
  best-response set by its positivity clause, and the interior
  demand `(1/2, 1/2)` lies in it. This is why the clause exists.

**Built on.** Stage 1172 (`HouseholdDemand`, `demand_derived`,
`goodsDemand`, `computeDemand`, `aggregate_spending`,
`corner_full_taste`), Stage 1178 (`crra_demand`, `log_recovers`,
`share`, `savingShare`, `euler_crra`,
`compute_share_price_response`), Stage 1182 (`portfolioValue`,
`corner_characterisation`), Stage 1183 (`wedge`, `desiredSaving`),
Stage 1177 (`grossReturn`, `policyCons`, `policyWealth`,
`euler_partial`), Stage 1130 (`Households`, `con`, `Yp`), Stage
1146 (`M`); Stage 1238 (`Truncation`, `PriceBox`, `shareSet`,
`feasible_nonempty_compact_convex`, applied at the concrete valid
witness parameters of Stage 1237). Stage 1172 and Stage 1178 demand names collide at
different arities and are qualified throughout.

**Status: PARTIAL.** Correspondences and their properties on
truncated domains only. CRRA uniqueness is open; expenditure and
return endogeneity are deferred to Stages 1242/1244; the price box
is supplied, and both boundary failures (empty best response at
full taste, blow-up at zero price) show the truncation hypotheses
cannot be dropped.

**Not claimed.** Any equilibrium or existence theorem, CRRA demand
uniqueness, continuity at `p = 0` or `θ = 1`, any number about a
real economy.
-/

noncomputable section

namespace HouseholdBestResponseCorrespondence

open Filter Topology
open scoped BigOperators

/-- Interior household demand best response at taste `θ`, compute
price `p` and expenditure `e`: Stage 1172 optimal bundles with
strictly positive compute consumption. The positivity clause is
load-bearing — without it the corner `(e, 0)` can satisfy
`HouseholdDemand` under the `Real.log 0 = 0` convention
(`demandBR_corner_artefact`). -/
def householdDemandBR (θ p e : ℝ) : Set (ℝ × ℝ) :=
  {gc | HouseholdComputeDemand.HouseholdDemand θ p e gc.1 gc.2 ∧ 0 < gc.2}

#print axioms HouseholdBestResponseCorrespondence.householdDemandBR

/-- CRRA household demand best response at curvature `σ`, taste
`θ`, price `p` and expenditure `e`: positive budget bundles optimal
for Stage 1178 utility. Membership of the explicit demand is
proved; uniqueness is not claimed, and at `σ = 1` the utility is
identically zero so the set is the whole positive budget segment. -/
def crraDemandBR (σ θ p e : ℝ) : Set (ℝ × ℝ) :=
  {gc | gc.1 + p * gc.2 = e ∧ 0 < gc.1 ∧ 0 < gc.2 ∧
    ∀ g' c', 0 < g' → 0 < c' → g' + p * c' = e →
      CRRAComputeHouseholds.utility σ θ g' c' ≤
        CRRAComputeHouseholds.utility σ θ gc.1 gc.2}

#print axioms HouseholdBestResponseCorrespondence.crraDemandBR

/-- Portfolio best response: splits `x` of funds `F` with `x` in
goods capital at gross return `Rg` and `F - x` in compute claims
at gross return `Rc`, maximising Stage 1182 `portfolioValue` over
the feasible interval. Linear value: a corner, or everything. -/
def portfolioBR (Rg Rc F : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ F ∧ ∀ y, 0 ≤ y → y ≤ F →
    HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F y ≤
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc F x}

#print axioms HouseholdBestResponseCorrespondence.portfolioBR

/-- Saving best response at curvature `σ`, patience `β` and sure
gross return `R`: the singleton Stage 1178 saving share. A
function, carried as a correspondence so Stage 1242 assembles one
kind of object. -/
def savingBR (σ β R : ℝ) : Set ℝ :=
  {CRRAComputeHouseholds.savingShare σ β R}

#print axioms HouseholdBestResponseCorrespondence.savingBR

/-- **Log demand best response is a singleton, continuously.**
For interior taste and price in the box the interior best response
is exactly Stage 1172 demand, budget-exhausting; the selection is
continuous in price and expenditure on the truncated domain; and
aggregated over Stage 1130 households it is Stage 1146 spending. -/
theorem householdDemandBR_singleton_continuous {θ pmin pmax : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hpmin : 0 < pmin) :
    (∀ p e, p ∈ Set.Icc pmin pmax → 0 < e →
      householdDemandBR θ p e =
          {(HouseholdComputeDemand.goodsDemand θ e,
            HouseholdComputeDemand.computeDemand θ p e)} ∧
        HouseholdComputeDemand.goodsDemand θ e +
            p * HouseholdComputeDemand.computeDemand θ p e = e ∧
        p * HouseholdComputeDemand.computeDemand θ p e = θ * e) ∧
    ContinuousOn
      (fun pe : ℝ × ℝ =>
        (HouseholdComputeDemand.goodsDemand θ pe.2,
          HouseholdComputeDemand.computeDemand θ pe.1 pe.2))
      (Set.Icc pmin pmax ×ˢ Set.Ioi 0) ∧
    ∀ {ι : Type*} [Fintype ι] {A α β K0 : ℝ},
      0 < A → 0 < α → 0 < β → 0 < K0 →
      ∀ p, p ∈ Set.Icc pmin pmax →
        ∀ (h : JointHouseholdSaving.Households ι K0) (t : ℕ),
          (∀ i, 0 < JointHouseholdSaving.con A α β K0 h i t) →
          (∀ i, (HouseholdComputeDemand.goodsDemand θ
                (JointHouseholdSaving.con A α β K0 h i t),
              HouseholdComputeDemand.computeDemand θ p
                (JointHouseholdSaving.con A α β K0 h i t)) ∈
            householdDemandBR θ p
              (JointHouseholdSaving.con A α β K0 h i t)) ∧
          ∑ i, p * HouseholdComputeDemand.computeDemand θ p
              (JointHouseholdSaving.con A α β K0 h i t) =
            ComputationalOwnershipEquilibrium.M A α β K0 θ h t ∧
          ∑ i, HouseholdComputeDemand.computeDemand θ p
              (JointHouseholdSaving.con A α β K0 h i t) =
            ComputationalOwnershipEquilibrium.M A α β K0 θ h t / p ∧
          ComputationalOwnershipEquilibrium.M A α β K0 θ h t =
            θ * (1 - α * β) * JointHouseholdSaving.Yp A α β K0 t := by
  refine ⟨fun p e hp he => ?_, ?_, ?_⟩
  · have hp' : 0 < p := lt_of_lt_of_le hpmin hp.1
    have hd := HouseholdComputeDemand.demand_derived (θ := θ) (p := p)
      (e := e) hθ0 hθ1 hp' he
    refine ⟨Set.Subset.antisymm (fun gc hgc => ?_) (fun gc hgc => ?_),
      hd.1.budget, hd.2.2.1⟩
    · obtain ⟨hdem, hcpos⟩ := hgc
      have huniq := hd.2.2.2 gc.1 gc.2 hdem.g_pos hcpos hdem.budget
        (hdem.optimal _ _ hd.1.g_pos hd.2.1 hd.1.budget)
      exact Set.mem_singleton_iff.mpr (Prod.ext huniq.1 huniq.2)
    · rw [Set.mem_singleton_iff] at hgc
      subst hgc
      exact ⟨hd.1, hd.2.1⟩
  · apply ContinuousOn.prodMk
    · show ContinuousOn (fun pe : ℝ × ℝ => (1 - θ) * pe.2) _
      exact continuousOn_const.mul continuous_snd.continuousOn
    · show ContinuousOn (fun pe : ℝ × ℝ => θ * pe.2 / pe.1) _
      exact (continuousOn_const.mul continuous_snd.continuousOn).div
        continuous_fst.continuousOn
        (fun pe hpe => ne_of_gt (lt_of_lt_of_le hpmin hpe.1.1))
  · intro ι _ A α β K0 hA hα hβ hK0 p hp h t hcon
    have hp' : 0 < p := lt_of_lt_of_le hpmin hp.1
    have hagg := HouseholdComputeDemand.aggregate_spending (ι := ι)
      (A := A) (α := α) (β := β) (K0 := K0) hA hα hβ hK0 hθ0 hθ1 hp'
      h t hcon
    refine ⟨fun i => ⟨hagg.1 i, ?_⟩, hagg.2.1, hagg.2.2.1, hagg.2.2.2⟩
    show 0 < HouseholdComputeDemand.computeDemand θ p
      (JointHouseholdSaving.con A α β K0 h i t)
    unfold HouseholdComputeDemand.computeDemand
    exact div_pos (mul_pos hθ0 (hcon i)) hp'

#print axioms HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous

/-- **Composition with Stage 1238: household demand on the feasible
price box.** At one shared truncation `tr` with non-negative stock
caps and a positive price floor, Stage 1238
`feasible_nonempty_compact_convex` (applied at the concrete valid
witness parameters, so its validity hypothesis is discharged, not
supplied) gives the nonempty, compact, convex stock/share/price
projection whose price coordinate is `PriceBox tr`. On that same
price box, `householdDemandBR_singleton_continuous` gives the
singleton interior demand at every boxed price and positive
expenditure, budget exhaustion with compute spending `θ * e`, and
continuity of the demand selection on `PriceBox tr ×ˢ Set.Ioi 0`.
The hypotheses are satisfiable, for example at
`tr = ⟨8, 4, 1 / 2, 2⟩` with `θ = 1 / 2`. Whether the box binds at
a solution is not claimed, and CRRA uniqueness remains open. -/
theorem householdDemandBR_on_priceBox
    (tr : ComputeFeasibleStateInvariant.Truncation) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hKmax : 0 ≤ tr.Kmax)
    (hKcmax : 0 ≤ tr.Kcmax) (hpmin : 0 < tr.pmin)
    (hp : tr.pmin ≤ tr.pmax) :
    (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr).Nonempty ∧
    IsCompact (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
    Convex ℝ (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
    (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr, ∀ e, 0 < e →
      householdDemandBR θ p e =
          {(HouseholdComputeDemand.goodsDemand θ e,
            HouseholdComputeDemand.computeDemand θ p e)} ∧
        HouseholdComputeDemand.goodsDemand θ e +
            p * HouseholdComputeDemand.computeDemand θ p e = e ∧
        p * HouseholdComputeDemand.computeDemand θ p e = θ * e) ∧
    ContinuousOn
      (fun pe : ℝ × ℝ =>
        (HouseholdComputeDemand.goodsDemand θ pe.2,
          HouseholdComputeDemand.computeDemand θ pe.1 pe.2))
      (ComputeFeasibleStateInvariant.PriceBox tr ×ˢ Set.Ioi 0) := by
  have hfeas :=
    ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex
      (P := Unit) DynamicComputeEquilibriumState.witnessParamsFin1
      DynamicComputeEquilibriumState.witnessParamsFin1_valid tr
      hKmax hKcmax hpmin hp
  have hdem := householdDemandBR_singleton_continuous.{0} (θ := θ)
    (pmin := tr.pmin) (pmax := tr.pmax) hθ0 hθ1 hpmin
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun p hpbox e he => ?_,
    hdem.2.1⟩
  have hp' : p ∈ Set.Icc tr.pmin tr.pmax := hpbox
  exact hdem.1 p e hp' he

#print axioms HouseholdBestResponseCorrespondence.householdDemandBR_on_priceBox

/-- **CRRA demand lies in the best-response set; uniqueness open.**
For `σ ≠ 1` the explicit Stage 1178 demand is optimal and
budget-exhausting, the expenditure share responds to price with
the sign of `σ - 1`, and at `σ = 1` the explicit demand is the log
demand inside the log best-response set. No singleton claim is
made for the CRRA set. -/
theorem crraDemandBR_membership {σ θ p e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p) (he : 0 < e) :
    (CRRAComputeHouseholds.goodsDemand σ θ p e,
        CRRAComputeHouseholds.computeDemand σ θ p e) ∈
        crraDemandBR σ θ p e ∧
      CRRAComputeHouseholds.goodsDemand σ θ p e +
          p * CRRAComputeHouseholds.computeDemand σ θ p e = e ∧
      p * CRRAComputeHouseholds.computeDemand σ θ p e =
        CRRAComputeHouseholds.share σ θ p * e ∧
      (∀ p₁ p₂, 0 < p₁ → 0 < p₂ → p₁ < p₂ →
        (σ < 1 → CRRAComputeHouseholds.share σ θ p₂ <
            CRRAComputeHouseholds.share σ θ p₁) ∧
        (1 < σ → CRRAComputeHouseholds.share σ θ p₁ <
            CRRAComputeHouseholds.share σ θ p₂) ∧
        (σ = 1 → CRRAComputeHouseholds.share σ θ p₁ =
            CRRAComputeHouseholds.share σ θ p₂)) ∧
      CRRAComputeHouseholds.share 1 θ p = θ ∧
      (CRRAComputeHouseholds.goodsDemand 1 θ p e,
          CRRAComputeHouseholds.computeDemand 1 θ p e) ∈
        householdDemandBR θ p e := by
  have hcrra := CRRAComputeHouseholds.crra_demand (σ := σ) (θ := θ)
    (p := p) (e := e) hσ hσ1 hθ0 hθ1 hp he
  have hlog := CRRAComputeHouseholds.log_recovers (θ := θ) (p := p)
    (e := e) hθ0 hθ1 hp he
  refine ⟨⟨hcrra.1, hcrra.2.1, hcrra.2.2.1, hcrra.2.2.2.2⟩, hcrra.1,
    hcrra.2.2.2.1,
    fun p₁ p₂ hp₁ hp₂ hlt =>
      CRRAComputeHouseholds.compute_share_price_response (σ := σ)
        (θ := θ) (p₁ := p₁) (p₂ := p₂) hσ hθ0 hθ1 hp₁ hp₂ hlt,
    hlog.1, ⟨hlog.2.2.2.1, ?_⟩⟩
  show 0 < CRRAComputeHouseholds.computeDemand 1 θ p e
  rw [hlog.2.2.1]
  unfold HouseholdComputeDemand.computeDemand
  exact div_pos (mul_pos hθ0 he) hp

#print axioms HouseholdBestResponseCorrespondence.crraDemandBR_membership

/-- **Portfolio best response is a corner or the whole interval.**
According as the compute return exceeds, falls short of, or equals
the goods return, the best response is `{0}`, `{F}` or
`Set.Icc 0 F`; hence nonempty and convex, with closed graph in the
returns; an interior split is optimal iff returns equalise. -/
theorem portfolioBR_interval {Rg Rc F : ℝ} (hF : 0 ≤ F) :
    (Rc < Rg → portfolioBR Rg Rc F = {F}) ∧
    (Rg < Rc → portfolioBR Rg Rc F = {0}) ∧
    (Rg = Rc → portfolioBR Rg Rc F = Set.Icc 0 F) ∧
    (portfolioBR Rg Rc F).Nonempty ∧
    Convex ℝ (portfolioBR Rg Rc F) ∧
    (∀ (Rg' Rc' x' : ℕ → ℝ) (Rg₀ Rc₀ x₀ : ℝ),
      Tendsto Rg' atTop (𝓝 Rg₀) → Tendsto Rc' atTop (𝓝 Rc₀) →
      (∀ n, x' n ∈ portfolioBR (Rg' n) (Rc' n) F) →
      Tendsto x' atTop (𝓝 x₀) → x₀ ∈ portfolioBR Rg₀ Rc₀ F) ∧
    (0 < F → ((∃ x ∈ portfolioBR Rg Rc F, 0 < x ∧ x < F) ↔ Rg = Rc)) := by
  have hcc := HouseholdPortfolioComputeEquilibrium.corner_characterisation
    Rg Rc F 0 0
  have hid : ∀ a b u v : ℝ,
      HouseholdPortfolioComputeEquilibrium.portfolioValue a b F u -
          HouseholdPortfolioComputeEquilibrium.portfolioValue a b F v =
        (a - b) * (u - v) := fun a b u v => by
    unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
    ring
  have hF' : Rc < Rg → portfolioBR Rg Rc F = {F} := fun h =>
    Set.Subset.antisymm
      (fun x hx => by
        obtain ⟨hx0, hxF, hopt⟩ := hx
        have hle := (hcc.2.1 h x hx0 hxF).1
        have hge := hopt F hF le_rfl
        exact Set.mem_singleton_iff.mpr
          ((hcc.2.1 h x hx0 hxF).2 (le_antisymm hle hge)))
      (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hF, le_rfl, fun y hy0 hyF => (hcc.2.1 h y hy0 hyF).1⟩)
  have h0' : Rg < Rc → portfolioBR Rg Rc F = {0} := fun h =>
    Set.Subset.antisymm
      (fun x hx => by
        obtain ⟨hx0, hxF, hopt⟩ := hx
        have hle := (hcc.1 h x hx0 hxF).1
        have hge := hopt 0 le_rfl hF
        exact Set.mem_singleton_iff.mpr
          ((hcc.1 h x hx0 hxF).2 (le_antisymm hle hge)))
      (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨le_rfl, hF, fun y hy0 hyF => (hcc.1 h y hy0 hyF).1⟩)
  have hIcc : Rg = Rc → portfolioBR Rg Rc F = Set.Icc 0 F := fun h =>
    Set.Subset.antisymm
      (fun x hx => ⟨hx.1, hx.2.1⟩)
      (fun x hx => ⟨hx.1, hx.2, fun y _ _ =>
        le_of_eq (by
          have hdiff := hid Rg Rc y x
          rw [h, sub_self, zero_mul] at hdiff
          rw [h]
          linarith)⟩)
  refine ⟨hF', h0', hIcc, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy Rg Rc with h | h | h
    · rw [h0' h]
      exact ⟨0, Set.mem_singleton 0⟩
    · rw [hIcc h]
      exact ⟨0, ⟨le_rfl, hF⟩⟩
    · rw [hF' h]
      exact ⟨F, Set.mem_singleton F⟩
  · rcases lt_trichotomy Rg Rc with h | h | h
    · rw [h0' h]
      exact convex_singleton 0
    · rw [hIcc h]
      exact convex_Icc 0 F
    · rw [hF' h]
      exact convex_singleton F
  · intro Rg' Rc' x' Rg₀ Rc₀ x₀ hRg hRc hx hxlim
    have hx0 : 0 ≤ x₀ :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hxlim
        (fun n => (hx n).1)
    have hxF : x₀ ≤ F :=
      le_of_tendsto_of_tendsto' hxlim tendsto_const_nhds
        (fun n => (hx n).2.1)
    refine ⟨hx0, hxF, fun y hy0 hyF => ?_⟩
    have hle : ∀ n, (Rg' n - Rc' n) * (y - x' n) ≤ 0 := fun n => by
      have hopt := (hx n).2.2 y hy0 hyF
      have hdiff := hid (Rg' n) (Rc' n) y (x' n)
      linarith
    have hlim : Tendsto (fun n => (Rg' n - Rc' n) * (y - x' n))
        atTop (𝓝 ((Rg₀ - Rc₀) * (y - x₀))) :=
      (hRg.sub hRc).mul (tendsto_const_nhds.sub hxlim)
    have hlimle : (Rg₀ - Rc₀) * (y - x₀) ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hle
    have hdiff := hid Rg₀ Rc₀ y x₀
    linarith
  · intro hFpos
    constructor
    · rintro ⟨x, hx, hx0, hxF⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [h0' h] at hx
        rw [Set.mem_singleton_iff] at hx
        linarith
      · rw [hF' h] at hx
        rw [Set.mem_singleton_iff] at hx
        linarith
    · intro heq
      exact ⟨F / 2, by rw [hIcc heq]; exact ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩

#print axioms HouseholdBestResponseCorrespondence.portfolioBR_interval

/-- **Saving best response is continuous; Euler and wedge forms.**
The CRRA saving share is continuous in the gross return above any
positive floor; consumption growth is pinned by the Euler equation
in Stage 1178 form and by Stage 1177's dated gross return; the
no-borrowing truncation is continuous in wealth and its wedge is
non-negative exactly on the constrained region, with the Stage
1183 exact shortfall identity. -/
theorem savingBR_continuous {σ β Rmin : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hRmin : 0 < Rmin) :
    ContinuousOn (fun R => CRRAComputeHouseholds.savingShare σ β R)
        (Set.Ici Rmin) ∧
      (∀ R, savingBR σ β R = {CRRAComputeHouseholds.savingShare σ β R}) ∧
      (∀ x y R, 0 < R → 0 < x → 0 < y →
        (x ^ (-σ) = β * R * y ^ (-σ) ↔
          y = (β * R) ^ (1 / σ) * x)) ∧
      (∀ A α γ δ a0 : ℝ, ∀ L C : ℕ → ℝ, ∀ t : ℕ,
        PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0
            L C (t + 1) =
          β * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
              (PartialDepreciationHouseholdSaving.policyWealth
                A α γ β δ a0 L C t) (L t) (C t) *
            PartialDepreciationHouseholdSaving.policyCons A α γ β δ
              a0 L C t) ∧
      (∀ R y, 0 < R →
        Continuous (fun W =>
          max 0 (NoBorrowingComputeEquilibrium.desiredSaving β R W y))) ∧
      (∀ R W y, 0 < R → 0 < W → 0 < y → β * R * W ≤ y →
        0 ≤ NoBorrowingComputeEquilibrium.wedge β R W y ∧
        max 0 (-NoBorrowingComputeEquilibrium.desiredSaving β R W y) =
          NoBorrowingComputeEquilibrium.wedge β R W y *
            (W * y / (R * (1 + β)))) := by
  refine ⟨?_, fun R => rfl,
    fun x y R hR hx hy =>
      CRRAComputeHouseholds.euler_crra (σ := σ) (β := β) (R := R)
        (x := x) (y := y) hσ hβ hR hx hy,
    fun A α γ δ a0 L C t =>
      PartialDepreciationHouseholdSaving.euler_partial A α γ β δ a0
        L C t,
    fun R y _ => ?_, fun R W y hR hW hy hbind => ?_⟩
  · show ContinuousOn (fun R => (β * R ^ (1 - σ)) ^ (1 / σ)) _
    apply ContinuousOn.rpow_const
    · exact continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id
          (fun x hx => Or.inl
            (ne_of_gt (lt_of_lt_of_le hRmin hx))))
    · intro x _
      exact Or.inr (by positivity)
  · show Continuous (fun W => max 0 ((β * R * W - y) / (R * (1 + β))))
    exact continuous_const.max
      (((continuous_const.mul continuous_id).sub
        continuous_const).div_const _)
  · have hden : 0 < R * (1 + β) := mul_pos hR (by linarith)
    have hdes : NoBorrowingComputeEquilibrium.desiredSaving β R W y
        ≤ 0 := by
      unfold NoBorrowingComputeEquilibrium.desiredSaving
      rw [div_le_iff₀ hden]
      nlinarith
    have hwedge : 0 ≤ NoBorrowingComputeEquilibrium.wedge β R W y := by
      unfold NoBorrowingComputeEquilibrium.wedge
      rw [sub_nonneg, div_le_div_iff₀ hy hW]
      nlinarith [hbind]
    refine ⟨hwedge, ?_⟩
    rw [max_eq_right (by linarith :
      (0 : ℝ) ≤ -NoBorrowingComputeEquilibrium.desiredSaving β R W y)]
    unfold NoBorrowingComputeEquilibrium.desiredSaving
      NoBorrowingComputeEquilibrium.wedge
    field_simp
    ring

#print axioms HouseholdBestResponseCorrespondence.savingBR_continuous

/-- **NEGATIVE: full taste has empty best response.** At `θ = 1`
no interior bundle is optimal (Stage 1172 `corner_full_taste`), so
nonemptiness of the household correspondence fails at the taste
boundary and Stage 1244 must assume `θ < 1` or add a corner
regime. -/
theorem demandBR_empty_full_taste {p e : ℝ} (hp : 0 < p) :
    householdDemandBR 1 p e = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun gc hgc =>
    HouseholdComputeDemand.corner_full_taste (p := p) (e := e)
      (g := gc.1) (c := gc.2) hp hgc.1.g_pos hgc.2 hgc.1.budget hgc.1

#print axioms HouseholdBestResponseCorrespondence.demandBR_empty_full_taste

/-- **NEGATIVE: no zero-price extension.** At positive taste and
expenditure, compute demand exceeds any bound at some positive
price, so it has no continuous extension to `p = 0`; on a price
box with positive floor it is bounded by `θ * e / pmin`. The
truncation is load-bearing. -/
theorem household_demand_no_zero_price_extension {θ e : ℝ}
    (hθ : 0 < θ) (he : 0 < e) :
    (∀ B, ∃ p, 0 < p ∧
      B < HouseholdComputeDemand.computeDemand θ p e) ∧
    ∀ pmin pmax p, 0 < pmin → p ∈ Set.Icc pmin pmax →
      HouseholdComputeDemand.computeDemand θ p e ≤ θ * e / pmin := by
  refine ⟨fun B => ?_, fun pmin _ p hpmin hp => ?_⟩
  · have hθe : 0 < θ * e := mul_pos hθ he
    have hB1 : (0 : ℝ) < |B| + 1 := by linarith [abs_nonneg B]
    refine ⟨θ * e / (|B| + 1), div_pos hθe hB1, ?_⟩
    have hval : HouseholdComputeDemand.computeDemand θ
        (θ * e / (|B| + 1)) e = |B| + 1 := by
      unfold HouseholdComputeDemand.computeDemand
      field_simp
    rw [hval]
    exact lt_of_le_of_lt (le_abs_self B) (by linarith)
  · unfold HouseholdComputeDemand.computeDemand
    exact div_le_div_of_nonneg_left (mul_pos hθ he).le hpmin hp.1

#print axioms HouseholdBestResponseCorrespondence.household_demand_no_zero_price_extension

/-- **NEGATIVE: equal returns do not pin the split.** At
`Rg = Rc` the portfolio best response is the whole feasible
interval and contains distinct splits whenever funds are positive:
funding composition is not identified from returns alone. -/
theorem portfolio_split_unpinned_at_equal_returns {R F : ℝ}
    (hF : 0 ≤ F) :
    portfolioBR R R F = Set.Icc 0 F ∧
    (∀ x, x ∈ Set.Icc 0 F → x ∈ portfolioBR R R F) ∧
    (0 < F → ∃ x y, x ∈ portfolioBR R R F ∧ y ∈ portfolioBR R R F ∧
      x ≠ y) := by
  have hIcc := (portfolioBR_interval (Rg := R) (Rc := R) (F := F)
    hF).2.2.1 rfl
  refine ⟨hIcc, fun x hx => by rw [hIcc]; exact hx, fun hFpos =>
    ⟨0, F, by rw [hIcc]; exact ⟨le_rfl, hF⟩,
      by rw [hIcc]; exact ⟨hF, le_rfl⟩, ne_of_lt hFpos⟩⟩

#print axioms HouseholdBestResponseCorrespondence.portfolio_split_unpinned_at_equal_returns

/-- **The corner artefact behind the positivity clause.** At
`θ = 1/2`, `p = e = 1` the corner bundle `(1, 0)` satisfies Stage
1172 `HouseholdDemand`, because `Real.log 0 = 0` gives it utility
`0`, above the interior optimum's `log (1/2)`; the interior
best-response set excludes it by clause and contains `(1/2, 1/2)`.
Without the clause the demand correspondence would be two-valued
and non-convex at these parameters. -/
theorem demandBR_corner_artefact :
    HouseholdComputeDemand.HouseholdDemand (1 / 2) 1 1 1 0 ∧
    (1, 0) ∉ householdDemandBR (1 / 2) 1 1 ∧
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ householdDemandBR (1 / 2) 1 1 := by
  have hd := HouseholdComputeDemand.demand_derived (θ := 1 / 2)
    (p := 1) (e := 1) (by norm_num) (by norm_num) one_pos one_pos
  have hg : HouseholdComputeDemand.goodsDemand (1 / 2) 1 = 1 / 2 := by
    unfold HouseholdComputeDemand.goodsDemand
    norm_num
  have hc : HouseholdComputeDemand.computeDemand (1 / 2) 1 1
      = 1 / 2 := by
    unfold HouseholdComputeDemand.computeDemand
    norm_num
  have hcorner : HouseholdComputeDemand.HouseholdDemand (1 / 2) 1 1
      1 0 := by
    refine ⟨by norm_num, by norm_num, le_rfl,
      fun g' c' hg' hc' hbud => ?_⟩
    have hopt := hd.1.optimal g' c' hg' hc' hbud
    rw [hg, hc] at hopt
    have hutil : HouseholdComputeDemand.utility (1 / 2) (1 / 2) (1 / 2)
        = Real.log (1 / 2) := by
      unfold HouseholdComputeDemand.utility
      ring
    have hcorner_util :
        HouseholdComputeDemand.utility (1 / 2) 1 0 = 0 := by
      simp [HouseholdComputeDemand.utility]
    rw [hutil] at hopt
    rw [hcorner_util]
    exact le_trans hopt
      (Real.log_nonpos (by norm_num) (by norm_num))
  refine ⟨hcorner, fun h => by simpa using h.2, ?_⟩
  have hd1 := hd.1
  rw [hg, hc] at hd1
  exact ⟨hd1, by norm_num⟩

#print axioms HouseholdBestResponseCorrespondence.demandBR_corner_artefact

end HouseholdBestResponseCorrespondence

end
