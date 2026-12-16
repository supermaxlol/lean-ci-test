/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeMarketClearingMap
import JointGoodsLabourComputeClearing
import EndogenousDateConsistency

/-!
# Market-clearing residual map (Stage 1622)

Author: Shehzad Ahmed

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1622: `MarketClearingResidualMap`. Separate draft in
`drafts-1617-1666/`; not integrated into the formal library, not
published, and no neighbouring draft stage is claimed.

**Classification: BRIDGE.** The excess-demand correspondence, its
regularity, the derived clearing selection and the joint
goods/labour/capital-service consistency identities already exist in
the published base and are imported and read off, never redefined:
Stage 1242 `ComputeMarketClearingMap.excessDemand` with
`excessDemand_nonempty_convex_closed`, Stage 1255
`EndogenousDateConsistency.derived_clearing` at the derived context
`ctxOf`, and Stage 1174
`JointGoodsLabourComputeClearing.joint_clearing_consistent`. A fresh
excess-demand map would duplicate Stage 1242 and is not built here.

**What is new, and only this.** A five-component residual vector whose
first four components are exactly the Stage 1242 excess-demand tuple
(goods excess, household-versus-firm compute excess,
firm-versus-operator-supply compute excess, funding excess) and whose
fifth component is the claim/issuance residual of the Stage 1024
economy, which Stage 1242 does not carry. The headline theorem
composes the three base theorems at one tuple -- derived context,
derived truncation, unit-cost price, state stocks `s.K` and aggregate
labour `sel.L` -- and shows the residual vector vanishes there
exactly when the supplied claim/issuance residual vanishes. The
NEGATIVE shows Stage 1242 clearing alone does not discharge the
claim/issuance component: four-component zero with a nonzero claim
residual is not five-component clearing. Closing that fifth
component from derived saving and issuance is Stages 1638/1643/1646,
not this bridge.

**Supplied-vs-derived table.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, governance menu, domain bounds `b` | Supplied, as in Stages 1242/1255 |
| State `s` in the Stage 1254 invariant domain, selection `sel`, regime `DerivedRegime` | Supplied hypotheses, exactly as Stage 1255 requires them |
| Clearing context | Derived: Stage 1255 `ctxOf par s sel`, not a supplied context |
| Price | Derived: unit cost `unitCost par.q par.a`, the slack-regime price of Stages 1174/1255; no price discovery away from unit cost is claimed |
| Expenditure/capacity/funds positivity for regularity | Supplied as named hypotheses `he`, `hcap`, `hF` |
| Joint clearing tuple `C w r cons invG Mh` with `JointClearing` | Supplied hypothesis `hJoint` at the same stocks, labour and price |
| Claim/issuance residual | Supplied scalar, and its vanishing `hclaim` is a supplied hypothesis: this is the new Stage 1024 component and it is **not** derived here |
| Residual vector, its zero characterisation, regularity, clearing selection, Euler-exhaustion identities | Derived, by composing the three named base theorems in the headline proof |

**Status: PARTIAL.** The bridge is complete as stated: residual
interface over existing clearing, with the claim/issuance component
named and its non-discharge by Stage 1242 proved. The full roadmap
content -- goods, labour, capital-service and claim residuals
vanishing at a common fixed point of the Stage 1024 economy with
derived saving, issuance and prices -- is not proved here and is not
claimed. In particular `s`, `kappa_i`, `m_i` of Stage 1028 are not
derived in this file, and the compute-regime base composed here is
differentiated from that economy exactly by the supplied fifth
residual.

**Not claimed.** Existence of a joint equilibrium; price formation
beyond the unit-cost pin; chosen-hours labour-market clearing in the
Stage 1024 economy (labour enters through the Stage 1255 selection
and regime); any number about a real economy. The witness numbers
are stated numbers, not measurements.
-/

namespace MarketClearingResidualMap

open Filter Topology

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty J]

/-- The five-component market-clearing residual vector: the Stage 1242
excess-demand tuple (goods, household-versus-firm compute,
firm-versus-supply compute, funding) read off unchanged, extended by
the claim/issuance residual that Stage 1242 does not carry. This is a
projection/extension of the existing tuple, not a new excess-demand
object. -/
def residualVector (z : ℝ × ℝ × ℝ × ℝ) (claimResidual : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2, claimResidual)

/-- The residual vector vanishes exactly when the Stage 1242 tuple
vanishes and the claim/issuance residual vanishes: five-component
clearing is four-component clearing plus the new component, with
neither part absorbing the other. -/
theorem residualVector_eq_zero_iff (z : ℝ × ℝ × ℝ × ℝ)
    (claimResidual : ℝ) :
    residualVector z claimResidual = (0, 0, 0, 0, 0) ↔
      z = (0, 0, 0, 0) ∧ claimResidual = 0 := by
  obtain ⟨z1, z2, z3, z4⟩ := z
  simp only [residualVector, Prod.mk.injEq]
  tauto

/-- NEGATIVE: Stage 1242 clearing does not discharge the
claim/issuance residual. With the four excess-demand components
exactly zero and a nonzero claim residual, the five-component
residual vector is not zero, so market clearing in the Stage 1024
economy cannot be read off the Stage 1242 map alone. -/
theorem claim_residual_not_discharged_NEGATIVE
    {claimResidual : ℝ} (hclaim : claimResidual ≠ 0) :
    residualVector (0, 0, 0, 0) claimResidual ≠ (0, 0, 0, 0, 0) := by
  intro hzero
  exact hclaim ((residualVector_eq_zero_iff (0, 0, 0, 0)
    claimResidual).1 hzero).2

/-- **Headline bridge.** At one tuple -- Stage 1255 derived context
and truncation, unit-cost price, state capital `s.K`, aggregate
labour `sel.L` -- the residual vector vanishes, zero lies in the
Stage 1242 excess-demand correspondence, that correspondence is
nonempty-valued, convex-valued and sequentially closed-graph in
price, and the Stage 1174 joint-clearing identities hold: Euler
exhaustion on gross output, factor incomes exhausting net output,
household compute spending pinned to compute's Euler share, the
consumption/investment split dividing factor incomes, and the priced
input bill equal to household spending. The proof composes
`EndogenousDateConsistency.derived_clearing`,
`ComputeMarketClearingMap.excessDemand_nonempty_convex_closed` and
`JointGoodsLabourComputeClearing.joint_clearing_consistent` at that
tuple; the only supplied residual hypothesis is the vanishing of the
claim/issuance component, named as such. -/
theorem market_clearing_residual_map_bridge
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hr : EndogenousDateConsistency.DerivedRegime par b s sel)
    (he : 0 < (EndogenousDateConsistency.ctxOf par s sel).expenditure)
    (hcap : ∀ j, 0 ≤
      (EndogenousDateConsistency.ctxOf par s sel).cap j)
    (hF : 0 ≤ (EndogenousDateConsistency.ctxOf par s sel).funds)
    (hK : 0 < s.K)
    (C w r cons invG Mh claimResidual : ℝ)
    (hJoint : JointGoodsLabourComputeClearing.JointClearing
      par.A par.α par.γ s.K sel.L C w r
      (JointComputeFactorChoice.unitCost par.q par.a) cons invG Mh
      par.q par.a)
    (hclaim : claimResidual = 0) :
    residualVector (0, 0, 0, 0) claimResidual = (0, 0, 0, 0, 0) ∧
    (0, 0, 0, 0) ∈ ComputeMarketClearingMap.excessDemand par
      (EndogenousDateConsistency.ctxOf par s sel) s.toDynamicState
      (JointComputeFactorChoice.unitCost par.q par.a) ∧
    ((∀ p ∈ ComputeFeasibleStateInvariant.PriceBox
        (InvariantDomainAndTruncation.truncationOf par b),
        (ComputeMarketClearingMap.excessDemand par
          (EndogenousDateConsistency.ctxOf par s sel)
          s.toDynamicState p).Nonempty) ∧
      (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox
        (InvariantDomainAndTruncation.truncationOf par b),
        Convex ℝ (ComputeMarketClearingMap.excessDemand par
          (EndogenousDateConsistency.ctxOf par s sel)
          s.toDynamicState p)) ∧
      (∀ (u : ℕ → ℝ) (p : ℝ) (z : ℕ → ℝ × ℝ × ℝ × ℝ)
          (z0 : ℝ × ℝ × ℝ × ℝ),
        (∀ n, u n ∈ ComputeFeasibleStateInvariant.PriceBox
          (InvariantDomainAndTruncation.truncationOf par b)) →
        p ∈ ComputeFeasibleStateInvariant.PriceBox
          (InvariantDomainAndTruncation.truncationOf par b) →
        (∀ n, z n ∈ ComputeMarketClearingMap.excessDemand par
          (EndogenousDateConsistency.ctxOf par s sel)
          s.toDynamicState (u n)) →
        Tendsto u atTop (𝓝 p) → Tendsto z atTop (𝓝 z0) →
        z0 ∈ ComputeMarketClearingMap.excessDemand par
          (EndogenousDateConsistency.ctxOf par s sel)
          s.toDynamicState p)) ∧
    (w * sel.L + r * s.K
        + JointComputeFactorChoice.unitCost par.q par.a * C
      = ComputeAugmentedProduction.Y par.A par.α par.γ s.K sel.L C ∧
      w * sel.L + r * s.K
        = GoodsComputeResourceConstraint.netOutput
          par.A par.α par.γ s.K sel.L C par.q par.a ∧
      Mh = par.γ
        * ComputeAugmentedProduction.Y par.A par.α par.γ s.K sel.L C ∧
      cons + invG = w * sel.L + r * s.K ∧
      NetOutputAfterComputeCosts.inputDiversion par.q par.a C = Mh) := by
  have hclear := EndogenousDateConsistency.derived_clearing
    par V menu b s sel hs hbK hbKc hr
  have hreg :=
    ComputeMarketClearingMap.excessDemand_nonempty_convex_closed par
      (InvariantDomainAndTruncation.truncationOf par b)
      (EndogenousDateConsistency.ctxOf par s sel) s.toDynamicState
      V.toValid.hA V.toValid.hα V.hγ V.hγ1 hK hr.hLpos hr.hθ0 hr.hθ1
      hr.hucost he hcap hF
  have hjoint :=
    JointGoodsLabourComputeClearing.joint_clearing_consistent
      par.A par.α par.γ s.K sel.L C w r
      (JointComputeFactorChoice.unitCost par.q par.a) cons invG Mh
      par.q par.a V.toValid.hA hK hr.hLpos V.hγ V.hγ1 hr.hucost hJoint
  refine ⟨?_, hclear.2, hreg, hjoint⟩
  rw [hclaim]
  rfl

/-- Non-vacuity of the derived tuple the bridge is stated at: the
Stage 1255 consistency witness (one household type, one input, one
operator type) satisfies the domain, regime and clearing hypotheses,
and the residual vector vanishes there at zero claim residual. The
bridge hypotheses are therefore inhabited, not vacuous. -/
theorem witness_derived_tuple :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
      (sel : EndogenousDateConsistency.DerivedSelection (Fin 1)),
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      EndogenousDateConsistency.DerivedRegime par b s sel ∧
      residualVector (0, 0, 0, 0) 0 = (0, 0, 0, 0, 0) ∧
      ComputeMarketClearingMap.ClearingSelection par
        (InvariantDomainAndTruncation.truncationOf par b)
        (EndogenousDateConsistency.ctxOf par s sel) s.toDynamicState
        (JointComputeFactorChoice.unitCost par.q par.a) := by
  obtain ⟨par, V, menu, b, s, sel, hs, hbK, hbKc, hr, -, hclear,
    -, -, -⟩ := EndogenousDateConsistency.consistency_witness
  exact ⟨par, V, menu, b, s, sel, hs, hbK, hbKc, hr, rfl, hclear⟩

/-- Concrete non-vacuity of the residual vector itself: components
are read off in order, and the zero tuple with zero claim residual
is the zero vector. -/
theorem witness_concrete :
    residualVector (1, 2, 3, 4) 5 = (1, 2, 3, 4, 5) ∧
      residualVector (0, 0, 0, 0) 0 = (0, 0, 0, 0, 0) ∧
      residualVector (0, 0, 0, 0) 1 ≠ (0, 0, 0, 0, 0) := by
  refine ⟨rfl, rfl, ?_⟩
  exact claim_residual_not_discharged_NEGATIVE (by norm_num)

end MarketClearingResidualMap

#print axioms MarketClearingResidualMap.residualVector
#print axioms MarketClearingResidualMap.residualVector_eq_zero_iff
#print axioms
  MarketClearingResidualMap.claim_residual_not_discharged_NEGATIVE
#print axioms
  MarketClearingResidualMap.market_clearing_residual_map_bridge
#print axioms MarketClearingResidualMap.witness_derived_tuple
#print axioms MarketClearingResidualMap.witness_concrete
