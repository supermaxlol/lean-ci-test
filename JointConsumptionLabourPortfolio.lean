/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import HouseholdBestResponseCorrespondence
import HouseholdPortfolioComputeEquilibrium
import HouseholdPlan
import LucasTransversality

/-!
# Joint consumption, labour and portfolio choice (Stage 1632)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1632: `JointConsumptionLabourPortfolio`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit, with the stated condition: new only
if it proves joint choice, one argmax over consumption, hours,
saving and portfolio, rather than re-reading the Stage 1318 binding
package, which is a read-off of separate legs at a regime tuple.
This file proves the joint argmax and, in
`binding_hours_not_joint_at_lower_expenditure_NEGATIVE`, why the
Stage 1318 legs do not already give it. Stage 1633 is dropped as a
duplicate and is not created.

The joint problem is one household, two dates. A `JointChoice`
carries goods and compute consumption, hours, saving and the
goods-capital allocation of funds `saving + retained` in one tuple.
`Feasible` is the single budget
`goods + p * compute + saving = m + w * hours` with positive
consumption, hours in `[0, 1)`, non-negative saving and an
allocation inside funds. `payoff` is the Stage 1172 log bundle
utility, leisure `φ * Real.log (1 - hours)`, and discounted log
future consumption `β * Real.log (portfolioValue Rg Rc funds alloc
+ mNext)` with the Stage 1182 portfolio value. Every coordinate
moves every margin: hours move income, saving moves both
expenditure and funds, the allocation moves future consumption at
the two returns. That coupling is exactly what the sequential
legs do not state.

**Headline.** `joint_argmax_of_compatibility`: a feasible tuple
whose bundle is the Stage 1240 log best response at its own
expenditure `e`, whose hours satisfy `HouseholdPlan.Intra` at
expenditure `e` (not at income), whose allocation is in the Stage
1240 portfolio best response at its own funds, and whose future
consumption satisfies the Euler equation
`z = β * max Rg Rc * e` (or the zero-saving corner inequality),
is a joint argmax: no feasible tuple varying consumption, hours,
saving and allocation simultaneously beats it. The proof composes
Stage 1240 `householdDemandBR_singleton_continuous` (bundle shares
at expenditure `e`), Stage 1240 `portfolioBR_interval` and Stage
1182 `corner_characterisation` (portfolio value at the candidate
equals `max Rg Rc * funds`, and no feasible allocation beats that
rate), and Stage 297 `LucasTransversality.log_sg` at the three log
margins. `joint_argmax_bundle_leg` is the reverse reading for the
bundle coordinate: a joint argmax bundle is optimal at its own
expenditure, so the sequential leg is recovered from joint choice,
not assumed into it.

**Why Stage 1318 does not already prove this.** In
`HouseholdOptimalityBinding.Binding` the labour leg is `Intra` at
dividend income plus wage income, the demand leg is at aggregate
expenditure, saving is the Stage 1249 two-date rate at stationary
income, and the allocation is aggregate. With positive saving,
expenditure is below income, and
`binding_hours_not_joint_at_lower_expenditure_NEGATIVE` proves
from `binding_of_regime` that the binding hours then fail the
joint hours condition `Intra` at any lower expenditure: the two
conditions force two different values of `w * (1 - hours)`. The
compatibility conditions in the headline are therefore additional
economic content, not a restatement of the binding package.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Taste `θ`, compute price `p`, wage `w`, non-labour income `m`, leisure weight `φ`, discount `β` | Supplied scalars |
| Returns `Rg`, `Rc`; retained funds `retained`; next-date non-labour income `mNext > 0` | Supplied scalars; returns and prices are not formed here (Stages 1636--1646) |
| Candidate tuple `x` and expenditure `e = x.goods + p * x.compute` | Supplied tuple; feasibility is a hypothesis |
| Bundle in Stage 1240 `householdDemandBR θ p e` | Supplied compatibility condition |
| Hours `Intra w φ e x.hours` at expenditure | Supplied compatibility condition; Stage 1318 supplies `Intra` at income instead, and the NEGATIVE shows the two differ when saving is positive |
| Allocation in Stage 1240 `portfolioBR Rg Rc (x.saving + retained)` | Supplied compatibility condition |
| Euler equation `z = β * max Rg Rc * e`, or zero saving with `β * max Rg Rc * e ≤ z` | Supplied compatibility condition |
| Bundle shares `x.goods = (1 - θ) * e`, `p * x.compute = θ * e` | Derived (Stage 1240 singleton) |
| Portfolio value `= max Rg Rc * (x.saving + retained)` | Derived (Stages 1240 and 1182) |
| Joint argmax over all feasible tuples | Derived (headline) |
| Existence of a compatible tuple at general parameters | Not proved; inhabited at the concrete witness. Solving the compatibility system in general, and the equilibrium fixed point that would form `p`, `w`, `Rg`, `Rc`, `m`, are Stages 1636--1656 |
| CRRA bundle with curvature `σ ≠ 1` inside the joint payoff | Not claimed. `crra_bundle_at_expenditure` records the Stage 1240 CRRA membership at the same expenditure; its joint argmax needs the CRRA scaling and Euler coefficients, not the log ones proved here |
| Per-type joint choice inside the Stage 1318 tuple; aggregate welfare | Not claimed; the binding tuple mixes per-type hours and saving with aggregate demand and allocation, and no aggregate payoff is invented here |

**NEGATIVE.** `supplied_split_not_joint_argmax_NEGATIVE`: a
supplied fixed allocation share `s ∈ (0, 1)` of positive funds is
not a joint argmax when returns differ, by Stage 1182
`supplied_allocation_suboptimal` composed into the joint payoff:
moving only the allocation to the dominating corner strictly
raises future consumption and hence payoff, with every other
coordinate held at the candidate. Sequentially supplied portfolio
shares therefore fail joint choice exactly when return
equalisation fails. The binding-hours NEGATIVE above is the
labour-side boundary.

**Non-vacuity.** `witness_concrete`: at `θ = 1 / 2`, `p = 1`,
`w = 2`, `m = 1`, `φ = 1`, `β = 1 / 2`, `Rg = Rc = 2`,
`retained = 0`, `mNext = 1`, the tuple goods `7 / 10`, compute
`7 / 10`, hours `3 / 10`, saving `1 / 5`, allocation `1 / 10`
satisfies every compatibility condition with positive hours,
positive saving and an interior allocation, and is a joint argmax
by the headline. The compatibility hypotheses are inhabited away
from every boundary.

**Status: PARTIAL (COMPOSE).** Joint choice is proved as one
argmax from the named compatibility conditions, composing Stages
1240, 1182 and 297, with the Stage 1318 sequential package shown
insufficient on the labour margin. Existence of compatible tuples
in general, price and return formation, CRRA curvature inside the
joint payoff, and the common fixed point remain supplied or
later-stage objects exactly as tabled.
-/

namespace JointConsumptionLabourPortfolio

/-- One joint household choice: goods consumption, compute
consumption, hours, saving, and the goods-capital allocation of
funds. The compute allocation is funds minus `alloc`. -/
structure JointChoice where
  goods : ℝ
  compute : ℝ
  hours : ℝ
  saving : ℝ
  alloc : ℝ

/-- Feasibility of a joint choice at compute price `p`, wage `w`,
non-labour income `m` and retained funds `retained`: positive
consumption, hours in `[0, 1)`, non-negative saving, allocation
inside funds `saving + retained`, and the single budget coupling
consumption expenditure and saving to labour income. -/
def Feasible (p w m retained : ℝ) (x : JointChoice) : Prop :=
  0 < x.goods ∧ 0 < x.compute ∧ 0 ≤ x.hours ∧ x.hours < 1 ∧
    0 ≤ x.saving ∧ 0 ≤ x.alloc ∧ x.alloc ≤ x.saving + retained ∧
    x.goods + p * x.compute + x.saving = m + w * x.hours

/-- Joint payoff: Stage 1172 log bundle utility, leisure, and
discounted log future consumption at the Stage 1182 portfolio
value of funds plus next-date non-labour income `mNext`. -/
noncomputable def payoff (θ φ β Rg Rc retained mNext : ℝ) (x : JointChoice) :
    ℝ :=
  HouseholdComputeDemand.utility θ x.goods x.compute
    + φ * Real.log (1 - x.hours)
    + β * Real.log
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc + mNext)

/-- **Headline (COMPOSE): compatibility implies joint argmax.**
A feasible tuple whose bundle is the Stage 1240 best response at
its own expenditure `e`, whose hours meet `Intra` at expenditure
`e`, whose allocation is in the Stage 1240 portfolio best response
at its own funds, and whose future consumption meets the Euler
equation at the dominating return (or the zero-saving corner
inequality) maximises the joint payoff over every feasible tuple.
Consumption, hours, saving and allocation are varied together in
the conclusion; no coordinate is held at a sequentially supplied
value. -/
theorem joint_argmax_of_compatibility {θ p w m φ β Rg Rc retained
    mNext : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hφ : 0 < φ) (hβ : 0 < β) (hRg : 0 ≤ Rg) (hRc : 0 ≤ Rc)
    (hretained : 0 ≤ retained) (hmNext : 0 < mNext)
    (x : JointChoice) (e : ℝ) (he_def : e = x.goods + p * x.compute)
    (hx : Feasible p w m retained x)
    (hbundle : (x.goods, x.compute) ∈
      HouseholdBestResponseCorrespondence.householdDemandBR θ p e)
    (hhours : HouseholdPlan.Intra w φ e x.hours)
    (halloc : x.alloc ∈
      HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
        (x.saving + retained))
    (heuler : (x.saving = 0 ∧ β * max Rg Rc * e
          ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              Rg Rc (x.saving + retained) x.alloc + mNext) ∨
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc + mNext
          = β * max Rg Rc * e) :
    x.goods = (1 - θ) * e ∧ p * x.compute = θ * e ∧
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc
        = max Rg Rc * (x.saving + retained) ∧
      ∀ y : JointChoice, Feasible p w m retained y →
        payoff θ φ β Rg Rc retained mNext y
          ≤ payoff θ φ β Rg Rc retained mNext x := by
  obtain ⟨hxg, hxc, hxℓ0, hxℓ1, hxs, hxalloc0, hxallocF,
    hxbudget⟩ := hx
  have he : 0 < e := by
    rw [he_def]
    exact add_pos hxg (mul_pos hp hxc)
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have h1x : (0 : ℝ) < 1 - x.hours := by linarith
  have hfunds_x : 0 ≤ x.saving + retained :=
    add_nonneg hxs hretained
  -- Bundle shares from the Stage 1240 singleton at expenditure `e`.
  obtain ⟨hset, -, -⟩ :=
    (HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
      (θ := θ) (pmin := p) (pmax := p) hθ0 hθ1 hp).1 p e
      ⟨le_refl p, le_refl p⟩ he
  rw [hset, Set.mem_singleton_iff] at hbundle
  have hxg_eq : x.goods = (1 - θ) * e := by
    have h := congrArg Prod.fst hbundle
    simpa [HouseholdComputeDemand.goodsDemand] using h
  have hxc_form : x.compute = θ * e / p := by
    have h := congrArg Prod.snd hbundle
    simpa [HouseholdComputeDemand.computeDemand] using h
  have hxc_eq : p * x.compute = θ * e := by
    rw [hxc_form]
    field_simp [hp.ne']
  -- Portfolio value at the candidate, Stages 1240 and 1182.
  have hvalue_x :
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc
        = max Rg Rc * (x.saving + retained) := by
    rcases lt_trichotomy Rg Rc with h | h | h
    · have hBR :=
        (HouseholdBestResponseCorrespondence.portfolioBR_interval
          (Rg := Rg) (Rc := Rc) (F := x.saving + retained)
          hfunds_x).2.1 h
      rw [hBR, Set.mem_singleton_iff] at halloc
      unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      rw [halloc, max_eq_right h.le]
      ring
    · unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      rw [max_eq_left h.ge, ← h]
      ring
    · have hBR :=
        (HouseholdBestResponseCorrespondence.portfolioBR_interval
          (Rg := Rg) (Rc := Rc) (F := x.saving + retained)
          hfunds_x).1 h
      rw [hBR, Set.mem_singleton_iff] at halloc
      unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      rw [halloc, max_eq_left h.le]
      ring
  -- No feasible allocation beats the dominating return on funds.
  have hvalue_bound : ∀ y : JointChoice,
      0 ≤ y.alloc → y.alloc ≤ y.saving + retained →
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (y.saving + retained) y.alloc
        ≤ max Rg Rc * (y.saving + retained) := by
    intro y hyalloc0 hyallocF
    rcases lt_trichotomy Rg Rc with h | h | h
    · obtain ⟨hcorner, -⟩ :=
        (HouseholdPortfolioComputeEquilibrium.corner_characterisation
          Rg Rc (y.saving + retained) 0 0).1 h y.alloc hyalloc0
          hyallocF
      have h0val :
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (y.saving + retained) 0
            = Rc * (y.saving + retained) := by
        unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
        ring
      rw [max_eq_right h.le]
      linarith
    · unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      rw [max_eq_left h.ge, ← h]
      exact le_of_eq (by ring)
    · obtain ⟨hcorner, -⟩ :=
        (HouseholdPortfolioComputeEquilibrium.corner_characterisation
          Rg Rc (y.saving + retained) 0 0).2.1 h y.alloc hyalloc0
          hyallocF
      have hFval :
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (y.saving + retained) (y.saving + retained)
            = Rg * (y.saving + retained) := by
        unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
        ring
      rw [max_eq_left h.le]
      linarith
  refine ⟨hxg_eq, hxc_eq, hvalue_x, fun y hy => ?_⟩
  obtain ⟨hyg, hyc, hyℓ0, hyℓ1, hys, hyalloc0, hyallocF,
    hybudget⟩ := hy
  -- Bundle margin: log supergradients at the Stage 1240 shares.
  have hbundle_bound :
      HouseholdComputeDemand.utility θ y.goods y.compute
        ≤ HouseholdComputeDemand.utility θ x.goods x.compute
          + ((y.goods + p * y.compute) - e) / e := by
    have hlog_g := LucasTransversality.log_sg y.goods x.goods hyg hxg
    have hlog_c :=
      LucasTransversality.log_sg y.compute x.compute hyc hxc
    have hmul_g := mul_le_mul_of_nonneg_left hlog_g h1θ.le
    have hmul_c := mul_le_mul_of_nonneg_left hlog_c hθ0.le
    rw [mul_add] at hmul_g hmul_c
    have hcoef_g : (1 - θ) * (1 / x.goods * (y.goods - x.goods))
        = (y.goods - x.goods) / e := by
      rw [hxg_eq]
      field_simp [h1θ.ne', he.ne']
    have hcoef_c : θ * (1 / x.compute * (y.compute - x.compute))
        = p * (y.compute - x.compute) / e := by
      rw [hxc_form]
      field_simp [hθ0.ne', he.ne', hp.ne']
    have hsplit : ((y.goods + p * y.compute) - e) / e
        = (y.goods - x.goods) / e
          + p * (y.compute - x.compute) / e := by
      rw [he_def]
      have hne : x.goods + p * x.compute ≠ 0 := by
        rw [← he_def]
        exact he.ne'
      field_simp [hne]; ring
    rw [hcoef_g] at hmul_g
    rw [hcoef_c] at hmul_c
    rw [hsplit]
    unfold HouseholdComputeDemand.utility
    linarith [hmul_g, hmul_c]
  -- Leisure margin.
  have hleisure : φ * Real.log (1 - y.hours)
      ≤ φ * Real.log (1 - x.hours)
        - φ * (y.hours - x.hours) / (1 - x.hours) := by
    have hlog_ℓ := LucasTransversality.log_sg (1 - y.hours)
      (1 - x.hours) (by linarith) h1x
    have hmul := mul_le_mul_of_nonneg_left hlog_ℓ hφ.le
    rw [mul_add] at hmul
    have hcoef : φ * (1 / (1 - x.hours)
          * ((1 - y.hours) - (1 - x.hours)))
        = -φ * (y.hours - x.hours) / (1 - x.hours) := by
      field_simp [h1x.ne']; ring
    rw [hcoef] at hmul
    have hgoal : φ * Real.log (1 - x.hours)
          - φ * (y.hours - x.hours) / (1 - x.hours)
        = φ * Real.log (1 - x.hours)
          + (-φ * (y.hours - x.hours) / (1 - x.hours)) := by ring
    rw [hgoal]
    exact hmul
  -- Future-consumption margin, through the portfolio bound and
  -- the Euler equation or zero-saving corner.
  have hzpos : 0 <
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc + mNext := by
    have hval_nonneg : 0 ≤
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc := by
      rw [hvalue_x]
      exact mul_nonneg (le_trans hRg (le_max_left Rg Rc)) hfunds_x
    linarith
  have hz'pos : 0 <
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (y.saving + retained) y.alloc + mNext := by
    have hval_nonneg : 0 ≤
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (y.saving + retained) y.alloc := by
      unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      exact add_nonneg (mul_nonneg hRg hyalloc0)
        (mul_nonneg hRc (by linarith))
    linarith
  have hfuture : β * Real.log
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (y.saving + retained) y.alloc + mNext)
      ≤ β * Real.log
          (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (x.saving + retained) x.alloc + mNext)
        + (y.saving - x.saving) / e := by
    have hlog_z := LucasTransversality.log_sg
      (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (y.saving + retained) y.alloc + mNext)
      (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc + mNext) hz'pos hzpos
    have hmul := mul_le_mul_of_nonneg_left hlog_z hβ.le
    rw [mul_add] at hmul
    have hvaldiff :
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (y.saving + retained) y.alloc
          - HouseholdPortfolioComputeEquilibrium.portfolioValue
              Rg Rc (x.saving + retained) x.alloc
        ≤ max Rg Rc * (y.saving - x.saving) := by
      have hybound := hvalue_bound y hyalloc0 hyallocF
      have hcancel : max Rg Rc * (y.saving + retained)
            - max Rg Rc * (x.saving + retained)
          = max Rg Rc * (y.saving - x.saving) := by ring
      linarith
    have hcoef_le : β * (1 /
          (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (x.saving + retained) x.alloc + mNext)
          * ((HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (y.saving + retained) y.alloc + mNext)
            - (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext)))
        ≤ (y.saving - x.saving) / e := by
      have hstep1 : β * (1 /
            (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext)
            * ((HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (y.saving + retained) y.alloc + mNext)
              - (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)))
          ≤ β * max Rg Rc /
              (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)
              * (y.saving - x.saving) := by
        have hpos : 0 ≤ β /
            (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext) :=
          div_nonneg hβ.le hzpos.le
        have h := mul_le_mul_of_nonneg_left hvaldiff hpos
        have heq1 : β * (1 /
              (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)
              * ((HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (y.saving + retained) y.alloc + mNext)
                - (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc + mNext)))
            = β / (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)
              * (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (y.saving + retained) y.alloc
                - HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc) := by
          field_simp [hzpos.ne']; ring
        have heq2 : β /
              (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)
              * (max Rg Rc * (y.saving - x.saving))
            = β * max Rg Rc /
                (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc + mNext)
                * (y.saving - x.saving) := by
          field_simp [hzpos.ne']
        linarith
      have hstep2 : β * max Rg Rc /
            (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext)
            * (y.saving - x.saving)
          ≤ (y.saving - x.saving) / e := by
        rcases heuler with ⟨hs0, hcorner⟩ | heq
        · have hΔ : 0 ≤ y.saving - x.saving := by
            rw [hs0]
            linarith
          have hcoeff : β * max Rg Rc /
                (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc + mNext)
              ≤ 1 / e := by
            rw [div_le_div_iff₀ hzpos he]
            linarith
          calc β * max Rg Rc /
                (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc + mNext)
                * (y.saving - x.saving)
              ≤ (1 / e) * (y.saving - x.saving) :=
                mul_le_mul_of_nonneg_right hcoeff hΔ
            _ = (y.saving - x.saving) / e := by ring
        · have hmax_ne : max Rg Rc ≠ 0 := by
            intro h0
            rw [h0] at heq
            simp at heq
            linarith
          have hcoeff : β * max Rg Rc /
                (HouseholdPortfolioComputeEquilibrium.portfolioValue
                    Rg Rc (x.saving + retained) x.alloc + mNext)
              = 1 / e := by
            rw [heq]
            field_simp [hβ.ne', hmax_ne, he.ne']
          rw [hcoeff]
          exact le_of_eq (by ring)
      linarith
    linarith
  -- Budget and hours margins close the joint comparison.
  have hbudgetΔ : (y.goods + p * y.compute) - e
      = w * (y.hours - x.hours) - (y.saving - x.saving) := by
    rw [he_def]
    linarith
  have hhours_term : w * (y.hours - x.hours) / e
      - φ * (y.hours - x.hours) / (1 - x.hours) ≤ 0 := by
    have heq1 : w * (y.hours - x.hours) / e
          - φ * (y.hours - x.hours) / (1 - x.hours)
        = (y.hours - x.hours) * (w / e - φ / (1 - x.hours)) := by
      field_simp [he.ne', h1x.ne']
    rcases hxℓ0.eq_or_lt with hℓ0 | hℓpos
    · have hxℓ : x.hours = 0 := hℓ0.symm
      have hcoef : w / e ≤ φ / (1 - x.hours) := by
        rw [div_le_div_iff₀ he h1x]
        have h := hhours.1
        linarith
      have hΔ : 0 ≤ y.hours - x.hours := by
        rw [hxℓ]
        linarith
      rw [heq1]
      exact mul_nonpos_of_nonneg_of_nonpos hΔ (by linarith)
    · have heq := hhours.2 hℓpos
      have hcoef : w / e = φ / (1 - x.hours) := by
        rw [div_eq_div_iff he.ne' h1x.ne']
        exact heq
      rw [heq1, hcoef]
      simp
  have hsum : ((y.goods + p * y.compute) - e) / e
        + (y.saving - x.saving) / e
      = w * (y.hours - x.hours) / e := by
    rw [hbudgetΔ]
    field_simp [he.ne']; ring
  unfold payoff
  linarith

/-- **Joint argmax recovers the bundle leg.** If a feasible tuple
is a joint argmax, its bundle is optimal among positive bundles at
its own expenditure: the sequential demand condition is a
consequence of joint choice, obtained by varying only the bundle
inside the joint problem. -/
theorem joint_argmax_bundle_leg {θ p w m φ β Rg Rc retained
    mNext : ℝ} (x : JointChoice)
    (hx : Feasible p w m retained x)
    (hargmax : ∀ y : JointChoice, Feasible p w m retained y →
      payoff θ φ β Rg Rc retained mNext y
        ≤ payoff θ φ β Rg Rc retained mNext x)
    (g' c' : ℝ) (hg' : 0 < g') (hc' : 0 < c')
    (hbudget' : g' + p * c' = x.goods + p * x.compute) :
    HouseholdComputeDemand.utility θ g' c'
      ≤ HouseholdComputeDemand.utility θ x.goods x.compute := by
  obtain ⟨-, -, hxℓ0, hxℓ1, hxs, hxalloc0, hxallocF, hxbudget⟩ := hx
  have hfeas : Feasible p w m retained
      ⟨g', c', x.hours, x.saving, x.alloc⟩ :=
    ⟨hg', hc', hxℓ0, hxℓ1, hxs, hxalloc0, hxallocF, by linarith⟩
  have h := hargmax ⟨g', c', x.hours, x.saving, x.alloc⟩ hfeas
  have h2 : HouseholdComputeDemand.utility θ g' c'
        + φ * Real.log (1 - x.hours)
        + β * Real.log
            (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext)
      ≤ HouseholdComputeDemand.utility θ x.goods x.compute
        + φ * Real.log (1 - x.hours)
        + β * Real.log
            (HouseholdPortfolioComputeEquilibrium.portfolioValue
                Rg Rc (x.saving + retained) x.alloc + mNext) := h
  linarith

/-- **CRRA bundle at the same expenditure, boundary of the
headline.** Stage 1240 `crraDemandBR_membership`: for curvature
`σ ≠ 1` the explicit CRRA demand at expenditure `e` lies in the
CRRA best-response set, exhausts `e` and spends the derived share.
This is recorded to delimit the headline, whose joint payoff uses
the log bundle: CRRA membership at one expenditure does not by
itself give the joint argmax, whose Euler and hours coefficients
change with curvature. -/
theorem crra_bundle_at_expenditure {σ θ p e : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (he : 0 < e) :
    (CRRAComputeHouseholds.goodsDemand σ θ p e,
        CRRAComputeHouseholds.computeDemand σ θ p e) ∈
        HouseholdBestResponseCorrespondence.crraDemandBR σ θ p e ∧
      CRRAComputeHouseholds.goodsDemand σ θ p e
          + p * CRRAComputeHouseholds.computeDemand σ θ p e = e ∧
      p * CRRAComputeHouseholds.computeDemand σ θ p e
        = CRRAComputeHouseholds.share σ θ p * e := by
  obtain ⟨hmem, hbudget, hshare, -, -, -⟩ :=
    HouseholdBestResponseCorrespondence.crraDemandBR_membership
      hσ hσ1 hθ0 hθ1 hp he
  exact ⟨hmem, hbudget, hshare⟩

/-- **NEGATIVE: a supplied fixed split is not a joint argmax when
returns differ.** At positive funds, an allocation fixed at share
`s ∈ (0, 1)` of funds loses strictly to a corner allocation by
Stage 1182 `supplied_allocation_suboptimal`; holding consumption,
hours and saving at the candidate, that deviation is feasible in
the joint problem and strictly raises payoff. Joint choice
therefore rejects sequentially supplied portfolio shares exactly
when return equalisation fails. -/
theorem supplied_split_not_joint_argmax_NEGATIVE {θ p w m φ β Rg Rc
    retained mNext s : ℝ}
    (hβ : 0 < β) (hRg : 0 ≤ Rg) (hRc : 0 ≤ Rc)
    (hmNext : 0 < mNext) (x : JointChoice)
    (hx : Feasible p w m retained x)
    (hfunds : 0 < x.saving + retained) (hs0 : 0 < s) (hs1 : s < 1)
    (hne : Rg ≠ Rc) (halloc : x.alloc = s * (x.saving + retained)) :
    ¬ ∀ y : JointChoice, Feasible p w m retained y →
        payoff θ φ β Rg Rc retained mNext y
          ≤ payoff θ φ β Rg Rc retained mNext x := by
  obtain ⟨hxg, hxc, hxℓ0, hxℓ1, hxs, -, -, hxbudget⟩ := hx
  obtain ⟨y0, hy0ge, hy0le, hgain⟩ :=
    (HouseholdPortfolioComputeEquilibrium.supplied_allocation_suboptimal
      (Rg := Rg) (Rc := Rc) (F := x.saving + retained) (s := s)
      hfunds hs0 hs1 hne).1
  intro hargmax
  have hfeas : Feasible p w m retained
      ⟨x.goods, x.compute, x.hours, x.saving, y0⟩ :=
    ⟨hxg, hxc, hxℓ0, hxℓ1, hxs, hy0ge, hy0le, hxbudget⟩
  have hle := hargmax ⟨x.goods, x.compute, x.hours, x.saving, y0⟩
    hfeas
  have hzpos : 0 <
      HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
          (x.saving + retained) x.alloc + mNext := by
    have hval_nonneg : 0 ≤
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc := by
      rw [halloc]
      unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
      have hrem : 0 ≤ (x.saving + retained)
          - s * (x.saving + retained) := by
        have h := mul_nonneg (sub_nonneg.mpr hs1.le) hfunds.le
        nlinarith
      exact add_nonneg
        (mul_nonneg hRg (mul_nonneg hs0.le hfunds.le))
        (mul_nonneg hRc hrem)
    linarith
  have hlog : Real.log
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc + mNext)
      < Real.log
          (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (x.saving + retained) y0 + mNext) :=
    Real.log_lt_log hzpos (by rw [halloc]; linarith)
  have hβlog : β * Real.log
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
            (x.saving + retained) x.alloc + mNext)
      < β * Real.log
          (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc
              (x.saving + retained) y0 + mNext) :=
    mul_lt_mul_of_pos_left hlog hβ
  have hpay : payoff θ φ β Rg Rc retained mNext x
      < payoff θ φ β Rg Rc retained mNext
          ⟨x.goods, x.compute, x.hours, x.saving, y0⟩ := by
    show HouseholdComputeDemand.utility θ x.goods x.compute
          + φ * Real.log (1 - x.hours)
          + β * Real.log
              (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) x.alloc + mNext)
        < HouseholdComputeDemand.utility θ x.goods x.compute
          + φ * Real.log (1 - x.hours)
          + β * Real.log
              (HouseholdPortfolioComputeEquilibrium.portfolioValue
                  Rg Rc (x.saving + retained) y0 + mNext)
    linarith
  linarith

/-- **NEGATIVE: Stage 1318 binding hours are not joint hours at
lower expenditure.** At a regime date, `binding_of_regime` gives
the labour leg `Intra` at dividend income plus wage income. If
hours are positive and expenditure `e` is below that income, as
positive saving forces, the same hours fail `Intra` at `e`: the
two conditions would force `w * (1 - hours)` to equal two
different multiples of the leisure weight. The sequential binding
package therefore does not supply the joint hours compatibility
condition of the headline. -/
theorem binding_hours_not_joint_at_lower_expenditure_NEGATIVE
    {I T J P : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I T J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hr : EndogenousDateConsistency.DerivedRegime par b s sel)
    (i : I) (hφ : 0 < par.φ i)
    (hhours : 0 < EndogenousLabourAndHours.hoursOf par
      s.toDynamicState sel.L
      (EndogenousDateConsistency.computeQty par s sel.L) i)
    (e : ℝ)
    (he : e < EndogenousLabourAndHours.dividendIncome par
        s.toDynamicState sel.L
        (EndogenousDateConsistency.computeQty par s sel.L) i
      + ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
          sel.L (EndogenousDateConsistency.computeQty par s sel.L)
        * EndogenousLabourAndHours.hoursOf par s.toDynamicState
            sel.L
            (EndogenousDateConsistency.computeQty par s sel.L) i) :
    ¬ HouseholdPlan.Intra
        (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
          sel.L (EndogenousDateConsistency.computeQty par s sel.L))
        (par.φ i) e
        (EndogenousLabourAndHours.hoursOf par s.toDynamicState
          sel.L
          (EndogenousDateConsistency.computeQty par s sel.L) i) := by
  have hbind := HouseholdOptimalityBinding.binding_of_regime par V
    menu b s sel hs hbK hbKc hr
  have hseq := (hbind.labour_intra i).2 hhours
  intro hjoint
  have hjoint_eq := hjoint.2 hhours
  have hlt := mul_lt_mul_of_pos_left he hφ
  linarith

/-- **Non-vacuity witness.** The compatibility conditions are
inhabited with positive hours, positive saving and an interior
allocation, and the tuple is a joint argmax by the headline:
goods and compute `7 / 10`, hours `3 / 10`, saving `1 / 5`,
allocation `1 / 10` at expenditure `7 / 5`. -/
theorem witness_concrete :
    ∃ x : JointChoice, Feasible 1 2 1 0 x ∧
      (∀ y : JointChoice, Feasible 1 2 1 0 y →
        payoff (1 / 2) 1 (1 / 2) 2 2 0 1 y
          ≤ payoff (1 / 2) 1 (1 / 2) 2 2 0 1 x) ∧
      x.hours = 3 / 10 ∧ x.saving = 1 / 5 ∧ 0 < x.alloc ∧
      x.alloc < x.saving + 0 := by
  have hfeas : Feasible 1 2 1 0 ⟨7 / 10, 7 / 10, 3 / 10, 1 / 5,
      1 / 10⟩ :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hbundle : ((7 / 10 : ℝ), (7 / 10 : ℝ)) ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        (1 / 2) 1 (7 / 5) := by
    have hset :=
      (HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
        (θ := 1 / 2) (pmin := 1) (pmax := 1) (by norm_num)
        (by norm_num) (by norm_num)).1 1 (7 / 5)
        ⟨le_refl 1, le_refl 1⟩ (by norm_num)
    rw [hset.1]
    simp only [Set.mem_singleton_iff,
      HouseholdComputeDemand.goodsDemand,
      HouseholdComputeDemand.computeDemand]
    norm_num [Prod.ext_iff]
  have hhours : HouseholdPlan.Intra 2 1 (7 / 5) (3 / 10) :=
    ⟨by norm_num, fun _ => by norm_num⟩
  have halloc : (1 / 10 : ℝ) ∈
      HouseholdBestResponseCorrespondence.portfolioBR 2 2
        (1 / 5 + 0) := by
    have h :=
      (HouseholdBestResponseCorrespondence.portfolioBR_interval
        (Rg := 2) (Rc := 2) (F := 1 / 5 + 0) (by norm_num)).2.2.1 rfl
    rw [h]
    exact ⟨by norm_num, by norm_num⟩
  have heuler : ((1 / 5 : ℝ) = 0 ∧ (1 / 2) * max 2 2 * (7 / 5)
        ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue 2 2
            (1 / 5 + 0) (1 / 10) + 1) ∨
      HouseholdPortfolioComputeEquilibrium.portfolioValue 2 2
          (1 / 5 + 0) (1 / 10) + 1
        = (1 / 2) * max 2 2 * (7 / 5) :=
    Or.inr (by
      norm_num [HouseholdPortfolioComputeEquilibrium.portfolioValue])
  obtain ⟨-, -, -, hargmax⟩ := joint_argmax_of_compatibility
    (θ := 1 / 2) (p := 1) (w := 2) (m := 1) (φ := 1) (β := 1 / 2)
    (Rg := 2) (Rc := 2) (retained := 0) (mNext := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨7 / 10, 7 / 10, 3 / 10, 1 / 5, 1 / 10⟩ (7 / 5) (by norm_num)
    hfeas hbundle hhours halloc heuler
  exact ⟨⟨7 / 10, 7 / 10, 3 / 10, 1 / 5, 1 / 10⟩, hfeas, hargmax,
    rfl, rfl, by norm_num, by
      show (1 / 10 : ℝ) < 1 / 5 + 0
      norm_num⟩

end JointConsumptionLabourPortfolio

#print axioms JointConsumptionLabourPortfolio.joint_argmax_of_compatibility
#print axioms JointConsumptionLabourPortfolio.joint_argmax_bundle_leg
#print axioms JointConsumptionLabourPortfolio.crra_bundle_at_expenditure
#print axioms JointConsumptionLabourPortfolio.supplied_split_not_joint_argmax_NEGATIVE
#print axioms JointConsumptionLabourPortfolio.binding_hours_not_joint_at_lower_expenditure_NEGATIVE
#print axioms JointConsumptionLabourPortfolio.witness_concrete
