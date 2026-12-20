/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL assembly. Saving allocation between stocks is supplied, with log utility, full goods depreciation, common patience and fixed labour. Coupled transition convergence is OPEN.
 Exact construction: savings is set equal to the investment bill and retained is zero. Funding identity holds by construction. Derivation from household and operator budgets is OPEN. Reproduction legs 3 to 5 are field projections.

-/
import StationaryProductiveComputePath
import ComputationalOwnershipEquilibrium
import FirmComputeInvestmentFunding

/-!
# Productive-compute equilibrium (Stage 1176)

Assembly stage: the first working model. Stages 1171–1175 are joined
into one equilibrium object — resource costs deducted exactly once
(1171), household compute spending derived (1172), investment funded
from saving and retained cash (1173), goods, labour and compute
markets clearing jointly (1174), and a positive stationary state at
which both capital stocks reproduce themselves (1175), on the dated
compute transition of Stage 1147 and the replacement accounting of
Stage 1150. Interest-free throughout: investment is funded by saving
and retained earnings, never by an interest-bearing instrument.

This is a first working model, not the complete endogenous
reproducing economy targeted at Stage 1186. It inherits log utility,
full goods-capital depreciation, common patience, fixed labour
(`L = 1`), slack operator capacity, and a supplied allocation of
saving between the two capital stocks. Coupled transition convergence
is not claimed: Stage 1175's `legs_converge` covers the inherited
goods and compute legs separately. Ownership of the operators is not
pinned (Stage 1146). The three roadmap stages not absorbed by
1171–1175 (input–output network, endogenous compute productivity,
value-added distribution) remain post-1176 extensions; that decision
is recorded in the stage note, not silently dropped.

**Supplied:** parameters `A α β γ`, unit compute cost `uc` with input
prices `q a` pricing it, investment share `lam`, hardware price `ph`,
outflow rates `δw δr δo`. **Derived:** stationary stocks, prices,
quantities, funding, and the reproduction identities.

* `productive_compute_assembly_supplied_allocation` (headline): in the Stage 1175
  parameter region a `ProductiveComputeEq` exists, with positive
  stocks at the closed-form stationary state, clearing every date.
* `reproduction_identities`: on any such equilibrium the loop
  resources → production → distribution → household spending → funded
  investment → next-period state holds as identities, each arrow cited
  to its stage, with no external financing term.
* `worked_example`: explicit parameters
  `A = 4, α = 1/2, γ = 1/4, β = 2/3, uc = 1` giving
  `K* = C* = Kc* = 1`, `Y* = 4`, consumption `2`, funding `3/2`,
  verified by the compiler.
* `boundaries` (NEGATIVE bundle, by citation): compute is not free
  (1171), spending is not quantity (1172), unfunded investment is
  impossible (1173), clearing does not fund itself (1174), stationary
  reproduction is not free (1175), owners are not pinned (1146).
* `regressions`: `γ = 0` recovers Stage 1131's stationary capital;
  `C = 0` with `γ > 0` does not recover the two-factor economy
  (Stage 1167 essentiality) — the exact difference from Stage 1146's
  accounting, where the resource cost was carried undeducted.

**Status: PARTIAL.** Assembly of 1171–1175 under their stated
restrictions; the restrictions above are exactly what Wave 4 removes
on the way to Stage 1186.
-/

namespace ProductiveComputeEquilibrium

open ComputeAugmentedProduction JointComputeFactorChoice
  GoodsComputeResourceConstraint JointGoodsLabourComputeClearing
  StationaryProductiveComputePath

variable {κ J H : Type*} [Fintype κ] [Fintype J] [Fintype H]

/-- One stationary productive-compute equilibrium: joint clearing at
the stationary state (1174), investment funded from saving and
retained cash (1173), and compute replacement exactly meeting the
hardware investment rule with zero shortfall (1150/1175). The constant
path through these values clears and reproduces every date. -/
structure ProductiveComputeEq (A α β γ uc lam ph δw δr δo : ℝ)
    (q a : κ → ℝ) where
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
  clearing : JointClearing A α γ K 1 C w r uc cons K (γ * Y A α γ K 1 C)
    q a
  funding : FirmComputeInvestmentFunding.Funding savings retained K
    (ph * (lam * (γ * Y A α γ K 1 C) / ph))
  shortfall_zero :
    ComputeReplacementPolicy.shortfall (fun _ => Kc)
      (fun _ => lam * (γ * Y A α γ K 1 C) / ph)
      (fun _ => δw) (fun _ => δr) (fun _ => δo) 0 = 0

/-- **Headline: a productive-compute equilibrium exists.** In the
Stage 1175 parameter region the closed-form stationary state clears
jointly, states funding at constructed funds, and reproduces its
compute stock with zero replacement shortfall. Construction by
assembly of Stages 1174 and 1175; no new analysis. -/
theorem productive_compute_assembly_supplied_allocation (A α β γ uc lam ph δw δr δo : ℝ)
    (q a : κ → ℝ)
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hαβ : α * β < 1) (huc : 0 < uc)
    (hqa : unitCost q a = uc)
    (hlam : 0 < lam) (hph : 0 < ph) (hδ : 0 < δw + δr + δo) :
    ∃ eq : ProductiveComputeEq A α β γ uc lam ph δw δr δo q a,
      eq.K = KsC A α β γ uc ∧ eq.C = Cs A α β γ uc ∧
      eq.Kc = Kcs A α β γ uc lam ph (δw + δr + δo) ∧
      ∀ _t : ℕ, JointClearing A α γ eq.K 1 eq.C eq.w eq.r uc eq.cons
        eq.K (γ * Y A α γ eq.K 1 eq.C) q a := by
  obtain ⟨hC, hK, hYpos, -, -, -⟩ :=
    stationary_equations A α β γ uc hA hα hβ hγ hγ1 hαγ huc
  obtain ⟨w, r, cons, hclear, -, -⟩ :=
    stationary_clearing A α β γ uc q a hA hα hβ hγ hγ1 hαγ hαβ huc hqa
  have hKc : 0 < Kcs A α β γ uc lam ph (δw + δr + δo) := by
    unfold Kcs
    exact div_pos (div_pos (mul_pos hlam (mul_pos hγ hYpos)) hph) hδ
  have hshort := (compute_reproduction A α β γ uc lam ph δw δr δo
    hph hδ 0).2.1
  refine ⟨⟨KsC A α β γ uc, Kcs A α β γ uc lam ph (δw + δr + δo),
    Cs A α β γ uc, w, r, cons,
    KsC A α β γ uc + ph * (lam * (γ * Ys A α β γ uc) / ph), 0,
    hK, hKc, hC, hclear, ⟨by simp only [Ys]; ring, by positivity, le_refl 0⟩, ?_⟩,
    rfl, rfl, rfl, fun _ => hclear⟩
  exact hshort

/-- **The reproduction loop is closed.** On any productive-compute
equilibrium: factor payments exhaust gross output and factor incomes
net output (1174), household spending is compute's Euler share
(1172/1174), goods plus compute investment equals saving plus
retained cash with no external financing term (1173), and compute
replacement shortfall is zero (1150). -/
theorem reproduction_identities (A α β γ uc lam ph δw δr δo : ℝ)
    (q a : κ → ℝ) (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ < 1) (huc : 0 < uc)
    (eq : ProductiveComputeEq A α β γ uc lam ph δw δr δo q a) :
    eq.w * 1 + eq.r * eq.K + uc * eq.C = Y A α γ eq.K 1 eq.C ∧
      eq.w * 1 + eq.r * eq.K = netOutput A α γ eq.K 1 eq.C q a ∧
      uc * eq.C = γ * Y A α γ eq.K 1 eq.C ∧
      eq.K + ph * (lam * (γ * Y A α γ eq.K 1 eq.C) / ph)
        = eq.savings + eq.retained ∧
      ComputeReplacementPolicy.shortfall (fun _ => eq.Kc)
        (fun _ => lam * (γ * Y A α γ eq.K 1 eq.C) / ph)
        (fun _ => δw) (fun _ => δr) (fun _ => δo) 0 = 0 := by
  obtain ⟨h1, h2, -, -, -⟩ := joint_clearing_consistent A α γ eq.K 1 eq.C
    eq.w eq.r uc eq.cons eq.K (γ * Y A α γ eq.K 1 eq.C) q a
    hA eq.K_pos one_pos hγ hγ1 huc eq.clearing
  exact ⟨h1, h2, eq.clearing.household_demand, eq.funding.identity,
    eq.shortfall_zero⟩

/-- **Worked example, verified by the compiler.** At
`A = 4, α = 1/2, γ = 1/4, β = 2/3, uc = 1` the stationary state is
`K* = C* = 1`, `Y* = 4`; with `lam = 1/2, ph = 1` and total outflow
`1/2` the compute stock is `Kc* = 1`; consumption is `2` and total
funding is `3/2`. Every number is checked, none asserted. -/
theorem worked_example :
    KsC 4 (1 / 2) (2 / 3) (1 / 4) 1 = 1 ∧
      Cs 4 (1 / 2) (2 / 3) (1 / 4) 1 = 1 ∧
      Ys 4 (1 / 2) (2 / 3) (1 / 4) 1 = 4 ∧
      Kcs 4 (1 / 2) (2 / 3) (1 / 4) 1 (1 / 2) 1 (1 / 2) = 1 ∧
      (1 - 1 / 4 : ℝ) * 4 - 1 = 2 ∧
      (1 : ℝ) + 1 * ((1 / 2) * ((1 / 4) * 4) / 1) = 3 / 2 := by
  have hratio : ratio (1 / 2) (2 / 3) (1 / 4) 1 = 1 := by
    unfold ratio
    norm_num
  have hCs : Cs 4 (1 / 2) (2 / 3) (1 / 4) 1 = 1 := by
    unfold Cs
    rw [hratio]
    norm_num
  have hKsC : KsC 4 (1 / 2) (2 / 3) (1 / 4) 1 = 1 := by
    unfold KsC
    rw [hratio, hCs]
    norm_num
  have hYs : Ys 4 (1 / 2) (2 / 3) (1 / 4) 1 = 4 := by
    unfold Ys Y
    rw [hKsC, hCs]
    norm_num
  refine ⟨hKsC, hCs, hYs, ?_, by norm_num, by norm_num⟩
  unfold Kcs
  rw [hYs]
  norm_num

/-- **Boundaries (NEGATIVE bundle, by citation).** The milestone's
limits are part of the milestone: compute is not free (1171),
spending is not quantity (1172), unfunded investment is impossible
(1173), clearing does not fund itself (1174), stationary replacement
above available funds is not fundable (1175), and the ownership split
is not pinned (1146). -/
theorem boundaries (A α β γ uc lam ph δw δr δo : ℝ) (q a : κ → ℝ)
    (_cons invG θ e p₁ p₂ savings retained : ℝ)
    (σ σ' : J → ℝ) (shares : H → ℝ) (Mt : ℝ) (k : κ) (t : ℕ)
    (hA : 0 < A) (hγ : 0 < γ) (huc : 0 < uc)
    (eq : ProductiveComputeEq A α β γ uc lam ph δw δr δo q a)
    (hθ : 0 < θ) (he : 0 < e) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hpne : p₁ ≠ p₂)
    (hshares : ∑ i, shares i = 1)
    (hgt : savings + retained < invG + uc * eq.C)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (hbill : savings + retained - KsC A α β γ uc
      < ph * ComputeReplacementPolicy.required
          (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
          (fun _ => δw) (fun _ => δr) (fun _ => δo) t)
    (hσ : ∑ j, σ j = 1) (hσ' : ∑ j, σ' j = 1) :
    (eq.cons + eq.K < Y A α γ eq.K 1 eq.C ∧
      Y A α γ eq.K 1 eq.C - (eq.cons + eq.K) = unitCost q a * eq.C) ∧
      (p₁ * HouseholdComputeDemand.computeDemand θ p₁ e
        = p₂ * HouseholdComputeDemand.computeDemand θ p₂ e ∧
        HouseholdComputeDemand.computeDemand θ p₁ e
          ≠ HouseholdComputeDemand.computeDemand θ p₂ e) ∧
      ¬ FirmComputeInvestmentFunding.Funding savings retained invG
        (uc * eq.C) ∧
      ¬ FirmComputeInvestmentFunding.Funding 0 0 eq.K (uc * eq.C) ∧
      ¬ FirmComputeInvestmentFunding.Fundable savings retained
        (KsC A α β γ uc)
        (ph * ComputeReplacementPolicy.required
          (fun _ => Kcs A α β γ uc lam ph (δw + δr + δo))
          (fun _ => δw) (fun _ => δr) (fun _ => δo) t) ∧
      (∑ j, ComputeIndustryGE.out q a Mt σ j
        = ∑ j, ComputeIndustryGE.out q a Mt σ' j) := by
  have hqa : unitCost q a = uc := eq.clearing.price_cost.symm
  have hfree := compute_not_free A α γ eq.K 1 eq.C q a eq.cons eq.K
    eq.clearing.goods eq.C_pos (by rw [hqa]; exact huc)
  have hspend := HouseholdComputeDemand.spending_not_quantity
    hθ he hp₁ hp₂ hpne
  have hunfunded :=
    (FirmComputeInvestmentFunding.unfunded_investment_impossible
      shares hshares hgt).1
  have hclear := clearing_without_funding A α γ eq.K 1 eq.C eq.w eq.r
    uc eq.cons eq.K (γ * Y A α γ eq.K 1 eq.C) q a
    hA eq.K_pos one_pos hγ huc eq.clearing
  have hnotfree := stationary_not_free A α β γ uc lam ph δw δr δo
    savings retained t hsav hret hbill
  have howners := (ComputationalOwnershipEquilibrium.owners_not_pinned
    (κ := κ) (J := J) (a := a) (q := q) (σ := σ) (σ' := σ')
    hσ hσ' Mt k).1
  exact ⟨⟨hfree.1, hfree.2.1⟩, ⟨hspend.1, hspend.2.1⟩, hunfunded,
    hclear, hnotfree, howners⟩

/-- **Regressions.** At `γ = 0` the stationary equation is Stage
1131's and capital is `Ks` (1175). At `C = 0` with `γ > 0` output is
zero and the two-factor economy is not recovered (1167): productive
compute is essential, so the pre-1167 economy is the `γ = 0` special
case only — the exact difference from Stage 1146, where compute was a
consumption good with its resource cost carried undeducted. -/
theorem regressions (A α β γ K C : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hK : 0 < K) (hC : 0 < C) (hγ : 0 < γ)
    (hKeq : K = α * β * Y A α 0 K 1 C) :
    (Y A α 0 K 1 C = FactorPrices.output A α K 1 ∧
      K = EndogenousStationaryGE.Ks A α β) ∧
      (Y A α γ K 1 0 = 0 ∧
        Y A α γ K 1 0 ≠ FactorPrices.output A α K 1) := by
  have hzero := zero_gamma_recovers A α β K C hA hα hα1 hβ hK hC hKeq
  have hess := no_compute_no_output A α γ K 1 hγ hA hK one_pos
  exact ⟨hzero, hess.1, hess.2.2⟩

end ProductiveComputeEquilibrium

#print axioms ProductiveComputeEquilibrium.productive_compute_assembly_supplied_allocation
#print axioms ProductiveComputeEquilibrium.reproduction_identities
#print axioms ProductiveComputeEquilibrium.worked_example
#print axioms ProductiveComputeEquilibrium.boundaries
#print axioms ProductiveComputeEquilibrium.regressions
