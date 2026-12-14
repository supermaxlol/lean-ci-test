/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister
import ComputeClaims
import ComputeOwnershipDistribution
import FirmComputeInvestmentFunding
import LongRunComputeIndustryEquilibrium
import PartialDepreciationHouseholdSaving

/-!
# Household portfolio allocation between goods capital and compute claims (Stage 1182)

Stage 1173 proved the funding identity `invGoods + invComputeCash = savings + retained`
but supplied the allocation of saving between the two stocks, and Stage 1176 kept that
allocation supplied. This stage derives the allocation margin. A household splitting total
funds `F` with `x` into goods capital and `F - x` into compute ownership claims earns the
goods gross return of Stage 1177, `1 - δ + rentC A α γ K L C`, on the first part and the
compute gross return `1 - δc + p / q` on the second, where `p / q` is gross receipts per
unit of claim book value. The yield is stated gross, before the replacement reserve, so
depreciation is deducted exactly once: Stage 1126's cash flow already subtracts the reserve
`q * δc * B`, and `compute_return_eq` shows the compute gross return is one plus that
after-reserve cash flow per unit claim value. Defining the yield from the after-reserve
cash flow and then subtracting `δc` again would double-count depreciation.

**Supplied:** the claim price formation behind `p` and `q` (clearing the claim market is
Stage 1207), the state `(K, L, C)`, depreciation rates, total funds, and ownership shares
(the share dynamics of Stage 1181 are not imported; shares enter here as a simplex).
**Derived:** the return-equalisation condition for an interior allocation, the corner
allocations, the endogenous split under the Stage 1173 identity, and the stationary
replacement split.

* `compute_return_eq`: the compute gross return `1 - δc + p / q` equals one plus Stage
  1126's after-reserve cash flow per unit claim value (Stage 1126 `owner_return`).
* `portfolio_optimal` (headline): an interior allocation, positive amounts in both
  stocks, is optimal exactly when net returns equalise,
  `1 - δ + rentC A α γ K L C = 1 - δc + p / q`. With linear returns there is no other
  interior optimum.
* `euler_portfolio`: at equalised returns the Stage 1177 Euler equation holds with the
  compute return in place of the goods return, so the household is indifferent at the
  margin between the two claims (Stage 1177 `euler_partial`).
* `corner_characterisation`: if either return strictly dominates, the optimum is the
  corresponding corner, uniquely. With a goods replacement floor `repG` imposed and the
  compute return dominating, the optimum is replacement-only goods investment `x = repG`;
  symmetrically, with a compute replacement floor `repC` and the goods return
  dominating, compute investment is exactly `repC`. Corners are characterised by
  inequalities, not assumed away.
* `allocation_derived`: an interior funded allocation (Stage 1173 `Funding`) forces
  return equalisation and the split exhausts saving plus retained cash, with allocation
  shares summing to one. Return equalisation alone does not pin the split: at equal
  returns every feasible split is optimal, so the split itself is pinned by replacement
  requirements and funding, as in `stationary_portfolio`, not by returns.
* `payout_shrinks_compute_allocation`: raising distributions by `Δ` at fixed saving and
  goods investment lowers the compute allocation by exactly `Δ` (Stage 1173
  `distribution_crowds_out`), so the portfolio margin inherits the funding margin.
* `claims_reconcile_portfolio`: household claim holdings sum to the operator book value
  of serviceable hardware (Stage 1148 `claims_reconcile`, Stage 1126 `claims_conserve`
  inside it), and dividends split by the same shares (Stage 1144 `dividends_by_share`).
  Portfolio holdings and distributions are consistent.
* `stationary_portfolio`: when both stocks are exactly replaced, goods investment
  `δ * K` and compute investment `q * δc * Kc`, funding requires
  `savings + retained = δ * K + q * δc * Kc`, the allocation shares are explicit, dated
  compute replacement is fundable exactly when its bill fits the funds left after goods
  replacement (Stage 1173 `replacement_funded_iff`), and operator rent covers the
  replacement and holding bill exactly at full-cost pricing (Stage 1163
  `replacement_funded_in_long_run`). This is conditional on the stationary allocations;
  existence of the stationary state is Stage 1184.
* `supplied_allocation_suboptimal` (NEGATIVE): a fixed allocation share `s ∈ (0, 1)`
  (the Stage 1176 form) is strictly suboptimal whenever returns differ. The loss against
  the goods corner is `(Rg - Rc) * (1 - s) * F` and against the compute corner
  `(Rc - Rg) * s * F`: return gap times misallocated saving, signed.

**Built on.** Stage 1173 (`Funding`, `Fundable`, `replacement_funded_iff`,
`distribution_crowds_out`), Stage 1126 (`cashFlow`, `owner_return`, `claims_conserve`),
Stage 1144 (`dividends_by_share`), Stage 1148 (`Register`, `claims_reconcile`), Stage
1163 (`replacement_funded_in_long_run`), Stage 1177 (`grossReturn`, `policyCons`,
`euler_partial`), Stage 1167 (`rentC`, inside `grossReturn`).

**Status: PARTIAL.** The allocation margin is derived for one date with deterministic
linear returns, but claim prices are supplied rather than formed in a clearing market
(Stage 1207), risk is absent (Wave 5), borrowing constraints are Stage 1183, and the
stationary state whose replacement split is characterised here is Stage 1184. At
equalised returns the split is not pinned by returns alone.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

namespace HouseholdPortfolioComputeEquilibrium

open Finset

/-- Gross return on compute ownership claims: surviving book value `1 - δc` plus gross
receipts `p / q` per unit of claim book value. Gross, so depreciation is deducted once. -/
noncomputable def computeReturn (δc p q : ℝ) : ℝ := 1 - δc + p / q

/-- Next-date value of splitting funds `F` with `x` in goods capital at gross return
`Rg` and `F - x` in compute claims at gross return `Rc`. -/
def portfolioValue (Rg Rc F x : ℝ) : ℝ := Rg * x + Rc * (F - x)

/-- **The compute return is one plus after-reserve cash flow per claim value.** Stage
1126's cash flow already subtracts the replacement reserve, so no second depreciation
term appears. -/
theorem compute_return_eq {δc p q B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    computeReturn δc p q
      = 1 + ComputeClaims.cashFlow p q δc 0 B / (q * B) := by
  have h := (ComputeClaims.owner_return (p := p) (q := q) (δh := δc)
    (ρ := 0) (B := B) hq hB).1
  unfold computeReturn
  rw [h]
  ring

/-- **Interior allocation exactly at return equalisation.** A split with positive
amounts in both stocks is optimal if and only if the goods gross return
`1 - δ + rentC A α γ K L C` (Stage 1177 `grossReturn`) equals the compute gross return
`1 - δc + p / q`. -/
theorem portfolio_optimal (A α γ δ K L C δc p q F : ℝ) (hF : 0 < F) :
    (∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
        portfolioValue (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
            (computeReturn δc p q) F y
          ≤ portfolioValue (PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C)
            (computeReturn δc p q) F x)
      ↔ PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
          = computeReturn δc p q := by
  set Rg := PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
  set Rc := computeReturn δc p q
  have hid : ∀ x y, portfolioValue Rg Rc F x - portfolioValue Rg Rc F y
      = (Rg - Rc) * (x - y) := fun x y => by unfold portfolioValue; ring
  constructor
  · rintro ⟨x, hx0, hxF, hopt⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : 0 < portfolioValue Rg Rc F 0 - portfolioValue Rg Rc F x := by
        rw [hid 0 x]
        have : (0:ℝ) < (Rc - Rg) * x := mul_pos (by linarith) hx0
        linarith
      have := hopt 0 le_rfl hF.le
      linarith
    · have hgap : 0 < portfolioValue Rg Rc F F - portfolioValue Rg Rc F x := by
        rw [hid F x]
        exact mul_pos (by linarith) (by linarith)
      have := hopt F hF.le le_rfl
      linarith
  · intro heq
    refine ⟨F / 2, by linarith, by linarith, fun y _ _ => ?_⟩
    have hconst : ∀ z, portfolioValue Rg Rc F z = Rg * F := by
      intro z
      unfold portfolioValue
      rw [← heq]
      ring
    have hy := hconst y
    have hx := hconst (F / 2)
    linarith

/-- **The Euler equation at equalised returns.** When the compute return equals the
goods return at the policy state, Stage 1177 consumption growth is `β` times the compute
return: the household margin is the same in either claim. -/
theorem euler_portfolio (A α γ β δ a0 : ℝ) (L C : ℕ → ℝ) (t : ℕ)
    (δc p q : ℝ)
    (heq : computeReturn δc p q
      = PartialDepreciationHouseholdSaving.grossReturn A α γ δ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ β δ a0 L C t)
          (L t) (C t)) :
    PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0 L C (t + 1)
      = β * computeReturn δc p q
        * PartialDepreciationHouseholdSaving.policyCons A α γ β δ a0 L C t := by
  rw [PartialDepreciationHouseholdSaving.euler_partial A α γ β δ a0 L C t, ← heq]

/-- **Corners characterised.** A strictly dominating return drives the optimum to the
corresponding corner, uniquely. Under a replacement floor on the dominated stock, the
optimum holds that stock at replacement only and puts the rest in the dominating claim. -/
theorem corner_characterisation (Rg Rc F repG repC : ℝ) :
    (Rc > Rg → ∀ x, 0 ≤ x → x ≤ F →
        portfolioValue Rg Rc F x ≤ portfolioValue Rg Rc F 0 ∧
          (portfolioValue Rg Rc F x = portfolioValue Rg Rc F 0 → x = 0)) ∧
    (Rg > Rc → ∀ x, 0 ≤ x → x ≤ F →
        portfolioValue Rg Rc F x ≤ portfolioValue Rg Rc F F ∧
          (portfolioValue Rg Rc F x = portfolioValue Rg Rc F F → x = F)) ∧
    (Rc > Rg → repG ≤ F → ∀ x, repG ≤ x → x ≤ F →
        portfolioValue Rg Rc F x ≤ portfolioValue Rg Rc F repG ∧
          (portfolioValue Rg Rc F x = portfolioValue Rg Rc F repG → x = repG)) ∧
    (Rg > Rc → repC ≤ F → ∀ x, 0 ≤ x → x ≤ F - repC →
        portfolioValue Rg Rc F x ≤ portfolioValue Rg Rc F (F - repC) ∧
          (portfolioValue Rg Rc F x = portfolioValue Rg Rc F (F - repC)
            → x = F - repC)) := by
  have hid : ∀ x y, portfolioValue Rg Rc F x - portfolioValue Rg Rc F y
      = (Rg - Rc) * (x - y) := fun x y => by unfold portfolioValue; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdom x hx0 _
    have hdiff := hid x 0
    have hle : (Rg - Rc) * (x - 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · linarith
    · linarith
  · intro hdom x _ hxF
    have hdiff := hid x F
    have hle : (Rg - Rc) * (x - F) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · linarith
    · linarith
  · intro hdom _ x hxrep _
    have hdiff := hid x repG
    have hle : (Rg - Rc) * (x - repG) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · linarith
    · linarith
  · intro hdom _ x _ hxle
    have hdiff := hid x (F - repC)
    have hle : (Rg - Rc) * (x - (F - repC)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · linarith
    · linarith

/-- **The funded split is derived, and returns do not pin it.** An interior allocation
satisfying the Stage 1173 funding identity forces return equalisation, exhausts saving
plus retained cash with shares summing to one, and at the equalised returns every
feasible split is optimal: the split is pinned by funding and replacement requirements,
not by returns alone. -/
theorem allocation_derived {Rg Rc savings retained g c : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained g c)
    (hg : 0 < g) (hc : 0 < c) (hden : savings + retained ≠ 0)
    (hopt : ∀ y, 0 ≤ y → y ≤ g + c →
      portfolioValue Rg Rc (g + c) y ≤ portfolioValue Rg Rc (g + c) g) :
    Rg = Rc ∧ g + c = savings + retained ∧
      g / (savings + retained) + c / (savings + retained) = 1 ∧
      ∀ g', 0 ≤ g' → g' ≤ g + c →
        portfolioValue Rg Rc (g + c) g' ≤ portfolioValue Rg Rc (g + c) g := by
  have hid : ∀ x y, portfolioValue Rg Rc (g + c) x
      - portfolioValue Rg Rc (g + c) y = (Rg - Rc) * (x - y) :=
    fun x y => by unfold portfolioValue; ring
  have heq : Rg = Rc := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : 0 < portfolioValue Rg Rc (g + c) 0
          - portfolioValue Rg Rc (g + c) g := by
        rw [hid 0 g]
        have : (0:ℝ) < (Rc - Rg) * g := mul_pos (by linarith) hg
        linarith
      have := hopt 0 le_rfl (by linarith)
      linarith
    · have hgap : 0 < portfolioValue Rg Rc (g + c) (g + c)
          - portfolioValue Rg Rc (g + c) g := by
        rw [hid (g + c) g]
        have : (0:ℝ) < (Rg - Rc) * c := mul_pos (by linarith) hc
        linarith
      have := hopt (g + c) (by linarith) le_rfl
      linarith
  refine ⟨heq, hfund.identity, ?_, fun g' _ _ => ?_⟩
  · rw [← add_div, hfund.identity, div_self hden]
  · have hconst : ∀ z, portfolioValue Rg Rc (g + c) z = Rg * (g + c) := by
      intro z
      unfold portfolioValue
      rw [← heq]
      ring
    have h1 := hconst g'
    have h2 := hconst g
    linarith

/-- **Distributions shrink the compute allocation one for one.** At fixed saving and
goods investment, raising distributions by `Δ` lowers retained cash and the funded
compute allocation by exactly `Δ` (Stage 1173 `distribution_crowds_out`). -/
theorem payout_shrinks_compute_allocation
    {b b' : ComputeFirmBudgetPath.Budget} {savings invGoods c c' Δ : ℝ}
    (t : ℕ)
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
    c' = c - Δ ∧
      FirmComputeInvestmentFunding.retainedOf b' t
        = FirmComputeInvestmentFunding.retainedOf b t - Δ :=
  let h := FirmComputeInvestmentFunding.distribution_crowds_out
    (b := b) (b' := b') (savings := savings) (invGoods := invGoods)
    (c := c) (c' := c') (Δ := Δ) t hrec hresale hin hwages hmaint hdist
    hfund hfund'
  ⟨h.2, h.1⟩

/-- **Claim holdings reconcile and dividends follow holdings.** Household claims sum to
the book value of serviceable hardware in the Stage 1148 register, the replacement
reserve splits by outflow cause, and dividends from free cash split by the same shares
(Stage 1144 `dividends_by_share`). -/
theorem claims_reconcile_portfolio {H J : Type*} [Fintype H] [Fintype J]
    (r : ComputeAssetRegister.Register J) (sh : H → ℝ)
    (hsh : ∀ i, 0 ≤ sh i) (hsum : ∑ i, sh i = 1)
    (p q c d b : ℝ) (xs : List ℝ) (t : ℕ) (Kcp : ℕ → ℝ) (δc : ℕ → ℝ)
    (hdec : δc t * Kcp t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
      + (∑ j, r.resold j t))
    (hd0 : 0 ≤ d) (hd : d ≤ b - FormationLedgerCore.bufferNeeded xs) :
    (∑ i, sh i * (q * r.Kreg t)) = q * r.Kreg t ∧
      ComputeClaims.cashFlow p q (δc t) c (Kcp t)
        = p * Kcp t - q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
            + (∑ j, r.resold j t)) - c ∧
      (∑ i, sh i * d) = d ∧ ∀ i, 0 ≤ sh i * d := by
  have hreg := ComputeAssetRegister.claims_reconcile (r := r) (Kc := Kcp)
    (δc := δc) sh hsum p q c t hdec
  have hdiv := ComputeOwnershipDistribution.dividends_by_share sh hsh hsum
    (b := b) (d := d) xs hd0 hd
  exact ⟨hreg.1, hreg.2, hdiv.2.1, hdiv.2.2⟩

/-- **The stationary replacement split.** Replacing both stocks exactly, goods
investment `δ * K` and compute investment `q * δc * Kc`, is funded exactly by saving
plus retained cash; allocation shares are explicit; dated compute replacement fits
exactly when its bill fits the funds left after goods replacement (Stage 1173); and
operator rent covers replacement plus holding exactly at full-cost pricing (Stage
1163). Conditional on the stationary allocations: existence is Stage 1184. -/
theorem stationary_portfolio {savings retained δ K q δc Kc p c₀ holding : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      (δ * K) (q * δc * Kc))
    (hKc : 0 < Kc) (hden : savings + retained ≠ 0)
    (Kcp δw δr δo : ℕ → ℝ) (t : ℕ) :
    savings + retained = δ * K + q * δc * Kc ∧
      (δ * K) / (savings + retained) + (q * δc * Kc) / (savings + retained) = 1 ∧
      FirmComputeInvestmentFunding.Fundable savings retained (δ * K)
        (q * δc * Kc) ∧
      (FirmComputeInvestmentFunding.Fundable savings retained (δ * K)
          (q * ComputeReplacementPolicy.required Kcp δw δr δo t)
        ↔ q * ComputeReplacementPolicy.required Kcp δw δr δo t
            ≤ savings + retained - δ * K) ∧
      ((q * δc + holding) * Kc ≤ (p - c₀) * Kc
        ↔ c₀ + q * δc + holding ≤ p) := by
  have hrep := (FirmComputeInvestmentFunding.replacement_funded_iff
    (Kc := Kcp) (I := Kcp) (δw := δw) (δr := δr) (δo := δo) (q := q)
    (savings := savings) (retained := retained) (invGoods := δ * K) t
    hfund.savings_nonneg hfund.retained_nonneg).1
  have hprice := (LongRunComputeIndustryEquilibrium.replacement_funded_in_long_run
    (δc := δc) (p := p) (c₀ := c₀) (q := q) (holding := holding) (K := Kc)
    hKc).1
  refine ⟨hfund.identity.symm, ?_, ⟨le_of_eq hfund.identity,
    hfund.savings_nonneg, hfund.retained_nonneg⟩, hrep, hprice⟩
  rw [← add_div, hfund.identity, div_self hden]

/-- **NEGATIVE: a supplied fixed allocation is suboptimal when returns differ.** The
fixed share `s ∈ (0, 1)` of Stage 1176 form loses `(Rg - Rc) * (1 - s) * F` against
the goods corner and `(Rc - Rg) * s * F` against the compute corner; one of the two is
strictly positive whenever `Rg ≠ Rc`. Return gap times misallocated saving. -/
theorem supplied_allocation_suboptimal {Rg Rc F s : ℝ}
    (hF : 0 < F) (hs0 : 0 < s) (hs1 : s < 1) (hne : Rg ≠ Rc) :
    (∃ y, 0 ≤ y ∧ y ≤ F ∧
        portfolioValue Rg Rc F (s * F) < portfolioValue Rg Rc F y) ∧
      portfolioValue Rg Rc F F - portfolioValue Rg Rc F (s * F)
        = (Rg - Rc) * (1 - s) * F ∧
      portfolioValue Rg Rc F 0 - portfolioValue Rg Rc F (s * F)
        = (Rc - Rg) * s * F := by
  have hgoods : portfolioValue Rg Rc F F - portfolioValue Rg Rc F (s * F)
      = (Rg - Rc) * (1 - s) * F := by unfold portfolioValue; ring
  have hcomp : portfolioValue Rg Rc F 0 - portfolioValue Rg Rc F (s * F)
      = (Rc - Rg) * s * F := by unfold portfolioValue; ring
  refine ⟨?_, hgoods, hcomp⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨0, le_rfl, hF.le, ?_⟩
    have hpos : (0:ℝ) < (Rc - Rg) * s * F :=
      mul_pos (mul_pos (by linarith) hs0) hF
    linarith
  · refine ⟨F, hF.le, le_rfl, ?_⟩
    have hpos : (0:ℝ) < (Rg - Rc) * (1 - s) * F :=
      mul_pos (mul_pos (by linarith) (by linarith)) hF
    linarith

end HouseholdPortfolioComputeEquilibrium

#print axioms HouseholdPortfolioComputeEquilibrium.computeReturn
#print axioms HouseholdPortfolioComputeEquilibrium.portfolioValue
#print axioms HouseholdPortfolioComputeEquilibrium.compute_return_eq
#print axioms HouseholdPortfolioComputeEquilibrium.portfolio_optimal
#print axioms HouseholdPortfolioComputeEquilibrium.euler_portfolio
#print axioms HouseholdPortfolioComputeEquilibrium.corner_characterisation
#print axioms HouseholdPortfolioComputeEquilibrium.allocation_derived
#print axioms HouseholdPortfolioComputeEquilibrium.payout_shrinks_compute_allocation
#print axioms HouseholdPortfolioComputeEquilibrium.claims_reconcile_portfolio
#print axioms HouseholdPortfolioComputeEquilibrium.stationary_portfolio
#print axioms HouseholdPortfolioComputeEquilibrium.supplied_allocation_suboptimal
