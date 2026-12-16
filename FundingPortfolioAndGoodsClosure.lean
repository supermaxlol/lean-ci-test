/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HouseholdBestResponseCorrespondence
import FirmComputeInvestmentFunding
import HouseholdPortfolioComputeEquilibrium
import ComputeInvestmentFundingClearing
import GoodsComputeResourceConstraint
import HouseholdComputeDemand
import ComputeBudgetWalrasConsistency

/-!
# Funding, portfolio and goods closure (Stage 1251)

Wave 11 eliminates Stage 1244's supplied `DateConsistency` clause by
clause. Stage 1249 derived income, saving and expenditure, with the
distribution margin meeting the slack-price spending equation
`θ * e = γ * Y`. Stage 1250 derived operator supply attainability at
price equal to unit cost. This stage closes the funding, portfolio
and goods legs: investment quantities are defined from saving,
retained cash and a portfolio best-response split, so the funding
identity holds by construction, and the goods identity is reduced
to one exact equation for the split.

**Order of determination, recorded once.** Saving comes from Stage
1249 and retained cash from the budget interface (Stage 1252 makes
the budget dated; here surplus is an interface parameter, labelled
as such). Funds are saving plus retained. The portfolio split
`alloc` is a best response at the two returns (Stage 1240). Goods
investment is `alloc`; compute investment cash is the residual
`funds - alloc`, buying `invCOf` units at hardware price `ph`.
There is exactly one absorber in this stage — the split — and the
goods identity pins what it must be: `allocRequired`. Whether a
best response can be that number is then an exact corner-or-
equalisation condition, not an assumption. If it cannot, the
absorber must move elsewhere (distribution, retained, price regime
or expenditure target); that is stated, not solved by fiat.

**Results.**

* `funding_by_construction`: with `fundsOf`, `invGoods := alloc`
  and residual compute cash, Stage 1173's `Funding` structure is
  assembled, `ph * invCOf = funds - alloc`, and all quantities are
  non-negative from portfolio membership plus saving and retained
  non-negativity. No external funds (Stage 1173
  `no_external_funds` cited).
* `goods_identity_iff_alloc_required`: goods demand `(1 - θ) * e`
  (Stage 1172) plus goods investment plus resource cost equals
  output exactly when `alloc = allocRequired`. At the slack price,
  where expenditure meets `θ * e = γ * Y` and resource cost is
  `γ * Y`, the required split is `(1 - γ / θ) * Y`. The Walras
  value of a pure goods gap is the gap itself (Stage 1243
  `walrasValue`), so this is the goods component of the Walras
  identity once the other components clear.
* `theta_lt_gamma_no_closure` (NEGATIVE): if `θ < γ` and output is
  positive, the required split at the slack price is negative, so
  no portfolio selection closes the goods market there. The sign
  condition `γ ≤ θ` is a parameter condition for this regime,
  named rather than buried.
* `alloc_attainable_iff`: the required split is portfolio-optimal
  exactly when it is feasible and either a corner or returns
  equalise (Stage 1240 `portfolioBR_interval`). An interior
  required split forces `Rg = Rc`; a corner required split forces
  the return inequality in the corner's direction or equalisation.
  Return regime is a domain condition; preservation across dates
  is Stage 1254's question.
* `fundable_interval`: the three successor bounds — goods
  investment at most `δ * Kmax`, compute cash at most the hardware
  bill for the compute-stock cap, compute investment at least
  replacement of the current stock — hold for some split exactly
  when an explicit interval is non-empty. This is the condition
  Stage 1254's invariant domain must preserve.
* `retained_distribution_split`: a distribution meeting the
  spending equation and retained cash meeting a fundable minimum
  fit inside operating surplus, after a reserve top-up, exactly
  when one surplus bound holds. Distributions are paid only from
  what is free after the reserve (Stage B3
  `distributions_only_free` is the landed form of that rule; here
  surplus is the interface).
* `equalisation_not_persistent` (NEGATIVE): exhibited returns
  equal at one date and strict at the next, with the same interior
  required split optimal then not optimal. Interior portfolio
  closure is not self-sustaining without a price or return
  mechanism; equalisation at one date does not persist by itself.
* `closure_regressions`: Stage 1182's stationary portfolio form
  and Stage 1209's residual-claimant funding clearing as special
  cases, with their supplied hypotheses identified.

**Built on.** Stage 1249 (income, saving, distribution meeting
spending — interface quantities here); Stage 1250 (slack price,
supply attainability); Stage 1240 (`portfolioBR`,
`portfolioBR_interval`); Stage 1182 (`allocation_derived`,
`stationary_portfolio`, `computeReturn`); Stage 1173 (`Funding`,
`funding_identity`, `no_external_funds`, `replacement_funded_iff`);
Stage 1209 (`funding_split_of_supplied_funds`); Stage 1172
(`goodsDemand`); Stage 1171 (`resourceCostOf`,
`resource_cost_identity_of_supplied_prices`); Stage 1243 (`walrasValue`,
`walras_identity`); Stage 1150 (replacement requirement form);
Stage B3 (`distributions_only_free`).

**Status: PARTIAL.** Funding and goods closure are by construction
given saving, retained cash and surplus interfaces; the dated
budget that generates retained cash and surplus is Stage 1252.
The slack price is Stage 1250's regime. Return equalisation or a
corner regime, the sign condition `γ ≤ θ`, and the fundable
interval are domain conditions whose preservation is deferred to
Stage 1254. Integrated in the integrated library, compiled in the library; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** That returns equalise in equilibrium; that the
distribution and retained margins can always meet their targets
simultaneously (the surplus bound can fail); heterogeneous supply
or vector input-price formation; preservation of any domain
condition across dates; any number about a real economy.
-/

namespace FundingPortfolioAndGoodsClosure

/-- Funds available for investment at a date: household saving
(Stage 1249) plus retained operator cash (budget interface,
Stage 1252). There is no external-funds term. -/
def fundsOf (savings retained : ℝ) : ℝ := savings + retained

#print axioms FundingPortfolioAndGoodsClosure.fundsOf

/-- Compute investment in units: the residual cash after the
goods split, at hardware price `ph`. -/
noncomputable def invCOf (ph funds alloc : ℝ) : ℝ := (funds - alloc) / ph

#print axioms FundingPortfolioAndGoodsClosure.invCOf

/-- The goods split the goods identity requires: output less
household goods demand `(1 - θ) * e` (Stage 1172) less the
resource cost of compute (Stage 1171). -/
def allocRequired (θ Y e resource : ℝ) : ℝ :=
  Y - (1 - θ) * e - resource

#print axioms FundingPortfolioAndGoodsClosure.allocRequired

/-- **Funding by construction.** With funds defined as saving
plus retained, goods investment the portfolio split and compute
cash the residual, Stage 1173's `Funding` holds, the hardware
bill identity `ph * invCOf = funds - alloc` holds, and every
quantity is non-negative. The attainable funding leg of Stage
1244 is discharged by definition, not assumed. -/
theorem funding_by_construction (savings retained alloc Rg Rc ph : ℝ)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained) (hph : 0 < ph)
    (halloc : alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
      Rg Rc (fundsOf savings retained)) :
    FirmComputeInvestmentFunding.Funding savings retained alloc
        (fundsOf savings retained - alloc) ∧
      ph * invCOf ph (fundsOf savings retained) alloc
        = fundsOf savings retained - alloc ∧
      0 ≤ fundsOf savings retained ∧ 0 ≤ alloc ∧
      alloc ≤ fundsOf savings retained ∧
      0 ≤ fundsOf savings retained - alloc ∧
      0 ≤ invCOf ph (fundsOf savings retained) alloc ∧
      alloc + (fundsOf savings retained - alloc)
        ≤ savings + retained := by
  obtain ⟨h0, hle, -⟩ := halloc
  have hfunds : 0 ≤ fundsOf savings retained := by
    unfold fundsOf; linarith
  have hfund : FirmComputeInvestmentFunding.Funding savings retained
      alloc (fundsOf savings retained - alloc) :=
    ⟨by unfold fundsOf; ring, hsav, hret⟩
  refine ⟨hfund, ?_, hfunds, h0, hle, by linarith, ?_, ?_⟩
  · unfold invCOf
    field_simp
  · unfold invCOf
    exact div_nonneg (by linarith) hph.le
  · exact (FirmComputeInvestmentFunding.no_external_funds hfund h0
      (by linarith)).1

#print axioms FundingPortfolioAndGoodsClosure.funding_by_construction

/-- **The goods identity is one equation for the split.** Goods
demand plus goods investment plus resource cost equals output
exactly when the split is `allocRequired`. At the slack price,
expenditure meeting `θ * e = γ * Y` (Stage 1249) and resource
cost `γ * Y` (price equal to unit cost, firm expenditure share,
Stages 1169/1250) give the required split `(1 - γ / θ) * Y`.
A pure goods gap has Walras value equal to itself (Stage 1243),
so with the other components clearing this is the goods leg of
the Walras identity. -/
theorem goods_identity_iff_alloc_required
    (θ γ Y e resource alloc p : ℝ) (hθ : θ ≠ 0)
    (hspend : θ * e = γ * Y) (hresource : resource = γ * Y) :
    (HouseholdComputeDemand.goodsDemand θ e + alloc + resource = Y
        ↔ alloc = allocRequired θ Y e resource) ∧
      allocRequired θ Y e resource = (1 - γ / θ) * Y ∧
      ComputeBudgetWalrasConsistency.walrasValue p
          (HouseholdComputeDemand.goodsDemand θ e + alloc + resource
            - Y, 0, 0, 0)
        = HouseholdComputeDemand.goodsDemand θ e + alloc + resource
            - Y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold HouseholdComputeDemand.goodsDemand allocRequired
    constructor <;> intro h <;> linarith
  · unfold allocRequired
    rw [hresource]
    have he : (1 - θ) * e = e - γ * Y := by linarith [hspend]
    rw [he]
    have he2 : e = γ * Y / θ := by
      field_simp
      linarith [hspend]
    rw [he2]
    field_simp
    ring
  · unfold ComputeBudgetWalrasConsistency.walrasValue
    simp

#print axioms FundingPortfolioAndGoodsClosure.goods_identity_iff_alloc_required

/-- **NEGATIVE: taste below the compute exponent cannot close at
the slack price.** If `θ < γ` with positive output and taste,
the required split `(1 - γ / θ) * Y` is negative, while every
portfolio selection is non-negative; so no best-response split
closes the goods market at the slack price. The absorber must
move — price regime or expenditure target — and `γ ≤ θ` is a
named parameter condition of this regime. -/
theorem theta_lt_gamma_no_closure (θ γ Y e resource Rg Rc funds : ℝ)
    (hθ0 : 0 < θ) (hlt : θ < γ) (hY : 0 < Y)
    (hspend : θ * e = γ * Y) (hresource : resource = γ * Y) :
    allocRequired θ Y e resource < 0 ∧
      ∀ alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          Rg Rc funds,
        HouseholdComputeDemand.goodsDemand θ e + alloc + resource
          ≠ Y := by
  have hreq := (goods_identity_iff_alloc_required θ γ Y e resource
    0 0 hθ0.ne' hspend hresource).2.1
  have hneg : allocRequired θ Y e resource < 0 := by
    rw [hreq]
    have hγθ : 1 < γ / θ := by
      rw [lt_div_iff₀ hθ0]
      linarith
    have : (1 - γ / θ) * Y < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hY
    exact this
  refine ⟨hneg, fun alloc halloc hgoods => ?_⟩
  have hiff := (goods_identity_iff_alloc_required θ γ Y e resource
    alloc 0 hθ0.ne' hspend hresource).1
  have : alloc = allocRequired θ Y e resource := hiff.mp hgoods
  obtain ⟨h0, -, -⟩ := halloc
  linarith

#print axioms FundingPortfolioAndGoodsClosure.theta_lt_gamma_no_closure

/-- **When a best response can close the goods market.** The
required split is portfolio-optimal exactly when it is feasible
and the corner matches the return direction, or returns equalise
(Stage 1240 `portfolioBR_interval`): split `0` needs `Rg ≤ Rc`,
split all funds needs `Rc ≤ Rg`, and an interior split needs
`Rg = Rc`. The return regime is a domain condition, not derived
here; preservation across dates is Stage 1254's question. -/
theorem alloc_attainable_iff (Rg Rc funds req : ℝ)
    (hfunds : 0 ≤ funds) :
    (req ∈ HouseholdBestResponseCorrespondence.portfolioBR Rg Rc funds
        ↔ 0 ≤ req ∧ req ≤ funds ∧
          ((req = 0 ∧ Rg ≤ Rc) ∨ (req = funds ∧ Rc ≤ Rg)
            ∨ Rg = Rc)) ∧
      (0 < req → req < funds →
        req ∈ HouseholdBestResponseCorrespondence.portfolioBR
            Rg Rc funds → Rg = Rc) ∧
      (req = 0 → 0 < funds →
        req ∈ HouseholdBestResponseCorrespondence.portfolioBR
            Rg Rc funds → Rg ≤ Rc) ∧
      (req = funds → 0 < funds →
        req ∈ HouseholdBestResponseCorrespondence.portfolioBR
            Rg Rc funds → Rc ≤ Rg) := by
  have hI := HouseholdBestResponseCorrespondence.portfolioBR_interval
    (Rg := Rg) (Rc := Rc) (F := funds) hfunds
  have hmem : req ∈ HouseholdBestResponseCorrespondence.portfolioBR
        Rg Rc funds
      ↔ 0 ≤ req ∧ req ≤ funds ∧
          ((req = 0 ∧ Rg ≤ Rc) ∨ (req = funds ∧ Rc ≤ Rg)
            ∨ Rg = Rc) := by
    constructor
    · intro h
      have hcopy := h
      obtain ⟨h0, hle, -⟩ := h
      refine ⟨h0, hle, ?_⟩
      rcases lt_trichotomy Rg Rc with hlt | heq | hgt
      · rw [hI.2.1 hlt] at hcopy
        exact Or.inl ⟨Set.mem_singleton_iff.mp hcopy, hlt.le⟩
      · exact Or.inr (Or.inr heq)
      · rw [hI.1 hgt] at hcopy
        exact Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hcopy, hgt.le⟩)
    · rintro ⟨h0, hle, hcase⟩
      rcases lt_trichotomy Rg Rc with hlt | heq | hgt
      · rw [hI.2.1 hlt]
        rcases hcase with ⟨h, -⟩ | ⟨h, hle'⟩ | h
        · exact Set.mem_singleton_iff.mpr h
        · -- req = funds with Rc ≤ Rg contradicts Rg < Rc unless
          -- funds = 0, in which case req = 0.
          by_cases hf : funds = 0
          · exact Set.mem_singleton_iff.mpr (by rw [h, hf])
          · exfalso; linarith
        · linarith [h ▸ hlt]
      · rw [hI.2.2.1 heq]
        exact ⟨h0, hle⟩
      · rw [hI.1 hgt]
        rcases hcase with ⟨h, hle'⟩ | ⟨h, -⟩ | h
        · by_cases hf : funds = 0
          · exact Set.mem_singleton_iff.mpr (by rw [h, hf])
          · exfalso; linarith
        · exact Set.mem_singleton_iff.mpr h
        · linarith [h ▸ hgt]
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro h0 hlt h
    rcases (hmem.mp h).2.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | h1
    · linarith
    · linarith
    · exact h1
  · intro hreq hf h
    rcases (hmem.mp h).2.2 with ⟨-, h1⟩ | ⟨h1, h2⟩ | h1
    · exact h1
    · rw [hreq] at h1; linarith
    · exact h1.le
  · intro hreq hf h
    rcases (hmem.mp h).2.2 with ⟨h1, h2⟩ | ⟨-, h1⟩ | h1
    · rw [hreq] at h1; linarith
    · exact h1
    · exact h1.ge

#print axioms FundingPortfolioAndGoodsClosure.alloc_attainable_iff

/-- **The fundable interval.** Some split meets all three
successor bounds — goods investment at most `δ * Kmax`, compute
cash at most the hardware bill `ph * out * Kcmax` for the
compute-stock cap, and compute investment at least replacement
`out * Kc` of the current stock (Stage 1150's requirement form) —
exactly when the explicit lower bound does not exceed the
explicit upper bound. Non-emptiness is the condition Stage
1254's invariant domain must preserve; it is not automatic. -/
theorem fundable_interval (ph out δ funds Kmax Kcmax Kc : ℝ)
    (hph : 0 < ph) :
    (∃ alloc : ℝ, 0 ≤ alloc ∧ alloc ≤ funds ∧
        alloc ≤ δ * Kmax ∧
        funds - alloc ≤ ph * out * Kcmax ∧
        out * Kc ≤ invCOf ph funds alloc)
      ↔ max 0 (funds - ph * out * Kcmax)
          ≤ min (δ * Kmax) (funds - ph * out * Kc) ∧
        max 0 (funds - ph * out * Kcmax) ≤ funds := by
  have hinv : ∀ alloc : ℝ,
      (out * Kc ≤ invCOf ph funds alloc
        ↔ ph * out * Kc ≤ funds - alloc) := by
    intro alloc
    unfold invCOf
    rw [le_div_iff₀ hph]
    constructor <;> intro h <;> linarith [h]
  constructor
  · rintro ⟨alloc, h0, hle, hδ, hcap, hrep⟩
    rw [hinv alloc] at hrep
    constructor
    · apply max_le_iff.mpr
      constructor
      · exact le_min (by linarith [h0, hδ] : (0:ℝ) ≤ δ * Kmax)
          (by linarith)
      · exact le_min (by linarith) (by linarith)
    · exact max_le_iff.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hlu, hlf⟩
    refine ⟨max 0 (funds - ph * out * Kcmax), le_max_left _ _, hlf,
      ?_, ?_, ?_⟩
    · exact le_trans hlu (min_le_left _ _)
    · have h1 : funds - ph * out * Kcmax
          ≤ max 0 (funds - ph * out * Kcmax) := le_max_right _ _
      linarith
    · rw [hinv]
      have h2 : max 0 (funds - ph * out * Kcmax)
          ≤ funds - ph * out * Kc :=
        le_trans hlu (min_le_right _ _)
      linarith

#print axioms FundingPortfolioAndGoodsClosure.fundable_interval

/-- **Retained and distribution fit inside surplus exactly when
one bound holds.** A distribution equal to the amount `Dreq`
required by the spending equation (Stage 1249) and retained cash
at least the fundable minimum `retMin`, after reserve top-up
`topUp`, split operating surplus exactly when `Dreq` is
non-negative and `Dreq + topUp + retMin ≤ surplus`. Surplus is
an interface parameter here; Stage 1252 generates it from dated
budget lines, and Stage B3's `distributions_only_free` is the
landed rule that distributions come only from free cash after
the reserve. -/
theorem retained_distribution_split (surplus topUp Dreq retMin : ℝ) :
    (∃ D retained : ℝ, D = Dreq ∧ 0 ≤ D ∧ retMin ≤ retained ∧
        0 ≤ retained ∧ D + retained + topUp = surplus)
      ↔ 0 ≤ Dreq ∧ Dreq + topUp + retMin ≤ surplus ∧
        Dreq + topUp ≤ surplus := by
  constructor
  · rintro ⟨D, retained, rfl, hD, hmin, hret, hsplit⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hD, hbound, hbound2⟩
    exact ⟨Dreq, surplus - Dreq - topUp, rfl, hD, by linarith,
      by linarith, by ring⟩

#print axioms FundingPortfolioAndGoodsClosure.retained_distribution_split

/-- **NEGATIVE: return equalisation is not persistent.** With
funds `2` and interior required split `1`, equal returns make
the split optimal at one date and a strict return gap makes the
same split suboptimal at the next. Interior portfolio closure is
not self-sustaining without a price or return mechanism; whether
the domain requires equalisation every date or tracks corners is
Stage 1254's design question, recorded here as a boundary. -/
theorem equalisation_not_persistent :
    (1 : ℝ) ∈ HouseholdBestResponseCorrespondence.portfolioBR 1 1 2 ∧
      (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 2 1 2 ∧
      (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 1 2 2 := by
  have h1 := (alloc_attainable_iff 1 1 2 1 (by norm_num)).1
  have h2 := (alloc_attainable_iff 2 1 2 1 (by norm_num)).1
  have h3 := (alloc_attainable_iff 1 2 2 1 (by norm_num)).1
  refine ⟨h1.mpr ⟨by norm_num, by norm_num, Or.inr (Or.inr rfl)⟩,
    fun h => ?_, fun h => ?_⟩
  · rcases (h2.mp h).2.2 with ⟨h4, -⟩ | ⟨h4, -⟩ | h4 <;> norm_num at h4
  · rcases (h3.mp h).2.2 with ⟨h4, -⟩ | ⟨h4, -⟩ | h4 <;> norm_num at h4

#print axioms FundingPortfolioAndGoodsClosure.equalisation_not_persistent

/-- **Regressions.** Stage 1182's stationary portfolio: at
replacement allocations the funding identity, share split,
fundability, dated replacement condition and full-cost pricing
condition hold in their landed forms. Stage 1209's funding
clearing: under either priority the residual claimant closes
funding, subscriptions clear and an interior split is optimal at
return equalisation. Both are special cases of closure by
construction with their supplied hypotheses identified; neither
derives the return regime. -/
theorem closure_regressions
    {savings retained δ K q δc Kc p c₀ holding : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      (δ * K) (q * δc * Kc))
    (hKc : 0 < Kc) (hden : savings + retained ≠ 0)
    (Kcp δw δr δo : ℕ → ℝ) (t : ℕ)
    {ι : Type*} [Fintype ι]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hclear : EndogenousComputeSubscriptions.Clears m)
    (e : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (g0 c0 : ℝ) (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (hg0 : 0 ≤ g0) (hc0 : 0 ≤ c0)
    (hg0le : g0 ≤ savings + retained)
    (hc0le : c0 ≤ savings + retained)
    (htotal : 0 < savings + retained)
    (A α γ L C : ℝ)
    (heq : PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) :
    (savings + retained = δ * K + q * δc * Kc ∧
      (δ * K) / (savings + retained)
        + (q * δc * Kc) / (savings + retained) = 1) ∧
    (∃ f f' : ComputeInvestmentFundingClearing.FundingClearing,
      f.invGoods = g0 ∧ f'.invComputeCash = c0 ∧
      f.invGoods + f.invComputeCash = savings + retained ∧
      EndogenousComputeSubscriptions.subscribed m = m.sought) := by
  have hstat := HouseholdPortfolioComputeEquilibrium.stationary_portfolio
    (savings := savings) (retained := retained) (δ := δ) (K := K)
    (q := q) (δc := δc) (Kc := Kc) (p := p) (c₀ := c₀)
    (holding := holding) hfund hKc hden Kcp δw δr δo t
  have hclearing := ComputeInvestmentFundingClearing.funding_split_of_supplied_funds
    m hclear e hgi hlam savings retained g0 c0 hsav hret hg0 hc0
    hg0le hc0le htotal A α γ δ K L C δc p q heq
  obtain ⟨f, f', hf1, -, hf2, -, -, -, -, -, hf3, -, -, -, hsub,
    -, -⟩ := hclearing
  exact ⟨⟨hstat.1, hstat.2.1⟩, ⟨f, f', hf1, hf2, hf3, hsub⟩⟩

#print axioms FundingPortfolioAndGoodsClosure.closure_regressions


/-- **Funding witness.** Saving and retained cash are one.
Allocation one is portfolio optimal at equal returns.
The headline funding identities hold at those numbers. -/
theorem funding_by_construction_witness :
    FirmComputeInvestmentFunding.Funding 1 1 1
        (fundsOf 1 1 - 1) ∧
      (1 : ℝ) * invCOf 1 (fundsOf 1 1) 1 = fundsOf 1 1 - 1 ∧
      0 ≤ fundsOf 1 1 ∧ 0 ≤ (1 : ℝ) ∧
      (1 : ℝ) ≤ fundsOf 1 1 ∧ 0 ≤ fundsOf 1 1 - 1 ∧
      0 ≤ invCOf 1 (fundsOf 1 1) 1 ∧
      (1 : ℝ) + (fundsOf 1 1 - 1) ≤ 1 + 1 := by
  apply funding_by_construction 1 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num [fundsOf], ?_⟩
  intro y hy0 hyF
  unfold HouseholdPortfolioComputeEquilibrium.portfolioValue
  norm_num [fundsOf] at hyF ⊢

#print axioms FundingPortfolioAndGoodsClosure.funding_by_construction_witness

/-- **Fundable interval witness.** Explicit numbers satisfy the
interval condition. The headline gives an allocation. -/
theorem fundable_interval_witness :
    ∃ alloc : ℝ, 0 ≤ alloc ∧ alloc ≤ 2 ∧
      alloc ≤ (1 / 2) * 4 ∧
      2 - alloc ≤ 1 * (1 / 2) * 4 ∧
      (1 / 2) * 1 ≤ invCOf 1 2 alloc := by
  have h := (fundable_interval 1 (1 / 2) (1 / 2) 2 4 4 1
    (by norm_num)).2
  apply h
  norm_num

#print axioms FundingPortfolioAndGoodsClosure.fundable_interval_witness

end FundingPortfolioAndGoodsClosure
