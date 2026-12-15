/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeFactorSubstitution
import CESGrossSubstitutesBoundary
import EnergyAllocation

/-!
# Input substitution and complementarity (Stage 1369)

Milestone 11, general production theory. Earlier stages treat
substitution one regime at a time and leave the comparison
open. Stage 1170 (`ComputeFactorSubstitution`) fixes
Cobb-Douglas: unit elasticity, constant factor shares, wage
level rising as compute gets cheap, and a Leontief bottleneck
past which substitution stops; it states plainly that a CES
generalisation is future work. Stage 870
(`CESGrossSubstitutesBoundary`) proves the sharp elasticity
threshold on the demand side: aggregate CES excess demand is
gross substitutes when every elasticity is at least one, and
gross substitutes fails for every elasticity in `(0, 1)`.
Stage 815 (`EnergyAllocation`) caps useful output at the
minimum of hardware, energy, compute and demand caps. This
stage joins those legs into one factor system over a general
input index `ι` — labour, capital, energy, compute and
intermediate goods are five values of `ι`, exhibited
concretely in `fiveInputSystem` — and signs the cross-price
response of factor demand and of expenditure shares by the
elasticity regime, with the Leontief bottleneck as the
limiting complementarity case.

Notation, kept distinct throughout because the landed stages
collide: `sigmaSub` is the elasticity of substitution.
`gammaCompute` is the compute exponent in the landed
Cobb-Douglas output function (written with the Greek letter
gamma there); it is not a curvature parameter and never
appears in the CES formulas here. The CES denominator
exponent `1 - sigmaSub` is called the denominator exponent;
its sign is the whole regime distinction. No symbol does
double duty.

The factor demand formula is the landed CES demand
`CESGrossSubstitutesBoundary.cesDemand`, read as conditional
factor demand at a fixed cost budget: input `k` is demanded
in proportion to `weight k ^ sigmaSub * price k ^ (-sigmaSub)`,
normalised by the denominator sum. That reading is supplied,
not derived: cost-minimisation derivation of the formula
from a CES production function is not proved here, and the
landed optimality theorem for the same formula is a utility
statement, not a production statement. What is derived is
the sign structure of the formula and its join with the
bottleneck cap.

**Results.**

* `regime_trichotomy`: every elasticity is in exactly one of
  the complement regime `sigmaSub < 1`, the unit regime
  `sigmaSub = 1`, or the substitute regime `1 < sigmaSub`.
* `cesDenom_rises_of_complement`,
  `cesDenom_falls_of_substitute`, `cesDenom_eq_of_unit`: when
  one input price rises and all others are fixed, the CES
  denominator rises in the complement regime (denominator
  exponent positive), falls in the substitute regime
  (exponent negative), and is unchanged at unit elasticity
  (exponent zero). This one sign drives everything below.
* `cross_demand_response` (headline): when the price of input
  `j` rises, demand for a different input `k` falls strictly
  in the complement regime, is unchanged at unit elasticity,
  and rises strictly in the substitute regime. Gross
  complementarity and gross substitution are the two sides
  of the `sigmaSub = 1` threshold, for every pair of inputs
  — labour against compute, energy against capital,
  intermediates against any of them.
* `cross_share_response` and `share_eq_expenditure`: the
  expenditure share of input `k` is its denominator term over
  the denominator, spending on `k` is budget times share,
  and the share response to another input's price rise has
  the same regime sign as the demand response. In
  particular a cheaper complementary input raises the other
  input's share; a cheaper substitute lowers it.
* `own_demand_falls_of_le_one`: in the complement and unit
  regimes, demand for an input falls strictly when its own
  price rises. The substitute-regime own-price response is
  not proved here; see Status.
* `compute_labour_threshold`: the headline specialised to
  cheaper compute. Labour demand rises when compute gets
  cheaper exactly in the complement regime, is unchanged at
  unit elasticity, and falls in the substitute regime.
  Whether automation complements or displaces labour demand
  at fixed cost budget is an elasticity question, not a
  price-direction question.
* `increasingDifferences_marginal_gain`,
  `product_increasingDifferences`,
  `min_increasingDifferences`: production-side
  complementarity as increasing differences (the discrete
  supermodular / nonnegative cross-partial notion). The
  marginal gain from one input rises with the other input;
  the product aggregator and the Leontief minimum both have
  increasing differences. This is Edgeworth complementarity,
  a different notion from gross complementarity above.
* `leontief_cap_of_feasible`,
  `essential_input_caps_output`: feasible output is capped
  by every input's stock over its unit requirement (Stage
  1170 `leontief_bound`, cited), and an essential input with
  zero stock caps output at zero however the other inputs
  are priced. The Leontief limit is complementarity with no
  substitution margin at all.
* `cheaper_compute_need_not_raise_labour_NEGATIVE`
  (NEGATIVE): one identical compute price fall, three
  elasticities, three labour-demand outcomes — falls at
  `sigmaSub = 2` (computed exactly: `1 / 2` to `1 / 3`),
  unchanged at `sigmaSub = 1`, rises at
  `sigmaSub = 1 / 2`. The sign of the labour response to
  cheaper compute is not pinned without the elasticity
  regime; any claim that cheaper compute raises (or lowers)
  labour demand simpliciter is false in this system.
* `supermodularity_does_not_pin_gross_sign_NEGATIVE`
  (NEGATIVE): increasing differences of the aggregator does
  not pin the gross cross-price sign. The product aggregator
  has increasing differences, while the CES cross response
  at the same time is positive in the substitute regime and
  negative in the complement regime. Edgeworth and gross
  complementarity must not be conflated.
* `cited_landed_legs`: the landed legs whole — Stage 870
  gross substitutes at elasticity at least one and its
  failure below one, Stage 1170 wage level rising as compute
  gets cheap under Cobb-Douglas, constant wage share, no
  substitution past a missing bottleneck input, output
  capped at the bottleneck quantity, and Stage 815 output
  capped by each of hardware, energy, compute and demand.
* `witness_bool`: non-vacuity at two inputs (labour, compute)
  with exact numbers, and `five_input_caps` at the five
  named inputs with the compute cap binding.

**Supplied:** the input index and weights, the elasticity
`sigmaSub`, the cost budget, unit requirements and stocks,
prices, and the CES conditional-demand formula itself read
at fixed cost budget. **Derived:** the regime trichotomy,
denominator sign, cross-demand and cross-share signs by
regime, own-demand fall in the complement and unit regimes,
the compute-labour threshold, increasing-differences
complementarity of product and minimum, the bottleneck cap
and essential-input cap, and both NEGATIVE results.

**Built on.** Stage 1170 (`ComputeFactorSubstitution`:
`leontief_bound`, `wage_level_rises_cheap_compute`,
`shares_not_policy`, `no_substitution_past_bottleneck`,
`leontief_bound_binds`), Stage 870
(`CESGrossSubstitutesBoundary`: `cesDemand`,
`cesDemand_denom_pos`, `cesExcess`,
`cesExcess_grossSub_of_ge_one`,
`ces_below_one_fails_grossSub`), Stage 815
(`EnergyAllocation`: `Q`, `q_le`), and through Stage 1170
Stage 1167 (`ComputeAugmentedProduction.Y`, `wageC`), Stage
1169 (`FirmOptimalComputeDemand.Cstar`) and Stage 1136
(`JointComputeFactorChoice.Feasible`). Every cited statement
is used as proved there, not re-derived. Stages 1367 and
1368 are separate drafts and are not imported.

**Status: PARTIAL.** The regime sign structure is proved for
the CES conditional-demand formula at fixed cost budget over
a general input index, joined with the Leontief bottleneck
cap. Open: derivation of the demand formula from CES cost
minimisation; the own-price response in the substitute
regime (true, but the numerator and denominator move in
opposite directions there and the net sign needs the
expenditure-share rewrite, not done here); nested CES
(substitution elasticities differing by input pair, which
is where labour-compute and energy-capital plausibly
differ); endogenous cost budget and output scale, so all
responses are substitution effects at fixed budget with no
scale effect; and equilibrium price formation across input
markets.

**Not claimed.** No claim that any real labour-compute,
energy-capital or intermediate-input elasticity lies in a
particular regime, and no number about a real economy. No
wage, employment or welfare conclusion: demand at fixed
cost budget is not employment at equilibrium. No derivation
of the CES formula from production primitives. Increasing
differences is stated for a two-input aggregator, not
derived from the CES system. The bottleneck cap is a
feasibility cap, not a shadow-price or rent statement.
-/

namespace InputSubstitutionAndComplementarity

open scoped BigOperators

/-- A factor system over input index `ι`: CES weights,
elasticity of substitution `sigmaSub`, fixed cost budget,
Leontief unit requirements and input stocks. Labour,
capital, energy, compute and intermediate goods are values
of `ι`. Each field on its own line with its own type. -/
structure FactorSystem (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  sigmaSub : ℝ
  budget : ℝ
  requirement : ι → ℝ
  stock : ι → ℝ

#print axioms InputSubstitutionAndComplementarity.FactorSystem

/-- The CES denominator at prices `p`: the sum of
`weight s ^ sigmaSub * p s ^ (1 - sigmaSub)` over inputs.
The sign of the denominator exponent `1 - sigmaSub` is the
regime distinction. -/
noncomputable def cesDenom {ι : Type*} [Fintype ι]
    (sys : FactorSystem ι) (p : ι → ℝ) : ℝ :=
  ∑ s : ι, sys.weight s ^ sys.sigmaSub
    * p s ^ (1 - sys.sigmaSub)

#print axioms InputSubstitutionAndComplementarity.cesDenom

/-- Conditional factor demand at fixed cost budget: the
landed CES demand formula of Stage 870 read as factor
demand. The formula is supplied; its sign structure is what
this stage derives. -/
noncomputable def factorDemand {ι : Type*} [Fintype ι]
    (sys : FactorSystem ι) (p : ι → ℝ) (k : ι) : ℝ :=
  CESGrossSubstitutesBoundary.cesDemand
    sys.weight sys.sigmaSub p sys.budget k

#print axioms InputSubstitutionAndComplementarity.factorDemand

/-- Expenditure share of input `k`: its denominator term
over the CES denominator. -/
noncomputable def expenditureShare {ι : Type*} [Fintype ι]
    (sys : FactorSystem ι) (p : ι → ℝ) (k : ι) : ℝ :=
  (sys.weight k ^ sys.sigmaSub
    * p k ^ (1 - sys.sigmaSub)) / cesDenom sys p

#print axioms InputSubstitutionAndComplementarity.expenditureShare

/-- Leontief feasibility of output `Q`: every input's unit
requirement times output is covered by its stock. This is
Stage 1136 `JointComputeFactorChoice.Feasible` read on the
production side. -/
def feasibleOutput {ι : Type*} [Fintype ι]
    (sys : FactorSystem ι) (Q : ℝ) : Prop :=
  ∀ k : ι, sys.requirement k * Q ≤ sys.stock k

#print axioms InputSubstitutionAndComplementarity.feasibleOutput

/-- Increasing differences for a two-input aggregator: the
discrete supermodular notion, nonnegative cross-partial in
difference form. Inputs are Edgeworth complements. -/
def IncreasingDifferences (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a a' b b' : ℝ, a ≤ a' → b ≤ b' →
    F a b' + F a' b ≤ F a b + F a' b'

#print axioms InputSubstitutionAndComplementarity.IncreasingDifferences

/-- **Regime trichotomy.** Every elasticity is in exactly
one regime: complement, unit, or substitute. -/
theorem regime_trichotomy (sigmaSub : ℝ) :
    (sigmaSub < 1 ∧ ¬ sigmaSub = 1 ∧ ¬ 1 < sigmaSub) ∨
    (¬ sigmaSub < 1 ∧ sigmaSub = 1 ∧ ¬ 1 < sigmaSub) ∨
    (¬ sigmaSub < 1 ∧ ¬ sigmaSub = 1 ∧ 1 < sigmaSub) := by
  rcases lt_trichotomy sigmaSub 1 with h | h | h
  · exact Or.inl ⟨h, ne_of_lt h, not_lt.mpr h.le⟩
  · exact Or.inr (Or.inl ⟨not_lt.mpr h.ge, h,
      not_lt.mpr h.le⟩)
  · exact Or.inr (Or.inr ⟨not_lt.mpr h.le, ne_of_gt h, h⟩)

#print axioms InputSubstitutionAndComplementarity.regime_trichotomy

/-- **The CES denominator is positive** at positive weights
and prices, for every elasticity. Stage 870
`cesDemand_denom_pos`, cited. -/
theorem cesDenom_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {sys : FactorSystem ι} {p : ι → ℝ}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hp : ∀ s : ι, 0 < p s) :
    0 < cesDenom sys p :=
  CESGrossSubstitutesBoundary.cesDemand_denom_pos
    (α := sys.weight) (p := p) hw hp sys.sigmaSub

#print axioms InputSubstitutionAndComplementarity.cesDenom_pos

/-- **Spending on an input is budget times its share.** The
share formula is the expenditure form of the demand
formula: price times demand collapses to budget times the
denominator term over the denominator. -/
theorem share_eq_expenditure {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {p : ι → ℝ} {k : ι}
    (hp : ∀ s : ι, 0 < p s) :
    p k * factorDemand sys p k
      = sys.budget * expenditureShare sys p k := by
  have hpow : p k * p k ^ (-sys.sigmaSub)
      = p k ^ (1 - sys.sigmaSub) := by
    calc p k * p k ^ (-sys.sigmaSub)
        = p k ^ (1 : ℝ) * p k ^ (-sys.sigmaSub) := by
          rw [Real.rpow_one]
      _ = p k ^ (1 + -sys.sigmaSub) :=
          (Real.rpow_add (hp k) _ _).symm
      _ = p k ^ (1 - sys.sigmaSub) := by
          rw [sub_eq_add_neg]
  unfold factorDemand expenditureShare cesDenom
    CESGrossSubstitutesBoundary.cesDemand
  have heq : p k * (sys.budget
        * (sys.weight k ^ sys.sigmaSub
          * p k ^ (-sys.sigmaSub))
        / ∑ s : ι, sys.weight s ^ sys.sigmaSub
            * p s ^ (1 - sys.sigmaSub))
      = sys.budget * (sys.weight k ^ sys.sigmaSub
          * (p k * p k ^ (-sys.sigmaSub)))
        / ∑ s : ι, sys.weight s ^ sys.sigmaSub
            * p s ^ (1 - sys.sigmaSub) := by
    ring
  rw [heq, hpow]
  ring

#print axioms InputSubstitutionAndComplementarity.share_eq_expenditure

/-- **Denominator rises in the complement regime.** When the
price of input `j` rises and every other price is fixed,
the denominator exponent `1 - sigmaSub` is positive, so
input `j`'s denominator term rises strictly and no other
term moves. -/
theorem cesDenom_rises_of_complement {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {p q : ι → ℝ} {j : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hp : ∀ s : ι, 0 < p s)
    (hother : ∀ s : ι, s ≠ j → p s = q s)
    (hprice : p j < q j)
    (hregime : sys.sigmaSub < 1) :
    cesDenom sys p < cesDenom sys q := by
  unfold cesDenom
  refine Finset.sum_lt_sum (fun s _ => ?_)
    ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases hs : s = j
    · subst hs
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hp s).le hprice.le
          (by linarith : (0 : ℝ) ≤ 1 - sys.sigmaSub))
        (Real.rpow_pos_of_pos (hw s) sys.sigmaSub).le
    · rw [hother s hs]
  · exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (hp j).le hprice
        (by linarith : (0 : ℝ) < 1 - sys.sigmaSub))
      (Real.rpow_pos_of_pos (hw j) sys.sigmaSub)

#print axioms InputSubstitutionAndComplementarity.cesDenom_rises_of_complement

/-- **Denominator falls in the substitute regime.** The
denominator exponent `1 - sigmaSub` is negative, so a price
rise at input `j` shrinks its denominator term strictly and
no other term moves. -/
theorem cesDenom_falls_of_substitute {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {p q : ι → ℝ} {j : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hp : ∀ s : ι, 0 < p s)
    (hq : ∀ s : ι, 0 < q s)
    (hother : ∀ s : ι, s ≠ j → p s = q s)
    (hprice : p j < q j)
    (hregime : 1 < sys.sigmaSub) :
    cesDenom sys q < cesDenom sys p := by
  have hterm : q j ^ (1 - sys.sigmaSub)
      < p j ^ (1 - sys.sigmaSub) := by
    have hpow : p j ^ (sys.sigmaSub - 1)
        < q j ^ (sys.sigmaSub - 1) :=
      Real.rpow_lt_rpow (hp j).le hprice
        (by linarith : (0 : ℝ) < sys.sigmaSub - 1)
    rw [show (1 : ℝ) - sys.sigmaSub
          = -(sys.sigmaSub - 1) by ring,
      Real.rpow_neg (hq j).le, Real.rpow_neg (hp j).le]
    exact inv_strictAnti₀
      (Real.rpow_pos_of_pos (hp j) (sys.sigmaSub - 1)) hpow
  unfold cesDenom
  refine Finset.sum_lt_sum (fun s _ => ?_)
    ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases hs : s = j
    · subst hs
      exact mul_le_mul_of_nonneg_left hterm.le
        (Real.rpow_pos_of_pos (hw s) sys.sigmaSub).le
    · rw [hother s hs]
  · exact mul_lt_mul_of_pos_left hterm
      (Real.rpow_pos_of_pos (hw j) sys.sigmaSub)

#print axioms InputSubstitutionAndComplementarity.cesDenom_falls_of_substitute

/-- **Denominator unchanged at unit elasticity.** The
denominator exponent is zero, every denominator term is a
weight, and no price appears. This is the Cobb-Douglas
knife-edge between the two regimes. -/
theorem cesDenom_eq_of_unit {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {p q : ι → ℝ} {j : ι}
    (hother : ∀ s : ι, s ≠ j → p s = q s)
    (hregime : sys.sigmaSub = 1) :
    cesDenom sys p = cesDenom sys q := by
  unfold cesDenom
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = j
  · subst hs
    rw [hregime]
    norm_num
  · rw [hother s hs]

#print axioms InputSubstitutionAndComplementarity.cesDenom_eq_of_unit

/-- **Headline: cross-price demand response signed by
regime.** The price of input `j` rises, every other price
fixed. Demand for a different input `k` falls strictly in
the complement regime, is unchanged at unit elasticity, and
rises strictly in the substitute regime. The numerator of
demand for `k` does not move; the denominator sign of the
three lemmas above is the whole response. -/
theorem cross_demand_response {ι : Type*} [Fintype ι]
    [Nonempty ι] {sys : FactorSystem ι} {p q : ι → ℝ}
    {j k : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hbud : 0 < sys.budget)
    (hp : ∀ s : ι, 0 < p s)
    (hq : ∀ s : ι, 0 < q s)
    (hjk : j ≠ k)
    (hother : ∀ s : ι, s ≠ j → p s = q s)
    (hprice : p j < q j) :
    (sys.sigmaSub < 1 →
      factorDemand sys q k < factorDemand sys p k) ∧
    (sys.sigmaSub = 1 →
      factorDemand sys q k = factorDemand sys p k) ∧
    (1 < sys.sigmaSub →
      factorDemand sys p k < factorDemand sys q k) := by
  have hpk : p k = q k :=
    hother k (fun h : k = j => hjk h.symm)
  have hnum : (0 : ℝ) < sys.budget
      * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub)) :=
    mul_pos hbud (mul_pos
      (Real.rpow_pos_of_pos (hw k) sys.sigmaSub)
      (Real.rpow_pos_of_pos (hp k) (-sys.sigmaSub)))
  have hDp : 0 < cesDenom sys p := cesDenom_pos hw hp
  have hDq : 0 < cesDenom sys q := cesDenom_pos hw hq
  have hform : ∀ r : ι → ℝ, r k = p k →
      factorDemand sys r k
        = (sys.budget * (sys.weight k ^ sys.sigmaSub
            * p k ^ (-sys.sigmaSub))) / cesDenom sys r := by
    intro r hrk
    unfold factorDemand cesDenom
      CESGrossSubstitutesBoundary.cesDemand
    rw [hrk]
  refine ⟨fun hregime : sys.sigmaSub < 1 => ?_,
    fun hregime : sys.sigmaSub = 1 => ?_,
    fun hregime : 1 < sys.sigmaSub => ?_⟩
  · rw [hform q hpk.symm, hform p rfl,
      div_lt_div_iff₀ hDq hDp]
    exact mul_lt_mul_of_pos_left
      (cesDenom_rises_of_complement hw hp hother hprice
        hregime) hnum
  · rw [hform q hpk.symm, hform p rfl,
      cesDenom_eq_of_unit hother hregime]
  · rw [hform p rfl, hform q hpk.symm,
      div_lt_div_iff₀ hDp hDq]
    exact mul_lt_mul_of_pos_left
      (cesDenom_falls_of_substitute hw hp hq hother hprice
        hregime) hnum

#print axioms InputSubstitutionAndComplementarity.cross_demand_response

/-- **Cross-price share response signed by regime.** The
expenditure share of input `k` moves with the same sign as
its demand when another input's price rises: down in the
complement regime, unchanged at unit elasticity, up in the
substitute regime. Equivalently, a cheaper complementary
input raises the other input's share of the cost budget and
a cheaper substitute lowers it. -/
theorem cross_share_response {ι : Type*} [Fintype ι]
    [Nonempty ι] {sys : FactorSystem ι} {p q : ι → ℝ}
    {j k : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hp : ∀ s : ι, 0 < p s)
    (hq : ∀ s : ι, 0 < q s)
    (hjk : j ≠ k)
    (hother : ∀ s : ι, s ≠ j → p s = q s)
    (hprice : p j < q j) :
    (sys.sigmaSub < 1 →
      expenditureShare sys q k
        < expenditureShare sys p k) ∧
    (sys.sigmaSub = 1 →
      expenditureShare sys q k
        = expenditureShare sys p k) ∧
    (1 < sys.sigmaSub →
      expenditureShare sys p k
        < expenditureShare sys q k) := by
  have hpk : p k = q k :=
    hother k (fun h : k = j => hjk h.symm)
  have hterm : (0 : ℝ) < sys.weight k ^ sys.sigmaSub
      * p k ^ (1 - sys.sigmaSub) :=
    mul_pos (Real.rpow_pos_of_pos (hw k) sys.sigmaSub)
      (Real.rpow_pos_of_pos (hp k) (1 - sys.sigmaSub))
  have hDp : 0 < cesDenom sys p := cesDenom_pos hw hp
  have hDq : 0 < cesDenom sys q := cesDenom_pos hw hq
  have hform : ∀ r : ι → ℝ, r k = p k →
      expenditureShare sys r k
        = (sys.weight k ^ sys.sigmaSub
            * p k ^ (1 - sys.sigmaSub)) / cesDenom sys r := by
    intro r hrk
    unfold expenditureShare
    rw [hrk]
  refine ⟨fun hregime : sys.sigmaSub < 1 => ?_,
    fun hregime : sys.sigmaSub = 1 => ?_,
    fun hregime : 1 < sys.sigmaSub => ?_⟩
  · rw [hform q hpk.symm, hform p rfl,
      div_lt_div_iff₀ hDq hDp]
    exact mul_lt_mul_of_pos_left
      (cesDenom_rises_of_complement hw hp hother hprice
        hregime) hterm
  · rw [hform q hpk.symm, hform p rfl,
      cesDenom_eq_of_unit hother hregime]
  · rw [hform p rfl, hform q hpk.symm,
      div_lt_div_iff₀ hDp hDq]
    exact mul_lt_mul_of_pos_left
      (cesDenom_falls_of_substitute hw hp hq hother hprice
        hregime) hterm

#print axioms InputSubstitutionAndComplementarity.cross_share_response

/-- **Own-price demand falls in the complement and unit
regimes.** When input `k`'s own price rises, its demand
numerator falls strictly for every positive elasticity, and
for `sigmaSub ≤ 1` the denominator does not fall, so demand
falls strictly. In the substitute regime the denominator
falls too and the net sign is not proved here. -/
theorem own_demand_falls_of_le_one {ι : Type*} [Fintype ι]
    [Nonempty ι] {sys : FactorSystem ι} {p q : ι → ℝ}
    {k : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hbud : 0 < sys.budget)
    (hp : ∀ s : ι, 0 < p s)
    (hq : ∀ s : ι, 0 < q s)
    (hother : ∀ s : ι, s ≠ k → p s = q s)
    (hprice : p k < q k)
    (hregime0 : 0 < sys.sigmaSub)
    (hregime : sys.sigmaSub ≤ 1) :
    factorDemand sys q k < factorDemand sys p k := by
  have hnum : sys.budget * (sys.weight k ^ sys.sigmaSub
        * q k ^ (-sys.sigmaSub))
      < sys.budget * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub)) := by
    have hpow : p k ^ sys.sigmaSub < q k ^ sys.sigmaSub :=
      Real.rpow_lt_rpow (hp k).le hprice hregime0
    have hinv : q k ^ (-sys.sigmaSub)
        < p k ^ (-sys.sigmaSub) := by
      rw [Real.rpow_neg (hq k).le, Real.rpow_neg (hp k).le]
      exact inv_strictAnti₀
        (Real.rpow_pos_of_pos (hp k) sys.sigmaSub) hpow
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left hinv
        (Real.rpow_pos_of_pos (hw k) sys.sigmaSub)) hbud
  have hden : cesDenom sys p ≤ cesDenom sys q := by
    unfold cesDenom
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s = k
    · subst hs
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hp s).le hprice.le
          (by linarith : (0 : ℝ) ≤ 1 - sys.sigmaSub))
        (Real.rpow_pos_of_pos (hw s) sys.sigmaSub).le
    · rw [hother s hs]
  have hDp : 0 < cesDenom sys p := cesDenom_pos hw hp
  have hDq : 0 < cesDenom sys q := cesDenom_pos hw hq
  have hnumpos : (0 : ℝ) < sys.budget
      * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub)) :=
    mul_pos hbud (mul_pos
      (Real.rpow_pos_of_pos (hw k) sys.sigmaSub)
      (Real.rpow_pos_of_pos (hp k) (-sys.sigmaSub)))
  have hform : ∀ r : ι → ℝ,
      factorDemand sys r k
        = (sys.budget * (sys.weight k ^ sys.sigmaSub
            * r k ^ (-sys.sigmaSub))) / cesDenom sys r :=
    fun r : ι → ℝ => rfl
  rw [hform q, hform p, div_lt_div_iff₀ hDq hDp]
  have h1 : (sys.budget * (sys.weight k ^ sys.sigmaSub
        * q k ^ (-sys.sigmaSub))) * cesDenom sys p
      < (sys.budget * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub))) * cesDenom sys p :=
    mul_lt_mul_of_pos_right hnum hDp
  have h2 : (sys.budget * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub))) * cesDenom sys p
      ≤ (sys.budget * (sys.weight k ^ sys.sigmaSub
        * p k ^ (-sys.sigmaSub))) * cesDenom sys q :=
    mul_le_mul_of_nonneg_left hden hnumpos.le
  linarith

#print axioms InputSubstitutionAndComplementarity.own_demand_falls_of_le_one

/-- **Compute-labour threshold.** Compute gets cheaper:
prices move from `pHigh` to `pLow`, differing only at the
compute input `c` with `pLow c < pHigh c`. Labour demand at
the cheaper compute price is higher exactly in the
complement regime, equal at unit elasticity, and lower in
the substitute regime. Automation complementing or
displacing labour demand at fixed cost budget is decided by
the elasticity, not by the direction of the price move. -/
theorem compute_labour_threshold {ι : Type*} [Fintype ι]
    [Nonempty ι] {sys : FactorSystem ι}
    {pLow pHigh : ι → ℝ} {l c : ι}
    (hw : ∀ s : ι, 0 < sys.weight s)
    (hbud : 0 < sys.budget)
    (hpLow : ∀ s : ι, 0 < pLow s)
    (hpHigh : ∀ s : ι, 0 < pHigh s)
    (hlc : l ≠ c)
    (hother : ∀ s : ι, s ≠ c → pLow s = pHigh s)
    (hcheaper : pLow c < pHigh c) :
    (sys.sigmaSub < 1 →
      factorDemand sys pHigh l
        < factorDemand sys pLow l) ∧
    (sys.sigmaSub = 1 →
      factorDemand sys pLow l
        = factorDemand sys pHigh l) ∧
    (1 < sys.sigmaSub →
      factorDemand sys pLow l
        < factorDemand sys pHigh l) := by
  have h := cross_demand_response (sys := sys)
    (p := pLow) (q := pHigh) (j := c) (k := l)
    hw hbud hpLow hpHigh
    (fun h : c = l => hlc h.symm) hother hcheaper
  exact ⟨h.1, fun hregime : sys.sigmaSub = 1 =>
    (h.2.1 hregime).symm, h.2.2⟩

#print axioms InputSubstitutionAndComplementarity.compute_labour_threshold

/-- **Increasing differences is rising marginal gain.** If a
two-input aggregator has increasing differences, the gain
from raising the second input from `b` to `b'` is at least
as large at the higher first-input level `a'` as at `a`:
the inputs are Edgeworth complements. -/
theorem increasingDifferences_marginal_gain
    {F : ℝ → ℝ → ℝ} (hF : IncreasingDifferences F)
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    F a b' - F a b ≤ F a' b' - F a' b := by
  have h := hF a a' b b' ha hb
  linarith

#print axioms InputSubstitutionAndComplementarity.increasingDifferences_marginal_gain

/-- **The product aggregator has increasing differences** on
all of the plane: the cross term is
`(a' - a) * (b' - b) ≥ 0`. Multiplicative production is
Edgeworth-complementary in its inputs. -/
theorem product_increasingDifferences :
    IncreasingDifferences
      (fun a b : ℝ => a * b) := by
  intro a a' b b' ha hb
  have h : (0 : ℝ) ≤ (a' - a) * (b' - b) :=
    mul_nonneg (by linarith) (by linarith)
  show a * b' + a' * b ≤ a * b + a' * b'
  nlinarith

#print axioms InputSubstitutionAndComplementarity.product_increasingDifferences

/-- **The Leontief minimum has increasing differences.**
Fixed-proportions production is the extreme Edgeworth
complement: each input's marginal gain is concentrated
where the other input is not the binding one. -/
theorem min_increasingDifferences :
    IncreasingDifferences
      (fun a b : ℝ => min a b) := by
  intro a a' b b' ha hb
  show min a b' + min a' b ≤ min a b + min a' b'
  simp only [min_def]
  split_ifs <;> linarith

#print axioms InputSubstitutionAndComplementarity.min_increasingDifferences

/-- **Bottleneck cap.** Feasible output is capped by every
input's stock over its unit requirement. Stage 1170
`leontief_bound`, cited with the feasibility hypothesis in
this stage's form. -/
theorem leontief_cap_of_feasible {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {Q : ℝ} {k : ι}
    (hreq : 0 < sys.requirement k)
    (hfeas : feasibleOutput sys Q) :
    Q ≤ sys.stock k / sys.requirement k :=
  ComputeFactorSubstitution.leontief_bound
    (a := sys.requirement) (X := sys.stock) (C := Q) (k := k)
    hreq hfeas

#print axioms InputSubstitutionAndComplementarity.leontief_cap_of_feasible

/-- **An essential input caps output.** If input `k` has a
positive unit requirement and zero stock, every feasible
nonnegative output is zero, at every price vector and every
elasticity: there is no substitution margin around a missing
essential input. The general cap is the stock-over-
requirement bound. -/
theorem essential_input_caps_output {ι : Type*} [Fintype ι]
    {sys : FactorSystem ι} {Q : ℝ} {k : ι}
    (hreq : 0 < sys.requirement k)
    (hfeas : feasibleOutput sys Q) :
    Q ≤ sys.stock k / sys.requirement k ∧
    (sys.stock k = 0 → 0 ≤ Q → Q = 0) := by
  refine ⟨leontief_cap_of_feasible hreq hfeas,
    fun hstock hQ => ?_⟩
  have h := hfeas k
  rw [hstock] at h
  have hQ' : Q ≤ 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd h (not_le.mpr
      (mul_pos hreq hcon))
  linarith

#print axioms InputSubstitutionAndComplementarity.essential_input_caps_output

/-- The two-input witness system: `false` is labour, `true`
is compute. Unit weights and budget, labour requirement
`1` against stock `4`, compute requirement `2` against
stock `6`, so the compute cap `3` binds before the labour
cap `4`. The elasticity is the parameter. -/
noncomputable def boolSystem (sigmaSub : ℝ) :
    FactorSystem Bool where
  weight := fun _ : Bool => 1
  sigmaSub := sigmaSub
  budget := 1
  requirement := fun b : Bool => if b then 2 else 1
  stock := fun b : Bool => if b then 6 else 4

#print axioms InputSubstitutionAndComplementarity.boolSystem

/-- **NEGATIVE: cheaper compute need not raise labour
demand, and the sign is not pinned without the regime.**
One identical compute price fall, from `1` to `1 / 2` with
the labour price fixed at `1`, in the two-input system:
labour demand falls from `1 / 2` to `1 / 3` at
`sigmaSub = 2` (substitutes, computed exactly), is
unchanged at `1 / 2` at `sigmaSub = 1`, and rises at
`sigmaSub = 1 / 2` (complements, by
`compute_labour_threshold`). Only the elasticity differs.
Any unconditional claim about the labour response to cheaper
compute is false in this system. -/
theorem cheaper_compute_need_not_raise_labour_NEGATIVE :
    factorDemand (boolSystem 2) (fun _ : Bool => 1) false
        = 1 / 2 ∧
    factorDemand (boolSystem 2)
        (fun b : Bool => if b then 1 / 2 else 1) false
        = 1 / 3 ∧
    factorDemand (boolSystem 1)
        (fun b : Bool => if b then 1 / 2 else 1) false
        = factorDemand (boolSystem 1)
            (fun _ : Bool => 1) false ∧
    factorDemand (boolSystem (1 / 2)) (fun _ : Bool => 1)
        false
      < factorDemand (boolSystem (1 / 2))
          (fun b : Bool => if b then 1 / 2 else 1) false := by
  have hhalf : ((1 : ℝ) / 2) ^ ((1 : ℝ) - 2) = 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [factorDemand, boolSystem,
      CESGrossSubstitutesBoundary.cesDemand,
      Fintype.sum_bool]
  · norm_num [factorDemand, boolSystem,
      CESGrossSubstitutesBoundary.cesDemand,
      Fintype.sum_bool, hhalf]
  · have h := (compute_labour_threshold
      (sys := boolSystem 1)
      (pLow := fun b : Bool => if b then 1 / 2 else 1)
      (pHigh := fun _ : Bool => 1) (l := false) (c := true)
      (fun s : Bool => by simp [boolSystem])
      (by simp [boolSystem])
      (fun s : Bool => by cases s <;> simp)
      (fun s : Bool => by simp)
      (by decide)
      (by
        intro s hs
        cases s with
        | false => simp
        | true => exact absurd rfl hs)
      (by show (1 : ℝ) / 2 < 1; norm_num)).2.1
    exact h (by simp [boolSystem])
  · have h := (compute_labour_threshold
      (sys := boolSystem (1 / 2))
      (pLow := fun b : Bool => if b then 1 / 2 else 1)
      (pHigh := fun _ : Bool => 1) (l := false) (c := true)
      (fun s : Bool => by simp [boolSystem])
      (by simp [boolSystem])
      (fun s : Bool => by cases s <;> simp)
      (fun s : Bool => by simp)
      (by decide)
      (by
        intro s hs
        cases s with
        | false => simp
        | true => exact absurd rfl hs)
      (by show (1 : ℝ) / 2 < 1; norm_num)).1
    exact h (by simp [boolSystem]; norm_num)

#print axioms InputSubstitutionAndComplementarity.cheaper_compute_need_not_raise_labour_NEGATIVE

/-- **NEGATIVE: supermodularity does not pin the gross
sign.** The product aggregator has increasing differences —
Edgeworth complementarity — while the CES cross response to
a compute price rise is positive at `sigmaSub = 2` and
negative at `sigmaSub = 1 / 2`, by
`cross_demand_response`. The two complementarity notions
answer different questions and neither sign implies the
other in this formalisation. -/
theorem supermodularity_does_not_pin_gross_sign_NEGATIVE :
    IncreasingDifferences (fun a b : ℝ => a * b) ∧
    factorDemand (boolSystem 2) (fun _ : Bool => 1) false
      < factorDemand (boolSystem 2)
          (fun b : Bool => if b then 2 else 1) false ∧
    factorDemand (boolSystem (1 / 2))
        (fun b : Bool => if b then 2 else 1) false
      < factorDemand (boolSystem (1 / 2))
          (fun _ : Bool => 1) false := by
  have hother : ∀ s : Bool, s ≠ true →
      (fun _ : Bool => (1 : ℝ)) s
        = (fun b : Bool => if b then 2 else 1) s := by
    intro s hs
    cases s with
    | false => simp
    | true => exact absurd rfl hs
  refine ⟨product_increasingDifferences, ?_, ?_⟩
  · have h := (cross_demand_response
      (sys := boolSystem 2)
      (p := fun _ : Bool => 1)
      (q := fun b : Bool => if b then 2 else 1)
      (j := true) (k := false)
      (fun s : Bool => by simp [boolSystem])
      (by simp [boolSystem])
      (fun s : Bool => by simp)
      (fun s : Bool => by cases s <;> simp)
      (by decide) hother (by simp)).2.2
    exact h (by show (1 : ℝ) < 2; norm_num)
  · have h := (cross_demand_response
      (sys := boolSystem (1 / 2))
      (p := fun _ : Bool => 1)
      (q := fun b : Bool => if b then 2 else 1)
      (j := true) (k := false)
      (fun s : Bool => by simp [boolSystem])
      (by simp [boolSystem])
      (fun s : Bool => by simp)
      (fun s : Bool => by cases s <;> simp)
      (by decide) hother (by simp)).1
    exact h (by simp [boolSystem]; norm_num)

#print axioms InputSubstitutionAndComplementarity.supermodularity_does_not_pin_gross_sign_NEGATIVE

/-- **The landed legs, whole.** Stage 870: aggregate CES
excess demand is gross substitutes when every elasticity is
at least one, and gross substitutes fails for every
elasticity in `(0, 1)` — the equilibrium-side shadow of the
threshold proved above at the level of one factor system.
Stage 1170, at unit elasticity with compute exponent
`gammaCompute`: cheaper compute raises the Cobb-Douglas wage
level, the wage share does not move with the compute price,
a missing bottleneck input forces compute and output to
zero, and output is capped at the bottleneck quantity.
Stage 815: useful output is capped by each of hardware,
energy over unit energy, compute, network and demand caps.
These are cited as proved in their stages. -/
theorem cited_landed_legs :
    (∀ {I S : Type*} [Fintype I] [Fintype S] [Nonempty I]
        [Nonempty S] {ω α : I → S → ℝ} {σ : I → ℝ},
      (∀ i : I, ∀ s : S, 0 < ω i s) →
      (∀ i : I, ∀ s : S, 0 < α i s) →
      (∀ i : I, 1 ≤ σ i) →
      GrossSubstitutes.GrossSub
        (CESGrossSubstitutesBoundary.cesExcess ω α σ)) ∧
    (∀ {σ : ℝ}, 0 < σ → σ < 1 →
      ∃ ω α : Unit → Bool → ℝ,
        (∀ i : Unit, ∀ s : Bool, 0 < ω i s) ∧
        (∀ i : Unit, ∀ s : Bool, 0 < α i s) ∧
        ¬ GrossSubstitutes.GrossSub
          (CESGrossSubstitutesBoundary.cesExcess ω α
            (fun _ : Unit => σ))) ∧
    (∀ A alphaCap gammaCompute K L p p' : ℝ,
      0 < A → 0 < K → 0 < L → 0 < gammaCompute →
      gammaCompute < 1 → alphaCap + gammaCompute < 1 →
      0 < p → 0 < p' → p' < p →
      ComputeAugmentedProduction.wageC
          A alphaCap gammaCompute K L
          (FirmOptimalComputeDemand.Cstar
            A alphaCap gammaCompute K L p)
        < ComputeAugmentedProduction.wageC
            A alphaCap gammaCompute K L
            (FirmOptimalComputeDemand.Cstar
              A alphaCap gammaCompute K L p')) ∧
    (∀ A alphaCap gammaCompute K L p p' : ℝ,
      0 < A → 0 < K → 0 < L → 0 < gammaCompute →
      gammaCompute < 1 → 0 < p → 0 < p' →
      ComputeAugmentedProduction.wageC
          A alphaCap gammaCompute K L
          (FirmOptimalComputeDemand.Cstar
            A alphaCap gammaCompute K L p) * L
        / ComputeAugmentedProduction.Y
            A alphaCap gammaCompute K L
            (FirmOptimalComputeDemand.Cstar
              A alphaCap gammaCompute K L p)
      = ComputeAugmentedProduction.wageC
            A alphaCap gammaCompute K L
            (FirmOptimalComputeDemand.Cstar
              A alphaCap gammaCompute K L p') * L
        / ComputeAugmentedProduction.Y
            A alphaCap gammaCompute K L
            (FirmOptimalComputeDemand.Cstar
              A alphaCap gammaCompute K L p')) ∧
    (∀ {ι : Type*} (A alphaCap gammaCompute K L C : ℝ)
        (a X : ι → ℝ) (k : ι),
      0 < gammaCompute → 0 < a k → X k = 0 → 0 ≤ C →
      JointComputeFactorChoice.Feasible a C X →
      C = 0 ∧ ComputeAugmentedProduction.Y
        A alphaCap gammaCompute K L C = 0) ∧
    (∀ {ι : Type*} (A alphaCap gammaCompute K L C : ℝ)
        (a X : ι → ℝ) (k : ι),
      0 < A → 0 < K → 0 < L → 0 < gammaCompute →
      0 < a k → 0 ≤ C → 0 ≤ X k / a k →
      JointComputeFactorChoice.Feasible a C X →
      ComputeAugmentedProduction.Y
          A alphaCap gammaCompute K L C
        ≤ ComputeAugmentedProduction.Y
            A alphaCap gammaCompute K L (X k / a k)) ∧
    (∀ H Eg e Ccap N Dm : ℝ,
      EnergyAllocation.Q H Eg e Ccap N Dm ≤ H ∧
      EnergyAllocation.Q H Eg e Ccap N Dm ≤ Eg / e ∧
      EnergyAllocation.Q H Eg e Ccap N Dm ≤ Ccap ∧
      EnergyAllocation.Q H Eg e Ccap N Dm ≤ N ∧
      EnergyAllocation.Q H Eg e Ccap N Dm ≤ Dm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I S instI instS instNEI instNES ω α σ hω hα hσ
    exact CESGrossSubstitutesBoundary.cesExcess_grossSub_of_ge_one
      (ω := ω) (α := α) (σ := σ) hω hα hσ
  · intro σ hσ0 hσ1
    exact CESGrossSubstitutesBoundary.ces_below_one_fails_grossSub
      (σ := σ) hσ0 hσ1
  · intro A alphaCap gammaCompute K L p p'
      hA hK hL hgamma hgamma1 hag hp hp' hpp
    exact ComputeFactorSubstitution.wage_level_rises_cheap_compute
      (A := A) (α := alphaCap) (γ := gammaCompute)
      (K := K) (L := L) (p := p) (p' := p')
      hA hK hL hgamma hgamma1 hag hp hp' hpp
  · intro A alphaCap gammaCompute K L p p'
      hA hK hL hgamma hgamma1 hp hp'
    exact ComputeFactorSubstitution.shares_not_policy
      (A := A) (α := alphaCap) (γ := gammaCompute)
      (K := K) (L := L) (p := p) (p' := p')
      hA hK hL hgamma hgamma1 hp hp'
  · intro ι A alphaCap gammaCompute K L C a X k
      hgamma ha hX hC hF
    exact ComputeFactorSubstitution.no_substitution_past_bottleneck
      (ι := ι) (A := A) (α := alphaCap) (γ := gammaCompute)
      (K := K) (L := L) (C := C) (a := a) (X := X) (k := k)
      hgamma ha hX hC hF
  · intro ι A alphaCap gammaCompute K L C a X k
      hA hK hL hgamma ha hC hcap hF
    exact ComputeFactorSubstitution.leontief_bound_binds
      (ι := ι) (A := A) (α := alphaCap) (γ := gammaCompute)
      (K := K) (L := L) (C := C) (a := a) (X := X) (k := k)
      hA hK hL hgamma ha hC hcap hF
  · intro H Eg e Ccap N Dm
    exact EnergyAllocation.q_le
      (H := H) (Eg := Eg) (e := e) (C := Ccap)
      (N := N) (Dm := Dm)

#print axioms InputSubstitutionAndComplementarity.cited_landed_legs

/-- **Non-vacuity witness, two inputs.** Labour and compute,
unit weights and budget. In the substitute regime
`sigmaSub = 2`, a compute price rise from `1` to `2` raises
labour demand from `1 / 2` to `2 / 3` and the labour
expenditure share from `1 / 2` to `2 / 3`; at unit
elasticity labour demand stays `1 / 2`. The bottleneck caps
feasible output at `3` (compute stock `6` over requirement
`2`, before the labour cap `4`), output `3` is feasible,
and every hypothesis of the stage's theorems holds at these
numbers. -/
theorem witness_bool :
    factorDemand (boolSystem 2) (fun _ : Bool => 1) false
        = 1 / 2 ∧
    factorDemand (boolSystem 2)
        (fun b : Bool => if b then 2 else 1) false
        = 2 / 3 ∧
    expenditureShare (boolSystem 2) (fun _ : Bool => 1) false
        = 1 / 2 ∧
    expenditureShare (boolSystem 2)
        (fun b : Bool => if b then 2 else 1) false
        = 2 / 3 ∧
    factorDemand (boolSystem 1)
        (fun b : Bool => if b then 2 else 1) false
        = 1 / 2 ∧
    (∀ Q : ℝ, feasibleOutput (boolSystem 2) Q → Q ≤ 3) ∧
    feasibleOutput (boolSystem 2) 3 := by
  have htwo : (2 : ℝ) ^ ((1 : ℝ) - 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [factorDemand, boolSystem,
      CESGrossSubstitutesBoundary.cesDemand,
      Fintype.sum_bool]
  · norm_num [factorDemand, boolSystem,
      CESGrossSubstitutesBoundary.cesDemand,
      Fintype.sum_bool, htwo]
  · norm_num [expenditureShare, cesDenom, boolSystem,
      Fintype.sum_bool]
  · norm_num [expenditureShare, cesDenom, boolSystem,
      Fintype.sum_bool, htwo]
  · norm_num [factorDemand, boolSystem,
      CESGrossSubstitutesBoundary.cesDemand,
      Fintype.sum_bool]
  · intro Q hQ
    have h := leontief_cap_of_feasible
      (sys := boolSystem 2) (Q := Q) (k := true)
      (by simp [boolSystem]) hQ
    simp only [boolSystem] at h
    norm_num at h
    exact h
  · intro k
    cases k <;> simp [boolSystem] <;> norm_num

#print axioms InputSubstitutionAndComplementarity.witness_bool

/-- The five named inputs at concrete numbers: index `0`
labour, `1` capital, `2` energy, `3` compute, `4`
intermediate goods. Unit weights, budget `1`, elasticity
`2`; requirements `1, 2, 1, 2, 1` against stocks
`10, 8, 6, 6, 9`, so caps are `10, 4, 6, 3, 9` and compute
binds first. -/
noncomputable def fiveInputSystem : FactorSystem (Fin 5) where
  weight := fun _ : Fin 5 => 1
  sigmaSub := 2
  budget := 1
  requirement := ![1, 2, 1, 2, 1]
  stock := ![10, 8, 6, 6, 9]

#print axioms InputSubstitutionAndComplementarity.fiveInputSystem

/-- **Five-input bottleneck.** Feasible output in
`fiveInputSystem` is at most `3`, the compute cap, and `3`
is feasible at every one of labour, capital, energy,
compute and intermediate goods. -/
theorem five_input_caps :
    (∀ Q : ℝ, feasibleOutput fiveInputSystem Q → Q ≤ 3) ∧
    feasibleOutput fiveInputSystem 3 := by
  constructor
  · intro Q hQ
    have h := leontief_cap_of_feasible
      (sys := fiveInputSystem) (Q := Q) (k := 3)
      (by norm_num [fiveInputSystem]) hQ
    norm_num [fiveInputSystem] at h
    exact h
  · intro k
    fin_cases k <;> norm_num [fiveInputSystem]

#print axioms InputSubstitutionAndComplementarity.five_input_caps

end InputSubstitutionAndComplementarity
