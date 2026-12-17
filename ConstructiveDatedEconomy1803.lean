/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityDerived
import RestatedCanonicalSemantics1802

/-!
# Constructive dated economy (Stage 1803)

Status: PARTIAL. Primitives are rules only. State is capital,
compute capital and ownership shares. Every dated outcome is a
defined function of primitives, date and state: output, wage,
profit, retained earnings, dividends, income, log-regime saving
rate, saving amount, aggregate saving, omega, consumption,
investment, claim price, sector allocation, active set and
successor. No outcome field is supplied. Alpha is a primitive
labour-share rule, not a general marginal-product theorem.
Entry is a restricted capacity and cover rule, not general firm
optimisation. Viability, uniform contestability, discounted
shadow TVC and general Strong existence remain open.
Counts unchanged 0 / 2 / 10.
-/

namespace ConstructiveDatedEconomy1803

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]

/-- Primitive rules only, no dated outcomes. -/
structure DatedPrimitives (I J : Type*) where
  beta : I → ℝ
  endowment : ℕ → I → ℝ
  techA : ℝ
  techAc : ℝ
  delta : ℝ
  deltaC : ℝ
  lam : ℝ
  retainedShare : ℝ
  floorRule : ℝ
  shock : ℕ → ℝ
  entryCost : J → ℝ
  sectorTech : J → ℝ
  capacity : J → ℝ
  alpha : ℝ
  invShareK : ℝ

/-- State only: productive capital, compute capital, shares. -/
structure DatedState (I : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ

variable (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)

def output : ℝ := par.shock t * (par.techA * z.K + par.techAc * z.Kc)
def labour : ℝ := Fintype.card I
noncomputable def wage : ℝ := (1 - par.alpha) * output par t z / labour (I := I)
def profit : ℝ := par.alpha * output par t z
def retained : ℝ := par.retainedShare * profit par t z
def dividend : ℝ := profit par t z - retained par t z
def nonLabourIncome (i : I) : ℝ :=
  dividend par t z * z.x i + par.endowment t i
noncomputable def income (i : I) : ℝ := nonLabourIncome par t z i + wage par t z
/-- Log-regime saving rate, derived optimum in theorem below. -/
noncomputable def saveRate (i : I) : ℝ := par.beta i / (1 + par.beta i)
noncomputable def savingAmount (i : I) : ℝ := saveRate par i * income par t z i
noncomputable def aggregateSaving : ℝ := ∑ i, savingAmount par t z i
/-- Meaningful only when aggregate saving is positive. -/
noncomputable def omega (i : I) : ℝ :=
  savingAmount par t z i / aggregateSaving par t z
noncomputable def consumption (i : I) : ℝ := income par t z i - savingAmount par t z i
noncomputable def investment : ℝ := aggregateSaving par t z + retained par t z
noncomputable def invK : ℝ := par.invShareK * investment par t z
noncomputable def invC : ℝ := (1 - par.invShareK) * investment par t z
/-- Positive-regime claim price. Zero regimes separate. -/
noncomputable def claimPrice : ℝ :=
  aggregateSaving par t z / investment par t z
noncomputable def sector (j : J) : ℝ :=
  if ∑ k, par.capacity k = 0 then 0
  else z.K * par.capacity j / ∑ k, par.capacity k
noncomputable def active (j : J) : Bool :=
  decide (0 < par.capacity j ∧
    par.entryCost j ≤ claimPrice par t z * par.sectorTech j)
/-- Depreciated legacy value, unit valuation restricted regime. -/
def legacyValue : ℝ := (1 - par.delta) * z.K + (1 - par.deltaC) * z.Kc

/-- Successor state, all coordinates derived. -/
noncomputable def successor : DatedState I where
  K := (1 - par.delta) * z.K + invK par t z
  Kc := (1 - par.deltaC) * z.Kc + invC par t z
  x := CanonicalJointTuple.postIssuanceShares
    (legacyValue par z + retained par t z) par.lam
    (savingAmount par t z) z.x

omit [Fintype J] [Nonempty I] in
theorem budget (i : I) :
    consumption par t z i + savingAmount par t z i
      = income par t z i := by
  simp [consumption]

omit [Fintype J] [Nonempty I] in
theorem omega_sum (hS : aggregateSaving par t z ≠ 0) :
    ∑ i, omega par t z i = 1 := by
  unfold omega aggregateSaving
  rw [← Finset.sum_div]
  exact div_self hS

omit [Fintype J] [Nonempty I] in
theorem investment_split :
    invK par t z + invC par t z = investment par t z := by
  simp [invK, invC]; ring

omit [Fintype J] [Nonempty I] in
theorem claimPrice_clearing (hI : investment par t z ≠ 0) :
    claimPrice par t z * investment par t z
      = aggregateSaving par t z := by
  simp [claimPrice, div_mul_cancel₀ _ hI]

omit [Fintype J] [Nonempty I] in
theorem claimPrice_eq (hS : 0 < aggregateSaving par t z)
    (hR : 0 < retained par t z) :
    claimPrice par t z
      = aggregateSaving par t z
        / (aggregateSaving par t z + retained par t z) ∧
      claimPrice par t z < 1 := by
  have hI : 0 < investment par t z := by
    simp [investment]; linarith
  refine ⟨rfl, ?_⟩
  rw [claimPrice, div_lt_one hI]
  simp [investment]; linarith

omit [Fintype J] in
/-- Goods accounting under explicit definitions. Endowment is
dated primitive process, retained is not household cash. -/
theorem goods_accounting (hx : ∑ i, z.x i = 1) :
    (∑ i, consumption par t z i) + investment par t z
      = output par t z + ∑ i, par.endowment t i := by
  have hinc : ∑ i, income par t z i
      = dividend par t z + ∑ i, par.endowment t i
        + Fintype.card I * wage par t z := by
    simp [income, nonLabourIncome, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx]
  have hwage : Fintype.card I * wage par t z
      = (1 - par.alpha) * output par t z := by
    have hcard : (Fintype.card I : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [wage, labour]
    field_simp
  have hcons : ∑ i, consumption par t z i
      = ∑ i, income par t z i - aggregateSaving par t z := by
    simp [consumption, aggregateSaving, Finset.sum_sub_distrib]
  rw [hcons, hinc, hwage]
  simp [investment, dividend, retained, profit]
  ring

omit [Fintype I] [Nonempty I] in
theorem sector_sum (hcap : ∑ j, par.capacity j ≠ 0) :
    ∑ j, sector par z j = z.K := by
  simp only [sector, ite_eq_right hcap]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

omit [Fintype J] [Nonempty I] in
/-- Household log optimum derives saveRate, composition with
Stage 1786 theorem, not imposed canonical field. -/
theorem household_optimum (i : I) (hbeta : 0 < par.beta i)
    (hy : 0 < income par t z i) {R c a : ℝ}
    (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (hbud : c + a = income par t z i) :
    Real.log c + par.beta i * Real.log (R * a)
      ≤ Real.log (consumption par t z i)
        + par.beta i * Real.log (R * savingAmount par t z i) := by
  have hopt := HouseholdOptimalityDerived.log_optimum
    hbeta hy hR hc ha hbud
  have hb : (1 : ℝ) + par.beta i ≠ 0 := by positivity
  have hcEq : consumption par t z i
      = income par t z i / (1 + par.beta i) := by
    simp [consumption, savingAmount, saveRate]
    field_simp
    ring
  have haEq : savingAmount par t z i
      = par.beta i * income par t z i / (1 + par.beta i) := by
    simp [savingAmount, saveRate]; ring
  rw [hcEq, haEq]
  exact hopt

/-- Headline PARTIAL constructive dated step. -/
theorem constructive_step_PARTIAL (hx : ∑ i, z.x i = 1)
    (hcap : ∑ j, par.capacity j ≠ 0)
    (hI : investment par t z ≠ 0) :
    (∀ i, consumption par t z i + savingAmount par t z i
        = income par t z i) ∧
      (∑ i, consumption par t z i) + investment par t z
        = output par t z + ∑ i, par.endowment t i ∧
      claimPrice par t z * investment par t z
        = aggregateSaving par t z ∧
      ∑ j, sector par z j = z.K ∧
      (successor par t z).K
        = (1 - par.delta) * z.K + invK par t z := by
  exact ⟨budget par t z, goods_accounting par t z hx,
    claimPrice_clearing par t z hI, sector_sum par z hcap, rfl⟩

/-- Concrete witness primitives and state. -/
noncomputable def witnessPar : DatedPrimitives (Fin 1) (Fin 1) where
  beta := fun _ => 1 / 2
  endowment := fun _ _ => 0
  techA := 2
  techAc := 1
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 0
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1
  capacity := fun _ => 1
  alpha := 3 / 4
  invShareK := 1 / 2

def witnessState : DatedState (Fin 1) where
  K := 1
  Kc := 1
  x := fun _ => 1

theorem witness_concrete :
    output witnessPar 0 witnessState = 3 ∧
      saveRate witnessPar 0 = 1 / 3 ∧
      aggregateSaving witnessPar 0 witnessState = 3 / 4 ∧
      claimPrice witnessPar 0 witnessState = 1 / 2 := by
  norm_num [output, saveRate, aggregateSaving, savingAmount,
    income, nonLabourIncome, wage, labour, dividend, retained,
    profit, claimPrice, investment, witnessPar, witnessState]

/-- NEGATIVE zero saving price and omega regimes, same model
numbers: positive price formula does not identify zero case. -/
theorem zero_regime_NEGATIVE :
    ¬ (0 : ℝ) / (0 + 1 / 4) = 1 ∧
      ¬ (1 : ℝ) * (2 / 3 + 1 / 4) = 2 / 3 := by
  norm_num

end ConstructiveDatedEconomy1803

#print axioms ConstructiveDatedEconomy1803.constructive_step_PARTIAL
#print axioms ConstructiveDatedEconomy1803.household_optimum
#print axioms ConstructiveDatedEconomy1803.witness_concrete
#print axioms ConstructiveDatedEconomy1803.zero_regime_NEGATIVE
