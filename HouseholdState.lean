/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverMap
import RamseyConcave
import LabourAggregate
import FactorPrices

/-!
# A canonical household state for the integrated economy (Stage 1010)

Parts I to III built three pieces that each take their own inputs: the many-saver share map
`stepK` (Stages 909, 984), the resource map `fK` with depreciation (Stage 979), the labour
choice `lopt` and aggregate supply `Lsup` (Stages 1003, 1004), and the factor prices of
Stage 1005. This stage puts one state record under all of them.

A household type `i` carries

* `share`: its ownership share `s_i` of the one productive enterprise,
* `wealth`: its holding `a_i`,
* `mass`: the number of households of the type `μ_i` (its labour endowment),
* `phi`: the leisure weight `φ_i`,
* `beta`: patience `β_i`,
* `kappa`: the saving fraction `κ_i`.

An economy state is a finite family of types and the capital stock `K`. It is **valid** when
every type has `0 ≤ s_i`, `0 ≤ a_i`, `μ_i > 0`, `φ_i > 0`, `0 < β_i < 1`, `0 ≤ κ_i ≤ 1`,
when `K > 0`, when the shares lie on the simplex, and when wealth is the share of capital,
`a_i = s_i K`.

**Projections and what they preserve.**

* `wealth_sum`: in a valid state, holdings add up to `K`.
* `savingMass_pos`, `savingMass_pos_of_all`: the saving mass `M = Σ κ_j s_j` is positive when
  some type with a positive share saves, and in particular when every type saves.
* `nextShares_simplex`, `nextShares_sum`: the many-saver map applied to the state's shares and
  saving fractions is defined and lands on the simplex (Stage 909 and Stage 984's
  `step_sum`). `nextShares_floor`: every type holds at least the equal-grant floor.
* `advance_valid`: replacing the shares by `stepK`, the capital stock by any `K' > 0` and the
  holdings by `s'_i K'` gives a valid state again. So the state is closed under the share map.
* `resources_pos`, `resources_eq`: `fK(K) > 0`, and `fK(K)` is Cobb-Douglas output at one unit
  of labour plus undepreciated capital.
* `rent_one`, `wage_one`: at `L = 1` the factor prices of Stage 1005 are the `mpk` and `wage`
  used by the Ramsey stages.
* `prices_pos`: at any `L > 0` the wage and the rent are positive.
* `income_nonneg`, `hours_mem`: the capital income of a member of type `i`,
  `m_i = s_i r K / μ_i`, is nonnegative, and the hours `lopt(w, m_i, φ_i)` lie in `[0, 1)`.
* `labourSupply_eq`, `labourSupply_bounds`, `labourSupply_lt`: aggregate hours are Stage 1004's
  `Lsup`, lie in `[0, Σ μ_j)`.
* `income_exhaust`: dividends to all owners plus the wage bill are exactly output. Shares on
  the simplex pass all of the rent to owners.

Status: **PROVED** (definitions and bridge lemmas).

**Not claimed here.** That the saving fractions `κ_i` are optimal (Stage 1011). That `K'` comes
from production and investment (Stage 1012). Labour market clearing when capital income itself
depends on `L` through the rent: Stage 1006 clears the labour market only for fixed non-labour
income. No dynamics or convergence is claimed.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace HouseholdState
open VotedOwnership ConstrainedShares

/-- One household type. -/
structure Household where
  /-- Ownership share of the enterprise. -/
  share : ℝ
  /-- Holding of capital. -/
  wealth : ℝ
  /-- Number of households of this type (labour endowment). -/
  mass : ℝ
  /-- Weight on leisure. -/
  phi : ℝ
  /-- Patience. -/
  beta : ℝ
  /-- Fraction of the holding carried into the next date. -/
  kappa : ℝ

/-- Admissible parameters for one household type. -/
structure Household.Valid (h : Household) : Prop where
  share_nonneg : 0 ≤ h.share
  wealth_nonneg : 0 ≤ h.wealth
  mass_pos : 0 < h.mass
  phi_pos : 0 < h.phi
  beta_pos : 0 < h.beta
  beta_lt_one : h.beta < 1
  kappa_nonneg : 0 ≤ h.kappa
  kappa_le_one : h.kappa ≤ 1

/-- An economy state: finitely many household types and the capital stock. -/
structure Economy (I : Type*) where
  hh : I → Household
  K : ℝ

variable {I : Type*} [Fintype I]

def shares (E : Economy I) : I → ℝ := fun i => (E.hh i).share
def kappas (E : Economy I) : I → ℝ := fun i => (E.hh i).kappa
def phis (E : Economy I) : I → ℝ := fun i => (E.hh i).phi
def masses (E : Economy I) : I → ℝ := fun i => (E.hh i).mass

/-- A valid economy state. -/
structure Economy.Valid (E : Economy I) : Prop where
  hh_valid : ∀ i, (E.hh i).Valid
  K_pos : 0 < E.K
  simplex : Simplex (shares E)
  wealth_eq : ∀ i, (E.hh i).wealth = (E.hh i).share * E.K

theorem wealth_sum (E : Economy I) (hE : E.Valid) : ∑ i, (E.hh i).wealth = E.K := by
  rw [sum_congr rfl (fun i _ => hE.wealth_eq i), ← sum_mul]
  have h : ∑ i, (E.hh i).share = 1 := hE.simplex.2
  rw [h, one_mul]

/-! ## The share map -/

/-- The saving mass `Σ κ_j s_j`. -/
def savingMass (E : Economy I) : ℝ := ∑ j, kappas E j * shares E j

theorem savingMass_pos (E : Economy I) (hE : E.Valid) (i0 : I) (hk : 0 < (E.hh i0).kappa)
    (hs : 0 < (E.hh i0).share) : 0 < savingMass E := by
  unfold savingMass
  have hle : kappas E i0 * shares E i0 ≤ ∑ j, kappas E j * shares E j :=
    single_le_sum (f := fun j => kappas E j * shares E j)
      (fun j _ => mul_nonneg ((hE.hh_valid j).kappa_nonneg) ((hE.hh_valid j).share_nonneg))
      (mem_univ i0)
  have hp : 0 < kappas E i0 * shares E i0 := mul_pos hk hs
  linarith

theorem savingMass_pos_of_all [Nonempty I] (E : Economy I) (hE : E.Valid)
    (hk : ∀ i, 0 < (E.hh i).kappa) : 0 < savingMass E :=
  ManySaverReduce.mass_pos (kappas E) (shares E) hk hE.simplex

/-- The many-saver share map applied to the state. -/
def nextShares (γ lam : ℝ) (E : Economy I) : I → ℝ := stepK γ lam (kappas E) (shares E)

theorem nextShares_simplex [Nonempty I] (γ lam : ℝ) (E : Economy I) (hE : E.Valid)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hM : 0 < savingMass E) :
    Simplex (nextShares γ lam E) :=
  issue_simplex γ lam _ hγ hl0 hl1
    (saveStep_simplex (kappas E) (shares E) (fun i => (hE.hh_valid i).kappa_nonneg)
      (fun i => (hE.hh_valid i).share_nonneg) hM)

theorem nextShares_sum [Nonempty I] (γ lam : ℝ) (E : Economy I) (hγ : 0 ≤ γ)
    (hM : 0 < savingMass E) : ∑ i, nextShares γ lam E i = 1 :=
  ManySaverMap.step_sum γ lam (kappas E) (shares E) hγ hM

theorem nextShares_floor [Nonempty I] (γ lam : ℝ) (E : Economy I) (hE : E.Valid) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ nextShares γ lam E i :=
  equal_part_floor γ lam _ hγ hl0
    (saveStep_nonneg (kappas E) (shares E) (fun j => (hE.hh_valid j).kappa_nonneg)
      (fun j => (hE.hh_valid j).share_nonneg)) i

/-- The next state: new shares from the share map, a new capital stock `K'`, and holdings
equal to the new shares of `K'`. Preferences and saving fractions are kept. -/
def advance (γ lam K' : ℝ) (E : Economy I) : Economy I where
  hh := fun i =>
    { E.hh i with
      share := nextShares γ lam E i
      wealth := nextShares γ lam E i * K' }
  K := K'

theorem advance_valid [Nonempty I] (γ lam K' : ℝ) (E : Economy I) (hE : E.Valid)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hM : 0 < savingMass E) (hK' : 0 < K') :
    (advance γ lam K' E).Valid := by
  have hS := nextShares_simplex γ lam E hE hγ hl0 hl1 hM
  refine ⟨fun i => ?_, hK', hS, fun i => rfl⟩
  have hv := hE.hh_valid i
  exact ⟨hS.1 i, mul_nonneg (hS.1 i) hK'.le, hv.mass_pos, hv.phi_pos, hv.beta_pos,
    hv.beta_lt_one, hv.kappa_nonneg, hv.kappa_le_one⟩

/-! ## Resources and factor prices -/

/-- Resources at the state: output at one unit of labour plus undepreciated capital. -/
def resources (α A δ : ℝ) (E : Economy I) : ℝ := RamseyConcave.fK α A δ E.K

theorem resources_pos (α A δ : ℝ) (E : Economy I) (hE : E.Valid) (hA : 0 < A) (hδ1 : δ ≤ 1) :
    0 < resources α A δ E :=
  RamseyConcave.fK_pos α A δ E.K hA hδ1 hE.K_pos

omit [Fintype I] in
theorem resources_eq (α A δ : ℝ) (E : Economy I) :
    resources α A δ E = FactorPrices.output A α E.K 1 + (1 - δ) * E.K := by
  unfold resources RamseyConcave.fK FactorPrices.output
  rw [Real.one_rpow, mul_one]

theorem rent_one (α A K : ℝ) : FactorPrices.rent A α K 1 = ModifiedGoldenRule.mpk α A K := by
  unfold FactorPrices.rent ModifiedGoldenRule.mpk
  rw [Real.one_rpow, mul_one]

theorem wage_one (α A K : ℝ) : FactorPrices.wage A α K 1 = WageGrant.wage α A K := by
  unfold FactorPrices.wage WageGrant.wage
  rw [Real.one_rpow, mul_one]

theorem prices_pos (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hL : 0 < L) :
    0 < FactorPrices.wage A α E.K L ∧ 0 < FactorPrices.rent A α E.K L :=
  FactorPrices.prices_pos A α E.K L hα hα1 hA hE.K_pos hL

/-! ## Income and labour -/

/-- Dividends to type `i`: its share of the rent bill. -/
def dividend (α A L : ℝ) (E : Economy I) (i : I) : ℝ :=
  (E.hh i).share * FactorPrices.rent A α E.K L * E.K

/-- Non-labour income of one member of type `i`. -/
def income (α A L : ℝ) (E : Economy I) (i : I) : ℝ := dividend α A L E i / (E.hh i).mass

/-- Hours of one member of type `i` (Stage 1003). -/
def hours (α A L : ℝ) (E : Economy I) (i : I) : ℝ :=
  LabourAllTypes.lopt (FactorPrices.wage A α E.K L) (income α A L E i) (E.hh i).phi

/-- Aggregate hours supplied at the state (Stage 1004). -/
def labourSupply (α A L : ℝ) (E : Economy I) : ℝ :=
  LabourAggregate.Lsup (masses E) (income α A L E) (phis E) (FactorPrices.wage A α E.K L)

theorem income_nonneg (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hL : 0 < L) (i : I) : 0 ≤ income α A L E i := by
  have hr := (prices_pos α A L E hE hα hα1 hA hL).2
  have hv := hE.hh_valid i
  unfold income dividend
  exact div_nonneg (mul_nonneg (mul_nonneg hv.share_nonneg hr.le) hE.K_pos.le) hv.mass_pos.le

theorem hours_mem (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hL : 0 < L) (i : I) : 0 ≤ hours α A L E i ∧ hours α A L E i < 1 :=
  LabourAllTypes.lopt_mem (prices_pos α A L E hE hα hα1 hA hL).1
    (income_nonneg α A L E hE hα hα1 hA hL i) (hE.hh_valid i).phi_pos

theorem labourSupply_eq (α A L : ℝ) (E : Economy I) :
    labourSupply α A L E = ∑ i, (E.hh i).mass * hours α A L E i := rfl

theorem labourSupply_bounds (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hα : 0 < α)
    (hα1 : α < 1) (hA : 0 < A) (hL : 0 < L) :
    0 ≤ labourSupply α A L E ∧ labourSupply α A L E ≤ ∑ i, (E.hh i).mass :=
  LabourAggregate.Lsup_bounds (masses E) (income α A L E) (phis E)
    (fun i => (hE.hh_valid i).mass_pos.le) (income_nonneg α A L E hE hα hα1 hA hL)
    (fun i => (hE.hh_valid i).phi_pos) (prices_pos α A L E hE hα hα1 hA hL).1

theorem labourSupply_lt [Nonempty I] (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hα : 0 < α)
    (hα1 : α < 1) (hA : 0 < A) (hL : 0 < L) :
    labourSupply α A L E < ∑ i, (E.hh i).mass :=
  LabourAggregate.Lsup_lt_total (masses E) (income α A L E) (phis E)
    (fun i => (hE.hh_valid i).mass_pos.le) (income_nonneg α A L E hE hα hα1 hA hL)
    (fun i => (hE.hh_valid i).phi_pos) (prices_pos α A L E hE hα hα1 hA hL).1
    (Classical.arbitrary I) ((hE.hh_valid _).mass_pos)

/-- **Dividends plus wages are output.** -/
theorem income_exhaust (α A L : ℝ) (E : Economy I) (hE : E.Valid) (hL : 0 < L) :
    ∑ i, dividend α A L E i + FactorPrices.wage A α E.K L * L =
      FactorPrices.output A α E.K L := by
  have hd : ∑ i, dividend α A L E i =
      (∑ i, (E.hh i).share) * (FactorPrices.rent A α E.K L * E.K) := by
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by unfold dividend; ring)
  have hs : ∑ i, (E.hh i).share = 1 := hE.simplex.2
  rw [hd, hs, one_mul, ← FactorPrices.euler A α E.K L hE.K_pos hL]
  ring

end HouseholdState

#print axioms HouseholdState.wealth_sum
#print axioms HouseholdState.savingMass_pos
#print axioms HouseholdState.savingMass_pos_of_all
#print axioms HouseholdState.nextShares_simplex
#print axioms HouseholdState.nextShares_sum
#print axioms HouseholdState.nextShares_floor
#print axioms HouseholdState.advance_valid
#print axioms HouseholdState.resources_pos
#print axioms HouseholdState.resources_eq
#print axioms HouseholdState.rent_one
#print axioms HouseholdState.wage_one
#print axioms HouseholdState.prices_pos
#print axioms HouseholdState.income_nonneg
#print axioms HouseholdState.hours_mem
#print axioms HouseholdState.labourSupply_eq
#print axioms HouseholdState.labourSupply_bounds
#print axioms HouseholdState.labourSupply_lt
#print axioms HouseholdState.income_exhaust
