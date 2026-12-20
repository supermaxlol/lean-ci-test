import PrimaryCRRAFormation
import CRRAOwnershipLimit

/-! Stage 399: a two-period hand-off.

Period 1 is the accepted voluntary formation (`PrimaryCRRAFormation.Equilibrium`):
buyers choose actual CRRA optima, ownership clears the fixed issue, and the issue
funds physical cost, buffer and outside option. Period 2 is the accepted
nonnegative-initial-ownership market (`OwnershipLimit`).

The hand-off: after state `s` is realised and a total operating loss `L` occurs,
the buffer `B` absorbs loss first; any remainder `max (L - B) 0` is borne by owners
pro rata per unit. Each buyer's period-2 resources are realised income plus
distributed output net of that per-unit loss. Period-1 holdings become period-2
initial ownership.

Proved: if the uncovered loss is at most gross output (`max (L - B) 0 ≤ N * output s`),
every period-2 hypothesis holds and a period-2 equilibrium exists, for any
period-2 preferences and payoffs. Boundary: if an owner's share of the uncovered
loss exceeds that owner's income plus output share, that owner's resources are not
positive and the period-2 theorem does not apply.

Not proved: that the buffer is held as cash between periods (the accepted
`VoluntaryPrimaryMarket` identifies residual operating cash with `B`), any
insolvency or resolution procedure, repetition beyond two periods, or that
period-2 preferences are derived from period-1 ones. -/
noncomputable section
open scoped BigOperators

namespace CycleHandoff
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Per-unit loss borne by owners after the buffer is exhausted. -/
def unitLoss (P : Plan) (L : ℝ) : ℝ := max (L - P.buffer) 0 / supply P

/-- Period-2 resources of buyer `i` after state `s` and total loss `L`. -/
def resources (P : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) (i : I) : ℝ :=
  (E.buyers i).income s + a i * (E.output s - unitLoss P L)

theorem supply_pos (P : Plan) : 0 < supply P := by
  unfold supply; exact_mod_cast P.cap_pos

theorem unitLoss_nonneg (P : Plan) (L : ℝ) : 0 ≤ unitLoss P L :=
  div_nonneg (le_max_right _ _) (supply_pos P).le

omit [Fintype I] [Fintype S] in
theorem unitLoss_le_output (P : Plan) (E : Economy I S) (s : S) (L : ℝ)
    (hL : max (L - P.buffer) 0 ≤ supply P * E.output s) : unitLoss P L ≤ E.output s := by
  unfold unitLoss
  rw [div_le_iff₀ (supply_pos P)]
  linarith [hL]

/-- No loss beyond the buffer: owners receive the full output. -/
theorem unitLoss_eq_zero (P : Plan) {L : ℝ} (hL : L ≤ P.buffer) : unitLoss P L = 0 := by
  unfold unitLoss
  rw [max_eq_right (by linarith), zero_div]

theorem resources_pos (P : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ}
    (he : Equilibrium P E q a) (s : S) (L : ℝ)
    (hL : max (L - P.buffer) 0 ≤ supply P * E.output s) (i : I) :
    0 < resources P E a s L i := by
  unfold resources
  have ha : 0 ≤ a i := (he.feasible i).1
  have hu := unitLoss_le_output P E s L hL
  have hinc := (E.buyers i).income_pos s
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hu)]

omit [Fintype I] [Fintype S] in
/-- Boundary: an owner's share of uncovered loss above income plus output share
leaves non-positive period-2 resources. -/
theorem resources_nonpos_of_large_loss (P : Plan) (E : Economy I S) (a : I → ℝ)
    (s : S) (L : ℝ) (i : I)
    (hbig : (E.buyers i).income s + a i * E.output s ≤ a i * unitLoss P L) :
    resources P E a s L i ≤ 0 := by
  unfold resources
  nlinarith [hbig]

/-- Period-1 holdings as period-2 initial ownership of the single issue. -/
def handoffOwnership (a : I → ℝ) : I → Unit → ℝ := fun i _ => a i

/-- Two-period cycle: voluntary formation, then a realised state and loss absorbed
by the buffer first, then a period-2 market equilibrium exists. -/
theorem cycle_continues [Nonempty I] {S2 : Type*} [Fintype S2]
    (P : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ}
    (he : Equilibrium P E q a) (s : S) (L : ℝ)
    (hL : max (L - P.buffer) 0 ≤ supply P * E.output s)
    (D : I → OwnershipCRRA.Data Unit S2) :
    ∃ q2 : Unit → ℝ, ∃ c2 : I → ℝ, ∃ a2 : I → Unit → ℝ,
      OwnershipPositive.IsEquilibrium D (resources P E a s L) (handoffOwnership a)
        (fun _ => supply P) q2 c2 a2 :=
  OwnershipLimit.nonnegative_initial_ownership_equilibrium D (resources P E a s L)
    (handoffOwnership a) (fun _ => supply P)
    (fun i => resources_pos P E he s L hL i)
    (fun i _ => (he.feasible i).1)
    (fun _ => supply_pos P)
    (fun _ => by simpa [handoffOwnership] using he.clearing)

/-- Existence of formation plus continuation, from primitives only: the accepted
cost-demand condition and the loss bound. -/
theorem formation_then_continuation [Nonempty I] {S2 : Type*} [Fintype S2]
    (P : Plan) (E : Economy I S) (hc : supply P ≤ aggregate E (floorPrice P))
    (s : S) (L : ℝ) (hL : max (L - P.buffer) 0 ≤ supply P * E.output s)
    (D : I → OwnershipCRRA.Data Unit S2) :
    ∃ q a, Equilibrium P E q a ∧
      ∃ q2 : Unit → ℝ, ∃ c2 : I → ℝ, ∃ a2 : I → Unit → ℝ,
        OwnershipPositive.IsEquilibrium D (resources P E a s L) (handoffOwnership a)
          (fun _ => supply P) q2 c2 a2 := by
  obtain ⟨q, a, he⟩ := voluntary_formation_exists P E hc
  exact ⟨q, a, he, cycle_continues P E he s L hL D⟩

/-- Concrete plan for the witness below: cap `2`, physical cost `1`,
buffer `1`, outside option `0`, so supply is `2` and the floor price
is `1`. -/
def witnessPlan : Plan where
  cap := 2
  physicalCost := 1
  buffer := 1
  outside := 0
  cap_pos := by norm_num
  physicalCost_nonneg := by norm_num
  buffer_nonneg := by norm_num
  outside_nonneg := by norm_num
  total_pos := by norm_num

/-- Concrete buyer for the witness below: cash `3`, unit CRRA
curvatures, unit income, weight and output in both states. -/
def witnessHousehold : PrimaryCRRA.Household (Fin 2) where
  cash := 3
  gamma := 1
  income := fun _ : Fin 2 => (1 : ℝ)
  eta := fun _ : Fin 2 => (1 : ℝ)
  weight := fun _ : Fin 2 => (1 : ℝ)
  output := fun _ : Fin 2 => (1 : ℝ)
  cash_pos := by norm_num
  gamma_pos := by norm_num
  income_pos := fun _ => by norm_num
  eta_pos := fun _ => by norm_num
  weight_nonneg := fun _ => by norm_num
  output_nonneg := fun _ => by norm_num

/-- Concrete economy for the witness below: two identical buyers and
unit output in both states. -/
def witnessEconomy : Economy (Fin 2) (Fin 2) where
  buyers := fun _ : Fin 2 => witnessHousehold
  output := fun _ : Fin 2 => (1 : ℝ)
  output_nonneg := fun _ => by norm_num
  commonOutput := fun _ _ => rfl

/-- Concrete period-2 data for the witness below: unit curvatures,
income, weights and payoff of the single issue in both states. -/
def witnessData : Fin 2 → OwnershipCRRA.Data Unit (Fin 2) :=
  fun _ : Fin 2 =>
    { delta := 1
      gamma := 1
      eta := fun _ : Fin 2 => (1 : ℝ)
      income := fun _ : Fin 2 => (1 : ℝ)
      weight := fun _ : Fin 2 => (1 : ℝ)
      payoff := fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)
      delta_pos := by norm_num
      gamma_pos := by norm_num
      eta_pos := fun _ => by norm_num
      income_pos := fun _ => by norm_num
      weight_pos := fun _ => by norm_num
      payoff_nonneg := fun _ _ => by norm_num
      payoff_injective := by
        intro a b h
        funext j
        cases j
        have h0 := congrFun h 0
        simpa using h0 }

/-- The cost-demand condition for the concrete economy: at the floor
price `1`, each buyer's score at holding `1` is
`1 - 1 / 2 = 1 / 2 > 0` (marginal value `∑ s : Fin 2, 1 / 2 = 1`,
current consumption `3 - 1 = 2`), so each demand exceeds `1` and
aggregate demand exceeds supply `2`. -/
theorem witness_cost_demand :
    supply witnessPlan ≤ aggregate witnessEconomy (floorPrice witnessPlan) := by
  have hfloor : floorPrice witnessPlan = 1 := by
    norm_num [floorPrice, supply, witnessPlan]
  have hscore : ∀ i : Fin 2, 0 < score (witnessEconomy.buyers i) 1 1 := by
    intro i
    norm_num [score, marginal, future, current, witnessEconomy,
      witnessHousehold, Fin.sum_univ_two, Real.rpow_neg_one]
  have hdem : ∀ i : Fin 2, 1 < demand (witnessEconomy.buyers i) 1 := by
    intro i
    refine positive_score_below (witnessEconomy.buyers i) (by norm_num)
      ⟨by norm_num, ?_⟩ (hscore i)
    norm_num [current, witnessEconomy, witnessHousehold]
  have hsupply : supply witnessPlan = 2 := by
    norm_num [supply, witnessPlan]
  rw [hfloor, hsupply]
  unfold PrimaryCRRAFormation.aggregate
  rw [Fin.sum_univ_two]
  linarith [hdem 0, hdem 1]

/-- Non-vacuity witness for `formation_then_continuation`: the concrete
plan, economy and period-2 data above, realised state `0` and loss
`L = 1`, which the buffer `1` absorbs entirely. Every hypothesis is
checked and the headline is applied. -/
theorem witness_formation_then_continuation :
    supply witnessPlan ≤ aggregate witnessEconomy (floorPrice witnessPlan) ∧
    max ((1 : ℝ) - witnessPlan.buffer) 0 ≤
      supply witnessPlan * witnessEconomy.output 0 ∧
    ∃ q a, Equilibrium witnessPlan witnessEconomy q a ∧
      ∃ q2 : Unit → ℝ, ∃ c2 : Fin 2 → ℝ, ∃ a2 : Fin 2 → Unit → ℝ,
        OwnershipPositive.IsEquilibrium witnessData
          (resources witnessPlan witnessEconomy a 0 1)
          (handoffOwnership a) (fun _ : Unit => supply witnessPlan)
          q2 c2 a2 := by
  have hL : max ((1 : ℝ) - witnessPlan.buffer) 0 ≤
      supply witnessPlan * witnessEconomy.output 0 := by
    norm_num [witnessPlan, witnessEconomy, supply]
  refine ⟨witness_cost_demand, hL, ?_⟩
  exact formation_then_continuation witnessPlan witnessEconomy
    witness_cost_demand 0 1 hL witnessData

/-- NEGATIVE for `formation_then_continuation`, dropping the named
hypothesis `hL : max (L - P.buffer) 0 ≤ supply P * E.output s`. The
same concrete economy with loss `L = 100` satisfies the cost-demand
condition, but the uncovered loss `99` exceeds `supply * output = 2`,
and the conclusion fails: period-2 resources sum to
`∑ i : Fin 2, (1 - (97 / 2) * a i) = -95` at any formation equilibrium
(clearing `∑ i : Fin 2, a i = 2`), while period-2 consumption is
positive and must clear against those resources. -/
theorem formation_then_continuation_NEGATIVE :
    supply witnessPlan ≤ aggregate witnessEconomy (floorPrice witnessPlan) ∧
    ¬ max ((100 : ℝ) - witnessPlan.buffer) 0 ≤
      supply witnessPlan * witnessEconomy.output 0 ∧
    ¬ ∃ q a, Equilibrium witnessPlan witnessEconomy q a ∧
      ∃ q2 : Unit → ℝ, ∃ c2 : Fin 2 → ℝ, ∃ a2 : Fin 2 → Unit → ℝ,
        OwnershipPositive.IsEquilibrium witnessData
          (resources witnessPlan witnessEconomy a 0 100)
          (handoffOwnership a) (fun _ : Unit => supply witnessPlan)
          q2 c2 a2 := by
  refine ⟨witness_cost_demand, by
    norm_num [witnessPlan, witnessEconomy, supply], ?_⟩
  rintro ⟨q, a, he, q2, c2, a2, he2⟩
  have hclear : (∑ i : Fin 2, a i) = 2 := by
    have h := he.clearing
    norm_num [supply, witnessPlan] at h
    rw [Fin.sum_univ_two]
    exact h
  have hres : (∑ i : Fin 2,
      resources witnessPlan witnessEconomy a 0 100 i) = -95 := by
    norm_num [resources, unitLoss, witnessPlan, witnessEconomy, witnessHousehold,
      supply, Fin.sum_univ_two] at hclear ⊢
    linarith
  have hpos : 0 < ∑ i : Fin 2, c2 i :=
    Finset.sum_pos (fun i _ => he2.consumption_positive i)
      Finset.univ_nonempty
  rw [he2.consumption_clears, hres] at hpos
  norm_num at hpos

end CycleHandoff

#print axioms CycleHandoff.resources_pos
#print axioms CycleHandoff.resources_nonpos_of_large_loss
#print axioms CycleHandoff.unitLoss_eq_zero
#print axioms CycleHandoff.cycle_continues
#print axioms CycleHandoff.formation_then_continuation
#print axioms CycleHandoff.witness_formation_then_continuation
#print axioms CycleHandoff.formation_then_continuation_NEGATIVE
