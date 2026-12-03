import PrimaryCRRAFormation
import CRRAOwnershipLimit

/-! Stage 399 (draft): a two-period hand-off.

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

end CycleHandoff

#print axioms CycleHandoff.resources_pos
#print axioms CycleHandoff.resources_nonpos_of_large_loss
#print axioms CycleHandoff.unitLoss_eq_zero
#print axioms CycleHandoff.cycle_continues
#print axioms CycleHandoff.formation_then_continuation
