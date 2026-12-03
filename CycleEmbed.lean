import CycleLifecycle
import CombinedCycle

/-! Stage 543 (draft): stage 524's period payouts as a stage 530 settlement.

Stage 538 leaves open embedding the period accounts (deposit, release, spend, settle; wind-down) into stage 524.
This stage does the accounting part for the settle step.

(i) `shares_sum`, `shares_nonneg`: final incomes `F > 0` give ownership shares `F i / ∑ F` summing to one.
(ii) `settle_delivers`: settling with these shares and revenue `∑ F − f` (the firm's cash `f` topped up to the total
     paid) gives each household exactly its final income.
(iii) `xsettle_delivers`: for any period equilibrium of stage 524 and any state, settling with shares in proportion to
      `xfinal` delivers `xfinal` to every household.
(iv) `xperiod_total`: the full period (deposit, release, spend, settle) then raises the account total by exactly
     `∑ xfinal − f`, where `f` is the firm's cash after spending.

Status: PROVED as accounting. The shares here are read off stage 524's outcome, not chosen ex ante; the
wind-down branch is not embedded, because stage 524 has no failing projects. Stage 552 (`FailureBranch`) adds failure states to
the accounts; an equilibrium that prices failure remains OPEN. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace CycleEmbed
open Lifecycle

variable {H : Type*} [Fintype H]

/-- Shares in proportion to final incomes. -/
def shares (F : H → ℝ) (i : H) : ℝ := F i / ∑ k, F k

/-- (i) The shares sum to one. -/
theorem shares_sum {F : H → ℝ} (hF : 0 < ∑ k, F k) : ∑ i, shares F i = 1 := by
  unfold shares
  rw [← Finset.sum_div, div_self hF.ne']

/-- (i) The shares are nonnegative. -/
theorem shares_nonneg {F : H → ℝ} (hF : ∀ i, 0 ≤ F i) (i : H) : 0 ≤ shares F i :=
  div_nonneg (hF i) (Finset.sum_nonneg fun k _ => hF k)

/-- (ii) Settlement delivers the final incomes. -/
theorem settle_delivers {F : H → ℝ} (hF : 0 < ∑ k, F k) (s : St H) (i : H) :
    (settle (shares F) ((∑ k, F k) - s.f) s).h i = s.h i + F i := by
  unfold settle shares
  simp only
  rw [add_sub_cancel]
  field_simp

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
open CombinedCycle FullCycle

/-- (iii) Stage 524's final incomes, delivered by a settlement. -/
theorem xsettle_delivers [Nonempty Hh] {P : Setup Sx J Hh} {δ S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : XEq P δ S q u) (s : Sx) (st : St Hh) (h : Hh) :
    (settle (shares fun k => xfinal P δ q u k s) ((∑ k, xfinal P δ q u k s) - st.f) st).h h
      = st.h h + xfinal P δ q u h s :=
  settle_delivers (Finset.sum_pos (fun k _ => xfinal_pos e k s) Finset.univ_nonempty) st h

/-- (iv) The whole period raises the account total by `∑ xfinal − f`. -/
theorem xperiod_total [Nonempty Hh] {P : Setup Sx J Hh} {δ S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : XEq P δ S q u) (s : Sx) (d : Hh → ℝ) (cost : ℝ) (st : St Hh) :
    let mid := spend cost (release true (deposit d st))
    total (settle (shares fun k => xfinal P δ q u k s) ((∑ k, xfinal P δ q u k s) - mid.f) mid)
      = total st + ((∑ k, xfinal P δ q u k s) - mid.f) := by
  intro mid
  exact cycle_total (shares_sum (Finset.sum_pos (fun k _ => xfinal_pos e k s) Finset.univ_nonempty))
    d true cost _ st

end CycleEmbed

end

#print axioms CycleEmbed.settle_delivers
#print axioms CycleEmbed.xsettle_delivers
#print axioms CycleEmbed.xperiod_total
