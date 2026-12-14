import CycleEmbed

/-! Stage 552 (draft): success and failure in one period's accounts.

Stage 543 embeds the settle step into stage 524; stage 538 has the wind-down. Here each state `s` is marked as success
or failure, and the period ends with settlement in successful states and wind-down in failed ones, using the same
ownership shares.

(i) `period_total`: in every state the account total rises by the revenue if the project succeeds and is unchanged if
    it fails: nothing is created or lost in failure.
(ii) `period_ok`: on failure, every balance stays nonnegative: owners never owe more than they put in.
(iii) `owners_absorb`: on failure with assets short of outside claims, owners receive nothing back; the loss falls on
      owners first, and no household holds a claim fixed regardless of the outcome.
(iv) `xperiod_branch`: with stage 524's ownership shares (in proportion to final incomes), (i) holds state by state.

Status: PROVED as accounting. Stage 556 (`FailurePricing`) gives a one-project equilibrium that prices failure;
embedding failure pricing into stage 524 remains OPEN. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace FailureBranch
open Lifecycle Restructuring CycleLifecycle

variable {H I : Type*} [Fintype H] [Fintype I]

/-- One period ending in settlement (success) or wind-down (failure). -/
def period (good : Bool) (c : I → ℝ) (σ : H → ℝ) (d : H → ℝ) (q r : ℝ) (s : St H) : St H :=
  if good then settle σ r (spend q (release true (deposit d s)))
  else wind c σ (spend q (release true (deposit d s)))

/-- (i) The period total. -/
theorem period_total (good : Bool) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1)
    (d : H → ℝ) (q r : ℝ) (s : St H) (hf : 0 ≤ (spend q (release true (deposit d s))).f) :
    total (period good c σ d q r s) = total s + (if good then r else 0) := by
  cases good
  · simp only [period, Bool.false_eq_true, ite_false, add_zero]
    exact fail_total hc hσ d hf
  · simp only [period, ite_true]
    exact success_total hσ d q r s

/-- (ii) Failure keeps balances nonnegative. -/
theorem period_ok {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {d : H → ℝ} {q r : ℝ} {s : St H} (hs : Ok (spend q (release true (deposit d s)))) :
    Ok (period false c σ d q r s) := by
  simp only [period, Bool.false_eq_true, ite_false]
  exact wind_ok hc hσ hs

/-- (iii) Owners absorb a shortfall first. -/
theorem owners_absorb {c : I → ℝ} {σ : H → ℝ} {d : H → ℝ} {q r : ℝ} {s : St H}
    (h : (spend q (release true (deposit d s))).f < C c) (i : H) :
    (period false c σ d q r s).h i = (spend q (release true (deposit d s))).h i := by
  simp only [period, Bool.false_eq_true, ite_false]
  exact owners_last h i

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
open CombinedCycle FullCycle CycleEmbed

/-- (iv) Stage 524's shares, success or failure state by state. -/
theorem xperiod_branch [Nonempty Hh] {P : Setup Sx J Hh} {δ S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : XEq P δ S q u) (good : Sx → Bool) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (s : Sx) (d : Hh → ℝ) (cost r : ℝ) (st : St Hh)
    (hf : 0 ≤ (spend cost (release true (deposit d st))).f) :
    total (period (good s) c (shares fun k => xfinal P δ q u k s) d cost r st)
      = total st + (if good s then r else 0) :=
  period_total (good s) hc
    (shares_sum (Finset.sum_pos (fun k _ => xfinal_pos e k s) Finset.univ_nonempty)) d cost r st hf

end FailureBranch

end

#print axioms FailureBranch.period_total
#print axioms FailureBranch.period_ok
#print axioms FailureBranch.owners_absorb
#print axioms FailureBranch.xperiod_branch
