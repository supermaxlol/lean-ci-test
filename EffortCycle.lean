import VotedCycle
import EffortContract

/-! Stage 499 (draft): effort, private losses, the voted pool and chosen saving in one cycle.

Stage 497 runs on a fixed payoff matrix; stage 495 determines that matrix from managers' effort and
the pay contract. Here the recurring economy of stage 497 runs on the owners' payoffs of stage 495.

(i) `withEffort`: the economy whose unit payoffs to owners are those under the contract owners
    unanimously prefer, with each manager choosing effort optimally.
(ii) `output_split`: output under chosen effort is owners' payoff plus managers' pay, in every state.
(iii) `effort_cycle`: from any positive savings, each sequence of states gives exactly one path.
(iv) `full_accounts`: household incomes, private losses, managers' pay and real costs add up to
     output under chosen effort plus savings spent, in every period of the cycle.
(v) `effort_bound`: the bound on total savings with managers' effort.

Limits: managers consume their pay outside the household sector; otherwise as in stages 495 and 497. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace EffortCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortContract VotedCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) The economy on owners' payoffs when managers choose effort under the preferred contract.
`E.R` holds the payoffs per unit at unit effort. -/
def withEffort (E : Economy Sx J Hh) (κ m : J → ℝ) (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j) :
    Economy Sx J Hh :=
  { E with
    R := pay κ m E.R fun _ => 1 / 2
    hR := fun s j => by
      rw [pay_half hκ]
      exact mul_nonneg (div_pos (hm j) (by have := hκ j; linarith)).le (E.hR s j)
    hcov := fun s => by
      obtain ⟨j, hj⟩ := E.hcov s
      exact ⟨j, by
        rw [pay_half hκ]
        exact mul_pos (div_pos (hm j) (by have := hκ j; linarith)) hj⟩
    hpay := fun j => by
      obtain ⟨s, hs⟩ := E.hpay j
      exact ⟨s, by
        rw [pay_half hκ]
        exact mul_pos (div_pos (hm j) (by have := hκ j; linarith)) hs⟩ }

/-- Output per unit under chosen effort. -/
def output (E : Economy Sx J Hh) (κ m : J → ℝ) (s : Sx) (j : J) : ℝ :=
  effort (κ j) (m j) (1 / 2) * E.R s j

/-- Managers' pay per unit. -/
def managerPay (E : Economy Sx J Hh) (κ m : J → ℝ) (s : Sx) (j : J) : ℝ :=
  1 / 2 * output E κ m s j

/-- (ii) Output is split between owners and managers. -/
theorem output_split (E : Economy Sx J Hh) (κ m : J → ℝ) (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    (s : Sx) (j : J) :
    output E κ m s j = (withEffort E κ m hκ hm).R s j + managerPay E κ m s j := by
  change _ = pay κ m E.R (fun _ => 1 / 2) s j + _
  unfold managerPay output pay ownerPay
  ring

/-- (iii) Exactly one path for each sequence of states. -/
theorem effort_cycle [Nonempty Hh] (E : Economy Sx J Hh) (κ m : J → ℝ) (hκ : ∀ j, 0 < κ j)
    (hm : ∀ j, 0 < m j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ}
    (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ,
      (S 0 = S0 ∧ ∀ t, VStep (withEffort E κ m hκ hm) z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ,
        (T 0 = S0 ∧ ∀ t, VStep (withEffort E κ m hκ hm) z γ (T t) (ω t) (T (t + 1))) → T = S :=
  vpath_exists_unique _ hz hγ hS0 ω

/-- (iv) Accounts with effort, private losses and managers' pay. -/
theorem full_accounts (E : Economy Sx J Hh) (κ m : J → ℝ) (hκ : ∀ j, 0 < κ j)
    (hm : ∀ j, 0 < m j) (z : Hh → Sx → ℝ) {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm (withEffort E κ m hκ hm) S q u) (s : Sx) :
    ∑ h, inc (withEffort E κ m hκ hm) z q u h s
        + ∑ h, (1 - z h s) * W (withEffort E κ m hκ hm).R (u h) s
        + ∑ j, managerPay E κ m s j * (∑ h, u h j)
        + ∑ j, realCost (withEffort E κ m hκ hm) u j
      = ∑ j, output E κ m s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 := vaccounts (withEffort E κ m hκ hm) z e s
  have h2 : ∑ j, output E κ m s j * (∑ h, u h j)
      = ∑ j, (withEffort E κ m hκ hm).R s j * (∑ h, u h j)
        + ∑ j, managerPay E κ m s j * (∑ h, u h j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [output_split E κ m hκ hm s j, add_mul]
  linarith

/-- (v) Bound on total savings. -/
theorem effort_bound [Nonempty Hh] (E : Economy Sx J Hh) (κ m : J → ℝ) (hκ : ∀ j, 0 < κ j)
    (hm : ∀ j, 0 < m j) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) (hz1 : ∀ h s, z h s ≤ 1)
    {γ : Hh → ℝ} {b M : ℝ} (hb0 : 0 ≤ b) (hb : ∀ h, γ h / (1 + γ h) ≤ b)
    (hM : ∀ s, ∑ j, m j / (4 * κ j) * E.R s j * E.K j ≤ M) {S S' : Hh → ℝ} {s : Sx}
    (h : VStep (withEffort E κ m hκ hm) z γ S s S') :
    ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  refine vtotal_step (withEffort E κ m hκ hm) hz hz1 hb0 hb (fun t => ?_) h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hM t)
  change pay κ m E.R (fun _ => 1 / 2) t j * E.K j = _
  rw [pay_half hκ]

end EffortCycle

end

#print axioms EffortCycle.output_split
#print axioms EffortCycle.effort_cycle
#print axioms EffortCycle.full_accounts
#print axioms EffortCycle.effort_bound
