/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StochasticHistory
import StochasticInfinite
import StochasticOwnership

/-!
# The canonical stochastic ownership economy (Stage 1040)

A finite set of states `S` and a Markov kernel `P` on it. Histories are sequences of states.
A policy is admissible when its choice at date `t` depends only on the states up to `t`.

* `kernel_comp`: the composition of two Markov kernels is a Markov kernel, so every `n`-step
  kernel `kpow P n` is one (`kpow_stochastic`).
* `expect_const`, `expect_mono`, `expect_le_max`, `expect_add`, `expect_smul`: the one-step
  expectation is linear, monotone, keeps constants and never exceeds the largest value.
* `const_admissible`, `markov_admissible`, `admissible_comp`: constant policies and policies of
  the current state are admissible, and an admissible rule applied to admissible policies stays
  admissible.

Built on earlier stages: Stage 744's `markov_eq` (`markov_history_744`): for a Markov chain, the
history problem reduces to the state problem. Stage 739's `T_contr` (`bellman_contraction_739`):
the stochastic Bellman operator is a contraction. Stage 436's `pro_rata_rule`
(`pro_rata_rule_436`): ownership splits under random contributions.

**Not claimed here.** General probability spaces. Only finite states and kernels are built.
Measurable selection of policies on uncountable state spaces.
-/

namespace StochasticEconomy

open Finset BigOperators

variable {S : Type*} [Fintype S]

/-- A Markov kernel: nonnegative rows that sum to one. -/
def Stochastic (P : S → S → ℝ) : Prop := (∀ s s', 0 ≤ P s s') ∧ ∀ s, ∑ s', P s s' = 1

/-- Composition of kernels: first `P`, then `Q`. -/
def comp (P Q : S → S → ℝ) : S → S → ℝ := fun s s'' => ∑ s', P s s' * Q s' s''

/-- The `n`-step kernel. -/
def kpow [DecidableEq S] (P : S → S → ℝ) : ℕ → S → S → ℝ
  | 0 => fun s s' => if s = s' then 1 else 0
  | n + 1 => comp (kpow P n) P

theorem kernel_comp {P Q : S → S → ℝ} (hP : Stochastic P) (hQ : Stochastic Q) :
    Stochastic (comp P Q) := by
  refine ⟨fun s s'' => Finset.sum_nonneg fun s' _ => mul_nonneg (hP.1 _ _) (hQ.1 _ _), fun s => ?_⟩
  unfold comp
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.2, mul_one, hP.2]

theorem kpow_stochastic [DecidableEq S] {P : S → S → ℝ} (hP : Stochastic P) (n : ℕ) :
    Stochastic (kpow P n) := by
  induction n with
  | zero =>
    refine ⟨fun s s' => by simp only [kpow]; split_ifs <;> norm_num, fun s => ?_⟩
    simp [kpow]
  | succ n ih => exact kernel_comp ih hP

/-- The one-step expectation of a function of next period's state. -/
def expect (P : S → S → ℝ) (f : S → ℝ) (s : S) : ℝ := ∑ s', P s s' * f s'

theorem expect_const {P : S → S → ℝ} (hP : Stochastic P) (c : ℝ) (s : S) :
    expect P (fun _ => c) s = c := by
  simp [expect, ← Finset.sum_mul, hP.2 s]

theorem expect_mono {P : S → S → ℝ} (hP : Stochastic P) {f g : S → ℝ} (h : ∀ s, f s ≤ g s)
    (s : S) : expect P f s ≤ expect P g s :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hP.1 s s')

theorem expect_le_max {P : S → S → ℝ} (hP : Stochastic P) {f : S → ℝ} {M : ℝ}
    (hM : ∀ s, f s ≤ M) (s : S) : expect P f s ≤ M := by
  have := expect_mono hP (g := fun _ => M) hM s
  rwa [expect_const hP] at this

theorem expect_add (P : S → S → ℝ) (f g : S → ℝ) (s : S) :
    expect P (fun x => f x + g x) s = expect P f s + expect P g s := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_smul (P : S → S → ℝ) (c : ℝ) (f : S → ℝ) (s : S) :
    expect P (fun x => c * f x) s = c * expect P f s := by
  simp [expect, Finset.mul_sum, mul_left_comm]

/-- A policy is admissible when its date-`t` choice depends only on states up to `t`. -/
def Admissible {A : Type*} (π : ℕ → (ℕ → S) → A) : Prop :=
  ∀ t (h h' : ℕ → S), (∀ u ≤ t, h u = h' u) → π t h = π t h'

omit [Fintype S] in
theorem const_admissible {A : Type*} (a : ℕ → A) : Admissible (S := S) fun t _ => a t :=
  fun _ _ _ _ => rfl

omit [Fintype S] in
theorem markov_admissible {A : Type*} (g : ℕ → S → A) : Admissible fun t (h : ℕ → S) => g t (h t) :=
  fun t _ _ hh => by simp only [hh t le_rfl]

omit [Fintype S] in
theorem admissible_comp {A B C : Type*} {π : ℕ → (ℕ → S) → A} {σ : ℕ → (ℕ → S) → B}
    (hπ : Admissible π) (hσ : Admissible σ) (F : ℕ → A → B → C) :
    Admissible fun t h => F t (π t h) (σ t h) :=
  fun t h h' hh => by simp only [hπ t h h' hh, hσ t h h' hh]

/-- Stage 744: with Markov shocks the history problem reduces to the state problem. -/
alias markov_history_744 := StochasticHistory.markov_eq
/-- Stage 739: the stochastic Bellman operator is a contraction. -/
alias bellman_contraction_739 := StochasticInfinite.T_contr
/-- Stage 436: ownership splits under random contributions. -/
alias pro_rata_rule_436 := StochasticOwnership.pro_rata_rule

/-- Concrete witness. The two-state kernel with every entry one half is a
Markov kernel, its composition with itself is a Markov kernel, and its
expectation of the constant three is three. -/
theorem stochastic_kernel_witness :
    Stochastic (fun _ _ : Fin 2 => (1 : ℝ) / 2) ∧
    Stochastic (comp (fun _ _ : Fin 2 => (1 : ℝ) / 2)
      (fun _ _ : Fin 2 => (1 : ℝ) / 2)) ∧
    expect (fun _ _ : Fin 2 => (1 : ℝ) / 2) (fun _ => 3) 0 = 3 := by
  have hP : Stochastic (fun _ _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ _ => by norm_num, fun _ => by simp [Fin.sum_univ_two]; norm_num⟩
  exact ⟨hP, kernel_comp hP hP, expect_const hP 3 0⟩

/-- NEGATIVE. Drop the row-sum part of the kernel hypothesis. The two-state
kernel with every entry one is not a Markov kernel, and its expectation of
the constant one is two, not one. -/
theorem expect_const_NEGATIVE :
    ¬ Stochastic (fun _ _ : Fin 2 => (1 : ℝ)) ∧
    expect (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 0 ≠ 1 := by
  constructor
  · intro h
    have hrow := h.2 0
    simp [Fin.sum_univ_two] at hrow
  · simp [expect, Fin.sum_univ_two]

/-- Composition inside the stage. The two-step kernel is a Markov kernel
and keeps constants, by `kpow_stochastic`, `kernel_comp` and
`expect_const` at the same kernel. -/
theorem two_step_expect_composition {P : S → S → ℝ} (hP : Stochastic P)
    (c : ℝ) (s : S) :
    Stochastic (kpow P 2) ∧ expect (comp P P) (fun _ => c) s = c :=
  ⟨kpow_stochastic hP 2, expect_const (kernel_comp hP hP) c s⟩


end StochasticEconomy

#print axioms StochasticEconomy.kernel_comp
#print axioms StochasticEconomy.kpow_stochastic
#print axioms StochasticEconomy.expect_const
#print axioms StochasticEconomy.expect_mono
#print axioms StochasticEconomy.expect_le_max
#print axioms StochasticEconomy.expect_add
#print axioms StochasticEconomy.expect_smul
#print axioms StochasticEconomy.const_admissible
#print axioms StochasticEconomy.markov_admissible
#print axioms StochasticEconomy.admissible_comp
#print axioms StochasticEconomy.markov_history_744
#print axioms StochasticEconomy.bellman_contraction_739
#print axioms StochasticEconomy.pro_rata_rule_436
#print axioms StochasticEconomy.stochastic_kernel_witness
#print axioms StochasticEconomy.expect_const_NEGATIVE
#print axioms StochasticEconomy.two_step_expect_composition
