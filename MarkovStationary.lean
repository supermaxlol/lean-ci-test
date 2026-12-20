/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FixedPointTheorems.brouwer
import InvariantLaws

/-!
# Stationary laws for every finite Markov kernel (Stage 1110)

Closes the gap named in Stage 1047.

**Results.**
* `step`, `step_law`: one step of a law under a kernel, and that it keeps a probability law.
* `exists_stationary`: every Markov kernel on a finite non-empty state space has a stationary
  probability law, in the sense of Stage 1047's `Stationary`.
* `no_stationary_without_rows_NEGATIVE` (NEGATIVE): without row sums equal to one, a
  non-negative kernel can have no stationary law.

The proof is Brouwer's theorem on the probability simplex, as in Stage 885's share law
(`GrantSaving.stationary_exists`), with the same simplex argument.

**Built on.** Stage 1047 (`InvariantLaws.Stationary`, `stationary_convex`), the fixed-point
library already used by `GrantSaving`.

**Not claimed here.** Uniqueness, or convergence to the law. Both fail for some kernels (the
alternating chain of Stage 1041, `no_convergence_flip`). Rates of convergence.
-/

namespace MarkovStationary

open Finset BigOperators InvariantLaws

variable {S : Type*} [Fintype S]

/-- A probability law on `S`. -/
def Law (μ : S → ℝ) : Prop := (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1

/-- One step of the law `μ` under the kernel `P`. -/
def step (P : S → S → ℝ) (μ : S → ℝ) : S → ℝ := fun s' => ∑ s, μ s * P s s'

theorem step_law {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    {μ : S → ℝ} (hμ : Law μ) : Law (step P μ) := by
  refine ⟨fun s' => sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (hP0 s s'), ?_⟩
  simp only [step]
  rw [sum_comm]
  simp only [← mul_sum, hP1, mul_one]
  exact hμ.2

theorem exists_stationary [Nonempty S] {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) : ∃ μ : S → ℝ, Law μ ∧ Stationary P μ := by
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  let L : Set (S → ℝ) := {μ | Law μ}
  have hclosed : IsClosed L := by
    have e : L = (⋂ s, {μ : S → ℝ | 0 ≤ μ s}) ∩ {μ | ∑ s, μ s = 1} := by
      ext μ
      simp [L, Law]
    rw [e]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)
  have hsub : L ⊆ Set.Icc (0 : S → ℝ) 1 := by
    intro μ hμ
    refine ⟨fun s => hμ.1 s, fun s => ?_⟩
    have := single_le_sum (fun j _ => hμ.1 j) (mem_univ s)
    rw [hμ.2] at this
    exact this
  have hcomp : IsCompact L := IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub
  have hconv : Convex ℝ L := by
    intro x hx y hy a b ha hb hab
    show Law (a • x + b • y)
    refine ⟨fun s => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 s)) (mul_nonneg hb (hy.1 s))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2]
      linarith
  have hu : Law (fun _ : S => 1 / (Fintype.card S : ℝ)) := by
    refine ⟨fun _ => div_nonneg zero_le_one hn.le, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hc : Continuous (step P) :=
    continuous_pi fun s' => continuous_finsetSum _ fun s _ => (continuous_apply s).mul
      continuous_const
  let f : C(L, L) := ⟨fun p => ⟨step P p.1, step_law hP0 hP1 p.2⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨p, hp⟩ := brouwer_fixed_point L hconv hcomp ⟨_, hu⟩ f
  have hfix : step P p.1 = p.1 := congrArg Subtype.val hp
  exact ⟨p.1, p.2, fun s' => congrFun hfix s'⟩

/-- NEGATIVE. Drop the row-sum condition in `exists_stationary`.
There is one state. The kernel is zero. It is non-negative.
A law puts mass one on the state. Stationarity would force that mass to be zero. -/
theorem no_stationary_without_rows_NEGATIVE :
    (∀ s s' : Unit, 0 ≤ (fun _ _ : Unit => (0 : ℝ)) s s') ∧
      ¬ (∀ s : Unit, ∑ s', (fun _ _ : Unit => (0 : ℝ)) s s' = 1) ∧
      ¬ ∃ μ : Unit → ℝ, Law μ ∧ Stationary (fun _ _ : Unit => (0 : ℝ)) μ := by
  refine ⟨fun s s' => le_rfl, by simp, ?_⟩
  rintro ⟨μ, hμ, hstat⟩
  have hsum := hμ.2
  have hone := hstat ()
  simp at hsum hone
  linarith

end MarkovStationary

#print axioms MarkovStationary.no_stationary_without_rows_NEGATIVE
#print axioms MarkovStationary.step_law
#print axioms MarkovStationary.exists_stationary
