/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticProduction
import OwnerTransition

/-!
# Owners' saving under shocks with partial depreciation (Stage 1123)

Stage 1108 solved the stochastic production economy only with full depreciation (`δ = 1`),
where the planner has a closed form. With `δ < 1` it has none. This stage takes the owner and
worker economy instead: owners hold the capital and live on its returns, workers consume their
wages. That economy has an explicit equilibrium for every `δ ∈ (0, 1]` and every shock history.

Setting: shocks `Z (h t) > 0` along a history `h`, output `Y = Z k^α` with one unit of labour,
depreciation `δ`, owners' gross return `R = ((1 - δ) k + α Y) / k`, owners' wealth `R k`.

* `owner_path_eq_policy`: capital that follows the owners' rule `k_{t+1} = β W_t` makes owners'
  wealth equal Stage 1116's optimal wealth path at the realised returns.
* `owner_pathwise_optimal`: along every history, no plan that is feasible at that history's
  returns gains more than `β^n / (1 - β)` over the owners' rule by date `n` (Stage 1116's bound).
  The rule uses only the past, so it is optimal under any law of the shocks.
* `expected_gain`: for any probability weights on finitely many histories and any feasible plan
  on each, the weighted gain is at most `β^n / (1 - β)`.
* `owner_euler`: for any Markov kernel, the owners' Euler equation holds with equality,
  `β E[R' c / c'] = 1`, at every state.
* `saving_share`: investment is `α β Y - (1 - β)(1 - δ) k`, so the saving share is
  `α β - (1 - β)(1 - δ) k / Y` state by state. At `δ = 1` this is Stage 1108's `α β`.
* `resources`: owners' consumption plus wages plus next capital equals output plus
  undepreciated capital.
* `nonstochastic_kernel_euler_NEGATIVE` (NEGATIVE): with every other `owner_euler` hypothesis
  kept, weights that sum to two make the Euler expression equal two, not one. The kernel must
  be stochastic.

**Built on.** Stage 1116 (`Plan`, `polW`, `polC`, `D`, `policy_plan`, `gain_bound`),
Stage 1117 (the same saving formula without shocks), Stage 1108 (`StochasticProduction`,
`output`), Stage 1040 (`Stochastic`, `expect`).

**Status: PARTIAL.** Owners are price takers who live on returns; workers do not save. The
planner's problem with `δ < 1` under shocks is not solved, and whether this equilibrium is
efficient is not claimed. A stationary law for capital is not shown.

**Not claimed.** Any number from simulation or data.
-/

namespace StochasticOwnerSaving

open scoped BigOperators
open Finset Filter Topology FactorPrices

variable {S : Type*}

/-- Owners' wealth: undepreciated capital plus capital income. -/
noncomputable def wealth (δ α Z k : ℝ) : ℝ := (1 - δ) * k + α * output Z α k 1

/-- Owners' gross return. -/
noncomputable def ret (δ α Z k : ℝ) : ℝ := wealth δ α Z k / k

/-- Capital under the owners' rule along a history. -/
noncomputable def kpath (Z : S → ℝ) (δ α β : ℝ) (h : ℕ → S) (k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => β * wealth δ α (Z (h t)) (kpath Z δ α β h k0 t)

/-- Realised returns along a history. -/
noncomputable def R (Z : S → ℝ) (δ α β : ℝ) (h : ℕ → S) (k0 : ℝ) (t : ℕ) : ℝ :=
  ret δ α (Z (h t)) (kpath Z δ α β h k0 t)

theorem output_pos {Z α k : ℝ} (hZ : 0 < Z) (hk : 0 < k) : 0 < output Z α k 1 := by
  unfold output; rw [Real.one_rpow, mul_one]; exact mul_pos hZ (Real.rpow_pos_of_pos hk α)

theorem wealth_pos {δ α Z k : ℝ} (hδ1 : δ ≤ 1) (hα : 0 < α) (hZ : 0 < Z) (hk : 0 < k) :
    0 < wealth δ α Z k := by
  unfold wealth
  have := output_pos (α := α) hZ hk
  nlinarith [mul_nonneg (sub_nonneg.2 hδ1) hk.le]

variable {Z : S → ℝ} {δ α β k0 : ℝ} {h : ℕ → S}

theorem kpath_pos (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hk0 : 0 < k0) :
    ∀ t, 0 < kpath Z δ α β h k0 t
  | 0 => hk0
  | t + 1 => mul_pos hβ (wealth_pos hδ1 hα (hZ _) (kpath_pos hZ hδ1 hα hβ hk0 t))

theorem R_pos (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hk0 : 0 < k0)
    (t : ℕ) : 0 < R Z δ α β h k0 t := by
  have hk := kpath_pos (h := h) hZ hδ1 hα hβ hk0 t
  exact div_pos (wealth_pos hδ1 hα (hZ _) hk) hk

theorem wealth_eq (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hk0 : 0 < k0)
    (t : ℕ) :
    wealth δ α (Z (h t)) (kpath Z δ α β h k0 t) =
      R Z δ α β h k0 t * kpath Z δ α β h k0 t := by
  unfold R ret
  rw [div_mul_cancel₀ _ (kpath_pos hZ hδ1 hα hβ hk0 t).ne']

/-- **The owners' rule follows Stage 1116's optimal wealth path at the realised returns.** -/
theorem owner_path_eq_policy (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (hk0 : 0 < k0) (t : ℕ) :
    wealth δ α (Z (h t)) (kpath Z δ α β h k0 t) =
      OwnerTransition.polW β (wealth δ α (Z (h 0)) k0) (R Z δ α β h k0) t := by
  induction t with
  | zero => simp [OwnerTransition.polW, OwnerTransition.D, kpath]
  | succ t ih =>
    rw [wealth_eq hZ hδ1 hα hβ hk0, OwnerTransition.polW, OwnerTransition.D_succ, pow_succ]
    rw [OwnerTransition.polW] at ih
    show R Z δ α β h k0 (t + 1) * (β * wealth δ α (Z (h t)) (kpath Z δ α β h k0 t)) = _
    rw [ih]; ring

/-- **Along every history, no feasible plan beats the owners' rule by more than
`β^n / (1 - β)`.** -/
theorem owner_pathwise_optimal (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β < 1) (hk0 : 0 < k0) {W c : ℕ → ℝ}
    (P : OwnerTransition.Plan (R Z δ α β h k0) (wealth δ α (Z (h 0)) k0) W c) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) -
      Real.log ((1 - β) * wealth δ α (Z (h t)) (kpath Z δ α β h k0 t))) ≤ β ^ n / (1 - β) := by
  have hb := OwnerTransition.gain_bound (R_pos hZ hδ1 hα hβ hk0) hβ hβ1
    (wealth_pos hδ1 hα (hZ _) hk0) P n
  refine le_of_eq_of_le (sum_congr rfl fun t _ => ?_) hb
  rw [OwnerTransition.polC, ← owner_path_eq_policy hZ hδ1 hα hβ hk0 t]

/-- **Any weighting of histories: the weighted gain is at most `β^n / (1 - β)`.** -/
theorem expected_gain {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (H : J → ℕ → S) (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hβ : 0 < β) (hβ1 : β < 1) (hk0 : 0 < k0) (W c : J → ℕ → ℝ)
    (P : ∀ j, OwnerTransition.Plan (R Z δ α β (H j) k0) (wealth δ α (Z (H j 0)) k0) (W j) (c j))
    (n : ℕ) :
    ∑ j, p j * ∑ t ∈ range n, β ^ t * (Real.log (c j t) -
      Real.log ((1 - β) * wealth δ α (Z (H j t)) (kpath Z δ α β (H j) k0 t))) ≤
      β ^ n / (1 - β) := by
  calc _ ≤ ∑ j, p j * (β ^ n / (1 - β)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (owner_pathwise_optimal hZ hδ1 hα hβ hβ1 hk0 (P j) n) (hp j)
    _ = β ^ n / (1 - β) := by rw [← sum_mul, hp1, one_mul]

/-- **The owners' Euler equation holds with equality under any kernel.** -/
theorem owner_euler [Fintype S] {Pk : S → S → ℝ} (hP : StochasticEconomy.Stochastic Pk)
    (hZ : ∀ s, 0 < Z s) (hδ1 : δ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1) {k : ℝ}
    (hk : 0 < k) (s : S) :
    let k' := β * wealth δ α (Z s) k
    β * StochasticEconomy.expect Pk (fun s' => ret δ α (Z s') k' *
      ((1 - β) * wealth δ α (Z s) k) / ((1 - β) * wealth δ α (Z s') k')) s = 1 := by
  intro k'
  have hk' : 0 < k' := mul_pos hβ (wealth_pos hδ1 hα (hZ s) hk)
  have hW := wealth_pos hδ1 hα (hZ s) hk
  have h1 : 0 < 1 - β := by linarith
  have hterm : ∀ s', ret δ α (Z s') k' * ((1 - β) * wealth δ α (Z s) k) /
      ((1 - β) * wealth δ α (Z s') k') = 1 / β := by
    intro s'
    have hW' := wealth_pos hδ1 hα (hZ s') hk'
    unfold ret
    have : k' = β * wealth δ α (Z s) k := rfl
    field_simp
    rw [this]
  simp only [hterm]
  rw [StochasticEconomy.expect_const hP]
  field_simp

/-- **Saving share state by state.** -/
theorem saving_share {δ α β Z k : ℝ} (hZ : 0 < Z) (hk : 0 < k) :
    let Y := output Z α k 1
    β * wealth δ α Z k - (1 - δ) * k = α * β * Y - (1 - β) * (1 - δ) * k ∧
      (β * wealth δ α Z k - (1 - δ) * k) / Y = α * β - (1 - β) * (1 - δ) * k / Y ∧
      (δ = 1 → (β * wealth δ α Z k - (1 - δ) * k) / Y = α * β) := by
  intro Y
  have hY : 0 < Y := output_pos hZ hk
  refine ⟨by unfold wealth; ring, ?_, fun h1 => ?_⟩
  · unfold wealth; field_simp; ring
  · subst h1; unfold wealth; field_simp; ring

/-- **Goods clear.** -/
theorem resources (δ α β Z k : ℝ) :
    (1 - β) * wealth δ α Z k + (1 - α) * output Z α k 1 + β * wealth δ α Z k =
      output Z α k 1 + (1 - δ) * k := by
  unfold wealth; ring

/-- **NEGATIVE: the Euler equation needs a stochastic kernel.**
One state. Productivity is `1`. Depreciation, the capital share and discounting are `1 / 2`.
Capital is `1`. Every `owner_euler` hypothesis holds except that the kernel is stochastic.
The weights are constantly `2`, so they sum to `2`.
The Euler expression is then `2`, not `1`. -/
theorem nonstochastic_kernel_euler_NEGATIVE :
    ¬ StochasticEconomy.Stochastic (fun _ _ : Unit => (2 : ℝ)) ∧
      (∀ s : Unit, 0 < (fun _ : Unit => (1 : ℝ)) s) ∧
      (1 / 2 : ℝ) ≤ 1 ∧ 0 < (1 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      0 < (1 : ℝ) ∧
      (1 / 2 : ℝ) * StochasticEconomy.expect (fun _ _ : Unit => (2 : ℝ))
          (fun s' => ret (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
              ((1 / 2 : ℝ) * wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) *
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) /
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
                ((1 / 2 : ℝ) *
                  wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1))) () = 2 ∧
      ¬ (1 / 2 : ℝ) * StochasticEconomy.expect (fun _ _ : Unit => (2 : ℝ))
          (fun s' => ret (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
              ((1 / 2 : ℝ) * wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) *
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) /
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
                ((1 / 2 : ℝ) *
                  wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1))) () = 1 := by
  have hstoch : StochasticEconomy.Stochastic (fun _ _ : Unit => (1 : ℝ)) :=
    ⟨fun _ _ => by norm_num, fun _ => by simp⟩
  have hone := owner_euler (S := Unit) (Pk := fun _ _ : Unit => (1 : ℝ))
    (Z := fun _ : Unit => (1 : ℝ)) (δ := (1 / 2 : ℝ)) (α := (1 / 2 : ℝ))
    (β := (1 / 2 : ℝ)) hstoch (fun _ => by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (k := (1 : ℝ)) (by norm_num) ()
  dsimp only at hone
  have htwo :
      (1 / 2 : ℝ) * StochasticEconomy.expect (fun _ _ : Unit => (2 : ℝ))
          (fun s' => ret (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
              ((1 / 2 : ℝ) * wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) *
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1) /
            ((1 - (1 / 2 : ℝ)) *
              wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) s')
                ((1 / 2 : ℝ) *
                  wealth (1 / 2) (1 / 2) ((fun _ : Unit => (1 : ℝ)) ()) 1))) () = 2 := by
    have hexp : ∀ (c : ℝ) (f : Unit → ℝ),
        StochasticEconomy.expect (fun _ _ : Unit => c) f () = c * f () := by
      intro c f
      simp [StochasticEconomy.expect]
    rw [hexp] at hone ⊢
    dsimp only at hone ⊢
    linarith
  refine ⟨?_, fun _ => by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, htwo, by rw [htwo]; norm_num⟩
  intro hbad
  have hsum := hbad.2 ()
  simp at hsum

end StochasticOwnerSaving

#print axioms StochasticOwnerSaving.owner_path_eq_policy
#print axioms StochasticOwnerSaving.owner_pathwise_optimal
#print axioms StochasticOwnerSaving.expected_gain
#print axioms StochasticOwnerSaving.owner_euler
#print axioms StochasticOwnerSaving.saving_share
#print axioms StochasticOwnerSaving.resources
#print axioms StochasticOwnerSaving.nonstochastic_kernel_euler_NEGATIVE
