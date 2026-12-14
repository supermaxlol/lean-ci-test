/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IssuanceSettlement
import OwnerTransition

/-!
# Owners' choice pins the saving weights (Stage 1122)

The Stage 1024 economy carries saving weights `κ_i` as primitives: household `i`'s share of
saving is `κ_i x_i / Σ_j κ_j x_j` (Stage 909's `saveStep`). Stage 1106 left them unpinned.
This stage pins them for owners who live on returns.

Setting: owners `i` with discount factors `β_i`, holding shares `x_i` of wealth `W > 0`, so
owner `i` has wealth `x_i W`. Each follows Stage 1116's optimal rule: carry `β_i` of wealth into
the next date.

* `owner_carry`: under Stage 1116's rule an owner who starts with `x_i W` carries `β_i x_i W`,
  and next-date wealth is the gross return times that.
* `owner_saving_shares`: the owners' shares of what is carried are `saveStep β x`.
* `saveStep_smul`: scaling all weights by `c ≠ 0` changes nothing.
* `kappa_pinned`: if weights `κ` give the owners' shares at one point where every owner holds
  something, then `κ = c β` for some `c > 0`. So the only weights consistent with owners' choice
  are their discount factors, up to a scale that does not matter.
* `owner_economy`: in an equilibrium of a Stage 1024 economy whose weights are the owners'
  discount factors, next period's shares are issuance applied to the owners' chosen saving shares.
* `interior_stationary_iff`: with every unit sold (`λ = 1`), shares where every owner holds
  something are stationary exactly when all owners are equally patient.
* `patient_grows` (NEGATIVE for an interior rest point): with `λ = 1`, an owner more patient than
  the share-weighted average patience gains share next date. Stage 908 says who then holds the
  capital.

**Built on.** Stage 1116 (`polW`, `polC`, `D`), Stage 909 (`saveStep`, `stepK`), Stage 882
(`issue`), Stage 1024 (`Equilibrium`), Stage 908 (who holds capital at a stationary point).

**Status: PARTIAL.** The weights are pinned for owners who live on returns. Saving out of wages,
and saving when grants are income (Stage 885 shows the no-debt limit then binds), are not covered.

**Not claimed.** Any number from simulation or data.
-/

namespace OwnerWeights

open scoped BigOperators
open Finset VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

/-- **Stage 1116's rule carries `β` of wealth into the next date.** -/
theorem owner_carry (β W0 : ℝ) (R : ℕ → ℝ) :
    OwnerTransition.polW β W0 R 0 = W0 ∧
      OwnerTransition.polW β W0 R 1 = R 1 * (β * W0) ∧
      OwnerTransition.polW β W0 R 0 - OwnerTransition.polC β W0 R 0 = β * W0 := by
  refine ⟨by simp [OwnerTransition.polW, OwnerTransition.D], ?_, ?_⟩
  · simp [OwnerTransition.polW, OwnerTransition.D]; ring
  · simp [OwnerTransition.polC, OwnerTransition.polW, OwnerTransition.D]; ring

/-- **Owners' shares of what is carried are `saveStep β x`.** -/
theorem owner_saving_shares (β x : I → ℝ) {W : ℝ} (hW : W ≠ 0) (i : I) :
    β i * (x i * W) / ∑ j, β j * (x j * W) = saveStep β x i := by
  unfold saveStep
  have : ∑ j, β j * (x j * W) = (∑ j, β j * x j) * W := by
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [this]
  by_cases h : ∑ j, β j * x j = 0
  · simp [h]
  · field_simp

/-- **Scaling all weights changes nothing.** -/
theorem saveStep_smul (β x : I → ℝ) {c : ℝ} (hc : c ≠ 0) :
    saveStep (fun i => c * β i) x = saveStep β x := by
  funext i
  unfold saveStep
  have : ∑ j, c * β j * x j = c * ∑ j, β j * x j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this]
  by_cases h : ∑ j, β j * x j = 0
  · simp [h]
  · field_simp

/-- **Owners' choice pins the weights up to scale.** -/
theorem kappa_pinned {κ β x : I → ℝ} (hκ : ∀ i, 0 < κ i) (hβ : ∀ i, 0 < β i)
    (hx : ∀ i, 0 < x i) [Nonempty I] (h : ∀ i, saveStep κ x i = saveStep β x i) :
    ∃ c, 0 < c ∧ ∀ i, κ i = c * β i := by
  have hK : 0 < ∑ j, κ j * x j :=
    sum_pos (fun j _ => mul_pos (hκ j) (hx j)) univ_nonempty
  have hB : 0 < ∑ j, β j * x j :=
    sum_pos (fun j _ => mul_pos (hβ j) (hx j)) univ_nonempty
  refine ⟨(∑ j, κ j * x j) / ∑ j, β j * x j, div_pos hK hB, fun i => ?_⟩
  have hi := h i
  unfold saveStep at hi
  rw [div_eq_div_iff hK.ne' hB.ne'] at hi
  have hxi := (hx i).ne'
  field_simp
  apply mul_right_cancel₀ hxi
  linarith

/-- **With the owners' weights, the 1024 share step is issuance of the owners' saving shares.** -/
theorem owner_economy {e : ProductiveOwnershipEconomy I} {β : I → ℝ} (hκ : e.κ = β)
    {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) {W : ℝ}
    (hW : W ≠ 0) :
    ∀ i, x (t + 1) i =
      issue (γ t) e.lam (fun j => β j * (x t j * W) / ∑ k, β k * (x t k * W)) i := by
  intro i
  rw [E.shares t, stepK, hκ]
  congr 1
  funext j
  exact (owner_saving_shares β (x t) hW j).symm

theorem issue_one (γ : ℝ) (hγ : 1 + γ ≠ 0) (s : I → ℝ) : issue γ 1 s = s := by
  funext i; unfold issue; field_simp; ring

/-- **With every unit sold, interior shares are stationary exactly when patience is equal.** -/
theorem interior_stationary_iff [Nonempty I] {β x : I → ℝ} (hβ : ∀ i, 0 < β i)
    (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    stepK γ 1 β x = x ↔ ∀ i j, β i = β j := by
  have hB : 0 < ∑ j, β j * x j :=
    sum_pos (fun j _ => mul_pos (hβ j) (hx j)) univ_nonempty
  rw [stepK, issue_one γ (by linarith)]
  constructor
  · intro h
    have key : ∀ i, β i = ∑ j, β j * x j := by
      intro i
      have hi := congrFun h i
      unfold saveStep at hi
      rw [div_eq_iff hB.ne'] at hi
      exact mul_right_cancel₀ (hx i).ne' (by linarith)
    intro i j; rw [key i, key j]
  · intro h
    obtain ⟨i0⟩ := ‹Nonempty I›
    have hc : ∑ j, β j * x j = β i0 := by
      rw [show ∑ j, β j * x j = ∑ j, β i0 * x j from sum_congr rfl fun j _ => by rw [h j i0],
        ← mul_sum, hsum, mul_one]
    funext i
    unfold saveStep
    rw [hc, h i i0]
    field_simp [(hβ i0).ne']

/-- **NEGATIVE for an interior rest point.** With every unit sold, an owner more patient than
the share-weighted average gains share. -/
theorem patient_grows [Nonempty I] {β x : I → ℝ} (hβ : ∀ i, 0 < β i) (hx : ∀ i, 0 < x i)
    {γ : ℝ} (hγ : 0 ≤ γ) (i : I) (hi : ∑ j, β j * x j < β i) :
    x i < stepK γ 1 β x i := by
  have hB : 0 < ∑ j, β j * x j :=
    sum_pos (fun j _ => mul_pos (hβ j) (hx j)) univ_nonempty
  rw [stepK, issue_one γ (by linarith)]
  unfold saveStep
  rw [lt_div_iff₀ hB]
  exact mul_lt_mul_of_pos_left hi (hx i) |>.trans_eq (by ring)

end OwnerWeights

#print axioms OwnerWeights.owner_carry
#print axioms OwnerWeights.owner_saving_shares
#print axioms OwnerWeights.saveStep_smul
#print axioms OwnerWeights.kappa_pinned
#print axioms OwnerWeights.owner_economy
#print axioms OwnerWeights.issue_one
#print axioms OwnerWeights.interior_stationary_iff
#print axioms OwnerWeights.patient_grows
