/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryOwnershipEquilibrium

/-!
# A general productive network (Stage 1070)

Enterprises `G` produce goods with a non-negative input-output matrix `A`: making one unit of
good `j` uses `A g j` units of good `g`. Final demand is `c`. Gross output `x` serves the network
when `x = A x + c`.

* `fixed_nonpos`: in a productive network, a bundle with `d ≤ A d` is non-positive.
* `fixed_zero`: in a productive network, `d = A d` forces `d = 0`.
* `leontief_unique`: two gross outputs that serve the same final demand are equal.
* `network_output`: a productive network serves every non-negative final demand with exactly one
  gross output, and that output is non-negative.
* `value_added_identity`: at any prices `p`, the value added `p j - (p A) j` summed over gross
  output equals the value of final demand.

**Built on earlier stages.** Existence of the gross output is the Leontief solution of Stage 876
(`leontief_876`); ownership prices with a residual return are Stage 876's `ownership_prices`
(`prices_876`); the failure side is Stage 876's `no_reproduction` (`no_output_876`). Uniqueness and
the value-added identity are new here.

**Not claimed here.** Fixed coefficients: no substitution between inputs and no choice of
technique. Productivity is assumed, not derived.
-/

noncomputable section
open scoped BigOperators

namespace ProductiveNetwork

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem mulVec_sub (A : G → G → ℝ) (x y : G → ℝ) (g : G) :
    mulVec A (fun j => x j - y j) g = mulVec A x g - mulVec A y g := by
  unfold mulVec
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulVec_neg (A : G → G → ℝ) (x : G → ℝ) (g : G) :
    mulVec A (fun j => - x j) g = - mulVec A x g := by
  unfold mulVec
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- In a productive network, a bundle that is at most its own input requirement is non-positive. -/
theorem fixed_nonpos {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A) {d : G → ℝ}
    (hd : ∀ g, d g ≤ mulVec A d g) (g : G) : d g ≤ 0 := by
  obtain ⟨xb, hxb, hAxb⟩ := hP
  by_contra hpos
  push Not at hpos
  have hne : (Finset.univ : Finset G).Nonempty := ⟨g, Finset.mem_univ g⟩
  obtain ⟨g0, -, hg0⟩ := Finset.exists_max_image Finset.univ (fun h => d h / xb h) hne
  set t := d g0 / xb g0 with ht
  have htpos : 0 < t := lt_of_lt_of_le (div_pos hpos (hxb g)) (hg0 g (Finset.mem_univ g))
  have hle : ∀ h, d h ≤ t * xb h := fun h => by
    have := hg0 h (Finset.mem_univ h)
    rwa [div_le_iff₀ (hxb h)] at this
  have h1 : mulVec A d g0 ≤ mulVec A (fun h => t * xb h) g0 := mulVec_mono hA hle g0
  rw [mulVec_smul] at h1
  have h2 : t * mulVec A xb g0 < t * xb g0 := mul_lt_mul_of_pos_left (hAxb g0) htpos
  have h3 : t * xb g0 = d g0 := by rw [ht, div_mul_cancel₀ _ (hxb g0).ne']
  linarith [hd g0]

/-- In a productive network, the only bundle equal to its own input requirement is zero. -/
theorem fixed_zero {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A) {d : G → ℝ}
    (hd : ∀ g, d g = mulVec A d g) (g : G) : d g = 0 := by
  have h1 := fixed_nonpos hA hP (fun g => (hd g).le) g
  have h2 := fixed_nonpos hA hP (d := fun h => - d h)
    (fun h => by rw [mulVec_neg, ← hd h]) g
  linarith

/-- **Uniqueness.** Two gross outputs that serve the same final demand are equal. -/
theorem leontief_unique {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c x y : G → ℝ} (hx : ∀ g, x g = mulVec A x g + c g) (hy : ∀ g, y g = mulVec A y g + c g) :
    x = y := by
  funext g
  have := fixed_zero hA hP (d := fun h => x h - y h)
    (fun h => by rw [mulVec_sub, hx h, hy h]; ring) g
  linarith

/-- **The network serves every demand, in exactly one way.** -/
theorem network_output {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    ∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g := by
  obtain ⟨x, hx0, hx⟩ := leontief_solution hA hP hc
  exact ⟨x, ⟨hx0, hx⟩, fun y hy => leontief_unique hA hP hy.2 hx⟩

/-- Value added at prices `p`. -/
def valueAdded (p : G → ℝ) (A : G → G → ℝ) (j : G) : ℝ := p j - vecMul p A j

/-- **Value added equals final demand value.** Inputs bought inside the network cancel. -/
theorem value_added_identity {A : G → G → ℝ} {c x : G → ℝ} (p : G → ℝ)
    (hx : ∀ g, x g = mulVec A x g + c g) :
    ∑ j, valueAdded p A j * x j = ∑ g, p g * c g := by
  have h1 : ∑ g, p g * x g = ∑ g, p g * mulVec A x g + ∑ g, p g * c g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [hx g]; ring
  rw [StationaryOwnershipEquilibrium.sum_mulVec_swap] at h1
  unfold valueAdded
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

alias leontief_876 := SelfReproduction.leontief_solution
alias prices_876 := SelfReproduction.ownership_prices
alias no_output_876 := SelfReproduction.no_reproduction

end ProductiveNetwork

#print axioms ProductiveNetwork.fixed_nonpos
#print axioms ProductiveNetwork.fixed_zero
#print axioms ProductiveNetwork.leontief_unique
#print axioms ProductiveNetwork.network_output
#print axioms ProductiveNetwork.value_added_identity
