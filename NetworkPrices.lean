/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntegratedNetwork
import OwnerTransition

/-!
# The network's return and wage, set by owners and a numeraire (Stage 1120)

Stage 1079 took the owners' return `π` and the wage `w` as given. Here both are determined at the
stationary state. The return comes from the owners' own saving rule (Stage 1116), and the wage from
a numeraire basket.

Setting: a network `A ≥ 0` of goods, labour per unit `l ≥ 0`, prices with
`p j = (1 + π) (p A) j + w l j` (Stage 876's ownership prices), and a basket `d ≥ 0` whose price is
the unit of account.

**Results.**
* `owners_stationary`: an owner who follows Stage 1116's rule at the constant gross return `1 + π`
  keeps wealth constant at every date exactly when `β (1 + π) = 1`. So at the stationary state the
  return is `π = 1/β - 1`, set by patience.
* `prices_unique`: with `(1 + π) A` productive, the price equations have at most one solution for each
  `w` (Stage 1070's `leontief_unique`).
* `prices_scale`: prices are `w` times the labour-value prices `p₁` that solve the equations at
  `w = 1`.
* `wage_numeraire`: if the basket has positive labour value `p₁ · d > 0`, exactly one wage
  `w = 1 / (p₁ · d)` makes the basket cost one.
* `frontier`: a higher return gives higher labour-value prices in every good (Stage 1078's
  `output_mono_technology`), so a lower wage in the numeraire: the wage-return trade-off.
* `network_prices`: at `π = 1/β - 1` there is exactly one wage and one price vector with
  non-negative prices, the price equations, a unit-cost basket, and owners' wealth constant. Stage
  1079's income identity then holds at these prices.

**What this closes.** Stage 1079's "`π` and `w` are given", at the stationary state.

**Built on.** Stage 1116 (`polW`, `D`), Stage 876 (`ownership_prices`, `owner_receipt`), Stage 1070
(`leontief_unique`), Stage 1078 (`output_mono_technology`), Stage 1079 (`income_identity`).

Status: **PARTIAL.** The return and wage are determined at the stationary state for a given
numeraire. Clearing of hours in the network and the path off the stationary state are not joined.

**Not claimed here.** Labour supply from households' hours inside the network. The transition. That
the numeraire's choice leaves real allocations unchanged (it rescales prices and wage together).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace NetworkPrices
open SelfReproduction OwnerTransition

variable {G : Type*} [Fintype G]

/-- The price system as a Leontief system: `p = M p + w l` with `M j g = (1 + π) A g j`. -/
def M (π : ℝ) (A : G → G → ℝ) : G → G → ℝ := fun j g => (1 + π) * A g j

/-- The ownership price equations at return `π` and wage `w`. -/
def Prices (A : G → G → ℝ) (π w : ℝ) (l p : G → ℝ) : Prop :=
  ∀ j, p j = (1 + π) * vecMul p A j + w * l j

theorem prices_iff (A : G → G → ℝ) (π w : ℝ) (l p : G → ℝ) :
    Prices A π w l p ↔ ∀ j, p j = mulVec (M π A) p j + w * l j := by
  have e : ∀ j, (1 + π) * vecMul p A j = mulVec (M π A) p j := fun j => by
    unfold vecMul mulVec M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  unfold Prices
  simp only [e]

omit [Fintype G] in
theorem M_nonneg {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : -1 ≤ π) :
    ∀ j g, 0 ≤ M π A j g := fun j g => mul_nonneg (by linarith) (hA g j)

/-- **Owners set the return.** -/
theorem owners_stationary {β W0 π : ℝ} (hW0 : 0 < W0) :
    (∀ t, polW β W0 (fun _ => 1 + π) t = W0) ↔ β * (1 + π) = 1 := by
  have hD : ∀ t, D (fun _ => 1 + π) t = (1 + π) ^ t := fun t => by
    unfold D; rw [prod_const, card_range]
  have hW : ∀ t, polW β W0 (fun _ => 1 + π) t = (β * (1 + π)) ^ t * W0 := fun t => by
    unfold polW; rw [hD, mul_pow]
  constructor
  · intro h
    have h1 := h 1
    rw [hW, pow_one] at h1
    have := mul_right_cancel₀ hW0.ne' (h1.trans (one_mul W0).symm)
    exact this
  · intro h t
    rw [hW, h, one_pow, one_mul]

/-- **Prices are unique for each wage.** -/
theorem prices_unique {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : -1 ≤ π)
    (hP : Productive (M π A)) {w : ℝ} {l p q : G → ℝ} (hp : Prices A π w l p)
    (hq : Prices A π w l q) : p = q :=
  ProductiveNetwork.leontief_unique (M_nonneg hA hπ) hP ((prices_iff A π w l p).1 hp)
    ((prices_iff A π w l q).1 hq)

/-- Labour-value prices: the prices at `w = 1`. -/
theorem labour_values {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : 0 ≤ π)
    (hP : Productive (M π A)) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) :
    ∃ p₁ : G → ℝ, (∀ j, 0 ≤ p₁ j) ∧ Prices A π 1 l p₁ :=
  ownership_prices hA hπ hP zero_le_one hl

/-- **Prices are the wage times labour values.** -/
theorem prices_scale {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π : ℝ} (hπ : -1 ≤ π)
    (hP : Productive (M π A)) {w : ℝ} {l p p₁ : G → ℝ} (hp₁ : Prices A π 1 l p₁)
    (hp : Prices A π w l p) : p = fun j => w * p₁ j := by
  refine prices_unique hA hπ hP hp fun j => ?_
  have h := hp₁ j
  have e : vecMul (fun j => w * p₁ j) A j = w * vecMul p₁ A j := by
    unfold vecMul; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  calc w * p₁ j = w * ((1 + π) * vecMul p₁ A j + 1 * l j) := by rw [← h]
    _ = _ := by ring

/-- **The numeraire fixes the wage.** -/
theorem wage_numeraire {p₁ d : G → ℝ} (hv : 0 < ∑ g, p₁ g * d g) :
    ∃! w : ℝ, ∑ g, (w * p₁ g) * d g = 1 := by
  refine ⟨1 / ∑ g, p₁ g * d g, ?_, fun w hw => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
  · simp only [mul_assoc, ← Finset.mul_sum] at hw
    field_simp
    linarith

/-- **The wage-return trade-off.** A higher return raises labour values in every good. -/
theorem frontier {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {π π' : ℝ} (hπ : 0 ≤ π)
    (hππ : π ≤ π') (hP' : Productive (M π' A)) {l p₁ p₁' : G → ℝ}
    (hp₁0 : ∀ j, 0 ≤ p₁ j) (hp₁ : Prices A π 1 l p₁) (hp₁' : Prices A π' 1 l p₁') (j : G) :
    p₁ j ≤ p₁' j :=
  NetworkResilience.output_mono_technology (M_nonneg hA (by linarith)) hP'
    (fun j g => mul_le_mul_of_nonneg_right (by linarith) (hA g j)) hp₁0
    ((prices_iff A π 1 l p₁).1 hp₁) ((prices_iff A π' 1 l p₁').1 hp₁') j

/-- **...so the numeraire wage falls as the return rises.** -/
theorem wage_falls {p₁ p₁' d : G → ℝ} (hd : ∀ g, 0 ≤ d g) (hle : ∀ g, p₁ g ≤ p₁' g)
    (hv : 0 < ∑ g, p₁ g * d g) :
    1 / ∑ g, p₁' g * d g ≤ 1 / ∑ g, p₁ g * d g := by
  have hs : ∑ g, p₁ g * d g ≤ ∑ g, p₁' g * d g :=
    Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hle g) (hd g)
  exact one_div_le_one_div_of_le hv hs

/-- **The network's return and wage at the stationary state.** -/
theorem network_prices {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hP : Productive (M (1 / β - 1) A)) {l d : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {W0 : ℝ} (hW0 : 0 < W0)
    (hv : ∀ p₁ : G → ℝ, Prices A (1 / β - 1) 1 l p₁ → 0 < ∑ g, p₁ g * d g) :
    (∀ t, polW β W0 (fun _ => 1 + (1 / β - 1)) t = W0) ∧
    ∃! wp : ℝ × (G → ℝ), (∀ j, 0 ≤ wp.2 j) ∧ Prices A (1 / β - 1) wp.1 l wp.2 ∧
      ∑ g, wp.2 g * d g = 1 := by
  have hπ : 0 ≤ 1 / β - 1 := by
    have : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
    linarith
  refine ⟨(owners_stationary hW0).2 (by field_simp; ring), ?_⟩
  obtain ⟨p₁, hp₁0, hp₁⟩ := labour_values hA hπ hP hl
  have hv₁ := hv p₁ hp₁
  set w := 1 / ∑ g, p₁ g * d g
  have hw : 0 ≤ w := by positivity
  have hpw : Prices A (1 / β - 1) w l (fun j => w * p₁ j) := fun j => by
    have h := hp₁ j
    have e : vecMul (fun j => w * p₁ j) A j = w * vecMul p₁ A j := by
      unfold vecMul; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    show w * p₁ j = (1 + (1 / β - 1)) * vecMul (fun j => w * p₁ j) A j + w * l j
    rw [e]
    calc w * p₁ j = w * ((1 + (1 / β - 1)) * vecMul p₁ A j + 1 * l j) := by rw [← h]
      _ = _ := by ring
  have hunit : ∑ g, (w * p₁ g) * d g = 1 := by
    simp only [w, mul_assoc, ← Finset.mul_sum]
    field_simp
  refine ⟨(w, fun j => w * p₁ j), ⟨fun j => mul_nonneg hw (hp₁0 j), hpw, hunit⟩, ?_⟩
  rintro ⟨w', p'⟩ ⟨-, hp', hu'⟩
  dsimp only at hp' hu'
  have hs : p' = fun j => w' * p₁ j := prices_scale hA (by linarith) hP hp₁ hp'
  rw [hs] at hu'
  obtain ⟨w0, -, huniq⟩ := wage_numeraire (d := d) hv₁
  have hww : w' = w := (huniq w' hu').trans (huniq w hunit).symm
  rw [hs, hww]

/-- At these prices Stage 1079's income identity holds: final demand is owners' residual plus
wages. -/
alias income_identity_1079 := IntegratedNetwork.income_identity

end NetworkPrices

#print axioms NetworkPrices.owners_stationary
#print axioms NetworkPrices.prices_unique
#print axioms NetworkPrices.prices_scale
#print axioms NetworkPrices.wage_numeraire
#print axioms NetworkPrices.frontier
#print axioms NetworkPrices.wage_falls
#print axioms NetworkPrices.network_prices
