/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DerivedOutput
import IntegratedStationary
import SelfReproduction
import HawkinsSimon

/-!
# From the produced-capital equilibrium to stationary reproduction (Stage 1019)

Stage 876 (`SelfReproduction`) is a linear Leontief setting: one process per good, input
matrix `A`, labour coefficients `l`, and a reproduction is a stock `x ≥ 0` with
`x = A x + c`. Stage 1015 (`IntegratedStationary`) is a Cobb-Douglas setting: one good,
`Y = A K^α L^(1-α)`, depreciation `δ`, a constant saving share `s`, and a stationary state has
`K = s Y + (1 - δ) K`. Stage 1018 (`DerivedOutput`) feeds the Cobb-Douglas output into Stage
874's capacity sets.

The two frameworks meet on the ray of the stationary activity. Each period the stock of goods
is the gross stock `X = Y + (1 - δ) K`. It is split into the capital carried forward, `K`, and
consumption, `C = (1 - s) Y`. Because Cobb-Douglas has constant returns, scaling capital and
labour by `c > 0` scales the gross stock by `c` (`gross_ray`). So along that ray the technology
is exactly a fixed-coefficient (Leontief) process with input coefficient `a = K / X` and labour
coefficient `l = L / X`.

**Proved.**
* `gross_ray`: constant returns: `X(cK, cL) = c X(K, L)`.
* `stationary_leontief`: a Stage 1015 stationary state satisfies `X = a X + C` exactly.
* `a_lt_one_iff`, `hawkins_simon_iff`, `selfrep_productive`: the one-good Hawkins-Simon
  condition `a < 1` (Stage 875's `Productive`, and Stage 876's) holds **exactly when `s < 1`**,
  i.e. exactly when stationary consumption is positive. This is the one extra condition.
* `stationary_reproduction`: with `s < 1`, the stationary state is a Stage 876 reproduction
  (`x = A x + c`, `x ≥ 0`, labour `l · x = L`), and by Stage 875's `leontief_unique` its gross
  stock is the only non-negative reproducing stock. In particular the stock that Stage 876's
  `leontief_solution` produces is this `X`.
* `multi_reproduction`: the same with `G` goods, using a recipe composition `v`: the rank-one
  matrix `A_G g j = a v g` reproduces `C v` from the stock `X v`, and is productive iff `s < 1`.
* `price_identity`, `price_unique_one`: at the unit goods price, `1 = (1 + π) a + w l` with
  `π = r - δ`, and `1` is the only price meeting Stage 876's price equation. The ownership
  return of Stage 876 is the net rent of Stage 1015. `owner_receipt_stationary` is Stage 876's
  `owner_receipt` at this price.
* `pi_formula`, `pi_nonneg_iff`, `ownership_prices_apply`: `π = δ (α - s) / s`, so `π ≥ 0` iff
  `s ≤ α`; under that condition Stage 876's `ownership_prices` applies. At `s = s*`,
  `β (1 + π) = 1` (`pi_sstar`).
* `derived_stationary_capacity`, `integrated_stationary_capacity`: at the stationary capital
  the Stage 1018 capacity level is the stationary output at every date, so the derived Stage
  874 economy has date-invariant capacity, and its total capacity is `X - (1 - δ) K`.
* `derived_stationary_equilibrium`: that date-invariant Stage 874 economy has an equilibrium.

Status: **PARTIAL.**

**The gap.** The Stage 874 equilibrium of `derived_stationary_equilibrium` exists on stationary
primitives, but its allocation (consumption, storage through the matrix `A` of Stage 874, share
holdings, prices) is not shown to be the constant reproduction path. Stage 874 has a finite
horizon with a zero terminal share price, so its allocation cannot be constant up to the end;
Stage 876 runs forever. Stage 877's main open item (the equilibrium path is the reproduction
path) therefore stays open; what is proved is that the stationary state reproduces in Stage 876's
sense and that Stage 874's economy built on it is stationary in its primitives. The multi-good
correspondence is through a rank-one matrix built from the recipe, not the general input-output
matrix of Stage 874.
-/

noncomputable section
open scoped BigOperators
open Set Matrix

namespace ReproductionBridge

open FactorPrices LabourAggregate LabourCorners LabourTransition IntegratedFinite
  IntegratedStationary DerivedOutput

/-! ## The gross stock and the coefficients of the stationary activity -/

/-- Gross stock of goods in a period: output plus undepreciated capital. -/
def gross (A α δ K L : ℝ) : ℝ := output A α K L + (1 - δ) * K

/-- Capital input per unit of gross stock. -/
def acoef (A α δ K L : ℝ) : ℝ := K / gross A α δ K L

/-- Labour per unit of gross stock. -/
def lcoef (A α δ K L : ℝ) : ℝ := L / gross A α δ K L

theorem output_ray (A α K L c : ℝ) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    output A α (c * K) (c * L) = c * output A α K L := by
  unfold output
  rw [Real.mul_rpow hc.le hK.le, Real.mul_rpow hc.le hL.le]
  have h : c ^ α * c ^ (1 - α) = c := by
    rw [← Real.rpow_add hc, show α + (1 - α) = (1 : ℝ) by ring, Real.rpow_one]
  calc A * (c ^ α * K ^ α) * (c ^ (1 - α) * L ^ (1 - α))
      = (c ^ α * c ^ (1 - α)) * (A * K ^ α * L ^ (1 - α)) := by ring
    _ = c * (A * K ^ α * L ^ (1 - α)) := by rw [h]

/-- **Constant returns along the ray.** -/
theorem gross_ray (A α δ K L c : ℝ) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    gross A α δ (c * K) (c * L) = c * gross A α δ K L := by
  unfold gross
  rw [output_ray A α K L c hc hK hL]
  ring

theorem gross_pos {A α δ K L : ℝ} (hA : 0 < A) (hδ1 : δ ≤ 1) (hK : 0 < K) (hL : 0 < L) :
    0 < gross A α δ K L := by
  unfold gross
  have := output_pos (α := α) hA hK hL
  have : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK.le
  linarith

/-- Along the ray the coefficients do not change: the activity is a fixed-coefficient process. -/
theorem coef_ray {A α δ K L c : ℝ} (hA : 0 < A) (hδ1 : δ ≤ 1) (hc : 0 < c) (hK : 0 < K)
    (hL : 0 < L) :
    acoef A α δ (c * K) (c * L) = acoef A α δ K L ∧
      lcoef A α δ (c * K) (c * L) = lcoef A α δ K L := by
  have hX := (gross_pos (α := α) hA hδ1 hK hL).ne'
  unfold acoef lcoef
  rw [gross_ray A α δ K L c hc hK hL]
  constructor <;> field_simp

theorem rent_mul_K (A α K L : ℝ) (hK : 0 < K) : rent A α K L * K = α * output A α K L := by
  unfold rent output
  rw [Real.rpow_sub_one hK.ne']
  field_simp

/-! ## The stationary state as a Leontief reproduction -/

variable {I : Type*} [Fintype I]
variable {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

/-- **The stationary state reproduces itself** in the fixed-coefficient form `X = a X + C`. -/
theorem stationary_leontief (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    gross A α δ K L = acoef A α δ K L * gross A α δ K L + (1 - s) * output A α K L ∧
      acoef A α δ K L * gross A α δ K L = K := by
  have hX := (gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos).ne'
  have hsY := (invest_stationary S).2
  have hK : acoef A α δ K L * gross A α δ K L = K := by
    unfold acoef
    field_simp
  refine ⟨?_, hK⟩
  rw [hK]
  unfold gross
  linarith

/-- **Hawkins-Simon in one good is `s < 1`.** -/
theorem a_lt_one_iff (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    acoef A α δ K L < 1 ↔ s < 1 := by
  have hXp := gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos
  have hY := output_pos (α := α) H.hA S.K_pos S.L_pos
  have hsY := (invest_stationary S).2
  unfold acoef
  rw [div_lt_one hXp]
  unfold gross
  constructor
  · intro h
    by_contra hs
    push Not at hs
    have : output A α K L ≤ s * output A α K L := by nlinarith
    linarith
  · intro h
    have : s * output A α K L < output A α K L := by nlinarith
    linarith

theorem acoef_pos (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) : 0 < acoef A α δ K L :=
  div_pos S.K_pos (gross_pos H.hA hδ1 S.K_pos S.L_pos)

/-- The one-good technology matrix of the stationary activity. -/
def mat1 (a : ℝ) : Matrix Unit Unit ℝ := fun _ _ => a

theorem mulVec_mat1 (a : ℝ) (y : Unit → ℝ) : (mat1 a *ᵥ y) () = a * y () := by
  simp [mat1, Matrix.mulVec, dotProduct]

theorem selfrep_mulVec (a : ℝ) (y : Unit → ℝ) (g : Unit) :
    SelfReproduction.mulVec (fun _ _ => a) y g = a * y () := by
  simp [SelfReproduction.mulVec]

/-- **Stage 875's Hawkins-Simon condition for the stationary activity holds iff `s < 1`.** -/
theorem hawkins_simon_iff (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    HawkinsSimon.Productive (mat1 (acoef A α δ K L)) ↔ s < 1 := by
  rw [← a_lt_one_iff H hδ1 S]
  constructor
  · rintro ⟨-, v, hv, hlt⟩
    have h := hlt ()
    rw [mulVec_mat1] at h
    have hv0 := hv ()
    by_contra hc
    push Not at hc
    nlinarith
  · intro ha
    refine ⟨fun _ _ => (acoef_pos H hδ1 S).le, fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    rw [show i = () from rfl, mulVec_mat1]
    linarith

/-- **Stage 876's productivity for the stationary activity holds iff `s < 1`.** -/
theorem selfrep_productive (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    SelfReproduction.Productive (fun _ _ : Unit => acoef A α δ K L) ↔ s < 1 := by
  rw [← a_lt_one_iff H hδ1 S]
  constructor
  · rintro ⟨v, hv, hlt⟩
    have h := hlt ()
    rw [selfrep_mulVec] at h
    have hv0 := hv ()
    by_contra hc
    push Not at hc
    nlinarith
  · intro ha
    refine ⟨fun _ => 1, fun _ => one_pos, fun g => ?_⟩
    rw [selfrep_mulVec]
    linarith

/-- **The stationary state is a Stage 876 reproduction, and the only one.** With `s < 1`: the
one-good process `(a, l)` is productive; the gross stock `X` is non-negative and reproduces
consumption `C = (1 - s) Y`; labour used is `l X = L`; and every non-negative reproducing stock is
`X` (Stage 875's `leontief_unique`), so Stage 876's `leontief_solution` returns `X`. -/
theorem stationary_reproduction (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1) (hs1 : s < 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    let a := acoef A α δ K L
    let X : Unit → ℝ := fun _ => gross A α δ K L
    let C : Unit → ℝ := fun _ => (1 - s) * output A α K L
    SelfReproduction.Productive (fun _ _ : Unit => a) ∧
      (∀ g, 0 ≤ X g) ∧ (∀ g, X g = SelfReproduction.mulVec (fun _ _ => a) X g + C g) ∧
      (∀ g, 0 ≤ C g) ∧
      lcoef A α δ K L * gross A α δ K L = L ∧
      (∀ y : Unit → ℝ, (∀ g, 0 ≤ y g) →
        (∀ g, y g = SelfReproduction.mulVec (fun _ _ => a) y g + C g) → y = X) := by
  intro a X C
  have hXp := gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos
  have hY := output_pos (α := α) H.hA S.K_pos S.L_pos
  have hP := (selfrep_productive H hδ1 S).2 hs1
  have hHS := (hawkins_simon_iff H hδ1 S).2 hs1
  have hfix := (stationary_leontief H hδ1 S).1
  have hC : ∀ g, 0 ≤ C g := fun _ => mul_nonneg (by linarith) hY.le
  have hXeq : ∀ g, X g = SelfReproduction.mulVec (fun _ _ => a) X g + C g := fun g => by
    rw [selfrep_mulVec]
    exact hfix
  refine ⟨hP, fun _ => hXp.le, hXeq, hC, ?_, ?_⟩
  · unfold lcoef
    field_simp
  · intro y hy hyeq
    obtain ⟨z, -, hz⟩ := HawkinsSimon.leontief_unique hHS (c := C) hC
    have conv : ∀ u : Unit → ℝ, (∀ g, u g = SelfReproduction.mulVec (fun _ _ => a) u g + C g) →
        u = mat1 a *ᵥ u + C := fun u hu => by
      funext g
      have h := hu ()
      rw [selfrep_mulVec] at h
      rw [Pi.add_apply, show g = () from rfl, mulVec_mat1]
      exact h
    have h1 := hz y ⟨hy, conv y hyeq⟩
    have h2 := hz X ⟨fun _ => hXp.le, conv X hXeq⟩
    rw [h1, h2]

/-- **Many goods.** With a composition `v > 0`, `∑ v = 1`, the rank-one matrix
`A_G g j = a v g` reproduces `C v` from the stock `X v`, and is productive iff `s < 1`. -/
theorem multi_reproduction {G : Type*} [Fintype G] (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (v : G → ℝ) (hv : ∀ g, 0 < v g)
    (hv1 : ∑ g, v g = 1) :
    let a := acoef A α δ K L
    (∀ g, gross A α δ K L * v g =
        SelfReproduction.mulVec (fun g _ => a * v g) (fun j => gross A α δ K L * v j) g +
          (1 - s) * output A α K L * v g) ∧
      (SelfReproduction.Productive (fun g _ => a * v g) ↔ s < 1) := by
  intro a
  have hfix := (stationary_leontief H hδ1 S).1
  have hmv : ∀ (y : G → ℝ) g, SelfReproduction.mulVec (fun g _ => a * v g) y g =
      a * v g * ∑ j, y j := fun y g => by
    unfold SelfReproduction.mulVec
    rw [Finset.mul_sum]
  have ha0 := acoef_pos H hδ1 S
  refine ⟨fun g => ?_, ?_⟩
  · rw [hmv, ← Finset.mul_sum, hv1, mul_one]
    calc gross A α δ K L * v g
        = (a * gross A α δ K L + (1 - s) * output A α K L) * v g := by rw [← hfix]
      _ = _ := by ring
  · rw [← a_lt_one_iff H hδ1 S]
    constructor
    · rintro ⟨xb, hxb, hlt⟩
      obtain ⟨g0⟩ : Nonempty G := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp [Finset.univ_eq_empty] at hv1
      -- sum the inequalities `a v g (∑ xb) < xb g` over `g`
      have hsum : ∑ g, a * v g * ∑ j, xb j < ∑ g, xb g :=
        Finset.sum_lt_sum_of_nonempty ⟨g0, Finset.mem_univ g0⟩
          fun g _ => by rw [← hmv]; exact hlt g
      rw [← Finset.sum_mul, ← Finset.mul_sum, hv1, mul_one] at hsum
      have hpos : 0 < ∑ j, xb j :=
        Finset.sum_pos (fun j _ => hxb j) ⟨g0, Finset.mem_univ g0⟩
      by_contra hc
      push Not at hc
      nlinarith
    · intro ha
      refine ⟨v, hv, fun g => ?_⟩
      rw [hmv, hv1, mul_one]
      have := hv g
      nlinarith

/-! ## Prices: the ownership return is the net rent -/

/-- **Price identity.** At the unit goods price, `1 = (1 + π) a + w l` with `π = r - δ`. -/
theorem price_identity (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    (1 : ℝ) = (1 + (r - δ)) * acoef A α δ K L + w * lcoef A α δ K L := by
  have hXp := gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos
  have he := euler A α K L S.K_pos S.L_pos
  rw [← S.wage_eq, ← S.rent_eq] at he
  unfold acoef lcoef
  rw [eq_comm, ← sub_eq_zero]
  have : (1 + (r - δ)) * (K / gross A α δ K L) + w * (L / gross A α δ K L) - 1 =
      ((1 + (r - δ)) * K + w * L - gross A α δ K L) / gross A α δ K L := by
    field_simp
  rw [this, div_eq_zero_iff]
  left
  unfold gross
  linarith

/-- Owners' gross receipt per unit of the stationary activity is positive and covers labour:
`(1 + π) a < 1`. -/
theorem owner_lt_one (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    (1 + (r - δ)) * acoef A α δ K L < 1 := by
  have hXp := gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos
  have hw : 0 < w := by
    rw [S.wage_eq]
    exact (prices_pos A α K L H.hα H.hα1 H.hA S.K_pos S.L_pos).1
  have hl : 0 < lcoef A α δ K L := div_pos S.L_pos hXp
  have := price_identity H hδ1 S
  nlinarith [mul_pos hw hl]

/-- **The unit price is the only solution of Stage 876's price equation.** -/
theorem price_unique_one (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {p : ℝ}
    (hp : p = (1 + (r - δ)) * (p * acoef A α δ K L) + w * lcoef A α δ K L) : p = 1 := by
  have h1 := price_identity H hδ1 S
  have h2 := owner_lt_one H hδ1 S
  have hne : (1 - (1 + (r - δ)) * acoef A α δ K L) ≠ 0 := by linarith
  have : p * (1 - (1 + (r - δ)) * acoef A α δ K L) = 1 * (1 - (1 + (r - δ)) * acoef A α δ K L) := by
    nlinarith
  exact mul_right_cancel₀ hne this

/-- The unit price meets Stage 876's price equation, and Stage 876's `owner_receipt` reads:
owners receive `(1 + π)` times the capital they advance. -/
theorem owner_receipt_stationary (H : Hyp μ m φ A α i0) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    (∀ j : Unit, (fun _ => (1 : ℝ)) j =
      (1 + (r - δ)) * SelfReproduction.vecMul (fun _ => 1) (fun _ _ => acoef A α δ K L) j +
        w * (fun _ => lcoef A α δ K L) j) ∧
    (1 : ℝ) - w * lcoef A α δ K L = (1 + (r - δ)) * acoef A α δ K L := by
  have hv : ∀ j : Unit, SelfReproduction.vecMul (fun _ => (1 : ℝ))
      (fun _ _ => acoef A α δ K L) j = acoef A α δ K L := fun j => by
    simp [SelfReproduction.vecMul]
  have hp : ∀ j : Unit, (fun _ => (1 : ℝ)) j =
      (1 + (r - δ)) * SelfReproduction.vecMul (fun _ => 1) (fun _ _ => acoef A α δ K L) j +
        w * (fun _ => lcoef A α δ K L) j := fun j => by
    rw [hv]
    exact price_identity H hδ1 S
  exact ⟨hp, by have := SelfReproduction.owner_receipt hp (); simpa [hv] using this⟩

/-- **The ownership return.** `π = r - δ = δ (α - s) / s`. -/
theorem pi_formula (hs : 0 < s)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    r - δ = δ * (α - s) / s := by
  have hrK := rent_mul_K A α K L S.K_pos
  rw [← S.rent_eq] at hrK
  have hsY := (invest_stationary S).2
  have hK := S.K_pos
  have hr : r * s = α * δ := by
    have : r * K * s = α * δ * K := by
      calc r * K * s = α * (s * output A α K L) := by rw [hrK]; ring
        _ = α * δ * K := by rw [hsY]; ring
    have h2 : (r * s - α * δ) * K = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith
  field_simp
  linarith

theorem pi_nonneg_iff (hs : 0 < s) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) : 0 ≤ r - δ ↔ s ≤ α := by
  rw [pi_formula hs S]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : δ * (α - s) / s < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ (by linarith)) hs
    linarith
  · intro h
    exact div_nonneg (mul_nonneg hδ.le (by linarith)) hs.le

/-- **Stage 876's `ownership_prices` applies at the stationary state when `s ≤ α`.** -/
theorem ownership_prices_apply (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsα : s ≤ α) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    ∃ p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
      ∀ j, p j = (1 + (r - δ)) * SelfReproduction.vecMul p (fun _ _ => acoef A α δ K L) j +
        w * (fun _ => lcoef A α δ K L) j := by
  have hπ := (pi_nonneg_iff hs hδ S).2 hsα
  have hXp := gross_pos (α := α) H.hA hδ1 S.K_pos S.L_pos
  have hw : 0 ≤ w := by
    rw [S.wage_eq]
    exact (prices_pos A α K L H.hα H.hα1 H.hA S.K_pos S.L_pos).1.le
  have hP : SelfReproduction.Productive
      (fun j g : Unit => (1 + (r - δ)) * (fun _ _ => acoef A α δ K L) g j) := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun g => ?_⟩
    simp only [SelfReproduction.mulVec, Finset.univ_unique, Finset.sum_singleton, mul_one]
    exact owner_lt_one H hδ1 S
  exact SelfReproduction.ownership_prices (fun _ _ => (acoef_pos H hδ1 S).le) hπ hP hw
    (fun _ => (div_pos S.L_pos hXp).le)

/-- At the patient saving share `s*`, the Stage 876 ownership return satisfies `β (1 + π) = 1`. -/
theorem pi_sstar (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x) :
    β * (1 + (r - δ)) = 1 := by
  have := (sstar_intensity H hβ hβ1 hδ S).2.2
  linarith

/-! ## Stage 1018 at the stationary state -/

/-- At stationary capital, the Stage 1018 derived output is the stationary output. -/
theorem Yd_stationary (H : Hyp μ m φ A α i0)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    Yd μ m φ A α K = output A α K L := by
  unfold Yd
  rw [← L_eq_Leq H S]

/-- **Date-invariant derived capacity.** The derived Stage 874 economy built on the stationary
capital has the same capacity sets at every date, and total capacity is `X - (1 - δ) K`. -/
theorem derived_stationary_capacity {J G Ih : Type*} [Fintype J] [Fintype G] [Fintype Ih]
    {T : ℕ} (H : Hyp μ m φ A α i0) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (E : ClosedProducedPath.PFClosedEconomy Ih J G T) (R : Recipe J G) :
    (∀ t j, (derived E R (fun _ => Yd μ m φ A α K)
        fun _ => (Yd_pos H S.K_pos).le).Y t j = cap R (output A α K L) j) ∧
      ∑ j, ∑ g, top R (Yd μ m φ A α K) j g = gross A α δ K L - (1 - δ) * K := by
  refine ⟨fun t j => ?_, ?_⟩
  · rw [derived_Y, Yd_stationary H S]
  · rw [capacity_total, Yd_stationary H S]
    unfold gross
    ring

/-- Stage 1014's constructed path started at the stationary state gives the same derived
capacity level at every date. -/
theorem integrated_stationary_capacity (H : Hyp μ m φ A α i0)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (t : ℕ) :
    Yd μ m φ A α (Kp μ m φ A α s δ K t) = output A α K L := by
  rw [(path_constant H S t).1, Yd_stationary H S]

/-- **The Stage 874 economy on stationary primitives has an equilibrium.** Capacity is the
stationary output at every date; the equilibrium of Stage 1018 exists for it and every enterprise
produces to capacity in value. The equilibrium allocation is not claimed to be constant. -/
theorem derived_stationary_equilibrium {J G Ih : Type*} [Fintype J] [Fintype G] [Fintype Ih]
    [Nonempty Ih] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] {T : ℕ}
    (H : Hyp μ m φ A α i0) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (E : ClosedProducedPath.PFClosedEconomy Ih J G T) (R : Recipe J G)
    (hss : ∀ (i : Ih) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ a : ℝ, 0 < a → a < 1 → E.U i c < E.U i ((1 - a) • c + a • c')) :
    ∃ pv ∈ ProducedCapitalPath.PPF T G J, ∃ (hh : Ih → ProducedCapitalPath.HHPlan T G J)
      (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ cap R (output A α K L) j) ∧
      (∀ t j, MaximumTheorem.val (ProducedCapitalPath.pBlk pv t) (y t j) =
        R.σ j * output A α K L * ∑ g, ProducedCapitalPath.pBlk pv t g * R.v g) ∧
      (∀ i t, 0 < (derived E R (fun _ => Yd μ m φ A α K)
        fun _ => (Yd_pos H S.K_pos).le).wealth i pv (hh, y) t) := by
  obtain ⟨pv, hpv, hh, y, hY, -, -, -, hW, hV⟩ :=
    derived_equilibrium_exists H E R (fun _ => K) (fun _ => S.K_pos) hss
  refine ⟨pv, hpv, hh, y, fun t j => ?_, fun t j => ?_, hW⟩
  · have := (hY t j).1
    rw [derived_Y, Yd_stationary H S] at this
    exact this
  · rw [hV t j, Yd_stationary H S]

end ReproductionBridge

#print axioms ReproductionBridge.output_ray
#print axioms ReproductionBridge.gross_ray
#print axioms ReproductionBridge.gross_pos
#print axioms ReproductionBridge.coef_ray
#print axioms ReproductionBridge.rent_mul_K
#print axioms ReproductionBridge.stationary_leontief
#print axioms ReproductionBridge.a_lt_one_iff
#print axioms ReproductionBridge.acoef_pos
#print axioms ReproductionBridge.mulVec_mat1
#print axioms ReproductionBridge.selfrep_mulVec
#print axioms ReproductionBridge.hawkins_simon_iff
#print axioms ReproductionBridge.selfrep_productive
#print axioms ReproductionBridge.stationary_reproduction
#print axioms ReproductionBridge.multi_reproduction
#print axioms ReproductionBridge.price_identity
#print axioms ReproductionBridge.owner_lt_one
#print axioms ReproductionBridge.price_unique_one
#print axioms ReproductionBridge.owner_receipt_stationary
#print axioms ReproductionBridge.pi_formula
#print axioms ReproductionBridge.pi_nonneg_iff
#print axioms ReproductionBridge.ownership_prices_apply
#print axioms ReproductionBridge.pi_sstar
#print axioms ReproductionBridge.Yd_stationary
#print axioms ReproductionBridge.derived_stationary_capacity
#print axioms ReproductionBridge.integrated_stationary_capacity
#print axioms ReproductionBridge.derived_stationary_equilibrium
