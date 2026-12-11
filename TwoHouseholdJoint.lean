/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!
# The joint path with two households: one resting point, reached from every start (Stage 888)

Stage 885 proved that the joint saving-and-issuance map has a resting share distribution, by
Brouwer. It did not prove that the point is unique or that the path reaches it. Here we prove
both for two households.

Let `x` be household 1's share. One date of the joint path sends `x` to

`F x = ((1 + λγ) g x + (1 - λ) γ / 2) / (1 + γ)`, with `g x = β₁ x / (β₁ x + β₂ (1 - x))`.

* `jointStep_two`: this is Stage 885's `jointStep` for `I = Fin 2`.
* `F_mem`, `F_mono`: `F` maps `[0,1]` into itself and is increasing.
* `fixed_unique`: if `γ > 0` and `λ < 1`, `F` has at most one fixed point in `[0,1]`. The proof
  turns `F x = x` into a quadratic `q` with `q 0 < 0 < q 1`. Two roots in `[0,1]` would force
  `q 0 · q 1 ≥ 0`.
* `path_converges`: from every start in `[0,1]` the path is monotone, so it converges, and its
  limit is a fixed point.
* `path_converges_unique`: every path converges to the same point.

**Not claimed.** Three or more households; the speed of convergence.
-/

noncomputable section

open Filter Topology Finset

namespace TwoHouseholdJoint

/-- Patience reweighting of household 1's share. -/
def g (b1 b2 x : ℝ) : ℝ := b1 * x / (b1 * x + b2 * (1 - x))

/-- One date of the two-household joint path. -/
def F (γ lam b1 b2 x : ℝ) : ℝ := ((1 + lam * γ) * g b1 b2 x + (1 - lam) * γ / 2) / (1 + γ)

def path (γ lam b1 b2 x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => F γ lam b1 b2 (path γ lam b1 b2 x0 t)

theorem jointStep_two (γ lam : ℝ) (β s : Fin 2 → ℝ) (hs : s 1 = 1 - s 0) :
    GrantSaving.jointStep γ lam β s 0 = F γ lam (β 0) (β 1) (s 0) := by
  unfold GrantSaving.jointStep GrantSaving.patienceStep VotedOwnership.issue F g
  rw [Fin.sum_univ_two, Fintype.card_fin, hs]
  push_cast
  ring

theorem D_pos {b1 b2 x : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < b1 * x + b2 * (1 - x) := by
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h; simp; exact hb2
  · nlinarith [mul_nonneg hb2.le (sub_nonneg.2 hx1)]

theorem g_nonneg {b1 b2 x : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ g b1 b2 x :=
  div_nonneg (mul_nonneg hb1.le hx0) (D_pos hb1 hb2 hx0 hx1).le

theorem g_le_one {b1 b2 x : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    g b1 b2 x ≤ 1 := by
  unfold g
  rw [div_le_one (D_pos hb1 hb2 hx0 hx1)]
  nlinarith [mul_nonneg hb2.le (sub_nonneg.2 hx1)]

theorem g_mono {b1 b2 x y : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hy1 : y ≤ 1)
    (hxy : x ≤ y) : g b1 b2 x ≤ g b1 b2 y := by
  unfold g
  rw [div_le_div_iff₀ (D_pos hb1 hb2 hx0 (by linarith)) (D_pos hb1 hb2 (by linarith) hy1)]
  have : 0 ≤ b1 * b2 * (y - x) := mul_nonneg (mul_nonneg hb1.le hb2.le) (by linarith)
  nlinarith [this]

theorem F_mem {γ lam b1 b2 x : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ F γ lam b1 b2 x ∧ F γ lam b1 b2 x ≤ 1 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have ha : 0 ≤ 1 + lam * γ := by nlinarith
  have hg0 := g_nonneg hb1 hb2 hx0 hx1
  have hg1 := g_le_one hb1 hb2 hx0 hx1
  have hc : 0 ≤ (1 - lam) * γ := mul_nonneg (by linarith) hγ
  unfold F
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg ha hg0) (by linarith)) h1γ.le
  · rw [div_le_one h1γ]
    have := mul_le_of_le_one_right ha hg1
    nlinarith

theorem F_mono {γ lam b1 b2 x y : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    F γ lam b1 b2 x ≤ F γ lam b1 b2 y := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have ha : 0 ≤ 1 + lam * γ := by nlinarith
  unfold F
  rw [div_le_div_iff_of_pos_right h1γ]
  have := mul_le_mul_of_nonneg_left (g_mono hb1 hb2 hx0 hy1 hxy) ha
  linarith

/-- A quadratic negative at 0 and positive at 1 has at most one root in `[0,1]`. -/
theorem quad_unique {k m e x y : ℝ} (hx : k * x ^ 2 + m * x + e = 0)
    (hy : k * y ^ 2 + m * y + e = 0) (he : e < 0) (h1 : 0 < k + m + e)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : x = y := by
  by_contra hne
  have hm : k * (x + y) + m = 0 := by
    have h : (x - y) * (k * (x + y) + m) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  have hee : e = k * x * y := by linear_combination hx - x * hm
  have hone : k + m + e = k * ((1 - x) * (1 - y)) := by linear_combination hm + hee
  have hprod : e * (k + m + e) = k ^ 2 * ((x * y) * ((1 - x) * (1 - y))) := by
    rw [hone, hee]; ring
  have hnn : 0 ≤ k ^ 2 * ((x * y) * ((1 - x) * (1 - y))) :=
    mul_nonneg (sq_nonneg k)
      (mul_nonneg (mul_nonneg hx0 hy0) (mul_nonneg (by linarith) (by linarith)))
  have hneg : e * (k + m + e) < 0 := mul_neg_of_neg_of_pos he h1
  linarith

/-- A fixed point of `F` is a root of an explicit quadratic. -/
theorem fixed_poly {γ lam b1 b2 x : ℝ} (hγ : 0 ≤ γ) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hF : F γ lam b1 b2 x = x) :
    (1 + γ) * (b1 - b2) * x ^ 2
      + ((1 + γ) * b2 - (1 + lam * γ) * b1 - (1 - lam) * γ / 2 * (b1 - b2)) * x
      + -((1 - lam) * γ / 2 * b2) = 0 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hD := D_pos hb1 hb2 hx0 hx1
  unfold F g at hF
  rw [div_eq_iff h1γ.ne'] at hF
  have hc : (1 + lam * γ) * (b1 * x / (b1 * x + b2 * (1 - x))) * (b1 * x + b2 * (1 - x))
      = (1 + lam * γ) * (b1 * x) := by
    rw [mul_assoc, div_mul_cancel₀ _ hD.ne']
  linear_combination (-(b1 * x + b2 * (1 - x))) * hF + hc

/-- **At most one resting share.** -/
theorem fixed_unique {γ lam b1 b2 x y : ℝ} (hγ : 0 < γ) (hl1 : lam < 1) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hFx : F γ lam b1 b2 x = x) (hFy : F γ lam b1 b2 y = y) : x = y := by
  have hc : 0 < (1 - lam) * γ / 2 := by have := mul_pos (sub_pos.2 hl1) hγ; linarith
  refine quad_unique (fixed_poly hγ.le hb1 hb2 hx0 hx1 hFx) (fixed_poly hγ.le hb1 hb2 hy0 hy1 hFy)
    ?_ ?_ hx0 hx1 hy0 hy1
  · have := mul_pos hc hb2; linarith
  · have : (1 + γ) * (b1 - b2)
        + ((1 + γ) * b2 - (1 + lam * γ) * b1 - (1 - lam) * γ / 2 * (b1 - b2))
        + -((1 - lam) * γ / 2 * b2) = b1 * ((1 - lam) * γ / 2) := by ring
    rw [this]
    exact mul_pos hb1 hc

theorem path_mem {γ lam b1 b2 x0 : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) (t : ℕ) :
    0 ≤ path γ lam b1 b2 x0 t ∧ path γ lam b1 b2 x0 t ≤ 1 := by
  induction t with
  | zero => exact ⟨h0, h1⟩
  | succ t ih => exact F_mem hγ hl0 hl1 hb1 hb2 ih.1 ih.2

theorem F_continuousAt {γ lam b1 b2 L : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 1) : ContinuousAt (F γ lam b1 b2) L := by
  have hne := (D_pos hb1 hb2 hL0 hL1).ne'
  have hg : ContinuousAt (fun x => b1 * x / (b1 * x + b2 * (1 - x))) L :=
    (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) hne
  exact ((continuousAt_const.mul hg).add continuousAt_const).div_const (1 + γ)

/-- A limit of the path is a fixed point. -/
theorem limit_fixed {γ lam b1 b2 x0 L : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 1) (hT : Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L)) :
    F γ lam b1 b2 L = L := by
  have h1 : Tendsto (fun t => path γ lam b1 b2 x0 (t + 1)) atTop (𝓝 L) :=
    hT.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => path γ lam b1 b2 x0 (t + 1)) atTop (𝓝 (F γ lam b1 b2 L)) :=
    (F_continuousAt hb1 hb2 hL0 hL1).tendsto.comp hT
  exact tendsto_nhds_unique h2 h1

/-- **The path converges to a resting share.** -/
theorem path_converges {γ lam b1 b2 x0 : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F γ lam b1 b2 L = L ∧ Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L) := by
  have hmem := path_mem hγ hl0 hl1 hb1 hb2 h0 h1
  have hIcc : ∀ t, path γ lam b1 b2 x0 t ∈ Set.Icc (0 : ℝ) 1 := fun t => hmem t
  have finish : ∀ L, Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L) →
      ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F γ lam b1 b2 L = L ∧
        Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L) := by
    intro L hT
    have hL : L ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hT (Eventually.of_forall hIcc)
    exact ⟨L, hL.1, hL.2, limit_fixed hb1 hb2 hL.1 hL.2 hT, hT⟩
  rcases le_total x0 (path γ lam b1 b2 x0 1) with hup | hdn
  · have hstep : ∀ n, path γ lam b1 b2 x0 n ≤ path γ lam b1 b2 x0 (n + 1) := by
      intro n
      induction n with
      | zero => exact hup
      | succ n ih =>
        exact F_mono hγ hl0 hb1 hb2 (hmem n).1 (hmem (n + 1)).2 ih
    have hmono : Monotone (path γ lam b1 b2 x0) := monotone_nat_of_le_succ hstep
    exact finish _ (tendsto_atTop_ciSup hmono ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (hmem t).2⟩)
  · have hstep : ∀ n, path γ lam b1 b2 x0 (n + 1) ≤ path γ lam b1 b2 x0 n := by
      intro n
      induction n with
      | zero => exact hdn
      | succ n ih =>
        exact F_mono hγ hl0 hb1 hb2 (hmem (n + 1)).1 (hmem n).2 ih
    have hanti : Antitone (path γ lam b1 b2 x0) := antitone_nat_of_succ_le hstep
    exact finish _ (tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨t, ht⟩ => ht ▸ (hmem t).1⟩)

/-- **Every path reaches the same resting share** (`γ > 0`, `λ < 1`). -/
theorem path_converges_unique {γ lam b1 b2 : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 ∧ F γ lam b1 b2 L = L ∧
      ∀ x0, 0 ≤ x0 → x0 ≤ 1 → Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L) := by
  obtain ⟨L, hL0, hL1, hFL, -⟩ :=
    path_converges (x0 := 0) hγ.le hl0 hl1.le hb1 hb2 le_rfl zero_le_one
  refine ⟨L, hL0, hL1, hFL, fun x0 h0 h1 => ?_⟩
  obtain ⟨M, hM0, hM1, hFM, hT⟩ := path_converges hγ.le hl0 hl1.le hb1 hb2 h0 h1
  rwa [fixed_unique hγ hl1 hb1 hb2 hL0 hL1 hM0 hM1 hFL hFM]

end TwoHouseholdJoint

end

#print axioms TwoHouseholdJoint.jointStep_two
#print axioms TwoHouseholdJoint.D_pos
#print axioms TwoHouseholdJoint.g_nonneg
#print axioms TwoHouseholdJoint.g_le_one
#print axioms TwoHouseholdJoint.g_mono
#print axioms TwoHouseholdJoint.F_mem
#print axioms TwoHouseholdJoint.F_mono
#print axioms TwoHouseholdJoint.quad_unique
#print axioms TwoHouseholdJoint.fixed_poly
#print axioms TwoHouseholdJoint.fixed_unique
#print axioms TwoHouseholdJoint.path_mem
#print axioms TwoHouseholdJoint.F_continuousAt
#print axioms TwoHouseholdJoint.limit_fixed
#print axioms TwoHouseholdJoint.path_converges
#print axioms TwoHouseholdJoint.path_converges_unique
