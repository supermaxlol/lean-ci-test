/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ClosedProducedPath
import IntegratedFinite

/-!
# Output derived from technology and labour (Stage 1018)

Stage 874 (`ClosedProducedPath`) proves that a closed produced-capital economy has a
perfect-foresight equilibrium. Its one primitive inflow is enterprise operating capacity
`Y t j`, a given compact convex set of non-negative output bundles. Stages 874 and 877 both list
this as the gap: capacity is not derived from anything.

Here capacity is derived from technology and labour. Take a positive capital path `K_t`
(for example the integrated equilibrium path of Stage 1014) and the labour market of Stages
1006-1007. Output is
  `Ȳ_t = A K_t^α (Leq K_t)^(1-α)`,
where `Leq K` is the unique labour level that clears the labour market at capital `K`
(`LabourCorners.Leq`). A recipe splits it among enterprises (shares `σ j ≥ 0`, summing to one)
and among goods (a strictly positive composition `v g`, summing to one). Enterprise `j` can
produce any bundle between `0` and `σ j Ȳ_t v`. This box is the derived capacity set.

**Proved.**
* `Yd_pos`, `Yd_mono`, `Yd_strictMono`, `Yd_continuousOn`: derived output is positive, strictly
  increasing and continuous in capital (through both `K` and `Leq K`).
* `Yd_euler`, `Yd_labour_clears`: at the derived output the wage and the rent are marginal
  products, `wage · Leq K + rent · K = Ȳ`, and labour clears.
* `cap_compact`, `cap_convex`, `zero_mem_cap`, `cap_nonneg`: the derived capacity sets meet every
  condition Stage 874 places on `Y` (`Y_compact`, `Y_convex`, `Y_zero`, `Y_nonneg`). So
  `derived` is a Stage 874 economy.
* `survival`: at every date some enterprise can produce a strictly positive amount of every
  good. This is Stage 874's survival hypothesis `hsurv`, now a consequence of `Ȳ_t > 0`.
* `capacity_total`: summed over enterprises and goods, capacity is exactly `Ȳ_t`.
* `level_equilibrium_exists`, `derived_equilibrium_exists`: Stage 874's existence theorem
  applies to the derived economy. Its only remaining hypothesis is the preference condition
  `hss` (semi-strict quasi-concavity).
* `opt_value`: in that equilibrium every enterprise produces to capacity in value:
  `p_t · y_{t j} = σ j Ȳ_t (p_t · v)`.
* `integrated_equilibrium_exists`: the same with `K_t` the Stage 1014 integrated path
  `Kp K0 t`.

**Which Stage 874 assumptions are discharged.** `Y_compact`, `Y_convex`, `Y_zero`, `Y_nonneg`
and the survival condition `hsurv`. **Which remain.** The preference conditions (`U_cont`,
`U_qc`, `hss`), the founding stakes `θ₀ > 0`, the float `μ ∈ (0, 1)`, non-negative endowments
and the input-output matrix `A ≥ 0` are still primitives.

Status: **PROVED** for the claims above.

**Not claimed.** (1) The capital path `K_t` that sets capacity is given (or taken from Stage
1014). It is not the capital that households produce inside the Stage 874 equilibrium through
the matrix `A`; the fixed point that makes the two the same is not built. (2) Stage 874 has no
labour market: enterprise value goes to shareholders in full. The wage bill `wage · Leq K`
identified by `Yd_euler` is not paid to workers inside the Stage 874 budgets. (3) The recipe
`(σ, v)` is a given split of one aggregate good into many; it is not derived.
-/

noncomputable section
open scoped BigOperators
open Set

namespace DerivedOutput

open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy
open ProducedCapitalPath ProducedCapitalPath.PFHorizonEconomy ClosedProducedPath
open FactorPrices LabourAggregate LabourCorners LabourTransition IntegratedFinite

/-! ## Derived output -/

section Output

variable {H : Type*} [Fintype H]
variable {μ m φ : H → ℝ} {A α : ℝ} {i0 : H}

/-- Derived output at capital `K`: technology `A K^α L^(1-α)` with equilibrium labour
`L = Leq K`. -/
def Yd (μ m φ : H → ℝ) (A α K : ℝ) : ℝ := output A α K (Leq μ m φ A α K)

theorem Yd_pos (Hl : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) : 0 < Yd μ m φ A α K :=
  output_pos Hl.hA hK (Leq_spec Hl hK).1

theorem Yd_mono (Hl : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ ≤ K₂) :
    Yd μ m φ A α K₁ ≤ Yd μ m φ A α K₂ :=
  output_mono Hl h₁ h12 (Leq_spec Hl h₁).1 (Leq_mono Hl h₁ h12)

theorem Yd_strictMono (Hl : Hyp μ m φ A α i0) {K₁ K₂ : ℝ} (h₁ : 0 < K₁) (h12 : K₁ < K₂) :
    Yd μ m φ A α K₁ < Yd μ m φ A α K₂ := by
  have h₂ : 0 < K₂ := lt_trans h₁ h12
  have hL1 := (Leq_spec Hl h₁).1
  have hstep : output A α K₁ (Leq μ m φ A α K₁) < output A α K₂ (Leq μ m φ A α K₁) := by
    unfold output
    have hp : K₁ ^ α < K₂ ^ α := Real.rpow_lt_rpow h₁.le h12 Hl.hα
    have hl : 0 < Leq μ m φ A α K₁ ^ (1 - α) := Real.rpow_pos_of_pos hL1 _
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp Hl.hA) hl
  have hrest : output A α K₂ (Leq μ m φ A α K₁) ≤ output A α K₂ (Leq μ m φ A α K₂) :=
    output_mono Hl h₂ le_rfl hL1 (Leq_mono Hl h₁ h12.le)
  exact lt_of_lt_of_le hstep hrest

theorem Yd_continuousAt (Hl : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    ContinuousAt (Yd μ m φ A α) K := by
  have hL := Leq_continuousAt Hl hK
  show ContinuousAt (fun x => A * x ^ α * Leq μ m φ A α x ^ (1 - α)) K
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const K α (Or.inl hK.ne'))).mul
    (hL.rpow_const (Or.inr (by linarith [Hl.hα1])))

theorem Yd_continuousOn (Hl : Hyp μ m φ A α i0) : ContinuousOn (Yd μ m φ A α) (Ioi 0) :=
  fun _ hK => (Yd_continuousAt Hl (Set.mem_Ioi.mp hK)).continuousWithinAt

/-- Paying labour and capital their marginal products at equilibrium labour uses all derived
output. -/
theorem Yd_euler (Hl : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    wage A α K (Leq μ m φ A α K) * Leq μ m φ A α K + rent A α K (Leq μ m φ A α K) * K =
      Yd μ m φ A α K :=
  euler A α K _ hK (Leq_spec Hl hK).1

/-- The labour behind derived output clears the labour market at the marginal-product wage. -/
theorem Yd_labour_clears (Hl : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) :
    0 < Leq μ m φ A α K ∧
      Leq μ m φ A α K = Lsup μ m φ (wage A α K (Leq μ m φ A α K)) :=
  Leq_spec Hl hK

end Output

/-! ## Derived capacity sets -/

/-- How derived output is split: shares of enterprises and composition in goods. -/
structure Recipe (J G : Type*) [Fintype J] [Fintype G] where
  σ : J → ℝ
  σ_nonneg : ∀ j, 0 ≤ σ j
  σ_sum : ∑ j, σ j = 1
  v : G → ℝ
  v_pos : ∀ g, 0 < v g
  v_sum : ∑ g, v g = 1

variable {J G : Type*} [Fintype J] [Fintype G]

/-- The capacity of enterprise `j` when aggregate output is `Yb`: every bundle between `0` and
`σ j Yb v`. -/
def cap (R : Recipe J G) (Yb : ℝ) (j : J) : Set (G → ℝ) :=
  {y | ∀ g, 0 ≤ y g ∧ y g ≤ R.σ j * Yb * R.v g}

/-- The top corner of the capacity box. -/
def top (R : Recipe J G) (Yb : ℝ) (j : J) : G → ℝ := fun g => R.σ j * Yb * R.v g

theorem cap_eq_pi (R : Recipe J G) (Yb : ℝ) (j : J) :
    cap R Yb j = Set.univ.pi (fun g => Icc 0 (R.σ j * Yb * R.v g)) := by
  ext y
  simp only [cap, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]

theorem cap_compact (R : Recipe J G) (Yb : ℝ) (j : J) : IsCompact (cap R Yb j) := by
  rw [cap_eq_pi]
  exact isCompact_univ_pi fun g => isCompact_Icc

theorem cap_convex (R : Recipe J G) (Yb : ℝ) (j : J) : Convex ℝ (cap R Yb j) := by
  intro x hx y hy a b ha hb hab g
  have hxg := hx g
  have hyg := hy g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [hxg.1, hyg.1]
  · nlinarith [hxg.2, hyg.2]

theorem top_nonneg (R : Recipe J G) {Yb : ℝ} (hYb : 0 ≤ Yb) (j : J) (g : G) :
    0 ≤ top R Yb j g :=
  mul_nonneg (mul_nonneg (R.σ_nonneg j) hYb) (R.v_pos g).le

theorem zero_mem_cap (R : Recipe J G) {Yb : ℝ} (hYb : 0 ≤ Yb) (j : J) :
    (0 : G → ℝ) ∈ cap R Yb j :=
  fun g => ⟨le_rfl, top_nonneg R hYb j g⟩

theorem cap_nonneg (R : Recipe J G) (Yb : ℝ) (j : J) : ∀ y ∈ cap R Yb j, ∀ g, 0 ≤ y g :=
  fun _ hy g => (hy g).1

theorem top_mem (R : Recipe J G) {Yb : ℝ} (hYb : 0 ≤ Yb) (j : J) : top R Yb j ∈ cap R Yb j :=
  fun g => ⟨top_nonneg R hYb j g, le_rfl⟩

/-- Some enterprise has a strictly positive share. -/
theorem exists_pos_share (R : Recipe J G) : ∃ j, 0 < R.σ j := by
  by_contra h
  push Not at h
  have : ∑ j, R.σ j ≤ 0 := Finset.sum_nonpos fun j _ => h j
  rw [R.σ_sum] at this
  linarith

/-- **Survival.** With positive aggregate output some enterprise can produce a strictly positive
amount of every good. -/
theorem survival (R : Recipe J G) {Yb : ℝ} (hYb : 0 < Yb) :
    ∃ j, ∃ y' ∈ cap R Yb j, ∀ g, 0 < y' g := by
  obtain ⟨j, hj⟩ := exists_pos_share R
  exact ⟨j, top R Yb j, top_mem R hYb.le j,
    fun g => mul_pos (mul_pos hj hYb) (R.v_pos g)⟩

/-- **Total capacity is derived output.** -/
theorem capacity_total (R : Recipe J G) (Yb : ℝ) : ∑ j, ∑ g, top R Yb j g = Yb := by
  unfold top
  have h : ∀ j, ∑ g, R.σ j * Yb * R.v g = R.σ j * Yb := fun j => by
    rw [← Finset.mul_sum, R.v_sum, mul_one]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_mul, R.σ_sum, one_mul]

/-- At non-negative prices the value of any capacity bundle is at most the value of the top
corner. -/
theorem val_le_top (R : Recipe J G) (Yb : ℝ) (j : J) {p : G → ℝ} (hp : ∀ g, 0 ≤ p g)
    {y : G → ℝ} (hy : y ∈ cap R Yb j) :
    MaximumTheorem.val p y ≤ MaximumTheorem.val p (top R Yb j) := by
  unfold MaximumTheorem.val
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hy g).2 (hp g)

theorem val_top (R : Recipe J G) (Yb : ℝ) (j : J) (p : G → ℝ) :
    MaximumTheorem.val p (top R Yb j) = R.σ j * Yb * ∑ g, p g * R.v g := by
  unfold MaximumTheorem.val top
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

/-! ## The Stage 874 economy with derived capacity -/

variable {I : Type*} [Fintype I] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] {T : ℕ}

/-- The Stage 874 economy `E` with its capacity sets replaced by the derived boxes at aggregate
output levels `Yb t ≥ 0`. All other primitives are those of `E`. -/
def derived (E : PFClosedEconomy I J G T) (R : Recipe J G) (Yb : Fin (T + 1) → ℝ)
    (hYb : ∀ t, 0 ≤ Yb t) : PFClosedEconomy I J G T where
  U := E.U
  U_cont := E.U_cont
  U_qc := E.U_qc
  ω := E.ω
  ω_nonneg := E.ω_nonneg
  θ₀ := E.θ₀
  θ₀_pos := E.θ₀_pos
  θ₀_sum := E.θ₀_sum
  A := E.A
  A_nonneg := E.A_nonneg
  μ := E.μ
  μ_pos := E.μ_pos
  μ_lt_one := E.μ_lt_one
  Y := fun t j => cap R (Yb t) j
  Y_compact := fun t j => cap_compact R (Yb t) j
  Y_convex := fun t j => cap_convex R (Yb t) j
  Y_zero := fun t j => zero_mem_cap R (hYb t) j
  Y_nonneg := fun t j => cap_nonneg R (Yb t) j

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem derived_Y (E : PFClosedEconomy I J G T) (R : Recipe J G) (Yb : Fin (T + 1) → ℝ)
    (hYb : ∀ t, 0 ≤ Yb t) (t : Fin (T + 1)) (j : J) :
    (derived E R Yb hYb).Y t j = cap R (Yb t) j := rfl

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Stage 874's survival hypothesis holds for the derived economy when every level is positive. -/
theorem derived_survival (E : PFClosedEconomy I J G T) (R : Recipe J G) (Yb : Fin (T + 1) → ℝ)
    (hYb : ∀ t, 0 < Yb t) :
    ∀ t, ∃ j, ∃ y' ∈ (derived E R Yb fun t => (hYb t).le).Y t j, ∀ g, 0 < y' g :=
  fun t => survival R (hYb t)

omit [Nonempty I] in
/-- **Stage 874 with capacity derived from positive output levels.** The equilibrium of Stage
874 exists; survival is no longer assumed, and every enterprise produces to capacity in value. -/
theorem level_equilibrium_exists (E : PFClosedEconomy I J G T) (R : Recipe J G)
    (Yb : Fin (T + 1) → ℝ) (hYb : ∀ t, 0 < Yb t)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c')) :
    let D := derived E R Yb fun t => (hYb t).le
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ D.Y t j ∧ ∀ y' ∈ D.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, D.cost pv y t (hh i) ≤ D.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, D.cost pv y t x' ≤ D.wealth i pv (hh, y) t) →
          D.U i x'.1 ≤ D.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, D.ω i t g) + (∑ i, D.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < D.wealth i pv (hh, y) t) ∧
      (∀ t j, val (pBlk pv t) (y t j) = R.σ j * Yb t * ∑ g, pBlk pv t g * R.v g) := by
  intro D
  obtain ⟨pv, hpv, hh, y, hY, hH, hC, hS, hW⟩ :=
    D.closed_equilibrium_exists hss (derived_survival E R Yb hYb)
  refine ⟨pv, hpv, hh, y, hY, hH, hC, hS, hW, fun t j => ?_⟩
  have hp : ∀ g, 0 ≤ pBlk pv t g := (PFClosedEconomy.blk_sum hpv t).1
  have hYt := (hY t j).1
  have h1 := val_le_top R (Yb t) j hp hYt
  have h2 := (hY t j).2 (top R (Yb t) j) (top_mem R (hYb t).le j)
  rw [← val_top R (Yb t) j]
  exact le_antisymm h1 h2

omit [Nonempty I] in
/-- **Stage 874 with output derived from technology and equilibrium labour.** For any positive
capital path `K_t`, capacity is `Ȳ_t = A K_t^α (Leq K_t)^(1-α)` split by the recipe `R`. -/
theorem derived_equilibrium_exists {H : Type*} [Fintype H] {μL m φ : H → ℝ} {A α : ℝ} {i0 : H}
    (Hl : Hyp μL m φ A α i0) (E : PFClosedEconomy I J G T) (R : Recipe J G)
    (K : Fin (T + 1) → ℝ) (hK : ∀ t, 0 < K t)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ a : ℝ, 0 < a → a < 1 → E.U i c < E.U i ((1 - a) • c + a • c')) :
    let D := derived E R (fun t => Yd μL m φ A α (K t)) fun t => (Yd_pos Hl (hK t)).le
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ D.Y t j ∧ ∀ y' ∈ D.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, D.cost pv y t (hh i) ≤ D.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, D.cost pv y t x' ≤ D.wealth i pv (hh, y) t) →
          D.U i x'.1 ≤ D.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, D.ω i t g) + (∑ i, D.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < D.wealth i pv (hh, y) t) ∧
      (∀ t j, val (pBlk pv t) (y t j) =
        R.σ j * Yd μL m φ A α (K t) * ∑ g, pBlk pv t g * R.v g) :=
  level_equilibrium_exists E R (fun t => Yd μL m φ A α (K t)) (fun t => Yd_pos Hl (hK t)) hss

omit [Nonempty I] in
/-- **The Stage 1014 integrated capital path sets capacity.** With `K_t = Kp K0 t`, the capital
of Stage 1014's unique finite equilibrium, the derived Stage 874 economy has an equilibrium. -/
theorem integrated_equilibrium_exists {H : Type*} [Fintype H] {μL m φ : H → ℝ}
    {A α s δ K0 : ℝ} {i0 : H} (Hl : Hyp μL m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0) (E : PFClosedEconomy I J G T) (R : Recipe J G)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ a : ℝ, 0 < a → a < 1 → E.U i c < E.U i ((1 - a) • c + a • c')) :
    let D := derived E R (fun t => Yd μL m φ A α (Kp μL m φ A α s δ K0 t.val))
      fun t => (Yd_pos Hl (Kp_pos Hl hs hδ hδ1 h0 t.val)).le
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ D.Y t j ∧ ∀ y' ∈ D.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, D.cost pv y t (hh i) ≤ D.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, D.cost pv y t x' ≤ D.wealth i pv (hh, y) t) →
          D.U i x'.1 ≤ D.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, D.ω i t g) + (∑ i, D.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < D.wealth i pv (hh, y) t) ∧
      (∀ t j, val (pBlk pv t) (y t j) =
        R.σ j * Yd μL m φ A α (Kp μL m φ A α s δ K0 t.val) * ∑ g, pBlk pv t g * R.v g) :=
  derived_equilibrium_exists Hl E R (fun t => Kp μL m φ A α s δ K0 t.val)
    (fun t => Kp_pos Hl hs hδ hδ1 h0 t.val) hss

end DerivedOutput

#print axioms DerivedOutput.Yd_pos
#print axioms DerivedOutput.Yd_mono
#print axioms DerivedOutput.Yd_strictMono
#print axioms DerivedOutput.Yd_continuousAt
#print axioms DerivedOutput.Yd_continuousOn
#print axioms DerivedOutput.Yd_euler
#print axioms DerivedOutput.Yd_labour_clears
#print axioms DerivedOutput.cap_eq_pi
#print axioms DerivedOutput.cap_compact
#print axioms DerivedOutput.cap_convex
#print axioms DerivedOutput.top_nonneg
#print axioms DerivedOutput.zero_mem_cap
#print axioms DerivedOutput.cap_nonneg
#print axioms DerivedOutput.top_mem
#print axioms DerivedOutput.exists_pos_share
#print axioms DerivedOutput.survival
#print axioms DerivedOutput.capacity_total
#print axioms DerivedOutput.val_le_top
#print axioms DerivedOutput.val_top
#print axioms DerivedOutput.derived_Y
#print axioms DerivedOutput.derived_survival
#print axioms DerivedOutput.level_equilibrium_exists
#print axioms DerivedOutput.derived_equilibrium_exists
#print axioms DerivedOutput.integrated_equilibrium_exists
