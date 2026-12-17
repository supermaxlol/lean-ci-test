/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ReproductionBridge
import HouseholdSaving

/-!
# The infinite-horizon equilibrium path is the reproduction path (Stage 1109)

Stage 1019 (`ReproductionBridge`) showed that a Stage 1015 stationary state is a Stage 876
reproduction when `s < 1`, that Stage 876's ownership prices apply when `s ≤ α`, and that
`β (1 + π) = 1` at the patient share `s*`. Stage 1106 (`HouseholdSaving`) showed that the saving
share is pinned at `s*` by the holders' Euler condition and that the constant plan is optimal
for a household facing a constant gross return `R` with `β R = 1`.

This stage puts the pieces together on the infinite horizon. At `s = s*` the conditions of
Stage 1019 hold by themselves (`sstar_lt_alpha`, `sstar_lt_one`), so no extra assumption on `s` is
needed. The stationary state exists and is unique (Stage 1015), and at it:

**Results.**
* `sstar_lt_alpha`, `sstar_lt_one`: `s* < α < 1` whenever `β < 1`.
* `holders_euler`: the stationary gross return `R = 1 - δ + r` satisfies `β R = 1`.
* `holders_optimal`: every household, from any non-negative wealth, finds the constant plan
  optimal against every feasible alternative plan (Stage 1106's `constant_plan_optimal`).
* `reproduction_path`: the constant path of the gross stock solves Stage 876's reproduction
  `x_t = A x_t + C` at every date, and is the only non-negative solution date by date.
* `reproduction_equilibrium`: there is exactly one stationary state at `s*`; it is a Stage 876
  reproduction with positive consumption, Stage 876's ownership prices exist with `π ≥ 0`, and
  `β (1 + π) = 1`.
* `impatient_share_NEGATIVE` (NEGATIVE): without `β < 1`, `s*` can exceed one. Positive
  consumption at `s*` then fails.

Status: **PARTIAL.**

**What this closes.** Stage 877's open item, read on the infinite horizon: the equilibrium path
of the produced-capital economy at the patient share is the Stage 876 reproduction path, with
prices, ownership return and household choices all consistent.

**Built on.** Stage 1015 (`IntegratedStationary.exists_unique`, `sstar_intensity`), Stage 1019
(`stationary_reproduction`, `ownership_prices_apply`, `pi_nonneg_iff`, `pi_sstar`), Stage 1106
(`saving_pinned`, `constant_plan_optimal`), Stage 1009 (`LabourConverge.sstar`), Stage 1005 (`prices_pos`), Stage 875
(`HawkinsSimon.leontief_unique`, through Stage 1019).

**Not claimed here.** The finite-horizon Stage 874 allocation is not shown to equal the
reproduction path. Stage 874 has a zero terminal share price, so its allocation cannot be
constant up to the last date. Convergence from a non-stationary start is not claimed.
-/

noncomputable section
open scoped BigOperators
open Filter Topology Finset

namespace ReproductionEquilibrium

open FactorPrices LabourAggregate LabourCorners LabourTransition IntegratedFinite
  IntegratedStationary ReproductionBridge

variable {I : Type*} [Fintype I]
variable {μ m φ κ : I → ℝ} {A α δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

/-- The patient saving share is below the capital share. -/
theorem sstar_lt_alpha {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    LabourConverge.sstar α β δ < α := by
  unfold LabourConverge.sstar
  have hd : 0 < 1 - β * (1 - δ) := by nlinarith
  rw [div_lt_iff₀ hd]
  nlinarith

/-- The patient saving share is below one. -/
theorem sstar_lt_one {α β δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) : LabourConverge.sstar α β δ < 1 :=
  (sstar_lt_alpha hα hβ hβ1 hδ).trans hα1

/-- **The holders' Euler condition.** At `s*`, `β (1 - δ + r) = 1`. -/
theorem holders_euler (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x) :
    β * (1 - δ + r) = 1 :=
  (sstar_intensity H hβ hβ1 hδ S).2.2

theorem wage_pos (H : Hyp μ m φ A α i0) {s : ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) : 0 < w := by
  rw [S.wage_eq]
  exact (prices_pos A α K L H.hα H.hα1 H.hA S.K_pos S.L_pos).1

/-- **Every household's constant plan is optimal at the stationary prices.** -/
theorem holders_optimal (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x)
    {ψ a0 : ℝ} (hψ : 0 < ψ) (ha0 : 0 ≤ a0) (ℓ' a' : ℕ → ℝ) (h0 : a' 0 = a0)
    (ha' : ∀ t, 0 ≤ a' t) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc' : ∀ t, 0 < HouseholdPlan.cons (fun _ => 1 - δ + r) (fun _ => w) ℓ' a' t) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      HouseholdPlan.period ψ (fun _ => 1 - δ + r) (fun _ => w)
        (fun _ => HouseholdSaving.hoursAt (1 - δ + r) w ψ a0) (fun _ => a0) t) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      HouseholdPlan.period ψ (fun _ => 1 - δ + r) (fun _ => w) ℓ' a' t) atTop (𝓝 U')) :
    U' ≤ U :=
  HouseholdSaving.constant_plan_optimal hβ hβ1 hψ (wage_pos H S) (holders_euler H hβ hβ1 hδ S)
    ha0 ℓ' a' h0 ha' hℓ' hc' U U' hU hU'

/-- **The reproduction path.** At `s*` the constant gross stock reproduces consumption at every
date, and at every date it is the only non-negative reproducing stock. -/
theorem reproduction_path (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x) :
    let a := acoef A α δ K L
    let C : Unit → ℝ := fun _ => (1 - LabourConverge.sstar α β δ) * output A α K L
    let path : ℕ → Unit → ℝ := fun _ _ => gross A α δ K L
    ∀ t, (∀ g, 0 ≤ path t g) ∧
      (∀ g, path t g = SelfReproduction.mulVec (fun _ _ => a) (path t) g + C g) ∧
      ∀ y : Unit → ℝ, (∀ g, 0 ≤ y g) →
        (∀ g, y g = SelfReproduction.mulVec (fun _ _ => a) y g + C g) → y = path t := by
  intro a C path t
  have R := stationary_reproduction H hδ1 (sstar_lt_one H.hα H.hα1 hβ hβ1 hδ) S
  exact ⟨R.2.1, R.2.2.1, R.2.2.2.2.2⟩

/-- **The infinite-horizon equilibrium is the reproduction.** There is exactly one stationary
state at `s*`. It is a Stage 876 reproduction with positive consumption, Stage 876's ownership
prices exist at a non-negative ownership return, and `β (1 + π) = 1`. -/
theorem reproduction_equilibrium [Nonempty I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) :
    ∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ,
      IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x ∧
      SelfReproduction.Productive (fun _ _ : Unit => acoef A α δ K L) ∧
      0 < (1 - LabourConverge.sstar α β δ) * output A α K L ∧
      (∃ p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
        ∀ j, p j = (1 + (r - δ)) * SelfReproduction.vecMul p (fun _ _ => acoef A α δ K L) j +
          w * (fun _ => lcoef A α δ K L) j) ∧
      0 ≤ r - δ ∧ β * (1 + (r - δ)) = 1 ∧
      ∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' : I → ℝ,
        IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K' L' w' r' γ' ℓ' x' →
          K = K' ∧ L = L' ∧ w = w' ∧ r = r' := by
  have hs := LabourConverge.sstar_pos H.hα hβ hβ1 hδ
  have hsα := (sstar_lt_alpha H.hα hβ hβ1 hδ).le
  have hs1 := sstar_lt_one H.hα H.hα1 hβ hβ1 hδ
  obtain ⟨⟨K, L, w, r, γ, ℓ, x, S⟩, U⟩ := exists_unique H hs hδ hδ1 hl0 hl1 hκ
  have hY := output_pos (α := α) H.hA S.K_pos S.L_pos
  refine ⟨K, L, w, r, γ, ℓ, x, S, (stationary_reproduction H hδ1.le hs1 S).1,
    mul_pos (by linarith) hY, ownership_prices_apply H hs hδ hδ1.le hsα S,
    (pi_nonneg_iff hs hδ S).2 hsα, pi_sstar H hβ hβ1 hδ S, ?_⟩
  intro K' L' w' r' γ' ℓ' x' S'
  obtain ⟨h1, h2, h3, h4, -⟩ := U K L w r γ K' L' w' r' γ' ℓ x ℓ' x' S S'
  exact ⟨h1, h2, h3, h4⟩

/-- NEGATIVE. Drop `β < 1` in `sstar_lt_alpha` and `reproduction_equilibrium`.
Take `α = δ = 1 / 2` and `β = 3 / 2`. Then `s* = 3 / 2`.
It is not below `α`. At unit output, consumption `(1 - s*)` times output is negative. -/
theorem impatient_share_NEGATIVE :
    ¬ (3 / 2 : ℝ) < 1 ∧
      LabourConverge.sstar (1 / 2) (3 / 2) (1 / 2) = 3 / 2 ∧
      ¬ LabourConverge.sstar (1 / 2 : ℝ) (3 / 2) (1 / 2) < 1 / 2 ∧
      ¬ 0 < (1 - LabourConverge.sstar (1 / 2 : ℝ) (3 / 2) (1 / 2)) *
        output 1 (1 / 2) 1 1 := by
  have hs : LabourConverge.sstar (1 / 2 : ℝ) (3 / 2) (1 / 2) = 3 / 2 := by
    unfold LabourConverge.sstar
    norm_num
  refine ⟨by norm_num, hs, by rw [hs]; norm_num, ?_⟩
  rw [hs]
  norm_num [output]

end ReproductionEquilibrium

#print axioms ReproductionEquilibrium.impatient_share_NEGATIVE
#print axioms ReproductionEquilibrium.sstar_lt_alpha
#print axioms ReproductionEquilibrium.holders_optimal
#print axioms ReproductionEquilibrium.reproduction_path
#print axioms ReproductionEquilibrium.reproduction_equilibrium
