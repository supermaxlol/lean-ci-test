/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IntegratedStationary
import ManySaverUnequal
import ManySaverBounds
import GoldenCompare
import RamseyDecentral

/-!
# Welfare and distribution in the integrated economy (Stage 1017)

Setting of Stage 1015: a stationary equilibrium `(K, L, w, r, γ, ℓ, x)` of the integrated
economy with constant saving share `s`, `0 < δ < 1`, fractions `κ_i > 0`, `0 ≤ λ < 1`. Write
`n` for the number of household types. By Stage 1015 the shares `x` are the stationary split of
the many-saver map at `γ* = δ / (1 - δ)`, so the distribution results of Stages 970-973 apply.

**Distribution of ownership.**

* `share_order`, `share_equal`: more patient savers own strictly more: `κ_i < κ_j` gives
  `x_i < x_j`, and equal fractions give equal shares (Stage 970).
* `floor_value`, `share_floor`, `share_pos`: every share is at least `(1 - λ) δ / n`, so no
  household owns nothing. The floor rises with the grant fraction `1 - λ` and with
  depreciation: replacement investment is what the grant is paid from.
* `ceiling_value`, `share_ceiling`: every share is at most `1 - (1 - λ) δ (1 - 1/n)`, so with at
  least two types no household owns everything (Stage 973).
* `above_average`, `below_average`: a type whose `κ_i` is at least the saving mass `Σ κ_k x_k`
  owns at least `1/n`, one at most the mass owns at most `1/n` (Stage 970).
* `unequal`: if two fractions differ, some share is above `1/n` and some below (Stage 971);
  `uniform`: if all are equal, every share is `1/n`.

**Distribution of income.**

* `income_exhaust`: dividends `x_i r K` and wages `w L` add up to output.
* `factor_shares`: dividends are the share `α` of output and wages `1 - α`.
* `dividend_order`, `dividend_floor`: dividends inherit the order and the floor of the shares.
* `consumption_eq`: aggregate consumption is `Y - δ K = (1 - s) Y`.

**Welfare, representative case** (per worker, resources `f(k) = A k^α + (1 - δ) k`, Stages
979-1002). With `s = s*` the stationary intensity is `k = K*_δ` (Stage 1015), and:

* `no_overaccumulation`: `k` is strictly below the golden-rule intensity, and stationary
  consumption per worker at `k` is at most the golden-rule level (Stage 982). The economy does
  not save too much.
* `planner_optimal`: from `k`, no feasible per-worker path with positive capital and
  consumption and convergent discounted log utility beats staying at `k` (Stage 981).
* `decentralised`: a representative household holding `k` at the prices `R(k) = 1 - δ + r`
  and `w(k)` consumes exactly the planner's consumption, which is positive, and meets its Euler
  equation (Stage 1002). There is no interest-bearing claim in this decentralisation.

Status: **PARTIAL.** The distribution and income results are **PROVED** for the stationary
equilibrium of Stage 1015. The welfare results are **PROVED** only in the representative,
per-worker economy at `s = s*`.

**Not claimed here (OPEN).** Pareto efficiency, or any welfare ranking, of the many-household
equilibrium: the fractions `κ_i` are given, not chosen, and households' consumption is not
split by type here. Welfare along the transition. Whether the grant (`λ < 1`), which is a
transfer by Stage 1013's `grant_transfer`, raises any social welfare function. With `λ = 1`
the floor is zero and less patient households' shares vanish (Stage 1016's
`lambda_one_vanishes`; Stage 903 for a fixed issuance rate).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace IntegratedWelfare
open VotedOwnership ConstrainedShares FactorPrices LabourCorners LabourTransition
  LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite IntegratedStationary
  ManySaverReduce ModifiedGoldenRule DepreciationGolden

variable {I : Type*} [Fintype I] [Nonempty I]
variable {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

/-! ## Distribution of ownership -/

omit [Nonempty I] in
theorem fixed (hδ1 : δ < 1) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    stepK (δ / (1 - δ)) lam κ x = x :=
  (shares_manySaver hδ1 S).2

/-- **More patient savers own more.** -/
theorem share_order (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i j : I)
    (hij : κ i < κ j) : x i < x j :=
  ManySaverOrder.order _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex (fixed hδ1 S) i j
    hij

theorem share_equal (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i j : I)
    (hij : κ i = κ j) : x i = x j :=
  ManySaverOrder.equal_save _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) i j hij

omit [Nonempty I] in
theorem floor_value (δ lam : ℝ) (hδ1 : δ < 1) :
    (1 - lam) * (δ / (1 - δ)) / (Fintype.card I : ℝ) / (1 + δ / (1 - δ)) =
      (1 - lam) * δ / (Fintype.card I : ℝ) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : 1 + δ / (1 - δ) = 1 / (1 - δ) := by field_simp; ring
  rw [h2]
  field_simp

/-- **Nobody owns nothing: every share is at least `(1 - λ) δ / n`.** -/
theorem share_floor (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i : I) :
    (1 - lam) * δ / (Fintype.card I : ℝ) ≤ x i := by
  rw [← floor_value δ lam hδ1]
  exact ManySaverOrder.floor _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) i

theorem share_pos (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i : I) :
    0 < x i := by
  have hn := card_pos_real (I := I)
  have : 0 < (1 - lam) * δ / (Fintype.card I : ℝ) := div_pos (mul_pos (by linarith) hδ) hn
  exact this.trans_le (share_floor hδ hδ1 hl0 hl1 hκ S i)

omit [Nonempty I] in
theorem ceiling_value (δ lam : ℝ) (hδ1 : δ < 1) :
    (1 + lam * (δ / (1 - δ)) + (1 - lam) * (δ / (1 - δ)) / (Fintype.card I : ℝ)) /
        (1 + δ / (1 - δ)) =
      1 - (1 - lam) * δ * (1 - 1 / (Fintype.card I : ℝ)) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : 1 + δ / (1 - δ) = 1 / (1 - δ) := by field_simp; ring
  rw [h2, div_div_eq_mul_div, div_one]
  field_simp
  ring

/-- **Nobody owns everything.** -/
theorem share_ceiling (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i : I) :
    x i ≤ 1 - (1 - lam) * δ * (1 - 1 / (Fintype.card I : ℝ)) := by
  rw [← ceiling_value δ lam hδ1]
  exact ManySaverBounds.ceiling _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) i

theorem above_average (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i : I)
    (hi : ∑ k, κ k * x k ≤ κ i) : 1 / (Fintype.card I : ℝ) ≤ x i :=
  ManySaverOrder.above_avg _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) i hi

theorem below_average (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i : I)
    (hi : κ i ≤ ∑ k, κ k * x k) : x i ≤ 1 / (Fintype.card I : ℝ) :=
  ManySaverOrder.below_avg _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) i hi

/-- **Different patience means unequal ownership.** -/
theorem unequal (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (i j : I)
    (hij : κ i < κ j) :
    (∃ k, 1 / (Fintype.card I : ℝ) < x k) ∧ ∃ k, x k < 1 / (Fintype.card I : ℝ) :=
  ⟨ManySaverUnequal.exists_above _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
      (fixed hδ1 S) i j hij,
    ManySaverUnequal.exists_below _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
      (fixed hδ1 S) i j hij⟩

theorem uniform (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (hκc : ∀ i j, κ i = κ j) (i : I) : x i = 1 / (Fintype.card I : ℝ) :=
  ManySaverUnequal.uniform _ lam κ x (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ S.simplex
    (fixed hδ1 S) hκc i

/-! ## Distribution of income -/

omit [Nonempty I] in
/-- **Dividends plus wages are output.** -/
theorem income_exhaust (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    ∑ i, x i * (r * K) + w * L = output A α K L := by
  rw [← sum_mul, S.simplex.2, one_mul, S.rent_eq, S.wage_eq]
  have := euler A α K L S.K_pos S.L_pos
  linarith

omit [Nonempty I] in
/-- **Factor shares: dividends are `α Y`, wages `(1 - α) Y`.** -/
theorem factor_shares (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    ∑ i, x i * (r * K) = α * output A α K L ∧ w * L = (1 - α) * output A α K L := by
  rw [← sum_mul, S.simplex.2, one_mul, S.rent_eq, S.wage_eq]
  exact ⟨rent_mul A α K L S.K_pos, wage_mul A α K L S.L_pos⟩

theorem dividend_order (H : Hyp μ m φ A α i0) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (i j : I) (hij : κ i < κ j) : x i * (r * K) < x j * (r * K) := by
  have hr : 0 < r := by
    rw [S.rent_eq]
    exact (prices_pos A α K L H.hα H.hα1 H.hA S.K_pos S.L_pos).2
  exact mul_lt_mul_of_pos_right (share_order hδ hδ1 hl0 hl1 hκ S i j hij) (mul_pos hr S.K_pos)

theorem dividend_floor (H : Hyp μ m φ A α i0) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x)
    (i : I) : (1 - lam) * δ / (Fintype.card I : ℝ) * (r * K) ≤ x i * (r * K) := by
  have hr : 0 < r := by
    rw [S.rent_eq]
    exact (prices_pos A α K L H.hα H.hα1 H.hA S.K_pos S.L_pos).2
  exact mul_le_mul_of_nonneg_right (share_floor hδ hδ1 hl0 hl1 hκ S i) (mul_pos hr S.K_pos).le

omit [Nonempty I] in
/-- **Aggregate consumption.** -/
theorem consumption_eq (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    output A α K L - δ * K = (1 - s) * output A α K L := by
  have := (invest_stationary S).2
  linarith

/-! ## Welfare in the representative case -/

omit [Nonempty I] in
/-- **No over-accumulation.** -/
theorem no_overaccumulation (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) :
    K / L < GoldenCompare.kgold α A δ ∧
      A * (K / L) ^ α - δ * (K / L) ≤
        A * GoldenCompare.kgold α A δ ^ α - δ * GoldenCompare.kgold α A δ := by
  rw [(sstar_intensity H hβ hβ1 hδ S).1]
  exact ⟨GoldenCompare.below_golden α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ,
    GoldenCompare.cons_below_golden α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ⟩

omit [Nonempty I] in
/-- **The stationary intensity is the planner's optimum from itself.** -/
theorem planner_optimal (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x)
    (kk : ℕ → ℝ) (hkk0 : kk 0 = K / L) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < RamseySufficient.cons α A δ kk t) (U' : ℝ)
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (RamseySufficient.cons α A δ kk t))
      atTop (𝓝 U')) :
    U' ≤ Real.log (RamseyConcave.fK α A δ (K / L) - K / L) * (1 - β)⁻¹ := by
  have hk := (sstar_intensity H hβ hβ1 hδ S).1
  rw [hk] at hkk0 ⊢
  exact RamseyStationary.stay_optimal α A β δ kk H.hα H.hα1 H.hA hβ hβ1 hδ.le hkk0 hkk hcc U' hU'

omit [Nonempty I] in
/-- **Decentralisation at the stationary intensity.** -/
theorem decentralised (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (S : IsStationary μ m φ κ A α (sstar α β δ) δ lam K L w r γ ℓ x) (t : ℕ) :
    RamseyDecentral.hcons (fun _ => rgross α A δ (K / L)) (fun _ => WageGrant.wage α A (K / L))
        (fun _ => K / L) t = RamseyConcave.fK α A δ (K / L) - K / L ∧
      0 < RamseyConcave.fK α A δ (K / L) - K / L ∧
      β * rgross α A δ (K / L) = 1 := by
  have hk := (sstar_intensity H hβ hβ1 hδ S).1
  have hkp : 0 < K / L := div_pos S.K_pos S.L_pos
  refine ⟨?_, (ramsey_consistent H hβ hβ1 hδ S 0).2, ?_⟩
  · exact RamseyDecentral.household_cons_eq α A δ (fun _ => K / L) (fun _ => hkp) t
  · rw [hk]
    exact golden_rule_d α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le

end IntegratedWelfare

#print axioms IntegratedWelfare.fixed
#print axioms IntegratedWelfare.share_order
#print axioms IntegratedWelfare.share_equal
#print axioms IntegratedWelfare.floor_value
#print axioms IntegratedWelfare.share_floor
#print axioms IntegratedWelfare.share_pos
#print axioms IntegratedWelfare.ceiling_value
#print axioms IntegratedWelfare.share_ceiling
#print axioms IntegratedWelfare.above_average
#print axioms IntegratedWelfare.below_average
#print axioms IntegratedWelfare.unequal
#print axioms IntegratedWelfare.uniform
#print axioms IntegratedWelfare.income_exhaust
#print axioms IntegratedWelfare.factor_shares
#print axioms IntegratedWelfare.dividend_order
#print axioms IntegratedWelfare.dividend_floor
#print axioms IntegratedWelfare.consumption_eq
#print axioms IntegratedWelfare.no_overaccumulation
#print axioms IntegratedWelfare.planner_optimal
#print axioms IntegratedWelfare.decentralised
