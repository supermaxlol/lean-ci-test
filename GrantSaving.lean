/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FixedPointTheorems.brouwer
import Mathlib
import VotedOwnership

/-!
# Saving and issuance on one path (Stage 885)

Stage 882 had households save optimally, and it had issuance with an equal grant. It did not put
the two on one path. The difficulty is that a grant is income. A household that expects grants
does not save the fraction `β` of its financial wealth. This stage handles that and then studies
the joint path of shares.

**Part A. Grants are wealth.** Let `g_t` be the grant at date `t` and `H_t` the value of future
grants, with `R H_t = g_{t+1} + H_{t+1}`. Financial wealth moves by
`W_{t+1} = R (W_t - c_t) + g_{t+1}`.
* `grant_total_wealth`: total wealth `X = W + H` moves by `X_{t+1} = R (X_t - c_t)`, with no
  grant term.
* `grant_rule_optimal`: every plan with `0 < c_t < W_t + H_t` has utility at most the saver
  value at `W_0 + H_0`. `grant_rule_value`: consuming `1 - β` of total wealth reaches it.
So the log saver saves the fraction `β` of total wealth, grants included. Stage 882's
`impatient_share_vanishes` then applies to total wealth.

**Part B. The no-debt limit must bind.** `forced_binding`: take two households following the
total-wealth rule, `k` less patient than `h`. If the value of grants to `k` stays at least a fixed
fraction `η > 0` of the total wealth of `h`, then at some date the financial wealth of `k`
(`X_k - H`) is negative. Equal grants make this the generic case. So a household that cannot
borrow against future grants cannot follow the unconstrained rule. Its borrowing limit binds.

**Part C. The joint share path.** One date of the joint path applies the patience step
`s ↦ β s / Σ β s` (the share update of Stage 882 when every household saves its rule) and then
issuance with rule `λ`.
* `jointStep_simplex`, `jointPath_simplex`: shares stay a distribution.
* `joint_floor`: from date one on, every household holds at least `(1 - λ) γ / n / (1 + γ)`.
* `stationary_exists`: for `0 ≤ λ ≤ 1`, a stationary distribution of shares exists (Brouwer on
  the simplex), and every household holds at least the floor in it. With `λ < 1` and `γ > 0`
  the floor is positive, so no household vanishes in the long run, whatever its patience.
  Compare Stage 884, where `λ = 1` and impatient households vanish.

**Not claimed.** The joint path with the borrowing limit binding (Part C uses the unconstrained
patience step), uniqueness of the stationary distribution, and convergence to it.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace GrantSaving
open VotedOwnership

/-! ## Part A. Grants are wealth -/

theorem grant_total_wealth (R : ℝ) (g H W c : ℕ → ℝ) (hH : ∀ t, R * H t = g (t + 1) + H (t + 1))
    (hW : ∀ t, W (t + 1) = R * (W t - c t) + g (t + 1)) (t : ℕ) :
    W (t + 1) + H (t + 1) = R * ((W t + H t) - c t) := by
  linear_combination hW t - hH t

theorem grant_rule_optimal (β R : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R)
    (g H W c : ℕ → ℝ) (hH : ∀ t, R * H t = g (t + 1) + H (t + 1))
    (hW : ∀ t, W (t + 1) = R * (W t - c t) + g (t + 1))
    (hc : ∀ t, 0 < c t) (hcX : ∀ t, c t < W t + H t) (U : ℝ)
    (hU : Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t * Real.log (c t)) atTop (𝓝 U)) :
    U ≤ BellmanContraction.saverValue β R (W 0 + H 0) :=
  SaverOptimalityAll.rule_optimal_all β R hβ hβ1 hR c (fun t => W t + H t) hc hcX
    (fun t => grant_total_wealth R g H W c hH hW t) U hU

theorem grant_rule_value (β R X0 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R) (hX0 : 0 < X0) :
    Tendsto (fun T : ℕ => ∑ t ∈ range T, β ^ t * Real.log ((1 - β) * ((β * R) ^ t * X0)))
      atTop (𝓝 (BellmanContraction.saverValue β R X0)) :=
  SaverOptimality.rule_value β R X0 hβ hβ1 hR hX0

/-! ## Part B. The no-debt limit must bind -/

theorem forced_binding (βk βh R Xk0 Xh0 η : ℝ) (H : ℕ → ℝ) (hR : 0 < R) (hk : 0 < βk)
    (hkh : βk < βh) (hXk : 0 < Xk0) (hXh : 0 < Xh0) (hη : 0 < η)
    (hH : ∀ t, η * rulePath βh R Xh0 t ≤ H t) :
    ∃ t, rulePath βk R Xk0 t - H t < 0 := by
  have hh : 0 < βh := hk.trans hkh
  have hq0 : 0 ≤ βk / βh := (div_pos hk hh).le
  have hq1 : βk / βh < 1 := (div_lt_one hh).2 hkh
  have hlim : Tendsto (fun t : ℕ => (βk / βh) ^ t * (Xk0 / Xh0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (Xk0 / Xh0)
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨t, ?_⟩
  have hhne : βh ^ t ≠ 0 := (pow_pos hh t).ne'
  have hXne : Xh0 ≠ 0 := hXh.ne'
  have hid : rulePath βk R Xk0 t = (βk / βh) ^ t * (Xk0 / Xh0) * rulePath βh R Xh0 t := by
    unfold rulePath
    rw [mul_pow, mul_pow, div_pow]
    field_simp
  have hp : 0 < rulePath βh R Xh0 t := mul_pos (pow_pos (mul_pos hh hR) t) hXh
  have := mul_lt_mul_of_pos_right ht hp
  linarith [hH t]

/-! ## Part C. The joint share path -/

variable {I : Type*} [Fintype I]

/-- Share update when every household saves the fraction `β` of its wealth. -/
def patienceStep (β s : I → ℝ) : I → ℝ := fun i => β i * s i / ∑ j, β j * s j

/-- One date of the joint path: saving, then issuance. -/
def jointStep (γ lam : ℝ) (β s : I → ℝ) : I → ℝ := issue γ lam (patienceStep β s)

def jointPath (γ lam : ℝ) (β s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => jointStep γ lam β (jointPath γ lam β s0 t)

theorem weight_pos (β s : I → ℝ) (hβ : ∀ j, 0 < β j) (hs : Simplex s) :
    0 < ∑ j, β j * s j := by
  have h0 : ∀ j ∈ (univ : Finset I), 0 ≤ β j * s j := fun j _ => mul_nonneg (hβ j).le (hs.1 j)
  rcases (sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have hs0 : ∀ j, s j = 0 := fun j => by
      rcases mul_eq_zero.1 (hz j (mem_univ j)) with h1 | h1
      · exact absurd h1 (hβ j).ne'
      · exact h1
    have := hs.2
    simp [hs0] at this

theorem patienceStep_simplex (β s : I → ℝ) (hβ : ∀ j, 0 < β j) (hs : Simplex s) :
    Simplex (patienceStep β s) := by
  have hB := weight_pos β s hβ hs
  refine ⟨fun i => div_nonneg (mul_nonneg (hβ i).le (hs.1 i)) hB.le, ?_⟩
  unfold patienceStep
  rw [← sum_div, div_self hB.ne']

theorem jointStep_simplex [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) : Simplex (jointStep γ lam β s) :=
  issue_simplex γ lam _ hγ hl0 hl1 (patienceStep_simplex β s hβ hs)

theorem jointPath_simplex [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0) (t : ℕ) :
    Simplex (jointPath γ lam β s0 t) := by
  induction t with
  | zero => exact hs0
  | succ t ih => exact jointStep_simplex γ lam β _ hγ hl0 hl1 hβ ih

theorem joint_floor [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0) (t : ℕ) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ jointPath γ lam β s0 (t + 1) i :=
  equal_part_floor γ lam _ hγ hl0
    (patienceStep_simplex β _ hβ (jointPath_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t)).1 i

/-- **A stationary distribution of shares exists**, and in it every household holds at least
the equal-grant floor. -/
theorem stationary_exists [Nonempty I] (γ lam : ℝ) (β : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ j, 0 < β j) :
    ∃ s : I → ℝ, Simplex s ∧ jointStep γ lam β s = s ∧
      ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ s i := by
  have hn := card_pos_real (I := I)
  let S : Set (I → ℝ) := {s | Simplex s}
  have hclosed : IsClosed S := by
    have e : S = (⋂ i, {s : I → ℝ | 0 ≤ s i}) ∩ {s | ∑ i, s i = 1} := by
      ext s
      simp [S, Simplex]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hsub : S ⊆ Set.Icc (0 : I → ℝ) 1 := by
    intro s hs
    refine ⟨fun i => hs.1 i, fun i => ?_⟩
    have := single_le_sum (fun j _ => hs.1 j) (mem_univ i)
    rw [hs.2] at this
    exact this
  have hcomp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    show Simplex (a • x + b • y)
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2]
      linarith
  have hu : Simplex (fun _ : I => 1 / (Fintype.card I : ℝ)) := by
    refine ⟨fun _ => div_nonneg zero_le_one hn.le, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hBc : Continuous (fun s : I → ℝ => ∑ j, β j * s j) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hFc : ContinuousOn (jointStep γ lam β) S := by
    refine continuousOn_pi.2 fun i => ?_
    unfold jointStep issue patienceStep
    exact ((continuousOn_const.mul ((continuous_const.mul (continuous_apply i)).continuousOn.div
      hBc.continuousOn fun s hs => (weight_pos β s hβ hs).ne')).add continuousOn_const).div_const _
  have hmaps : ∀ s ∈ S, jointStep γ lam β s ∈ S := fun s hs =>
    jointStep_simplex γ lam β s hγ hl0 hl1 hβ hs
  let f : C(S, S) := ⟨fun p => ⟨jointStep γ lam β p.1, hmaps p.1 p.2⟩,
    hFc.domRestrict.subtype_mk _⟩
  obtain ⟨p, hp⟩ := brouwer_fixed_point S hconv hcomp ⟨_, hu⟩ f
  have hfix : jointStep γ lam β p.1 = p.1 := congrArg Subtype.val hp
  refine ⟨p.1, p.2, hfix, fun i => ?_⟩
  rw [← hfix]
  exact equal_part_floor γ lam _ hγ hl0 (patienceStep_simplex β _ hβ p.2).1 i

theorem stationary_floor_pos [Nonempty I] (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) :
    0 < (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
  div_pos (div_pos (mul_pos (by linarith) hγ) (card_pos_real (I := I))) (by linarith)

end GrantSaving

end

#print axioms GrantSaving.grant_total_wealth
#print axioms GrantSaving.grant_rule_optimal
#print axioms GrantSaving.grant_rule_value
#print axioms GrantSaving.forced_binding
#print axioms GrantSaving.weight_pos
#print axioms GrantSaving.patienceStep_simplex
#print axioms GrantSaving.jointStep_simplex
#print axioms GrantSaving.jointPath_simplex
#print axioms GrantSaving.joint_floor
#print axioms GrantSaving.stationary_exists
#print axioms GrantSaving.stationary_floor_pos
