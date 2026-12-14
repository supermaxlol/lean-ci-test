/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionPath
import EulerDirection

/-!
# Convergence to the stationary stock from below and from above (Stage 999)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, `0 < β < 1`, and `K*_δ` the
stationary stock of Stage 922.

**A monotone policy converges from either side.** Let capital follow a policy,
`k_{t+1} = g(k_t)`, where `g` is nondecreasing and continuous on `(0, ∞)`, `g(K*) = K*`,
`g(K) > K` below `K*` and `g(K) < K` above it (so `K*` is the only positive rest point).

* `step_up`, `step_down`: one step from `(0, K*]` stays in `[K, K*]`; one step from
  `[K*, ∞)` stays in `[K*, K]`.
* `below_invariant`, `above_invariant`: the whole path stays on the side where it started.
* `converge_below`: from `0 < k_0 ≤ K*` the path rises monotonically to `K*`.
* `converge_above`: from `k_0 ≥ K*` the path falls monotonically to `K*`.
* `converge`: so it converges to `K*` from every `k_0 > 0`.

**The only possible limit of an interior Euler path is `K*_δ`, for every `δ ≥ 0`.**

* `rest_point_unique`: a constant path with positive consumption that satisfies the Euler
  equation of Stage 980 sits at `K*_δ`.
* `limit_is_kstar`: if a path satisfies the Euler equation, has positive consumption,
  and converges to some `L > 0` with `f(L) - L > 0`, then `L = K*_δ`.

**Full depreciation with log utility: the optimal path meets every condition above.** For
`δ = 1` the optimal policy is `g(K) = α β A K^α` (Stages 945-948).

* `g1_fix`, `g1_mono`, `g1_strict`, `g1_up`, `g1_down`, `g1_cont`: `g` has the properties
  listed above, with `K* = K*_1`.
* `log_converge_below`, `log_converge_above`: the optimal path converges to `K*_1`,
  monotonically, from below and from above.
* `log_strict_below`: from `K_0 < K*_1` the path rises strictly and stays strictly below.
* `log_strict_above`: from `K_0 > K*_1` the path falls strictly and stays strictly above.

Status: **PARTIAL.** For `δ < 1` no optimal policy is constructed in this library: Stage 996
gives existence only for bounded utility, and Stage 997 gives the Euler equation only for
finite horizons. So the general theorem `converge` is stated for a policy with the listed
properties, and those properties are proved here only for `δ = 1` and log utility.

**Not claimed here.** That the optimal policy for `δ < 1` exists, is nondecreasing or is
continuous. That an Euler path from a given `K_0` with `δ < 1` converges (the saddle path is not
constructed). Convergence for utility other than log.
-/

noncomputable section
open Filter Topology Set

namespace RamseyConverge
open ModifiedGoldenRule DepreciationGolden RamseyConcave RamseySufficient TransitionPath
  EulerDirection

/-! ## A monotone policy with one positive rest point -/

theorem step_up (g : ℝ → ℝ) (ks : ℝ) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hup : ∀ K, 0 < K → K < ks → K < g K)
    (K : ℝ) (hK : 0 < K) (hKs : K ≤ ks) : K ≤ g K ∧ g K ≤ ks := by
  refine ⟨?_, (hmono K ks hK hKs).trans_eq hfix⟩
  rcases hKs.lt_or_eq with h | h
  · exact (hup K hK h).le
  · rw [h, hfix]

theorem step_down (g : ℝ → ℝ) (ks : ℝ) (hks : 0 < ks) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hdown : ∀ K, ks < K → g K < K)
    (K : ℝ) (hKs : ks ≤ K) : g K ≤ K ∧ ks ≤ g K := by
  refine ⟨?_, hfix.symm.le.trans (hmono ks K hks hKs)⟩
  rcases hKs.lt_or_eq with h | h
  · exact (hdown K h).le
  · rw [← h, hfix]

theorem below_invariant (g : ℝ → ℝ) (ks : ℝ) (k : ℕ → ℝ) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hup : ∀ K, 0 < K → K < ks → K < g K)
    (hstep : ∀ t, k (t + 1) = g (k t)) (h0 : 0 < k 0) (h0s : k 0 ≤ ks) :
    ∀ t, 0 < k t ∧ k t ≤ ks := by
  intro t
  induction t with
  | zero => exact ⟨h0, h0s⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := step_up g ks hfix hmono hup (k t) ih.1 ih.2
    rw [hstep t]
    exact ⟨lt_of_lt_of_le ih.1 h1, h2⟩

theorem above_invariant (g : ℝ → ℝ) (ks : ℝ) (k : ℕ → ℝ) (hks : 0 < ks) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hdown : ∀ K, ks < K → g K < K)
    (hstep : ∀ t, k (t + 1) = g (k t)) (h0s : ks ≤ k 0) :
    ∀ t, ks ≤ k t := by
  intro t
  induction t with
  | zero => exact h0s
  | succ t ih =>
    rw [hstep t]
    exact (step_down g ks hks hfix hmono hdown (k t) ih).2

/-- **From below, the path rises monotonically to `K*`.** -/
theorem converge_below (g : ℝ → ℝ) (ks : ℝ) (k : ℕ → ℝ) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hup : ∀ K, 0 < K → K < ks → K < g K)
    (hcont : ∀ K, 0 < K → ContinuousAt g K) (hstep : ∀ t, k (t + 1) = g (k t))
    (h0 : 0 < k 0) (h0s : k 0 ≤ ks) :
    Monotone k ∧ Tendsto k atTop (𝓝 ks) := by
  have hinv := below_invariant g ks k hfix hmono hup hstep h0 h0s
  have hm : Monotone k := monotone_nat_of_le_succ fun t => by
    rw [hstep t]
    exact (step_up g ks hfix hmono hup (k t) (hinv t).1 (hinv t).2).1
  have hb : BddAbove (range k) := ⟨ks, by rintro _ ⟨t, rfl⟩; exact (hinv t).2⟩
  have hL : Tendsto k atTop (𝓝 (⨆ t, k t)) := tendsto_atTop_ciSup hm hb
  have hL0 : 0 < ⨆ t, k t := lt_of_lt_of_le h0 (le_ciSup hb 0)
  have hLs : (⨆ t, k t) ≤ ks := ciSup_le fun t => (hinv t).2
  have hg : Tendsto (fun t => g (k t)) atTop (𝓝 (g (⨆ t, k t))) :=
    (hcont _ hL0).tendsto.comp hL
  have hshift : Tendsto (fun t => k (t + 1)) atTop (𝓝 (⨆ t, k t)) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hfixL : g (⨆ t, k t) = ⨆ t, k t :=
    tendsto_nhds_unique hg (hshift.congr fun t => hstep t)
  have hLeq : (⨆ t, k t) = ks := by
    rcases hLs.lt_or_eq with h | h
    · exact absurd hfixL (ne_of_gt (hup _ hL0 h))
    · exact h
  rw [hLeq] at hL
  exact ⟨hm, hL⟩

/-- **From above, the path falls monotonically to `K*`.** -/
theorem converge_above (g : ℝ → ℝ) (ks : ℝ) (k : ℕ → ℝ) (hks : 0 < ks) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hdown : ∀ K, ks < K → g K < K)
    (hcont : ∀ K, 0 < K → ContinuousAt g K) (hstep : ∀ t, k (t + 1) = g (k t))
    (h0s : ks ≤ k 0) :
    Antitone k ∧ Tendsto k atTop (𝓝 ks) := by
  have hinv := above_invariant g ks k hks hfix hmono hdown hstep h0s
  have ha : Antitone k := antitone_nat_of_succ_le fun t => by
    rw [hstep t]
    exact (step_down g ks hks hfix hmono hdown (k t) (hinv t)).1
  have hb : BddBelow (range k) := ⟨ks, by rintro _ ⟨t, rfl⟩; exact hinv t⟩
  have hL : Tendsto k atTop (𝓝 (⨅ t, k t)) := tendsto_atTop_ciInf ha hb
  have hLs : ks ≤ ⨅ t, k t := le_ciInf fun t => hinv t
  have hL0 : 0 < ⨅ t, k t := lt_of_lt_of_le hks hLs
  have hg : Tendsto (fun t => g (k t)) atTop (𝓝 (g (⨅ t, k t))) :=
    (hcont _ hL0).tendsto.comp hL
  have hshift : Tendsto (fun t => k (t + 1)) atTop (𝓝 (⨅ t, k t)) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hfixL : g (⨅ t, k t) = ⨅ t, k t :=
    tendsto_nhds_unique hg (hshift.congr fun t => hstep t)
  have hLeq : (⨅ t, k t) = ks := by
    rcases hLs.lt_or_eq with h | h
    · exact absurd hfixL (ne_of_lt (hdown _ h))
    · exact h.symm
  rw [hLeq] at hL
  exact ⟨ha, hL⟩

/-- **From every positive start the path converges to `K*`.** -/
theorem converge (g : ℝ → ℝ) (ks : ℝ) (k : ℕ → ℝ) (hks : 0 < ks) (hfix : g ks = ks)
    (hmono : ∀ a b, 0 < a → a ≤ b → g a ≤ g b) (hup : ∀ K, 0 < K → K < ks → K < g K)
    (hdown : ∀ K, ks < K → g K < K) (hcont : ∀ K, 0 < K → ContinuousAt g K)
    (hstep : ∀ t, k (t + 1) = g (k t)) (h0 : 0 < k 0) :
    Tendsto k atTop (𝓝 ks) := by
  rcases le_or_gt (k 0) ks with h | h
  · exact (converge_below g ks k hfix hmono hup hcont hstep h0 h).2
  · exact (converge_above g ks k hks hfix hmono hdown hcont hstep h.le).2

/-! ## The only interior limit of an Euler path is `K*_δ` -/

theorem fK_continuousAt (α A δ L : ℝ) (hL : 0 < L) : ContinuousAt (fK α A δ) L := by
  show ContinuousAt (fun K => A * K ^ α + (1 - δ) * K) L
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const L α (Or.inl hL.ne'))).add
    (continuousAt_const.mul continuousAt_id)

theorem rgross_continuousAt (α A δ L : ℝ) (hL : 0 < L) : ContinuousAt (rgross α A δ) L := by
  show ContinuousAt (fun K => 1 - δ + α * A * K ^ (α - 1)) L
  exact continuousAt_const.add
    (continuousAt_const.mul (Real.continuousAt_rpow_const L (α - 1) (Or.inl hL.ne')))

/-- **A stationary Euler path with positive consumption sits at `K*_δ`.** -/
theorem rest_point_unique (α A β δ K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hK : 0 < K)
    (hc : 0 < cons α A δ (fun _ => K) 0)
    (heu : cons α A δ (fun _ => K) 1 = β * rgross α A δ K * cons α A δ (fun _ => K) 0) :
    K = kstar_d α A β δ := by
  have e : cons α A δ (fun _ => K) 1 = cons α A δ (fun _ => K) 0 := rfl
  have h : (β * rgross α A δ K) * cons α A δ (fun _ => K) 0 =
      1 * cons α A δ (fun _ => K) 0 := by
    rw [one_mul, ← heu, e]
  exact golden_unique_d α A β δ K hα hα1 hA hβ hβ1 hδ0 hK (mul_right_cancel₀ hc.ne' h)

/-- **The limit of a convergent interior Euler path is `K*_δ`.** -/
theorem limit_is_kstar (α A β δ L : ℝ) (k : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hL : 0 < L) (hcL : 0 < fK α A δ L - L)
    (hk : Tendsto k atTop (𝓝 L))
    (heu : ∀ t, cons α A δ k (t + 1) = β * rgross α A δ (k (t + 1)) * cons α A δ k t) :
    L = kstar_d α A β δ := by
  have h2 : Tendsto (fun t => k (t + 1)) atTop (𝓝 L) := hk.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (cons α A δ k) atTop (𝓝 (fK α A δ L - L)) := by
    have h1 : Tendsto (fun t => fK α A δ (k t)) atTop (𝓝 (fK α A δ L)) :=
      (fK_continuousAt α A δ L hL).tendsto.comp hk
    exact h1.sub h2
  have hc1 : Tendsto (fun t => cons α A δ k (t + 1)) atTop (𝓝 (fK α A δ L - L)) :=
    hc.comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun t => β * rgross α A δ (k (t + 1)) * cons α A δ k t) atTop
      (𝓝 (β * rgross α A δ L * (fK α A δ L - L))) :=
    ((((rgross_continuousAt α A δ L hL).tendsto.comp h2).const_mul β).mul hc)
  have heq : fK α A δ L - L = β * rgross α A δ L * (fK α A δ L - L) :=
    tendsto_nhds_unique hc1 (hR.congr fun t => (heu t).symm)
  have h1 : (β * rgross α A δ L) * (fK α A δ L - L) = 1 * (fK α A δ L - L) := by
    rw [one_mul]; exact heq.symm
  exact golden_unique_d α A β δ L hα hα1 hA hβ hβ1 hδ0 hL (mul_right_cancel₀ hcL.ne' h1)

/-! ## Full depreciation, log utility -/

/-- The optimal policy for `δ = 1` and log utility (Stages 945-948). -/
def g1 (α A β K : ℝ) : ℝ := α * A * β * K ^ α

theorem kpath_step (α A β K0 : ℝ) (t : ℕ) :
    kpath α A β K0 (t + 1) = g1 α A β (kpath α A β K0 t) := rfl

theorem kstar_one_pos (α A β : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < kstar_d α A β 1 :=
  kstar_d_pos α A β 1 hα hA hβ hβ1 zero_le_one

theorem g1_fix (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β) :
    g1 α A β (kstar_d α A β 1) = kstar_d α A β 1 :=
  fixed_point α A β hα hα1 hA hβ

theorem g1_mono (α A β : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) : g1 α A β a ≤ g1 α A β b :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab hα.le) (by positivity)

theorem g1_strict (α A β : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) : g1 α A β a < g1 α A β b :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab hα) (by positivity)

theorem g1_eq (α A β K : ℝ) (hK : 0 < K) : g1 α A β K = β * rgross α A 1 K * K := by
  have hc : mpk α A K * K = α * A * K ^ α := by
    unfold mpk
    rw [Real.rpow_sub_one hK.ne']
    field_simp
  have e : rgross α A 1 K = mpk α A K := by unfold rgross; ring
  rw [e, mul_assoc, hc]
  unfold g1
  ring

theorem g1_up (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (K : ℝ) (hK : 0 < K) (hKs : K < kstar_d α A β 1) : K < g1 α A β K := by
  have h := (beta_R_gt_iff α A β 1 K hα hα1 hA hβ hβ1 zero_le_one hK).2 hKs
  have := mul_lt_mul_of_pos_right h hK
  rw [g1_eq α A β K hK]
  linarith

theorem g1_down (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (K : ℝ) (hKs : kstar_d α A β 1 < K) : g1 α A β K < K := by
  have hK : 0 < K := (kstar_one_pos α A β hα hA hβ hβ1).trans hKs
  have h := (beta_R_lt_iff α A β 1 K hα hα1 hA hβ hβ1 zero_le_one hK).2 hKs
  have := mul_lt_mul_of_pos_right h hK
  rw [g1_eq α A β K hK]
  linarith

theorem g1_cont (α A β : ℝ) (hα : 0 < α) (K : ℝ) : ContinuousAt (g1 α A β) K := by
  show ContinuousAt (fun K => α * A * β * K ^ α) K
  exact continuousAt_const.mul (Real.continuousAt_rpow_const K α (Or.inr hα.le))

/-- **From below, the optimal path rises monotonically to `K*_1`.** -/
theorem log_converge_below (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0) (hK0s : K0 ≤ kstar_d α A β 1) :
    Monotone (kpath α A β K0) ∧ (∀ t, kpath α A β K0 t ≤ kstar_d α A β 1) ∧
      Tendsto (kpath α A β K0) atTop (𝓝 (kstar_d α A β 1)) := by
  have hfix := g1_fix α A β hα hα1 hA hβ
  have hmono := g1_mono α A β hα hA hβ
  have hup := g1_up α A β hα hα1 hA hβ hβ1
  have h := converge_below (g1 α A β) _ (kpath α A β K0) hfix hmono hup
    (fun K _ => g1_cont α A β hα K) (kpath_step α A β K0) hK0 hK0s
  exact ⟨h.1, fun t => (below_invariant (g1 α A β) _ (kpath α A β K0) hfix hmono hup
    (kpath_step α A β K0) hK0 hK0s t).2, h.2⟩

/-- **From above, the optimal path falls monotonically to `K*_1`.** -/
theorem log_converge_above (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0s : kstar_d α A β 1 ≤ K0) :
    Antitone (kpath α A β K0) ∧ (∀ t, kstar_d α A β 1 ≤ kpath α A β K0 t) ∧
      Tendsto (kpath α A β K0) atTop (𝓝 (kstar_d α A β 1)) := by
  have hks := kstar_one_pos α A β hα hA hβ hβ1
  have hfix := g1_fix α A β hα hα1 hA hβ
  have hmono := g1_mono α A β hα hA hβ
  have hdown := g1_down α A β hα hα1 hA hβ hβ1
  have h := converge_above (g1 α A β) _ (kpath α A β K0) hks hfix hmono hdown
    (fun K _ => g1_cont α A β hα K) (kpath_step α A β K0) hK0s
  exact ⟨h.1, above_invariant (g1 α A β) _ (kpath α A β K0) hks hfix hmono hdown
    (kpath_step α A β K0) hK0s, h.2⟩

/-- **Strictly below `K*_1`, the optimal path rises strictly and never reaches `K*_1`.** -/
theorem log_strict_below (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0) (hK0s : K0 < kstar_d α A β 1) (t : ℕ) :
    kpath α A β K0 t < kpath α A β K0 (t + 1) ∧ kpath α A β K0 (t + 1) < kstar_d α A β 1 := by
  have hbelow : ∀ s, kpath α A β K0 s < kstar_d α A β 1 := by
    intro s
    induction s with
    | zero => exact hK0s
    | succ s ih =>
      rw [kpath_step, ← g1_fix α A β hα hα1 hA hβ]
      exact g1_strict α A β hα hA hβ _ _ (path_pos α A β K0 hα hA hβ hK0 s) ih
  refine ⟨?_, hbelow (t + 1)⟩
  rw [kpath_step]
  exact g1_up α A β hα hα1 hA hβ hβ1 _ (path_pos α A β K0 hα hA hβ hK0 t) (hbelow t)

/-- **Strictly above `K*_1`, the optimal path falls strictly and never reaches `K*_1`.** -/
theorem log_strict_above (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0s : kstar_d α A β 1 < K0) (t : ℕ) :
    kpath α A β K0 (t + 1) < kpath α A β K0 t ∧ kstar_d α A β 1 < kpath α A β K0 (t + 1) := by
  have hks := kstar_one_pos α A β hα hA hβ hβ1
  have habove : ∀ s, kstar_d α A β 1 < kpath α A β K0 s := by
    intro s
    induction s with
    | zero => exact hK0s
    | succ s ih =>
      rw [kpath_step, ← g1_fix α A β hα hα1 hA hβ]
      exact g1_strict α A β hα hA hβ _ _ hks ih
  refine ⟨?_, habove (t + 1)⟩
  rw [kpath_step]
  exact g1_down α A β hα hα1 hA hβ hβ1 _ (habove t)

end RamseyConverge

#print axioms RamseyConverge.step_up
#print axioms RamseyConverge.step_down
#print axioms RamseyConverge.below_invariant
#print axioms RamseyConverge.above_invariant
#print axioms RamseyConverge.converge_below
#print axioms RamseyConverge.converge_above
#print axioms RamseyConverge.converge
#print axioms RamseyConverge.fK_continuousAt
#print axioms RamseyConverge.rgross_continuousAt
#print axioms RamseyConverge.rest_point_unique
#print axioms RamseyConverge.limit_is_kstar
#print axioms RamseyConverge.kpath_step
#print axioms RamseyConverge.kstar_one_pos
#print axioms RamseyConverge.g1_fix
#print axioms RamseyConverge.g1_mono
#print axioms RamseyConverge.g1_strict
#print axioms RamseyConverge.g1_eq
#print axioms RamseyConverge.g1_up
#print axioms RamseyConverge.g1_down
#print axioms RamseyConverge.g1_cont
#print axioms RamseyConverge.log_converge_below
#print axioms RamseyConverge.log_converge_above
#print axioms RamseyConverge.log_strict_below
#print axioms RamseyConverge.log_strict_above
