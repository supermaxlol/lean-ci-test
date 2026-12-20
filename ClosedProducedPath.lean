/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

# Step C: a closed produced-capital economy

Step A (`ProducedCapitalPath`) needs strictly positive outside endowments at every date.
This file removes that need. Outside endowments may now be zero, at every date and for
every good. The only primitive inflow left is enterprise operating capacity `Y`, owned
through founding stakes.

The proof is a limit argument. Add `1/(n+1)` of every good to every endowment. Step A then
gives an equilibrium for each `n`. Prices lie in a compact set. Production lies in the compact
sets `Y`. Consumption and storage are bounded date by date through goods clearing. A
subsequence converges. Clearing, enterprise optimality, nonnegativity and budgets are closed
conditions, so they pass to the limit.

Household optimality needs one more idea. If limit wealth is strictly positive, a plan that
meets the limit budget can be shrunk toward zero. The shrunk plan meets every nearby budget
strictly, so it was affordable along the sequence, and its utility is at most the limit
utility. Continuity of utility then lets the shrink factor go to one.

Strictly positive limit wealth comes from a primitive survival condition: at every date some
enterprise can produce a strictly positive amount of every good. Every household holds a
positive founding core stake `(1 - μ) θ₀` in every enterprise, so it owns part of that value.

What this file does NOT claim: the economy does not start from nothing. Enterprise capacity
`Y` is a primitive. The horizon is finite.
-/
import ProducedCapitalPath

open Set Filter Topology
open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy
open ProducedCapitalPath ProducedCapitalPath.PFHorizonEconomy

namespace ClosedProducedPath

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J]

/-- A closed produced-capital economy. Same primitives as Step A, except endowments are only
non-negative. They may be zero everywhere. -/
structure PFClosedEconomy (I J G : Type*) [Fintype I] [Fintype J] [Fintype G] (T : ℕ) where
  U : I → (Fin (T + 1) → G → ℝ) → ℝ
  U_cont : ∀ i, Continuous (U i)
  U_qc : ∀ i r, Convex ℝ {c | U i c ≥ r}
  /-- Outside endowments: only non-negative, possibly zero. -/
  ω : I → Fin (T + 1) → G → ℝ
  ω_nonneg : ∀ i t g, 0 ≤ ω i t g
  θ₀ : I → J → ℝ
  θ₀_pos : ∀ i j, 0 < θ₀ i j
  θ₀_sum : ∀ j, ∑ i, θ₀ i j = 1
  A : G → G → ℝ
  A_nonneg : ∀ g g', 0 ≤ A g g'
  μ : ℝ
  μ_pos : 0 < μ
  μ_lt_one : μ < 1
  Y : Fin (T + 1) → J → Set (G → ℝ)
  Y_compact : ∀ t j, IsCompact (Y t j)
  Y_convex : ∀ t j, Convex ℝ (Y t j)
  Y_zero : ∀ t j, (0 : G → ℝ) ∈ Y t j
  Y_nonneg : ∀ t j, ∀ y ∈ Y t j, ∀ g, 0 ≤ y g

namespace PFClosedEconomy

variable {T : ℕ} (E : PFClosedEconomy I J G T)

/-- The Step A economy obtained by adding `ε > 0` of every good to every endowment. -/
noncomputable def perturb (ε : ℝ) (hε : 0 < ε) : PFHorizonEconomy I J G T where
  U := E.U
  U_cont := E.U_cont
  U_qc := E.U_qc
  ω := fun i t g => E.ω i t g + ε
  ω_pos := fun i t g => add_pos_of_nonneg_of_pos (E.ω_nonneg i t g) hε
  θ₀ := E.θ₀
  θ₀_pos := E.θ₀_pos
  θ₀_sum := E.θ₀_sum
  A := E.A
  A_nonneg := E.A_nonneg
  μ := E.μ
  μ_pos := E.μ_pos
  μ_lt_one := E.μ_lt_one
  Y := E.Y
  Y_compact := E.Y_compact
  Y_convex := E.Y_convex
  Y_zero := E.Y_zero
  Y_nonneg := E.Y_nonneg

/-- Net cost of a household plan at date `t`. It does not involve endowments, so it is the
same in every perturbed economy. -/
noncomputable def cost (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (y : Fin (T + 1) → J → G → ℝ)
    (t : Fin (T + 1)) (x : HHPlan T G J) : ℝ :=
  (E.perturb 1 one_pos).budLHS pv y t x

/-- Capital arriving at date `t` from storage at `t - 1`. -/
noncomputable def kIn (k : Fin T → G → ℝ) (t : Fin (T + 1)) (g : G) : ℝ :=
  (E.perturb 1 one_pos).kIn k t g

/-- Weight of household `i`'s founding stake in enterprise `j` at date `t`. -/
noncomputable def coef (i : I) (a : AggState T I J G) (t : Fin (T + 1)) (j : J) : ℝ :=
  if h : 0 < t.val then
    (1 - E.μ) * E.θ₀ i j + E.μ * E.θ₀ i j * max 0 (1 - ∑ i', (a.1 i').2.2 ⟨t.val - 1, by omega⟩ j)
  else E.θ₀ i j

/-- Date wealth of household `i` in the closed economy: endowment value plus founding stakes. -/
noncomputable def wealth (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : AggState T I J G)
    (t : Fin (T + 1)) : ℝ :=
  (∑ g, pBlk (retrPPF T pv) t g * E.ω i t g) +
    ∑ j, E.coef i a t j *
      (val (pBlk (retrPPF T pv) t) (posY (a.2 t j)) + vBlk (retrPPF T pv) t j)

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Wealth in the perturbed economy is closed wealth plus `ε` times the price sum. -/
theorem perturb_budRHS (ε : ℝ) (hε : 0 < ε) (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ)
    (a : AggState T I J G) (t : Fin (T + 1)) :
    (E.perturb ε hε).budRHS i pv a t =
      E.wealth i pv a t + ε * ∑ g, pBlk (retrPPF T pv) t g := by
  have h : ∑ g, pBlk (retrPPF T pv) t g * (E.ω i t g + ε) =
      ∑ g, pBlk (retrPPF T pv) t g * E.ω i t g + ε * ∑ g, pBlk (retrPPF T pv) t g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have e : (E.perturb ε hε).budRHS i pv a t =
      ∑ g, pBlk (retrPPF T pv) t g * (E.ω i t g + ε) +
        ∑ j, E.coef i a t j *
          (val (pBlk (retrPPF T pv) t) (posY (a.2 t j)) + vBlk (retrPPF T pv) t j) := rfl
  rw [e, h, wealth]
  ring

omit [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Price blocks of a point in `PPF` lie in the simplex on `G ⊕ J`. -/
theorem blk_sum {pv : Fin (T + 1) × (G ⊕ J) → ℝ} (hpv : pv ∈ PPF T G J) (t : Fin (T + 1)) :
    (∀ g, 0 ≤ pBlk pv t g) ∧ (∀ j, 0 ≤ vBlk pv t j) ∧
      ∑ g, pBlk pv t g + ∑ j, vBlk pv t j = 1 := by
  refine ⟨fun g => (hpv.1 t).1 (Sum.inl g), fun j => (hpv.1 t).1 (Sum.inr j), ?_⟩
  have h := (hpv.1 t).2
  rw [Fintype.sum_sum_type] at h
  exact h

omit [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem psum_bounds (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (t : Fin (T + 1)) :
    0 ≤ ∑ g, pBlk (retrPPF T pv) t g ∧ ∑ g, pBlk (retrPPF T pv) t g ≤ 1 := by
  obtain ⟨hp, hv, hs⟩ := blk_sum (retrPPF_mem T pv) t
  have h1 : 0 ≤ ∑ g, pBlk (retrPPF T pv) t g := Finset.sum_nonneg fun g _ => hp g
  have h2 : 0 ≤ ∑ j, vBlk (retrPPF T pv) t j := Finset.sum_nonneg fun j _ => hv j
  exact ⟨h1, by linarith⟩

omit [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem psum_cont (t : Fin (T + 1)) :
    Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      ∑ g, pBlk (retrPPF T z.1) t g) :=
  continuous_finsetSum _ fun g _ =>
    (continuous_apply g).comp ((pBlk_cont t).comp ((retrPPF_cont T).comp continuous_fst))

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem wealth_cont (i : I) (t : Fin (T + 1)) :
    Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      E.wealth i z.1 z.2 t) := by
  have h : (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G => E.wealth i z.1 z.2 t) =
      fun z => (E.perturb 1 one_pos).budRHS i z.1 z.2 t - ∑ g, pBlk (retrPPF T z.1) t g := by
    funext z
    rw [E.perturb_budRHS]
    ring
  rw [h]
  exact ((E.perturb 1 one_pos).budRHS_cont i t).sub (psum_cont t)

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem kIn_cont (t : Fin (T + 1)) (g : G) :
    Continuous (fun k : Fin T → G → ℝ => E.kIn k t g) := by
  unfold kIn PFHorizonEconomy.kIn
  split_ifs with h
  · exact continuous_finsetSum _ fun g' _ =>
      continuous_const.mul ((continuous_apply g').comp (continuous_apply _))
  · exact continuous_const

omit [Fintype I] [Fintype J] [Fintype G] [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J] in
theorem kOut_cont (t : Fin (T + 1)) (g : G) :
    Continuous (fun k : Fin T → G → ℝ => kOut k t g) := by
  unfold kOut
  split_ifs with h
  · exact (continuous_apply g).comp (continuous_apply _)
  · exact continuous_const

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
/-- **Survival gives positive wealth.** If at every date some enterprise can produce a strictly
positive amount of every good, then at prices in `PPF` with value-maximising enterprises, every
household has strictly positive wealth at every date. Endowments play no role. -/
theorem wealth_pos (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g)
    {pv : Fin (T + 1) × (G ⊕ J) → ℝ} (hpv : pv ∈ PPF T G J) (a : AggState T I J G)
    (hopt : ∀ t j, a.2 t j ∈ E.Y t j ∧
      ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (a.2 t j))
    (i : I) (t : Fin (T + 1)) : 0 < E.wealth i pv a t := by
  obtain ⟨j0, y', hy'Y, hy'pos⟩ := hsurv t
  obtain ⟨hp, hv, hsum⟩ := blk_sum hpv t
  obtain ⟨g0, -, hg0⟩ := Finset.exists_min_image Finset.univ y' Finset.univ_nonempty
  have hm : 0 < min 1 (y' g0) := lt_min one_pos (hy'pos g0)
  have hm1 : min 1 (y' g0) ≤ 1 := min_le_left _ _
  have hmy : ∀ g, min 1 (y' g0) ≤ y' g := fun g =>
    (min_le_right _ _).trans (hg0 g (Finset.mem_univ g))
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ
    (fun j => (1 - E.μ) * E.θ₀ i j) Finset.univ_nonempty
  have hd : 0 < (1 - E.μ) * E.θ₀ i j1 := mul_pos (sub_pos.mpr E.μ_lt_one) (E.θ₀_pos i j1)
  have hcoef : ∀ j, (1 - E.μ) * E.θ₀ i j1 ≤ E.coef i a t j := fun j => by
    refine (hj1 j (Finset.mem_univ j)).trans ?_
    unfold coef
    split_ifs with h
    · have : 0 ≤ E.μ * E.θ₀ i j *
          max 0 (1 - ∑ i', (a.1 i').2.2 ⟨t.val - 1, by omega⟩ j) :=
        mul_nonneg (mul_nonneg E.μ_pos.le (E.θ₀_pos i j).le) (le_max_left _ _)
      linarith
    · nlinarith [E.μ_pos, E.θ₀_pos i j]
  have hval : ∀ j, 0 ≤ val (pBlk pv t) (posY (a.2 t j)) := fun j =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hp g) (le_max_right _ _)
  have hj0 : min 1 (y' g0) * ∑ g, pBlk pv t g ≤ val (pBlk pv t) (posY (a.2 t j0)) := by
    rw [posY_eq (E.Y_nonneg t j0 _ (hopt t j0).1)]
    refine le_trans ?_ ((hopt t j0).2 y' hy'Y)
    unfold val
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => by nlinarith [hp g, hmy g]
  have hw : E.wealth i pv a t = (∑ g, pBlk pv t g * E.ω i t g) +
      ∑ j, E.coef i a t j * (val (pBlk pv t) (posY (a.2 t j)) + vBlk pv t j) := by
    unfold wealth
    rw [retrPPF_fix T pv hpv]
  have h1 : 0 ≤ ∑ g, pBlk pv t g * E.ω i t g :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hp g) (E.ω_nonneg i t g)
  have h2 : ∑ j, (1 - E.μ) * E.θ₀ i j1 * (val (pBlk pv t) (posY (a.2 t j)) + vBlk pv t j) ≤
      ∑ j, E.coef i a t j * (val (pBlk pv t) (posY (a.2 t j)) + vBlk pv t j) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hcoef j) (add_nonneg (hval j) (hv j))
  have h3 : (1 - E.μ) * E.θ₀ i j1 * (val (pBlk pv t) (posY (a.2 t j0)) + ∑ j, vBlk pv t j) ≤
      ∑ j, (1 - E.μ) * E.θ₀ i j1 * (val (pBlk pv t) (posY (a.2 t j)) + vBlk pv t j) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    have := Finset.single_le_sum (fun j _ => hval j) (Finset.mem_univ j0)
    linarith
  have hv0 : 0 ≤ ∑ j, vBlk pv t j := Finset.sum_nonneg fun j _ => hv j
  have h4 : 0 < val (pBlk pv t) (posY (a.2 t j0)) + ∑ j, vBlk pv t j := by
    have e : min 1 (y' g0) * (∑ g, pBlk pv t g + ∑ j, vBlk pv t j) = min 1 (y' g0) := by
      rw [hsum, mul_one]
    have e2 := mul_add (min 1 (y' g0)) (∑ g, pBlk pv t g) (∑ j, vBlk pv t j)
    have h5 : min 1 (y' g0) * ∑ j, vBlk pv t j ≤ ∑ j, vBlk pv t j := by
      nlinarith [mul_le_mul_of_nonneg_right hm1 hv0]
    linarith
  rw [hw]
  nlinarith [mul_pos hd h4]

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
/-- **Uniform bound.** Consumption and storage of any plan profile that clears goods markets,
with endowments raised by at most one unit, are bounded by a constant `M` that depends only on
the primitives. -/
theorem uniform_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ) (ε : ℝ), ε ≤ 1 →
      (∀ i t g, 0 ≤ (hh i).1 t g) → (∀ i t g, 0 ≤ (hh i).2.1 t g) →
      (∀ t j, y t j ∈ E.Y t j) →
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g) ≤
        (∑ i, (E.ω i t g + ε)) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) →
      (∀ i t g, (hh i).1 t g ≤ M) ∧ (∀ i (t : Fin T) g, (hh i).2.1 t g ≤ M) := by
  have hYb : ∀ t j, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ E.Y t j, ∀ g, y g ≤ B := fun t j => by
    obtain ⟨R, hR⟩ := (E.Y_compact t j).isBounded.subset_closedBall (0 : G → ℝ)
    refine ⟨max R 0, le_max_right _ _, fun y hy g => ?_⟩
    have h1 : ‖y g‖ ≤ ‖y‖ := norm_le_pi_norm y g
    have h2 : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hy
    exact (le_abs_self (y g)).trans
      ((Real.norm_eq_abs (y g) ▸ h1).trans (h2.trans (le_max_left _ _)))
  choose BY hBY0 hBY using hYb
  let aMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun g => ∑ g', E.A g g')
  have haMax : 0 ≤ aMax :=
    (Finset.sum_nonneg fun g' _ => E.A_nonneg (Classical.arbitrary G) g').trans
      (Finset.le_sup' (fun g => ∑ g', E.A g g') (Finset.mem_univ _))
  let stepCap : ℕ → ℝ := fun n =>
    if h : n < T + 1 then
      (∑ i, ∑ g, (E.ω i ⟨n, h⟩ g + 1)) + ∑ j, BY ⟨n, h⟩ j
    else 0
  have hstepCap_nn : ∀ n, 0 ≤ stepCap n := fun n => by
    unfold stepCap
    split_ifs
    · exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ =>
        add_nonneg (E.ω_nonneg i _ g) zero_le_one) (Finset.sum_nonneg fun j _ => hBY0 _ j)
    · exact le_rfl
  let avail : ℕ → ℝ := Nat.rec (stepCap 0) (fun m acc => stepCap (m + 1) + aMax * acc)
  have havail_nn : ∀ n, 0 ≤ avail n := fun n => by
    induction n with
    | zero => exact hstepCap_nn 0
    | succ m ih => exact add_nonneg (hstepCap_nn (m + 1)) (mul_nonneg haMax ih)
  let M : ℝ := ∑ n ∈ Finset.range (T + 1), avail n
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => havail_nn n
  have havM : ∀ n, n < T + 1 → avail n ≤ M := fun n hn =>
    Finset.single_le_sum (fun m _ => havail_nn m) (Finset.mem_range.mpr hn)
  refine ⟨M, hM0, fun hh y ε hε1 hc hk hy hclearG => ?_⟩
  have hωle : ∀ (t : Fin (T + 1)) g, ∑ i, (E.ω i t g + ε) ≤ ∑ i, ∑ g', (E.ω i t g' + 1) :=
    fun t g => Finset.sum_le_sum fun i _ =>
      (show E.ω i t g + ε ≤ E.ω i t g + 1 by linarith).trans
        (Finset.single_le_sum (f := fun g' => E.ω i t g' + 1)
          (fun g' _ => add_nonneg (E.ω_nonneg i t g') zero_le_one) (Finset.mem_univ g))
  have hsum_bound : ∀ n : ℕ, (hn : n ≤ T) →
      ∀ g, (∑ i, (hh i).1 ⟨n, Nat.lt_succ_of_le hn⟩ g) +
        (∑ i, kOut (hh i).2.1 ⟨n, Nat.lt_succ_of_le hn⟩ g) ≤ avail n := by
    intro n
    induction n with
    | zero =>
      intro h0 g
      have hcg := hclearG ⟨0, Nat.lt_succ_of_le h0⟩ g
      have hk0 : ∑ i, E.kIn (hh i).2.1 ⟨0, Nat.lt_succ_of_le h0⟩ g = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [kIn, PFHorizonEconomy.kIn]
      have hyle : ∑ j, y ⟨0, Nat.lt_succ_of_le h0⟩ j g ≤ ∑ j, BY ⟨0, Nat.lt_succ_of_le h0⟩ j :=
        Finset.sum_le_sum fun j _ => hBY _ j _ (hy _ j) g
      have hav0 : avail 0 = (∑ i, ∑ g', (E.ω i ⟨0, Nat.lt_succ_of_le h0⟩ g' + 1)) +
          ∑ j, BY ⟨0, Nat.lt_succ_of_le h0⟩ j := by
        simp [avail, stepCap]
      have := hωle ⟨0, Nat.lt_succ_of_le h0⟩ g
      linarith
    | succ m ih =>
      intro hm1 g
      have hm_lt : m < T := Nat.lt_of_succ_le hm1
      have hcg := hclearG ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g
      have hkin : ∑ i, E.kIn (hh i).2.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g ≤ aMax * avail m := by
        have h1 : ∑ i, E.kIn (hh i).2.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g =
            ∑ g', E.A g g' * ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g' := by
          have hk1 : ∀ i, E.kIn (hh i).2.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g =
              ∑ g', E.A g g' * (hh i).2.1 ⟨m, hm_lt⟩ g' := fun i => by
            simp [kIn, PFHorizonEconomy.kIn, perturb]
          rw [Finset.sum_congr rfl fun i _ => hk1 i, Finset.sum_comm]
          exact Finset.sum_congr rfl fun g' _ => by rw [Finset.mul_sum]
        have hk_le : ∀ g', ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g' ≤ avail m := fun g' => by
          have hprev' := ih hm_lt.le g'
          have hc_nn : 0 ≤ ∑ i, (hh i).1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩ g' :=
            Finset.sum_nonneg fun i _ => hc i _ g'
          have heq_out : ∑ i, kOut (hh i).2.1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩ g' =
              ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g' :=
            Finset.sum_congr rfl fun i _ => by simp [kOut, hm_lt]
          linarith
        have hrow : ∑ g', E.A g g' ≤ aMax :=
          Finset.le_sup' (fun g => ∑ g', E.A g g') (Finset.mem_univ g)
        rw [h1]
        calc ∑ g', E.A g g' * ∑ i, (hh i).2.1 ⟨m, hm_lt⟩ g'
            ≤ ∑ g', E.A g g' * avail m :=
              Finset.sum_le_sum fun g' _ =>
                mul_le_mul_of_nonneg_left (hk_le g') (E.A_nonneg g g')
          _ = (∑ g', E.A g g') * avail m := by rw [Finset.sum_mul]
          _ ≤ aMax * avail m := mul_le_mul_of_nonneg_right hrow (havail_nn m)
      have hyle : ∑ j, y ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j g ≤
          ∑ j, BY ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j :=
        Finset.sum_le_sum fun j _ => hBY _ j _ (hy _ j) g
      have havm : avail (m + 1) =
          (∑ i, ∑ g', (E.ω i ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g' + 1)) +
          (∑ j, BY ⟨m + 1, Nat.lt_succ_of_le hm1⟩ j) + aMax * avail m := by
        simp [avail, stepCap, hm_lt]
      have := hωle ⟨m + 1, Nat.lt_succ_of_le hm1⟩ g
      linarith
  refine ⟨fun i t g => ?_, fun i t g => ?_⟩
  · have h1 : (hh i).1 t g ≤ ∑ i', (hh i').1 t g :=
      Finset.single_le_sum (fun i' _ => hc i' t g) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i', kOut (hh i').2.1 t g := Finset.sum_nonneg fun i' _ => by
      unfold kOut
      split_ifs
      · exact hk i' _ g
      · exact le_rfl
    have h3 := hsum_bound t.val (Nat.le_of_lt_succ t.isLt) g
    have h4 := havM t.val t.isLt
    linarith
  · have h1 : (hh i).2.1 t g ≤ ∑ i', kOut (hh i').2.1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g := by
      have heq : ∑ i', kOut (hh i').2.1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g =
          ∑ i', (hh i').2.1 t g :=
        Finset.sum_congr rfl fun i' _ => by simp [kOut, t.isLt]
      rw [heq]
      exact Finset.single_le_sum (fun i' _ => hk i' t g) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i', (hh i').1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ g :=
      Finset.sum_nonneg fun i' _ => hc i' _ g
    have h3 := hsum_bound t.val (Nat.le_of_lt t.isLt) g
    have h4 := havM t.val (Nat.lt_succ_of_lt t.isLt)
    linarith

/-- A closed condition passes to the limit along a convergent sequence, up to a vanishing error. -/
theorem lim_le {Z : Type*} [TopologicalSpace Z] {F : Z → ℝ} (hF : Continuous F)
    {zs : ℕ → Z} {z : Z} (hz : Tendsto zs atTop (𝓝 z)) {c : ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, F (zs n) ≤ c + e n) : F z ≤ c := by
  have h2 : Tendsto (fun n => c + e n) atTop (𝓝 (c + 0)) := tendsto_const_nhds.add he
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' ((hF.tendsto z).comp hz) h2 h

/-- A continuous function of a convergent sequence converges, stated pointwise. -/
@[elab_without_expected_type]
theorem seq_tendsto {Z : Type*} [TopologicalSpace Z] {F : Z → ℝ} (hF : Continuous F)
    {zs : ℕ → Z} {z : Z} (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n => F (zs n)) atTop (𝓝 (F z)) :=
  (hF.tendsto z).comp hz

set_option maxHeartbeats 1600000 in
omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
/-- Household optimality passes to the limit, by the cheaper-point argument. -/
theorem opt_limit (i : I)
    (pv : ℕ → Fin (T + 1) × (G ⊕ J) → ℝ) (hh : ℕ → I → HHPlan T G J)
    (y : ℕ → Fin (T + 1) → J → G → ℝ) (ε : ℕ → ℝ) (hε0 : Tendsto ε atTop (𝓝 0))
    (pv0 : Fin (T + 1) × (G ⊕ J) → ℝ) (hh0 : I → HHPlan T G J)
    (y0 : Fin (T + 1) → J → G → ℝ)
    (hlim : Tendsto (fun n => (pv n, (hh n, y n))) atTop (𝓝 (pv0, (hh0, y0))))
    (hopt : ∀ n (x' : HHPlan T G J), (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) →
      (∀ t j, 0 ≤ x'.2.2 t j) →
      (∀ t, E.cost (pv n) (y n) t x' ≤
        E.wealth i (pv n) (hh n, y n) t + ε n * ∑ g, pBlk (retrPPF T (pv n)) t g) →
      E.U i x'.1 ≤ E.U i (hh n i).1)
    (hW : ∀ t, 0 < E.wealth i pv0 (hh0, y0) t)
    (x' : HHPlan T G J) (hx1 : ∀ t g, 0 ≤ x'.1 t g) (hx2 : ∀ t g, 0 ≤ x'.2.1 t g)
    (hx3 : ∀ t j, 0 ≤ x'.2.2 t j)
    (hxb : ∀ t, E.cost pv0 y0 t x' ≤ E.wealth i pv0 (hh0, y0) t) :
    E.U i x'.1 ≤ E.U i (hh0 i).1 := by
  have cH : Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      z.2.1 i) := by fun_prop
  have cCostX : ∀ t (x : HHPlan T G J), Continuous
      (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G => E.cost z.1 z.2.2 t x) :=
    fun t x => (E.perturb 1 one_pos).budLHS_cont_agg_const t x
  have hlam : ∀ l : ℝ, 0 < l → l < 1 → E.U i (l • x'.1) ≤ E.U i (hh0 i).1 := by
    intro l hl0 hl1
    have hstrict : ∀ t, E.cost pv0 y0 t (l • x') < E.wealth i pv0 (hh0, y0) t := fun t => by
      have hlin : E.cost pv0 y0 t (l • x') = l * E.cost pv0 y0 t x' := by
        have h := (E.perturb 1 one_pos).budLHS_lin pv0 y0 t x' 0 l 0
        simp only [zero_smul, add_zero, zero_mul] at h
        exact h
      rw [hlin]
      nlinarith [hxb t, hW t, mul_le_mul_of_nonneg_left (hxb t) hl0.le,
        mul_pos (sub_pos.mpr hl1) (hW t)]
    have hev : ∀ᶠ n in atTop, ∀ t, E.cost (pv n) (y n) t (l • x') <
        E.wealth i (pv n) (hh n, y n) t + ε n * ∑ g, pBlk (retrPPF T (pv n)) t g := by
      rw [Filter.eventually_all]
      intro t
      have hA : Tendsto (fun n => E.cost (pv n) (y n) t (l • x')) atTop
          (𝓝 (E.cost pv0 y0 t (l • x'))) := seq_tendsto (cCostX t (l • x')) hlim
      have hB : Tendsto (fun n => E.wealth i (pv n) (hh n, y n) t +
          ε n * ∑ g, pBlk (retrPPF T (pv n)) t g) atTop
          (𝓝 (E.wealth i pv0 (hh0, y0) t + 0 * ∑ g, pBlk (retrPPF T pv0) t g)) :=
        (seq_tendsto (E.wealth_cont i t) hlim).add
          (hε0.mul (seq_tendsto (psum_cont t) hlim))
      rw [zero_mul, add_zero] at hB
      exact hA.eventually_lt hB (hstrict t)
    have hev2 : ∀ᶠ n in atTop, E.U i (l • x'.1) ≤ E.U i (hh n i).1 :=
      hev.mono fun n hn => hopt n (l • x')
        (fun t g => show 0 ≤ l * x'.1 t g from mul_nonneg hl0.le (hx1 t g))
        (fun t g => show 0 ≤ l * x'.2.1 t g from mul_nonneg hl0.le (hx2 t g))
        (fun t j => show 0 ≤ l * x'.2.2 t j from mul_nonneg hl0.le (hx3 t j))
        (fun t => (hn t).le)
    have hU : Tendsto (fun n => E.U i (hh n i).1) atTop (𝓝 (E.U i (hh0 i).1)) :=
      seq_tendsto (F := fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
        E.U i (z.2.1 i).1) ((E.U_cont i).comp (continuous_fst.comp cH)) hlim
    exact ge_of_tendsto hU hev2
  have hcU : Continuous (fun l : ℝ => E.U i (l • x'.1)) :=
    (E.U_cont i).comp (continuous_id.smul continuous_const)
  have hT : Tendsto (fun l : ℝ => E.U i (l • x'.1)) (𝓝[<] 1) (𝓝 (E.U i ((1 : ℝ) • x'.1))) :=
    hcU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_smul] at hT
  have hev : ∀ᶠ l in 𝓝[<] (1 : ℝ), E.U i (l • x'.1) ≤ E.U i (hh0 i).1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with l hl
    exact hlam l hl.1 hl.2
  exact le_of_tendsto hT hev

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Enterprise optimality passes to the limit. -/
theorem ent_lim (pv : ℕ → Fin (T + 1) × (G ⊕ J) → ℝ) (hh : ℕ → I → HHPlan T G J)
    (y : ℕ → Fin (T + 1) → J → G → ℝ)
    (pv0 : Fin (T + 1) × (G ⊕ J) → ℝ) (hh0 : I → HHPlan T G J)
    (y0 : Fin (T + 1) → J → G → ℝ)
    (hlim : Tendsto (fun n => (pv n, (hh n, y n))) atTop (𝓝 (pv0, (hh0, y0))))
    (hY : ∀ n t j, ∀ y' ∈ E.Y t j, val (pBlk (pv n) t) y' ≤ val (pBlk (pv n) t) (y n t j))
    (t : Fin (T + 1)) (j : J) (y' : G → ℝ) (hy' : y' ∈ E.Y t j) :
    val (pBlk pv0 t) y' ≤ val (pBlk pv0 t) (y0 t j) := by
  have cP : ∀ g, Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      pBlk z.1 t g) := fun g => (continuous_apply g).comp ((pBlk_cont t).comp continuous_fst)
  have cY : ∀ g, Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      z.2.2 t j g) := fun g => by fun_prop
  have hF : Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      val (pBlk z.1 t) y' - val (pBlk z.1 t) (z.2.2 t j)) :=
    (continuous_finsetSum _ fun g _ => (cP g).mul continuous_const).sub
      (continuous_finsetSum _ fun g _ => (cP g).mul (cY g))
  have hT := seq_tendsto hF hlim
  have h0 : val (pBlk pv0 t) y' - val (pBlk pv0 t) (y0 t j) ≤ 0 :=
    le_of_tendsto' hT fun n => by
      have h := hY n t j y' hy'
      show val (pBlk (pv n) t) y' - val (pBlk (pv n) t) (y n t j) ≤ 0
      linarith
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] [Fintype J] [Fintype G] in
/-- Non-negativity and share clearing pass to the limit. -/
theorem plan_lim (hh : ℕ → I → HHPlan T G J) (hh0 : I → HHPlan T G J)
    (hlim : Tendsto hh atTop (𝓝 hh0))
    (hH : ∀ n i, (∀ t g, 0 ≤ (hh n i).1 t g) ∧ (∀ t g, 0 ≤ (hh n i).2.1 t g) ∧
      (∀ t j, 0 ≤ (hh n i).2.2 t j))
    (hS : ∀ n (t : Fin T) j, ∑ i, (hh n i).2.2 t j ≤ 1) :
    (∀ i t g, 0 ≤ (hh0 i).1 t g) ∧ (∀ i t g, 0 ≤ (hh0 i).2.1 t g) ∧
    (∀ i t j, 0 ≤ (hh0 i).2.2 t j) ∧ (∀ (t : Fin T) j, ∑ i, (hh0 i).2.2 t j ≤ 1) := by
  refine ⟨fun i t g => ?_, fun i t g => ?_, fun i t j => ?_, fun t j => ?_⟩
  · have hc : Continuous (fun h : I → HHPlan T G J => (h i).1 t g) := by fun_prop
    exact ge_of_tendsto' (seq_tendsto hc hlim) fun n => (hH n i).1 t g
  · have hc : Continuous (fun h : I → HHPlan T G J => (h i).2.1 t g) := by fun_prop
    exact ge_of_tendsto' (seq_tendsto hc hlim) fun n => (hH n i).2.1 t g
  · have hc : Continuous (fun h : I → HHPlan T G J => (h i).2.2 t j) := by fun_prop
    exact ge_of_tendsto' (seq_tendsto hc hlim) fun n => (hH n i).2.2 t j
  · have hc : Continuous (fun h : I → HHPlan T G J => ∑ i, (h i).2.2 t j) :=
      continuous_finsetSum _ fun i _ => by fun_prop
    exact le_of_tendsto' (seq_tendsto hc hlim) fun n => hS n t j

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Goods clearing passes to the limit. -/
theorem clear_lim (hh : ℕ → I → HHPlan T G J) (y : ℕ → Fin (T + 1) → J → G → ℝ)
    (hh0 : I → HHPlan T G J) (y0 : Fin (T + 1) → J → G → ℝ)
    (hlim : Tendsto (fun n => (hh n, y n)) atTop (𝓝 (hh0, y0)))
    (ε : ℕ → ℝ) (hε0 : Tendsto ε atTop (𝓝 0))
    (hclr : ∀ n t g, (∑ i, (hh n i).1 t g) + (∑ i, kOut (hh n i).2.1 t g) ≤
      (∑ i, (E.ω i t g + ε n)) + (∑ i, E.kIn (hh n i).2.1 t g) + ∑ j, y n t j g)
    (t : Fin (T + 1)) (g : G) :
    (∑ i, (hh0 i).1 t g) + (∑ i, kOut (hh0 i).2.1 t g)
      ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh0 i).2.1 t g) + ∑ j, y0 t j g := by
  have hF : Continuous (fun z : AggState T I J G =>
      (∑ i, (z.1 i).1 t g) + (∑ i, kOut (z.1 i).2.1 t g) -
        (∑ i, E.kIn (z.1 i).2.1 t g) - ∑ j, z.2 t j g) :=
    (((continuous_finsetSum _ fun i _ => by fun_prop).add
      (continuous_finsetSum _ fun i _ => (kOut_cont t g).comp (by fun_prop))).sub
      (continuous_finsetSum _ fun i _ => (E.kIn_cont t g).comp (by fun_prop))).sub
      (continuous_finsetSum _ fun j _ => by fun_prop)
  have he : Tendsto (fun n => (Fintype.card I : ℝ) * ε n) atTop (𝓝 0) := by
    simpa using hε0.const_mul (Fintype.card I : ℝ)
  have := lim_le hF hlim (c := ∑ i, E.ω i t g) he (fun n => by
    have h := hclr n t g
    have e : ∑ i, (E.ω i t g + ε n) =
        ∑ i, E.ω i t g + (Fintype.card I : ℝ) * ε n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    show (∑ i, (hh n i).1 t g) + (∑ i, kOut (hh n i).2.1 t g) -
        (∑ i, E.kIn (hh n i).2.1 t g) - ∑ j, y n t j g ≤
      ∑ i, E.ω i t g + (Fintype.card I : ℝ) * ε n
    linarith)
  simp only at this
  linarith

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
/-- Budgets pass to the limit. -/
theorem budget_lim (pv : ℕ → Fin (T + 1) × (G ⊕ J) → ℝ) (hh : ℕ → I → HHPlan T G J)
    (y : ℕ → Fin (T + 1) → J → G → ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (pv0 : Fin (T + 1) × (G ⊕ J) → ℝ) (hh0 : I → HHPlan T G J)
    (y0 : Fin (T + 1) → J → G → ℝ)
    (hlim : Tendsto (fun n => (pv n, (hh n, y n))) atTop (𝓝 (pv0, (hh0, y0))))
    (hbud : ∀ n i t, E.cost (pv n) (y n) t (hh n i) ≤
      E.wealth i (pv n) (hh n, y n) t + ε n * ∑ g, pBlk (retrPPF T (pv n)) t g)
    (i : I) (t : Fin (T + 1)) :
    E.cost pv0 y0 t (hh0 i) ≤ E.wealth i pv0 (hh0, y0) t := by
  have cH : Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      z.2.1 i) := by fun_prop
  have hF : Continuous (fun z : (Fin (T + 1) × (G ⊕ J) → ℝ) × AggState T I J G =>
      E.cost z.1 z.2.2 t (z.2.1 i) - E.wealth i z.1 z.2 t) :=
    (((E.perturb 1 one_pos).budLHS_cont_agg t).comp (continuous_id.prodMk cH)).sub
      (E.wealth_cont i t)
  have := lim_le hF hlim (c := 0) hε0 (fun n => by
    have h := hbud n i t
    obtain ⟨hp0, hp1⟩ := psum_bounds (pv n) t
    have h2 : ε n * ∑ g, pBlk (retrPPF T (pv n)) t g ≤ ε n := by
      nlinarith [hε n]
    show E.cost (pv n) (y n) t (hh n i) - E.wealth i (pv n) (hh n, y n) t ≤ 0 + ε n
    linarith)
  simp only at this
  linarith

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
/-- Every equilibrium condition passes to the limit of a convergent sequence of
perturbed equilibria with vanishing perturbation. -/
theorem seq_limit (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g)
    (pv : ℕ → Fin (T + 1) × (G ⊕ J) → ℝ) (hh : ℕ → I → HHPlan T G J)
    (y : ℕ → Fin (T + 1) → J → G → ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (pv0 : Fin (T + 1) × (G ⊕ J) → ℝ) (hh0 : I → HHPlan T G J)
    (y0 : Fin (T + 1) → J → G → ℝ) (hpv0 : pv0 ∈ PPF T G J)
    (hy0Y : ∀ t j, y0 t j ∈ E.Y t j)
    (hlim : Tendsto (fun n => (pv n, (hh n, y n))) atTop (𝓝 (pv0, (hh0, y0))))
    (hY : ∀ n t j, ∀ y' ∈ E.Y t j, val (pBlk (pv n) t) y' ≤ val (pBlk (pv n) t) (y n t j))
    (hH : ∀ n i, (∀ t g, 0 ≤ (hh n i).1 t g) ∧ (∀ t g, 0 ≤ (hh n i).2.1 t g) ∧
      (∀ t j, 0 ≤ (hh n i).2.2 t j))
    (hS : ∀ n (t : Fin T) j, ∑ i, (hh n i).2.2 t j ≤ 1)
    (hclr : ∀ n t g, (∑ i, (hh n i).1 t g) + (∑ i, kOut (hh n i).2.1 t g) ≤
      (∑ i, (E.ω i t g + ε n)) + (∑ i, E.kIn (hh n i).2.1 t g) + ∑ j, y n t j g)
    (hbud : ∀ n i t, E.cost (pv n) (y n) t (hh n i) ≤
      E.wealth i (pv n) (hh n, y n) t + ε n * ∑ g, pBlk (retrPPF T (pv n)) t g)
    (hopt : ∀ n i (x' : HHPlan T G J), (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) →
      (∀ t j, 0 ≤ x'.2.2 t j) →
      (∀ t, E.cost (pv n) (y n) t x' ≤
        E.wealth i (pv n) (hh n, y n) t + ε n * ∑ g, pBlk (retrPPF T (pv n)) t g) →
      E.U i x'.1 ≤ E.U i (hh n i).1) :
    (∀ t j, y0 t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv0 t) y' ≤ val (pBlk pv0 t) (y0 t j)) ∧
    (∀ i, (∀ t g, 0 ≤ (hh0 i).1 t g) ∧ (∀ t g, 0 ≤ (hh0 i).2.1 t g) ∧
      (∀ t j, 0 ≤ (hh0 i).2.2 t j) ∧
      (∀ t, E.cost pv0 y0 t (hh0 i) ≤ E.wealth i pv0 (hh0, y0) t) ∧
      (∀ x' : HHPlan T G J,
        (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
        (∀ t, E.cost pv0 y0 t x' ≤ E.wealth i pv0 (hh0, y0) t) →
        E.U i x'.1 ≤ E.U i (hh0 i).1)) ∧
    (∀ t g, (∑ i, (hh0 i).1 t g) + (∑ i, kOut (hh0 i).2.1 t g)
      ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh0 i).2.1 t g) + ∑ j, y0 t j g) ∧
    (∀ (t : Fin T) j, ∑ i, (hh0 i).2.2 t j ≤ 1) ∧
    (∀ i t, 0 < E.wealth i pv0 (hh0, y0) t) := by
  have hlimA : Tendsto (fun n => (hh n, y n)) atTop (𝓝 (hh0, y0)) :=
    (continuous_snd.tendsto _).comp hlim
  have hlimH : Tendsto hh atTop (𝓝 hh0) := (continuous_fst.tendsto _).comp hlimA
  have hent : ∀ t j, y0 t j ∈ E.Y t j ∧
      ∀ y' ∈ E.Y t j, val (pBlk pv0 t) y' ≤ val (pBlk pv0 t) (y0 t j) := fun t j =>
    ⟨hy0Y t j, fun y' hy' => E.ent_lim pv hh y pv0 hh0 y0 hlim hY t j y' hy'⟩
  obtain ⟨hc0, hk0, hθ0, hS0⟩ := plan_lim hh hh0 hlimH hH hS
  have hW : ∀ i t, 0 < E.wealth i pv0 (hh0, y0) t := fun i t =>
    E.wealth_pos hsurv hpv0 (hh0, y0) hent i t
  exact ⟨hent, fun i => ⟨hc0 i, hk0 i, hθ0 i,
    fun t => E.budget_lim pv hh y ε hε hε0 pv0 hh0 y0 hlim hbud i t,
    fun x' hx1 hx2 hx3 hxb =>
      E.opt_limit i pv hh y ε hε0 pv0 hh0 y0 hlim (hopt · i) (hW i) x' hx1 hx2 hx3 hxb⟩,
    fun t g => E.clear_lim hh y hh0 y0 hlimA ε hε0 hclr t g, hS0, hW⟩


omit [Nonempty I] in
/-- **Closed-economy equilibrium (Step C).** Endowments may be zero everywhere. Under the
survival condition (at every date some enterprise can produce a strictly positive amount of
every good), a perfect-foresight equilibrium with produced capital exists. Every household has
strictly positive wealth at every date, earned only from its stakes and its endowment. -/
theorem closed_equilibrium_exists
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c'))
    (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g) :
    ∃ pv ∈ PPF T G J, ∃ (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ),
      (∀ t j, y t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, E.cost pv y t (hh i) ≤ E.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan T G J,
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, E.cost pv y t x' ≤ E.wealth i pv (hh, y) t) →
          E.U i x'.1 ≤ E.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < E.wealth i pv (hh, y) t) := by
  -- The perturbation sequence `ε n = 1/(n+1)`.
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [div_le_one (by positivity)]
    linarith
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Step A in every perturbed economy.
  have hA := fun n : ℕ => (E.perturb (1 / ((n : ℝ) + 1)) (hε n)).produced_capital_equilibrium_exists hss
  choose pv hpv hh y hY hH hC hS using hA
  have hbud : ∀ n i t, E.cost (pv n) (y n) t (hh n i) ≤
      E.wealth i (pv n) (hh n, y n) t + 1 / ((n : ℝ) + 1) * ∑ g, pBlk (retrPPF T (pv n)) t g :=
    fun n i t => by
      have h := (hH n i).2.2.2.1 t
      rw [E.perturb_budRHS] at h
      exact h
  have hopt_n : ∀ n i (x' : HHPlan T G J), (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) →
      (∀ t j, 0 ≤ x'.2.2 t j) →
      (∀ t, E.cost (pv n) (y n) t x' ≤
        E.wealth i (pv n) (hh n, y n) t + 1 / ((n : ℝ) + 1) * ∑ g, pBlk (retrPPF T (pv n)) t g) →
      E.U i x'.1 ≤ E.U i (hh n i).1 := fun n i x' h1 h2 h3 hb =>
    (hH n i).2.2.2.2 x' h1 h2 h3 (fun t => by rw [E.perturb_budRHS]; exact hb t)
  have hclr : ∀ n t g, (∑ i, (hh n i).1 t g) + (∑ i, kOut (hh n i).2.1 t g) ≤
      (∑ i, (E.ω i t g + 1 / ((n : ℝ) + 1))) + (∑ i, E.kIn (hh n i).2.1 t g) +
        ∑ j, y n t j g :=
    fun n t g => hC n t g
  -- Uniform bounds and compactness.
  obtain ⟨M, -, hMb⟩ := E.uniform_bound
  have hb : ∀ n, (∀ i t g, (hh n i).1 t g ≤ M) ∧ (∀ i (t : Fin T) g, (hh n i).2.1 t g ≤ M) :=
    fun n => hMb (hh n) (y n) _ (hε1 n) (fun i => (hH n i).1) (fun i => (hH n i).2.1)
      (fun t j => (hY n t j).1) (hclr n)
  have hK : IsCompact (PPF T G J ×ˢ ({h : I → HHPlan T G J | ∀ i, h i ∈ hhBox M} ×ˢ
      {y : Fin (T + 1) → J → G → ℝ | ∀ t j, y t j ∈ E.Y t j})) := by
    refine (PPF_compact T).prod (IsCompact.prod ?_ ?_)
    · have e : {h : I → HHPlan T G J | ∀ i, h i ∈ hhBox M} =
          Set.univ.pi (fun _ => hhBox M) := by
        ext h; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      rw [e]; exact isCompact_univ_pi fun _ => hhBox_compact M
    · have e : {y : Fin (T + 1) → J → G → ℝ | ∀ t j, y t j ∈ E.Y t j} =
          Set.univ.pi (fun t => Set.univ.pi (fun j => E.Y t j)) := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      rw [e]; exact isCompact_univ_pi fun t => isCompact_univ_pi fun j => E.Y_compact t j
  have hθle : ∀ n i (t : Fin T) j, (hh n i).2.2 t j ≤ 1 := fun n i t j => by
    have h1 : (hh n i).2.2 t j ≤ ∑ i', (hh n i').2.2 t j :=
      Finset.single_le_sum (fun i' _ => (hH n i').2.2.1 t j) (Finset.mem_univ i)
    linarith [hS n t j]
  have hmem : ∀ n, (pv n, (hh n, y n)) ∈ PPF T G J ×ˢ
      ({h : I → HHPlan T G J | ∀ i, h i ∈ hhBox M} ×ˢ
        {y : Fin (T + 1) → J → G → ℝ | ∀ t j, y t j ∈ E.Y t j}) :=
    fun n => Set.mk_mem_prod (hpv n) (Set.mk_mem_prod
      (fun i => ⟨fun t g => ⟨(hH n i).1 t g, (hb n).1 i t g⟩,
        fun t g => ⟨(hH n i).2.1 t g, (hb n).2 i t g⟩,
        fun t j => ⟨(hH n i).2.2.1 t j, by linarith [hθle n i t j]⟩⟩)
      (fun t j => (hY n t j).1))
  obtain ⟨⟨pv0, hh0, y0⟩, hzK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hεφ : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    hε0.comp hφ.tendsto_atTop
  obtain ⟨hpv0, -, hy0Y⟩ := hzK
  refine ⟨pv0, hpv0, hh0, y0, E.seq_limit hsurv (fun n => pv (φ n)) (fun n => hh (φ n))
    (fun n => y (φ n)) (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) (fun n => hε (φ n)) hεφ
    pv0 hh0 y0 hpv0 hy0Y hlim (fun n t j => (hY (φ n) t j).2)
    (fun n i => ⟨(hH (φ n) i).1, (hH (φ n) i).2.1, (hH (φ n) i).2.2.1⟩)
    (fun n => hS (φ n)) (fun n => hclr (φ n)) (fun n => hbud (φ n)) (fun n => hopt_n (φ n))⟩

end PFClosedEconomy

/-- Concrete closed economy for the joint satisfiability witness.
There is one household, one enterprise and one good.
The horizon is `T = 1`, so there are two dates.
Utility is consumption at date `0` plus consumption at date `1`.
Outside endowments are zero everywhere.
The founding stake is `1`.
The input output coefficient is `1`.
The tradable float is `1 / 2`.
Enterprise output lies between `0` and `1` at every date. -/
noncomputable def closedWitnessEconomy : PFClosedEconomy (Fin 1) (Fin 1) (Fin 1) 1 where
  U := fun _ c => c 0 0 + c 1 0
  U_cont := fun _ => by fun_prop
  U_qc := fun _ r x hx y hy a b ha hb hab => by
    have hx' : r ≤ x 0 0 + x 1 0 := hx
    have hy' : r ≤ y 0 0 + y 1 0 := hy
    have h1 := mul_le_mul_of_nonneg_left hx' ha
    have h2 := mul_le_mul_of_nonneg_left hy' hb
    have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    show r ≤ (a • x + b • y) 0 0 + (a • x + b • y) 1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  ω := fun _ _ _ => 0
  ω_nonneg := fun _ _ _ => le_rfl
  θ₀ := fun _ _ => 1
  θ₀_pos := fun _ _ => one_pos
  θ₀_sum := fun _ => by simp
  A := fun _ _ => 1
  A_nonneg := fun _ _ => zero_le_one
  μ := 1 / 2
  μ_pos := by norm_num
  μ_lt_one := by norm_num
  Y := fun _ _ => Set.Icc 0 (fun _ => 1)
  Y_compact := fun _ _ => isCompact_Icc
  Y_convex := fun _ _ => convex_Icc 0 (fun _ => 1)
  Y_zero := fun _ _ => ⟨le_rfl, fun _ => zero_le_one⟩
  Y_nonneg := fun _ _ _ hy g => hy.1 g

/-- The same concrete economy with zero enterprise output only.
This drops the survival hypothesis of the headline. -/
noncomputable def closedZeroEconomy : PFClosedEconomy (Fin 1) (Fin 1) (Fin 1) 1 where
  U := fun _ c => c 0 0 + c 1 0
  U_cont := fun _ => by fun_prop
  U_qc := fun _ r x hx y hy a b ha hb hab => by
    have hx' : r ≤ x 0 0 + x 1 0 := hx
    have hy' : r ≤ y 0 0 + y 1 0 := hy
    have h1 := mul_le_mul_of_nonneg_left hx' ha
    have h2 := mul_le_mul_of_nonneg_left hy' hb
    have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    show r ≤ (a • x + b • y) 0 0 + (a • x + b • y) 1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  ω := fun _ _ _ => 0
  ω_nonneg := fun _ _ _ => le_rfl
  θ₀ := fun _ _ => 1
  θ₀_pos := fun _ _ => one_pos
  θ₀_sum := fun _ => by simp
  A := fun _ _ => 1
  A_nonneg := fun _ _ => zero_le_one
  μ := 1 / 2
  μ_pos := by norm_num
  μ_lt_one := by norm_num
  Y := fun _ _ => {(0 : Fin 1 → ℝ)}
  Y_compact := fun _ _ => isCompact_singleton
  Y_convex := fun _ _ => convex_singleton 0
  Y_zero := fun _ _ => rfl
  Y_nonneg := fun _ _ _ hy g => by
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact le_rfl

/-- Joint satisfiability witness for `closed_equilibrium_exists`.
The economy is `closedWitnessEconomy`.
Endowments are zero everywhere.
Utility is linear, so the strict quasi-concavity hypothesis holds.
Output `1` is feasible at every date, so survival holds.
The headline is then applied by name. -/
theorem closed_equilibrium_exists_witness :
    (∀ i t g, closedWitnessEconomy.ω i t g = 0) ∧
    ∃ pv ∈ PPF 1 (Fin 1) (Fin 1),
      ∃ (hh : Fin 1 → HHPlan 1 (Fin 1) (Fin 1))
        (y : Fin (1 + 1) → Fin 1 → Fin 1 → ℝ),
      (∀ t j, y t j ∈ closedWitnessEconomy.Y t j ∧
        ∀ y' ∈ closedWitnessEconomy.Y t j,
          val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, closedWitnessEconomy.cost pv y t (hh i)
          ≤ closedWitnessEconomy.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan 1 (Fin 1) (Fin 1),
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) →
          (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, closedWitnessEconomy.cost pv y t x'
            ≤ closedWitnessEconomy.wealth i pv (hh, y) t) →
          closedWitnessEconomy.U i x'.1 ≤ closedWitnessEconomy.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, closedWitnessEconomy.ω i t g)
          + (∑ i, closedWitnessEconomy.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin 1) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < closedWitnessEconomy.wealth i pv (hh, y) t) := by
  have hss : ∀ (i : Fin 1) (c c' : Fin (1 + 1) → Fin 1 → ℝ),
      closedWitnessEconomy.U i c < closedWitnessEconomy.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 →
        closedWitnessEconomy.U i c
          < closedWitnessEconomy.U i ((1 - α) • c + α • c') := by
    intro i c c' h α hα0 _hα1
    have h' : c 0 0 + c 1 0 < c' 0 0 + c' 1 0 := by
      dsimp only [closedWitnessEconomy] at h
      exact h
    dsimp only [closedWitnessEconomy]
    show c 0 0 + c 1 0 < ((1 - α) • c + α • c') 0 0 + ((1 - α) • c + α • c') 1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_pos hα0 (sub_pos.mpr h')]
  have hsurv : ∀ t, ∃ j, ∃ y' ∈ closedWitnessEconomy.Y t j, ∀ g, 0 < y' g :=
    fun _ => ⟨0, fun _ => 1, by simp [closedWitnessEconomy, Pi.le_def], fun _ => one_pos⟩
  exact ⟨fun _ _ _ => by simp [closedWitnessEconomy], closedWitnessEconomy.closed_equilibrium_exists hss hsurv⟩

/-- NEGATIVE for `closed_equilibrium_exists`.
The economy is `closedZeroEconomy`.
It is the witness economy with zero enterprise output only.
This drops the named survival hypothesis `hsurv`.
At the terminal date the share price is zero.
Output and endowments are also zero.
So terminal wealth is zero, not positive.
The full headline conclusion is false. -/
theorem closed_equilibrium_exists_NEGATIVE :
    ¬ (∃ pv ∈ PPF 1 (Fin 1) (Fin 1),
      ∃ (hh : Fin 1 → HHPlan 1 (Fin 1) (Fin 1))
        (y : Fin (1 + 1) → Fin 1 → Fin 1 → ℝ),
      (∀ t j, y t j ∈ closedZeroEconomy.Y t j ∧
        ∀ y' ∈ closedZeroEconomy.Y t j,
          val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
      (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
        (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
        (∀ t, closedZeroEconomy.cost pv y t (hh i)
          ≤ closedZeroEconomy.wealth i pv (hh, y) t) ∧
        (∀ x' : HHPlan 1 (Fin 1) (Fin 1),
          (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) →
          (∀ t j, 0 ≤ x'.2.2 t j) →
          (∀ t, closedZeroEconomy.cost pv y t x'
            ≤ closedZeroEconomy.wealth i pv (hh, y) t) →
          closedZeroEconomy.U i x'.1 ≤ closedZeroEconomy.U i (hh i).1)) ∧
      (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
        ≤ (∑ i, closedZeroEconomy.ω i t g)
          + (∑ i, closedZeroEconomy.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
      (∀ (t : Fin 1) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
      (∀ i t, 0 < closedZeroEconomy.wealth i pv (hh, y) t)) := by
  rintro ⟨pv, hpv, hh, y, hy, _hhh, _hclear, _hshare, hW⟩
  have hy0 : y (Fin.last 1) 0 = 0 := by
    have hmem : y (Fin.last 1) 0 ∈ ({0} : Set (Fin 1 → ℝ)) := (hy (Fin.last 1) 0).1
    exact Set.mem_singleton_iff.mp hmem
  have hω : ∀ i t g, closedZeroEconomy.ω i t g = 0 :=
    fun _ _ _ => by simp [closedZeroEconomy]
  have hw : closedZeroEconomy.wealth 0 pv (hh, y) (Fin.last 1) = 0 := by
    unfold PFClosedEconomy.wealth
    rw [retrPPF_fix 1 pv hpv]
    have hpvT : pv (1, Sum.inr 0) = 0 := hpv.2 0
    have hy00 : y 1 0 0 = 0 := by
      have hcongr := congrFun hy0 0
      simpa using hcongr
    simp [hy00, hpvT, hω, pBlk, vBlk, val, posY]
  have hW0 := hW 0 (Fin.last 1)
  rw [hw] at hW0
  exact lt_irrefl 0 hW0

#print axioms ClosedProducedPath.PFClosedEconomy.perturb_budRHS
#print axioms ClosedProducedPath.PFClosedEconomy.wealth_pos
#print axioms ClosedProducedPath.PFClosedEconomy.uniform_bound
#print axioms ClosedProducedPath.PFClosedEconomy.opt_limit
#print axioms ClosedProducedPath.PFClosedEconomy.seq_limit
#print axioms ClosedProducedPath.PFClosedEconomy.closed_equilibrium_exists
#print axioms ClosedProducedPath.closed_equilibrium_exists_witness
#print axioms ClosedProducedPath.closed_equilibrium_exists_NEGATIVE

end ClosedProducedPath
