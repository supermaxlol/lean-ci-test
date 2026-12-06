import Mathlib

/-!
# Stage 859: Boyd–Wong nonlinear contractions and global monotone box convergence for forward ownership dynamics

Ported and adapted to Lean 4.35 from `PaperLib.Analysis.FixedPoint.BoydWong` and
`PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder` (The PaperLib contributors, Apache 2.0
license), with original forward-ownership convergence bridges appended below. All proofs depend
strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Boyd–Wong (1969) nonlinear `φ`-contraction theorem** (`BoydWongCore`): existence, uniqueness,
   and global Picard convergence on complete metric spaces and closed forward-invariant subsets
   strictly beyond Banach Lipschitz contractions, with sharpness counterexamples.
2. **Generalized-quadrant orderings & global monotone box convergence** (`OrthantCore`): global
   existence, uniqueness, and attractivity of fixed points on compact boxes `Set.Icc a b` under
   coordinatewise monotonicity or planar cooperativity (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`,
   `existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`) with no contraction assumption.
3. **Ownership-GE forward dynamics bridge (`OwnershipForwardDynamics`)**:
   - `forward_ownership_boydWong_unique`: global uniqueness and Picard convergence of non-contractive
     sublinear forward ownership operators (`dist (T x) (T y) ≤ c * dist x y / (1 + a₀ * dist x y)`).
   - `positive_monotone_forward_box_convergence`: global convergence of every trajectory in a
     strictly positive ownership price/return box `[a, b]` to the unique positive fixed point.
   - `cooperative_two_fund_return_convergence`: concrete 2-fund cooperative return-adjustment
     system on `[1, 2] × [1, 2]` globally attracting every starting return pair to `(3/2, 3/2)`.
-/

namespace MonotoneBoxConvergence

/-!
# Boyd--Wong Nonlinear Contractions and Fixed-Point Theorem

This module formalizes the Boyd--Wong (1969) nonlinear contraction fixed-point theorem on complete
metric spaces and closed forward-invariant subsets, together with closure rules for Boyd--Wong
comparison gauges, Banach contraction specialization, non-Lipschitz-contractive positive examples,
and sharpness counterexamples showing that neither completeness nor right upper semicontinuity can
be omitted.

## Main declarations

- `IsBoydWongGauge`, `IsBoydWongGauge.exists_lt_eventually_le`,
  `IsBoydWongGauge.of_upperSemicontinuousOn`, `IsBoydWongGauge.of_continuousOn`,
  `isBoydWongGauge_const_mul`, `isBoydWongGauge_mul_div_one_add`, `IsBoydWongGauge.const_mul`:
  Boyd--Wong comparison functions $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
  $\varphi(t) < t$ and right upper semicontinuity at every $t > 0$.
- `existsUnique_fixedPoint_of_rightLt`, `IsBoydWongGauge.existsUnique_fixedPoint`,
  `IsBoydWongGauge.tendsto_iterate_fixedPoint`, `IsBoydWongGauge.existsUnique_fixedPointOn`,
  `boydWongFixedPoint`, `boydWongFixedPoint_isFixedPt`, `eq_boydWongFixedPoint_of_isFixedPt`,
  `tendsto_iterate_boydWongFixedPoint`: existence, uniqueness, and global Picard iteration
  convergence for Boyd--Wong contractions on complete nonempty metric spaces and closed subsets.
- `sublinearBoydWongMap`, `abs_sublinearBoydWongMap_sub_le`,
  `not_lipschitzWith_sublinearBoydWongMap`, `tendsto_iterate_sublinearBoydWongMap`: genuine
  sublinear Boyd--Wong contraction on $\mathbb{R}$ failing every strict Lipschitz contraction bound
  $k < 1$.
- `exists_no_fixedPoint_boydWong_incomplete`,
  `exists_no_fixedPoint_complete_ultrametric_without_usc`: sharpness counterexamples demonstrating
  that completeness and right upper semicontinuity are each indispensable.
-/



namespace BoydWongCore

open Filter Function Set Topology
open scoped NNReal

section BoydWongGauge

/-- A real comparison function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Boyd--Wong gauge* if
for every $t > 0$, $\varphi(t) < t$ and $\varphi$ is upper semicontinuous from the right at $t$
(within $[t, \infty)$). -/
def IsBoydWongGauge (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t

/-- Equational unfolding of `IsBoydWongGauge`. -/
lemma isBoydWongGauge_def (φ : ℝ → ℝ) :
    IsBoydWongGauge φ =
      (∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t) :=
  rfl

/-- Characterization expanding `IsBoydWongGauge`. -/
@[simp, grind =]
lemma isBoydWongGauge_iff {φ : ℝ → ℝ} :
    IsBoydWongGauge φ ↔ ∀ t : ℝ, 0 < t → φ t < t ∧ UpperSemicontinuousWithinAt φ (Ici t) t :=
  Iff.rfl

namespace IsBoydWongGauge

/-- Strict sub-identity bound $\varphi(t) < t$ for every $t > 0$. -/
lemma lt {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) : φ t < t :=
  (hφ t ht).1

/-- Right upper semicontinuity of a Boyd--Wong gauge within $[t, \infty)$ at every $t > 0$. -/
lemma upperSemicontinuousWithinAt {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) :
    UpperSemicontinuousWithinAt φ (Ici t) t :=
  (hφ t ht).2

/-- At every $t > 0$, a Boyd--Wong gauge satisfies $\varphi(s) \le \eta < t$ for all $s$ near $t$
within $[t, \infty)$ and some constant $\eta < t$. -/
theorem exists_lt_eventually_le {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ) {t : ℝ} (ht : 0 < t) :
    ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η := by
  refine ⟨(φ t + t) / 2, by linarith [hφ.lt ht], ?_⟩
  exact ((hφ.upperSemicontinuousWithinAt ht) ((φ t + t) / 2)
    (by linarith [hφ.lt ht])).mono fun _ hs ↦ hs.le

/-- Any comparison function that is strictly sub-identity and upper semicontinuous on $(0, \infty)$
is a Boyd--Wong gauge. -/
theorem of_upperSemicontinuousOn {φ : ℝ → ℝ} (husc : UpperSemicontinuousOn φ (Ioi 0))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) : IsBoydWongGauge φ := fun t ht ↦
  ⟨hlt t ht, (husc t ht).mono fun _ hs ↦ ht.trans_le hs⟩

/-- Any comparison function that is strictly sub-identity and continuous on $(0, \infty)$ is a
Boyd--Wong gauge. -/
theorem of_continuousOn {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ioi 0))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) : IsBoydWongGauge φ :=
  of_upperSemicontinuousOn hcont.upperSemicontinuousOn hlt

end IsBoydWongGauge

/-- The identically zero function is a Boyd--Wong gauge. -/
theorem isBoydWongGauge_zero : IsBoydWongGauge (0 : ℝ → ℝ) :=
  IsBoydWongGauge.of_continuousOn continuousOn_const fun _ ht ↦ ht

/-- Linear scaling $t \mapsto c t$ with $c < 1$ is a Boyd--Wong gauge. -/
theorem isBoydWongGauge_const_mul {c : ℝ} (hc1 : c < 1) :
    IsBoydWongGauge (fun t : ℝ ↦ c * t) :=
  IsBoydWongGauge.of_continuousOn (continuous_const.mul continuous_id).continuousOn
    fun _ ht ↦ by nlinarith

/-- Every `ContractingWith K` Lipschitz contraction induces a linear Boyd--Wong gauge
$t \mapsto (K : \mathbb{R}) t$. -/
theorem isBoydWongGauge_of_contractingWith {α : Type*} [EMetricSpace α] {K : ℝ≥0} {T : α → α}
    (hT : ContractingWith K T) : IsBoydWongGauge (fun t : ℝ ↦ (K : ℝ) * t) :=
  isBoydWongGauge_const_mul (NNReal.coe_lt_one.mpr hT.1)

/-- Sublinear rational comparison gauge $t \mapsto \frac{c t}{1 + a t}$ for $c \le 1$ and $a > 0$ is
a Boyd--Wong gauge. -/
theorem isBoydWongGauge_mul_div_one_add {c a : ℝ} (hc1 : c ≤ 1) (ha : 0 < a) :
    IsBoydWongGauge (fun t : ℝ ↦ c * t / (1 + a * t)) := by
  refine IsBoydWongGauge.of_continuousOn ?_ fun t ht ↦ ?_
  · refine (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun t ht ↦ ?_
    have htpos : 0 < t := ht
    exact ne_of_gt (by positivity)
  · have hden : 1 < 1 + a * t := lt_add_of_pos_right 1 (mul_pos ha ht)
    rw [div_lt_iff₀ (by positivity)]
    calc
      c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc1 ht.le
      _ = t := one_mul t
      _ < t * (1 + a * t) := lt_mul_of_one_lt_right ht hden

/-- Multiplying a nonnegative Boyd--Wong gauge on $(0, \infty)$ by a scalar $c \in [0, 1]$
yields a Boyd--Wong gauge. -/
theorem IsBoydWongGauge.const_mul {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hφ_nn : ∀ t, 0 < t → 0 ≤ φ t) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsBoydWongGauge (fun t ↦ c * φ t) := by
  intro t ht
  refine ⟨by nlinarith [hφ.lt ht, hφ_nn t ht], fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · simp only [zero_mul] at hy ⊢
    exact Eventually.of_forall fun _ ↦ hy
  · have hydiv : φ t < y / c := (lt_div_iff₀' hcpos).mpr hy
    exact ((hφ.upperSemicontinuousWithinAt ht) (y / c) hydiv).mono
      fun _ hs ↦ (lt_div_iff₀' hcpos).mp hs

/-- Positive witness for `IsBoydWongGauge`. -/
theorem exists_isBoydWongGauge : ∃ φ : ℝ → ℝ, IsBoydWongGauge φ :=
  ⟨fun t ↦ (1 / 2 : ℝ) * t, isBoydWongGauge_const_mul (by norm_num)⟩

/-- The identity map fails `IsBoydWongGauge`. -/
theorem not_isBoydWongGauge_id : ¬ IsBoydWongGauge (id : ℝ → ℝ) := fun h ↦
  lt_irrefl (1 : ℝ) (h.lt zero_lt_one)

/-- Piecewise gauge jumping up at $t = 1$ from the right satisfies $\varphi(t) < t$ for all $t > 0$
yet fails `IsBoydWongGauge` due to loss of right upper semicontinuity at $t = 1$. -/
theorem not_isBoydWongGauge_ultrametricJump :
    (∀ t : ℝ, 0 < t → (if t ≤ 1 then t / 2 else (t + 1) / 2) < t) ∧
      ¬ IsBoydWongGauge (fun t : ℝ ↦ if t ≤ 1 then t / 2 else (t + 1) / 2) := by
  refine ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩
  · split_ifs with hle <;> linarith
  · obtain ⟨η, hη, hev⟩ := h.exists_lt_eventually_le zero_lt_one
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let s : ℝ := 1 + min (δ / 2) ((1 - η) / 2)
    have hmin_pos : 0 < min (δ / 2) ((1 - η) / 2) :=
      lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hη))
    have hs_mem : s ∈ Ici (1 : ℝ) := by change (1 : ℝ) ≤ s; dsimp [s]; linarith
    have hs_dist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [s]; linarith)]
      have : s - 1 ≤ δ / 2 := by dsimp [s]; linarith [min_le_left (δ / 2) ((1 - η) / 2)]
      linarith
    have hle := hδ hs_dist hs_mem
    have hgt1 : ¬ s ≤ 1 := by dsimp [s]; linarith
    simp only [hgt1, ↓reduceIte] at hle
    linarith [min_le_right (δ / 2) ((1 - η) / 2)]

end BoydWongGauge

section BoydWongFixedPoint

/-- Every map on a metric space satisfying $d(T x, T y) \le \varphi(d(x, y))$ with $\varphi(t) < t$
for $t > 0$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_dist_le {α : Type*} [MetricSpace α] {T : α → α} {φ : ℝ → ℝ}
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (hlt : ∀ t : ℝ, 0 < t → φ t < t) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
  · simp only [dist_eq_zero.mp h0.symm, dist_self, le_refl]
  · exact (hT x y).trans (hlt _ hpos).le

private lemma antitone_dist_iterate_succ {α : Type*} [MetricSpace α] {T : α → α}
    {φ : ℝ → ℝ} (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) (x₀ : α) :
    Antitone (fun n : ℕ ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) := by
  have hlip : LipschitzWith 1 T := lipschitzWith_one_of_dist_le hT hlt
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ_apply' T (n + 1)]
  nth_rw 2 [Function.iterate_succ_apply' T n]
  simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul (T^[n + 1] x₀) (T^[n] x₀)

private lemma tendsto_dist_iterate_succ_zero {α : Type*} [MetricSpace α] {T : α → α}
    {φ : ℝ → ℝ} (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) (x₀ : α) :
    Tendsto (fun n : ℕ ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀)
  have hanti : Antitone a := antitone_dist_iterate_succ hT hlt x₀
  have hbdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨_, hn⟩ ↦ hn ▸ dist_nonneg⟩
  let L : ℝ := sInf (Set.range a)
  have htend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun _ ↦ dist_nonneg
  have hmem : ∀ n : ℕ, a n ∈ Ici L := fun n ↦ ciInf_le hbdd n
  have htend_within : Tendsto a atTop (𝓝[Ici L] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a htend (Eventually.of_forall hmem)
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · simpa only [a, L, ← hL0] using htend
  · obtain ⟨η, hη, hev⟩ := hbound L hLpos
    obtain ⟨n, hn⟩ := (htend_within.eventually hev).exists
    have hsucc_le : a (n + 1) ≤ φ (a n) := by
      simpa only [a, Function.iterate_succ_apply'] using hT (T^[n + 1] x₀) (T^[n] x₀)
    have hL_le : L ≤ a (n + 1) := hmem (n + 1)
    exact False.elim (not_lt.mpr (hL_le.trans (hsucc_le.trans hn)) hη)

private lemma cauchySeq_iterate_of_rightLt {α : Type*} [MetricSpace α] {T : α → α} {φ : ℝ → ℝ}
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) (x₀ : α) :
    CauchySeq (fun n : ℕ ↦ T^[n] x₀) := by
  classical
  let x : ℕ → α := fun n ↦ T^[n] x₀
  let a : ℕ → ℝ := fun n ↦ dist (x (n + 1)) (x n)
  have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_dist_iterate_succ_zero hT hlt hbound x₀
  by_contra hcauchy
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hnot⟩ := hcauchy
  obtain ⟨η, hη, hev⟩ := hbound ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ha_tend) (min (ε / 2) ((ε - η) / 4))
    (lt_min (half_pos hε) (by linarith))
  have hK_half : ∀ n ≥ K, a n < ε / 2 := fun n hn ↦ by
    have h1 := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hpair : ∀ k : ℕ, ∃ m n : ℕ, k ≤ n ∧ n < m ∧ ε ≤ dist (x m) (x n) := fun k ↦ by
    obtain ⟨p, hp, q, hq, hpq⟩ := hnot k
    rcases lt_trichotomy p q with hlt_pq | rfl | hgt_pq
    · exact ⟨q, p, hp, hlt_pq, by rwa [dist_comm]⟩
    · simp only [dist_self] at hpq
      exact False.elim (lt_irrefl 0 (hε.trans_le hpq))
    · exact ⟨p, q, hq, hgt_pq, hpq⟩
  have hstep : ∀ k ≥ K, ∃ m n : ℕ,
      k ≤ n ∧ n + 1 < m ∧ dist (x (m - 1)) (x n) < ε ∧ ε ≤ dist (x m) (x n) := by
    intro k hk
    have hfind : ∀ n : ℕ, (∃ m : ℕ, n < m ∧ ε ≤ dist (x m) (x n)) →
        k ≤ n → ∃ m : ℕ, n + 1 < m ∧ dist (x (m - 1)) (x n) < ε ∧ ε ≤ dist (x m) (x n) := by
      intro n hne hn_ge
      let P : ℕ → Prop := fun m ↦ n < m ∧ ε ≤ dist (x m) (x n)
      have hm_spec : n < Nat.find hne ∧ ε ≤ dist (x (Nat.find hne)) (x n) := Nat.find_spec hne
      have hm_gt_succ : n + 1 < Nat.find hne := by
        by_contra hle
        have heq : Nat.find hne = n + 1 := by omega
        have ha_lt := hK_half n (hk.trans hn_ge)
        have hε_le : ε ≤ a n := by simpa [a, heq] using hm_spec.2
        linarith
      have hprev_lt : dist (x (Nat.find hne - 1)) (x n) < ε := by
        by_contra hge
        have hprev_ge : ε ≤ dist (x (Nat.find hne - 1)) (x n) := not_lt.mp hge
        have hlt_find : Nat.find hne - 1 < Nat.find hne := by omega
        have hnot_P : ¬ P (Nat.find hne - 1) := Nat.find_min hne hlt_find
        exact hnot_P ⟨by omega, hprev_ge⟩
      exact ⟨Nat.find hne, hm_gt_succ, hprev_lt, hm_spec.2⟩
    have hnk : ∃ n : ℕ, k ≤ n ∧ ∃ m : ℕ, n < m ∧ ε ≤ dist (x m) (x n) := by
      obtain ⟨m, n, hn, hnm, hd⟩ := hpair k
      exact ⟨n, hn, m, hnm, hd⟩
    obtain ⟨n, hn_ge, hne⟩ := hnk
    obtain ⟨m, hm1, hm2, hm3⟩ := hfind n hne hn_ge
    exact ⟨m, n, hn_ge, hm1, hm2, hm3⟩
  let mSeq : ℕ → ℕ := fun k ↦ if hk : K ≤ k then (hstep k hk).choose else 0
  let nSeq : ℕ → ℕ := fun k ↦ if hk : K ≤ k then (hstep k hk).choose_spec.choose else 0
  let dSeq : ℕ → ℝ := fun k ↦ dist (x (mSeq k)) (x (nSeq k))
  have hmSeq_eq : ∀ k (hk : K ≤ k), mSeq k = (hstep k hk).choose := fun k hk ↦ by
    simp only [mSeq, hk, ↓reduceDIte]
  have hnSeq_eq : ∀ k (hk : K ≤ k), nSeq k = (hstep k hk).choose_spec.choose := fun k hk ↦ by
    simp only [nSeq, hk, ↓reduceDIte]
  have hd_mem : ∀ᶠ k in atTop, dSeq k ∈ Ici ε := by
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    dsimp [dSeq]
    rw [hmSeq_eq k hk, hnSeq_eq k hk]
    exact (hstep k hk).choose_spec.choose_spec.2.2.2
  have hd_tend : Tendsto dSeq atTop (𝓝 ε) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ha_tend r hr
    refine ⟨max K K₁, fun k hk ↦ ?_⟩
    have hkK : K ≤ k := (le_max_left K K₁).trans hk
    have hkK₁ : K₁ ≤ k := (le_max_right K K₁).trans hk
    have hspec := (hstep k hkK).choose_spec.choose_spec
    have hm_gt : nSeq k + 1 < mSeq k := by
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.1
    have hprev_lt : dist (x (mSeq k - 1)) (x (nSeq k)) < ε := by
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.2.1
    have hge_ε : ε ≤ dSeq k := by
      dsimp [dSeq]
      rw [hmSeq_eq k hkK, hnSeq_eq k hkK]
      exact hspec.2.2.2
    have hm1_ge : K₁ ≤ mSeq k - 1 := by
      have hn_ge : k ≤ nSeq k := by
        rw [hnSeq_eq k hkK]
        exact hspec.1
      omega
    have ha_lt_r : a (mSeq k - 1) < r := by
      have h1 := hK₁ (mSeq k - 1) hm1_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have htri : dSeq k ≤ a (mSeq k - 1) + dist (x (mSeq k - 1)) (x (nSeq k)) := by
      have hm_eq : mSeq k - 1 + 1 = mSeq k := by omega
      have htri0 := dist_triangle (x (mSeq k)) (x (mSeq k - 1)) (x (nSeq k))
      simpa [dSeq, a, hm_eq] using htri0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_ε)]
    linarith
  have hd_within : Tendsto dSeq atTop (𝓝[Ici ε] ε) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within dSeq hd_tend hd_mem
  have hfinal : ∀ᶠ k in atTop, K ≤ k ∧ φ (dSeq k) ≤ η :=
    (eventually_ge_atTop K).and (hd_within.eventually hev)
  obtain ⟨k, hk, hφd⟩ := hfinal.exists
  have hspec := (hstep k hk).choose_spec.choose_spec
  have hn_ge : K ≤ nSeq k := hk.trans (by rw [hnSeq_eq k hk]; exact hspec.1)
  have hm_ge : K ≤ mSeq k := by
    have hm_gt : nSeq k + 1 < mSeq k := by
      rw [hmSeq_eq k hk, hnSeq_eq k hk]
      exact hspec.2.1
    omega
  have ha_m : a (mSeq k) < (ε - η) / 4 := by
    have h1 := hK (mSeq k) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have ha_n : a (nSeq k) < (ε - η) / 4 := by
    have h1 := hK (nSeq k) hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hge_ε : ε ≤ dSeq k := by
    dsimp [dSeq]
    rw [hmSeq_eq k hk, hnSeq_eq k hk]
    exact hspec.2.2.2
  have htri4 : dSeq k ≤
      a (mSeq k) + dist (x (mSeq k + 1)) (x (nSeq k + 1)) + a (nSeq k) := by
    have h1 := dist_triangle (x (mSeq k)) (x (mSeq k + 1)) (x (nSeq k))
    have h2 := dist_triangle (x (mSeq k + 1)) (x (nSeq k + 1)) (x (nSeq k))
    have hcomm1 : dist (x (mSeq k)) (x (mSeq k + 1)) = a (mSeq k) := dist_comm _ _
    have hcomm2 : dist (x (nSeq k + 1)) (x (nSeq k)) = a (nSeq k) := rfl
    linarith [h1, h2]
  have hstep_T : dist (x (mSeq k + 1)) (x (nSeq k + 1)) ≤ φ (dSeq k) := by
    simpa only [dSeq, x, Function.iterate_succ_apply'] using hT (T^[mSeq k] x₀) (T^[nSeq k] x₀)
  linarith

/-- Generalized Boyd--Wong fixed-point theorem: on a complete nonempty metric space, any map
satisfying $d(T x, T y) \le \varphi(d(x, y))$ with $\varphi(t) < t$ and
$\exists \eta < t,\, \forallᶠ s \in \mathcal{N}_{[t,\infty)}(t),\, \varphi(s) \le \eta$ for all
$t > 0$ has a unique fixed point to which every Picard orbit $T^n(x_0)$ converges. -/
theorem tendsto_iterate_fixedPoint_of_rightLt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) (φ : ℝ → ℝ) (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) :
    ∃ xStar : α, IsFixedPt T xStar ∧ (∀ y : α, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : α, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  have hlip : LipschitzWith 1 T := lipschitzWith_one_of_dist_le hT hlt
  have hunique : ∀ x y : α, IsFixedPt T x → IsFixedPt T y → x = y := by
    intro x y hx hy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    have h1 := hT x y
    rw [hx.eq, hy.eq] at h1
    exact (hlt (dist x y) hpos).not_ge h1
  obtain ⟨xbase⟩ := ‹Nonempty α›
  have hcauchy0 : CauchySeq (fun n : ℕ ↦ T^[n] xbase) :=
    cauchySeq_iterate_of_rightLt hT hlt hbound xbase
  obtain ⟨xStar, hxStar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy0
  have hxStar_fp : IsFixedPt T xStar :=
    isFixedPt_of_tendsto_iterate hxStar_tend hlip.continuous.continuousAt
  refine ⟨xStar, hxStar_fp, fun y hy ↦ hunique y xStar hy hxStar_fp, fun x₀ ↦ ?_⟩
  obtain ⟨yStar, hyStar_tend⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_iterate_of_rightLt hT hlt hbound x₀)
  have hyStar_fp : IsFixedPt T yStar :=
    isFixedPt_of_tendsto_iterate hyStar_tend hlip.continuous.continuousAt
  rwa [hunique yStar xStar hyStar_fp hxStar_fp] at hyStar_tend

/-- Generalized Boyd--Wong uniqueness-and-existence fixed-point statement under the right-limit
upper bound $\exists \eta < t,\, \forallᶠ s \in \mathcal{N}_{[t,\infty)}(t),\, \varphi(s) \le \eta$.
-/
theorem existsUnique_fixedPoint_of_rightLt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) (φ : ℝ → ℝ) (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y))
    (hlt : ∀ t : ℝ, 0 < t → φ t < t)
    (hbound : ∀ t : ℝ, 0 < t → ∃ η < t, ∀ᶠ s in 𝓝[Ici t] t, φ s ≤ η) :
    ∃! xStar : α, IsFixedPt T xStar := by
  obtain ⟨xStar, hxStar, hunique, _⟩ :=
    tendsto_iterate_fixedPoint_of_rightLt T φ hT hlt hbound
  exact ⟨xStar, hxStar, hunique⟩

namespace IsBoydWongGauge

/-- **Boyd--Wong Fixed-Point Theorem** (1969): if $(X, d)$ is a complete nonempty metric space,
$\varphi$ is a Boyd--Wong gauge, and $T : X \to X$ satisfies $d(T x, T y) \le \varphi(d(x, y))$
for all $x, y \in X$, then $T$ has a unique fixed point in $X$ and every Picard orbit converges
to it. -/
theorem tendsto_iterate_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃ xStar : α, IsFixedPt T xStar ∧ (∀ y : α, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ : α, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) :=
  tendsto_iterate_fixedPoint_of_rightLt T φ hT (fun _ ht ↦ hφ.lt ht)
    (fun _ ht ↦ hφ.exists_lt_eventually_le ht)

/-- **Boyd--Wong Fixed-Point Theorem** (existence and uniqueness form): under `IsBoydWongGauge φ`
and $d(T x, T y) \le \varphi(d(x, y))$ on a complete nonempty metric space, $T$ admits a unique
fixed point. -/
theorem existsUnique_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃! xStar : α, IsFixedPt T xStar :=
  existsUnique_fixedPoint_of_rightLt T φ hT (fun _ ht ↦ hφ.lt ht)
    (fun _ ht ↦ hφ.exists_lt_eventually_le ht)

/-- Subset Boyd--Wong fixed-point theorem: if $s \subseteq X$ is a closed nonempty
forward-invariant subset of a complete metric space and $T$ satisfies
$d(T x, T y) \le \varphi(d(x, y))$ on $s$ for a Boyd--Wong gauge $\varphi$, then $T$ has a unique
fixed point in $s$ and Picard orbits starting in $s$ converge to it. -/
theorem existsUnique_fixedPointOn {α : Type*} [MetricSpace α] [CompleteSpace α] {s : Set α}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) {T : α → α} (hmaps : MapsTo T s s)
    {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ φ (dist x y)) :
    ∃ xStar ∈ s, IsFixedPt T xStar ∧ (∀ y ∈ s, IsFixedPt T y → y = xStar) ∧
      ∀ x₀ ∈ s, Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xStar) := by
  have : Nonempty s := hs_ne.to_subtype
  have : CompleteSpace s := hs_closed.isComplete.completeSpace_coe
  let R : s → s := hmaps.restrict T s s
  obtain ⟨⟨xStar, hxStar_mem⟩, hxStar_fp, hunique, htend⟩ :=
    hφ.tendsto_iterate_fixedPoint (T := R) fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ hT x hx y hy
  refine ⟨xStar, hxStar_mem, Subtype.ext_iff.mp hxStar_fp, ?_, ?_⟩
  · intro y hy hy_fp
    exact Subtype.ext_iff.mp (hunique ⟨y, hy⟩ (Subtype.ext hy_fp))
  · intro x₀ hx₀
    have hcoe := (continuous_subtype_val.tendsto ⟨xStar, hxStar_mem⟩).comp (htend ⟨x₀, hx₀⟩)
    have hfun : (Subtype.val ∘ fun n ↦ R^[n] ⟨x₀, hx₀⟩) = fun n ↦ T^[n] x₀ := by
      ext n
      dsimp only [comp_apply, R]
      exact (congrArg (fun f : s → s ↦ (f ⟨x₀, hx₀⟩).1) (MapsTo.iterate_restrict hmaps n)).trans rfl
    rwa [hfun] at hcoe

end IsBoydWongGauge

/-- The unique fixed point of a Boyd--Wong contraction $T$ on a complete nonempty metric space. -/
noncomputable def boydWongFixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) : α :=
  Classical.choose (hφ.tendsto_iterate_fixedPoint hT)

/-- Defining specification of `boydWongFixedPoint` via `Classical.choose`. -/
lemma boydWongFixedPoint_def {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    boydWongFixedPoint T hφ hT = Classical.choose (hφ.tendsto_iterate_fixedPoint hT) :=
  rfl

/-- `boydWongFixedPoint` is a fixed point of $T$. -/
theorem boydWongFixedPoint_isFixedPt {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    IsFixedPt T (boydWongFixedPoint T hφ hT) :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).1

/-- Uniqueness of `boydWongFixedPoint`: every fixed point of $T$ coincides with
`boydWongFixedPoint T hφ hT`. -/
theorem eq_boydWongFixedPoint_of_isFixedPt {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) {y : α} (hy : IsFixedPt T y) :
    y = boydWongFixedPoint T hφ hT :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).2.1 y hy

/-- Pointwise evaluation `T (boydWongFixedPoint T hφ hT) = boydWongFixedPoint T hφ hT`. -/
lemma boydWongFixedPoint_apply {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) :
    T (boydWongFixedPoint T hφ hT) = boydWongFixedPoint T hφ hT :=
  boydWongFixedPoint_isFixedPt T hφ hT

/-- Every Picard orbit $T^n(x_0)$ converges to `boydWongFixedPoint T hφ hT`. -/
theorem tendsto_iterate_boydWongFixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] (T : α → α) {φ : ℝ → ℝ} (hφ : IsBoydWongGauge φ)
    (hT : ∀ x y : α, dist (T x) (T y) ≤ φ (dist x y)) (x₀ : α) :
    Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 (boydWongFixedPoint T hφ hT)) :=
  (Classical.choose_spec (hφ.tendsto_iterate_fixedPoint hT)).2.2 x₀

end BoydWongFixedPoint

section WitnessesAndSharpness

/-- Sublinear self-map $g(s) = \frac{s}{1 + |s|}$ on $\mathbb{R}$, satisfying a genuine Boyd--Wong
contraction with gauge $t \mapsto \frac{t}{1 + t / 2}$ while failing every global strict Lipschitz
bound $k < 1$. -/
noncomputable def sublinearBoydWongMap (s : ℝ) : ℝ :=
  s / (1 + |s|)

/-- Equational unfolding of `sublinearBoydWongMap`. -/
lemma sublinearBoydWongMap_def :
    sublinearBoydWongMap = fun s : ℝ ↦ s / (1 + |s|) :=
  rfl

/-- Pointwise evaluation of `sublinearBoydWongMap`. -/
@[simp, grind =]
lemma sublinearBoydWongMap_apply (s : ℝ) :
    sublinearBoydWongMap s = s / (1 + |s|) :=
  rfl

private lemma sublinearBoydWongMap_bound_nonneg_nonpos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u / (1 + u) + v / (1 + v) ≤ (u + v) / (1 + (u + v) / 2) := by
  have hd1 : 0 < (1 + u) * (1 + v) := by positivity
  have hd2 : 0 < 1 + (u + v) / 2 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg (u - v)]

private lemma sublinearBoydWongMap_bound_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + u) - v / (1 + v)| ≤ |u - v| / (1 + |u - v| / 2) := by
  have hd1 : 0 < (1 + u) * (1 + v) := by positivity
  have hd2 : 0 < 1 + |u - v| / 2 := by positivity
  have heq : u / (1 + u) - v / (1 + v) = (u - v) / ((1 + u) * (1 + v)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    ring_nf
  rw [heq, abs_div, abs_of_pos hd1]
  rw [div_le_div_iff₀ hd1 hd2]
  have habs : |u - v| ≤ u + v := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : 1 + |u - v| / 2 ≤ (1 + u) * (1 + v) := by nlinarith
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Exact Boyd--Wong modulus bound for `sublinearBoydWongMap`: for all $s, t \in \mathbb{R}$,
$|g(s) - g(t)| \le \frac{|s - t|}{1 + |s - t| / 2}$. -/
theorem abs_sublinearBoydWongMap_sub_le (s t : ℝ) :
    dist (sublinearBoydWongMap s) (sublinearBoydWongMap t) ≤
      dist s t / (1 + dist s t / 2) := by
  simp only [Real.dist_eq, sublinearBoydWongMap_apply]
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · simp only [abs_of_nonneg hs, abs_of_nonneg ht]
    exact sublinearBoydWongMap_bound_nonneg hs ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have heq : s / (1 + |s|) - t / (1 + |t|) = s / (1 + s) + (-t) / (1 + -t) := by
      rw [abs_of_nonneg hs, abs_of_nonpos ht]
      ring
    have hdiff : |s - t| = s + -t := by
      rw [abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
      ring
    rw [heq, abs_of_nonneg (by positivity), hdiff]
    exact sublinearBoydWongMap_bound_nonneg_nonpos hs hnt
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have heq : s / (1 + |s|) - t / (1 + |t|) = -((-s) / (1 + -s) + t / (1 + t)) := by
      rw [abs_of_nonpos hs, abs_of_nonneg ht]
      ring
    have hdiff : |s - t| = -s + t := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity), hdiff]
    exact sublinearBoydWongMap_bound_nonneg_nonpos hns ht
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [abs_of_nonpos hs, abs_of_nonpos ht]
    have h1 : s / (1 + -s) - t / (1 + -t) = -((-s) / (1 + -s) - (-t) / (1 + -t)) := by ring
    have h2 : |s - t| = |(-s) - (-t)| := by rw [← abs_neg, neg_sub, sub_eq_add_neg]; ring_nf
    rw [h1, abs_neg, h2]
    exact sublinearBoydWongMap_bound_nonneg hns hnt

/-- `sublinearBoydWongMap` is not a strict Lipschitz contraction for any $k < 1$ (showing that
the Banach fixed-point theorem does not apply globally). -/
theorem not_lipschitzWith_sublinearBoydWongMap {k : ℝ≥0} (hk : k < 1) :
    ¬ LipschitzWith k sublinearBoydWongMap := by
  intro hlip
  have hkpos : (0 : ℝ) < 1 - (k : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hk)
  let r : ℝ := (1 - (k : ℝ)) / (2 * (k : ℝ) + 2)
  have hr_pos : 0 < r := div_pos hkpos (by positivity)
  have hbound := hlip.dist_le_mul r (-r)
  have hnorm : dist (sublinearBoydWongMap r) (sublinearBoydWongMap (-r)) = 2 * r / (1 + r) := by
    rw [Real.dist_eq, sublinearBoydWongMap_apply, sublinearBoydWongMap_apply, abs_neg,
      abs_of_pos hr_pos, neg_div, sub_neg_eq_add, ← two_mul,
      abs_of_pos (by positivity : 0 < 2 * (r / (1 + r)))]
    ring
  have hdist : dist r (-r) = 2 * r := by
    rw [Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hnorm, hdist] at hbound
  have hdiv : 2 * r / (1 + r) ≤ (k : ℝ) * (2 * r) ↔ 1 ≤ (k : ℝ) * (1 + r) := by
    have hr1 : 0 < 1 + r := by positivity
    rw [div_le_iff₀ hr1]
    constructor <;> intro h <;> nlinarith
  have hk_mul : (k : ℝ) * (1 + r) < 1 := by
    have hk1 : (k : ℝ) < 1 := NNReal.coe_lt_one.mpr hk
    have hk0 : 0 ≤ (k : ℝ) := k.2
    have hr_bound : r ≤ (1 - (k : ℝ)) / 2 := by
      dsimp [r]
      exact div_le_div_of_nonneg_left hkpos.le (by positivity) (by linarith)
    nlinarith
  exact hk_mul.not_ge (hdiv.mp hbound)

/-- Every Picard orbit of `sublinearBoydWongMap` on $\mathbb{R}$ converges to the unique fixed
point $0$, verified via the Boyd--Wong fixed-point theorem with gauge
$t \mapsto \frac{t}{1 + t / 2}$. -/
theorem tendsto_iterate_sublinearBoydWongMap (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ sublinearBoydWongMap^[n] x₀) atTop (𝓝 0) := by
  have hφ : IsBoydWongGauge (fun t : ℝ ↦ 1 * t / (1 + (1 / 2) * t)) :=
    isBoydWongGauge_mul_div_one_add le_rfl (by norm_num)
  have hcontr : ∀ x y : ℝ, dist (sublinearBoydWongMap x) (sublinearBoydWongMap y) ≤
      1 * dist x y / (1 + (1 / 2) * dist x y) := fun x y ↦ by
    simpa [one_mul, div_eq_mul_inv, mul_comm] using abs_sublinearBoydWongMap_sub_le x y
  have hfp0 : IsFixedPt sublinearBoydWongMap 0 := by simp [IsFixedPt]
  have huniq := eq_boydWongFixedPoint_of_isFixedPt sublinearBoydWongMap hφ hcontr hfp0
  simpa only [← huniq] using
    tendsto_iterate_boydWongFixedPoint sublinearBoydWongMap hφ hcontr x₀

/-- Sharpness witness for completeness: the half-open interval $(0, 1] \subseteq \mathbb{R}$ is
nonempty and $x \mapsto x / 2$ contracts with Boyd--Wong gauge $t \mapsto t / 2$, yet has no
fixed point in $(0, 1]$. -/
theorem exists_no_fixedPoint_boydWong_incomplete :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (T : X → X) (φ : ℝ → ℝ),
      IsBoydWongGauge φ ∧ (∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)) ∧
        ∀ x : X, ¬ IsFixedPt T x := by
  let T : Ioc (0 : ℝ) 1 → Ioc (0 : ℝ) 1 := fun x ↦ ⟨x.1 / 2, half_pos x.2.1, by linarith [x.2.2]⟩
  refine ⟨Ioc (0 : ℝ) 1, inferInstance, ⟨⟨1, zero_lt_one, le_rfl⟩⟩, T, fun t ↦ (1 / 2 : ℝ) * t,
    isBoydWongGauge_const_mul (by norm_num), ?_, ?_⟩
  · intro x y
    change dist (x.1 / 2) (y.1 / 2) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_two]
    ring_nf
    exact le_rfl
  · intro ⟨x, hx0, _⟩ hfp
    have heq : x / 2 = x := congrArg Subtype.val hfp
    linarith

private noncomputable def natUltrDist (m n : ℕ) : ℝ :=
  if m = n then 0 else max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n)

private lemma natUltrDist_pos {m n : ℕ} (hmn : m ≠ n) : 1 < natUltrDist m n := by
  simp only [natUltrDist, hmn, ↓reduceIte]
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  exact lt_max_of_lt_left (by linarith)

private lemma natUltrDist_nonneg (m n : ℕ) : 0 ≤ natUltrDist m n := by
  by_cases h : m = n
  · simp [natUltrDist, h]
  · exact zero_le_one.trans (natUltrDist_pos h).le

private lemma natUltrDist_triangle (m n k : ℕ) :
    natUltrDist m k ≤ natUltrDist m n + natUltrDist n k := by
  by_cases hmk : m = k
  · subst hmk
    simp only [natUltrDist, ↓reduceIte]
    exact add_nonneg (natUltrDist_nonneg m n) (natUltrDist_nonneg n m)
  · by_cases hmn : m = n
    · subst hmn; simp [natUltrDist]
    · by_cases hnk : n = k
      · subst hnk; simp [natUltrDist]
      · simp only [natUltrDist, hmk, hmn, hnk, ↓reduceIte]
        have h1 : 1 + (2 : ℝ)⁻¹ ^ m ≤
            max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n) +
              max (1 + (2 : ℝ)⁻¹ ^ n) (1 + (2 : ℝ)⁻¹ ^ k) :=
          (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
        have h2 : 1 + (2 : ℝ)⁻¹ ^ k ≤
            max (1 + (2 : ℝ)⁻¹ ^ m) (1 + (2 : ℝ)⁻¹ ^ n) +
              max (1 + (2 : ℝ)⁻¹ ^ n) (1 + (2 : ℝ)⁻¹ ^ k) :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
        exact max_le h1 h2

private structure NatUltr where
  val : ℕ

section NatUltrWitness

@[reducible]
private noncomputable def natUltrMetric : MetricSpace NatUltr where
  dist m n := natUltrDist m.val n.val
  dist_self m := by simp [natUltrDist]
  dist_comm m n := by
    by_cases h : m.val = n.val
    · simp [natUltrDist, h]
    · simp [natUltrDist, h, Ne.symm h, max_comm]
  dist_triangle m n k := natUltrDist_triangle m.val n.val k.val
  eq_of_dist_eq_zero {m n} h := by
    by_contra hne
    have hmnd : m.val ≠ n.val := fun hd ↦ hne (by cases m; cases n; congr)
    exact absurd h (zero_lt_one.trans (natUltrDist_pos hmnd)).ne'

attribute [local instance] natUltrMetric

private lemma completeSpace_natUltrMetric : CompleteSpace NatUltr := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : natUltrDist (u n).val (u N).val < 1 / 2 := hN n hn N le_rfl
  have heq : (u n).val = (u N).val := by
    by_contra hne
    have hgt : 1 < natUltrDist (u n).val (u N).val := natUltrDist_pos hne
    linarith
  have hueq : u n = u N := by
    cases h1 : u n; cases h2 : u N
    rw [h1, h2] at heq
    exact congrArg NatUltr.mk heq
  simpa [hueq] using hε

end NatUltrWitness

/-- Sharpness witness for right upper semicontinuity: there exist a complete nonempty metric space
$(X, d)$, a gauge $\varphi$ satisfying $\varphi(t) < t$ for every $t > 0$, and a self-map $T$ with
$d(T x, T y) \le \varphi(d(x, y))$ everywhere, yet $T$ has no fixed point. -/
theorem exists_no_fixedPoint_complete_ultrametric_without_usc :
    ∃ (X : Type) (m : MetricSpace X) (_ : @CompleteSpace X m.toUniformSpace) (_ : Nonempty X)
      (T : X → X) (φ : ℝ → ℝ),
      (∀ t : ℝ, 0 < t → φ t < t) ∧
        (∀ x y : X, @dist X m.toDist (T x) (T y) ≤ φ (@dist X m.toDist x y)) ∧
        ∀ x : X, ¬ IsFixedPt T x := by
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 then t / 2 else (t + 1) / 2
  refine ⟨NatUltr, natUltrMetric, completeSpace_natUltrMetric, ⟨⟨0⟩⟩,
    fun n ↦ ⟨n.val + 1⟩, φ, not_isBoydWongGauge_ultrametricJump.1, ?_, fun n hfp ↦ ?_⟩
  · intro x y
    change natUltrDist (x.val + 1) (y.val + 1) ≤ φ (natUltrDist x.val y.val)
    by_cases hxy : x.val = y.val
    · simp [natUltrDist, hxy, φ]
    · have hsucc_ne : x.val + 1 ≠ y.val + 1 := Nat.succ_ne_succ_iff.mpr hxy
      have hgt1 : ¬ natUltrDist x.val y.val ≤ 1 := not_le.mpr (natUltrDist_pos hxy)
      have hval : natUltrDist x.val y.val =
          max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) := by
        simp only [natUltrDist, hxy, ↓reduceIte]
      have hsval : natUltrDist (x.val + 1) (y.val + 1) =
          max (1 + (2 : ℝ)⁻¹ ^ (x.val + 1)) (1 + (2 : ℝ)⁻¹ ^ (y.val + 1)) := by
        simp only [natUltrDist, hsucc_ne, ↓reduceIte]
      have hphi : φ (natUltrDist x.val y.val) = (natUltrDist x.val y.val + 1) / 2 := by
        simp only [φ, hgt1, ↓reduceIte]
      rw [hphi, hval, hsval, pow_succ, pow_succ, le_div_iff₀ two_pos]
      rcases le_total ((2 : ℝ)⁻¹ ^ x.val) ((2 : ℝ)⁻¹ ^ y.val) with hle | hle
      · have h1 : (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        have hmax1 : max (1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹)
            (1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹) = 1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ :=
          max_eq_right (by linarith)
        have hmax2 : max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) =
            1 + (2 : ℝ)⁻¹ ^ y.val :=
          max_eq_right (by linarith)
        rw [hmax1, hmax2]
        linarith
      · have h1 : (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        have hmax1 : max (1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹)
            (1 + (2 : ℝ)⁻¹ ^ y.val * (2 : ℝ)⁻¹) = 1 + (2 : ℝ)⁻¹ ^ x.val * (2 : ℝ)⁻¹ :=
          max_eq_left (by linarith)
        have hmax2 : max (1 + (2 : ℝ)⁻¹ ^ x.val) (1 + (2 : ℝ)⁻¹ ^ y.val) =
            1 + (2 : ℝ)⁻¹ ^ x.val :=
          max_eq_left (by linarith)
        rw [hmax1, hmax2]
        linarith
  · have := congrArg NatUltr.val hfp
    dsimp at this
    omega

end WitnessesAndSharpness

end BoydWongCore

/-!
# Discrete Basins, Generalized-Quadrant Orderings, and Monotone Box Convergence

This module develops discrete basins of attraction, absorbing sets, generalized-quadrant (orthant)
partial orderings on finite-dimensional Euclidean coordinate spaces `Fin n → ℝ`, planar cooperative
and competitive specializations on `ℝ × ℝ`, and global monotone box convergence:

1. **Discrete basins of attraction and absorbing sets**: `PaperLib.Dynamics.discreteBasin W z`,
   iterate invariance, uniqueness of basin limits in Hausdorff spaces, and relative absorbing sets
   `PaperLib.Dynamics.IsAbsorbingSetOn W S A` with fixed-point containment and basin reduction
   equivalences.
2. **Generalized-quadrant cones, partial orders, and order intervals**: sign scalars
   `PaperLib.Dynamics.orthantSign`, closed convex orthant cones `PaperLib.Dynamics.orthantCone σ`
   and their open interiors, induced orders (`PaperLib.Dynamics.OrthantLE`,
   `PaperLib.Dynamics.OrthantLT`, `PaperLib.Dynamics.OrthantStrongLT`), compact convex order
   intervals `PaperLib.Dynamics.orthantInterval σ z₁ z₂`, the coordinatewise affine homeomorphism
   `PaperLib.Dynamics.orthantCubeHomeomorph`, and monotonicity predicates
   (`PaperLib.Dynamics.IsOrthantMonotoneOn`, `PaperLib.Dynamics.IsStrictlyOrthantMonotoneOn`,
   `PaperLib.Dynamics.IsStronglyOrthantMonotoneOn`).
3. **Planar North-East and South-East orderings**: `PaperLib.Dynamics.NorthEastLE`,
   `PaperLib.Dynamics.SouthEastLE`, `PaperLib.Dynamics.northEastInterval`,
   `PaperLib.Dynamics.southEastInterval`, `PaperLib.Dynamics.IsCooperativeOn`,
   `PaperLib.Dynamics.IsStronglyCooperativeOn`, `PaperLib.Dynamics.IsCompetitiveOn`, and the
   coordinate homeomorphism `PaperLib.Dynamics.planarVecEquiv : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ`.
4. **Monotone box global convergence and hypothesis sharpness**: global existence, uniqueness, and
   attractivity of fixed points on compact boxes under coordinatewise monotonicity and at-most-one
   fixed point (`PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`,
   `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`,
   `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`), plus planar
   sharpness counterexamples on the unit square.

## Main definitions

- `PaperLib.Dynamics.discreteBasin`, `PaperLib.Dynamics.IsAbsorbingSetOn`: discrete basins of
  attraction and relative absorbing sets for discrete-time self-maps.
- `PaperLib.Dynamics.orthantSign`, `PaperLib.Dynamics.orthantCone`, `PaperLib.Dynamics.OrthantLE`,
  `PaperLib.Dynamics.OrthantLT`, `PaperLib.Dynamics.OrthantStrongLT`,
  `PaperLib.Dynamics.orthantInterval`: generalized-quadrant cones, partial orderings, strong
  orderings, and compact convex order intervals on `Fin n → ℝ`.
- `PaperLib.Dynamics.orthantCubeHomeomorph`: affine homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)`
  identifying `Set.Icc 0 1` and its open cube interior with `orthantInterval σ z₁ z₂` and its
  interior when `OrthantStrongLT σ z₁ z₂`.
- `PaperLib.Dynamics.IsOrthantMonotoneOn`, `PaperLib.Dynamics.IsStrictlyOrthantMonotoneOn`,
  `PaperLib.Dynamics.IsStronglyOrthantMonotoneOn`: generalized-quadrant monotonicity predicates on
  subsets of `Fin n → ℝ`.
- `PaperLib.Dynamics.NorthEastLE`, `PaperLib.Dynamics.SouthEastLE`,
  `PaperLib.Dynamics.northEastInterval`, `PaperLib.Dynamics.southEastInterval`,
  `PaperLib.Dynamics.IsCooperativeOn`, `PaperLib.Dynamics.IsStronglyCooperativeOn`,
  `PaperLib.Dynamics.IsCompetitiveOn`, `PaperLib.Dynamics.planarVecEquiv`: planar cooperative and
  competitive orders, intervals, map predicates, and coordinate equivalence with `Fin 2 → ℝ`.

## Main results

- `PaperLib.Dynamics.orthantCubeHomeomorph_image_Icc`,
  `PaperLib.Dynamics.orthantCubeHomeomorph_image_openCube`: affine identification of orthant order
  intervals and their interiors with the unit cube and open unit cube.
- `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`,
  `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`,
  `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box`: global convergence
  of iterates on compact boxes under coordinatewise monotonicity and at-most-one fixed point.
- `PaperLib.Dynamics.exists_isCooperativeOn_unitSquare_two_fixedPts_not_same_limit`,
  `PaperLib.Dynamics.exists_continuousOn_unitSquare_unique_fixedPt_not_convergent`: sharpness
  witnesses on the planar unit square.

## References

- Saber Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005.
  DOI: `10.1007/0-387-27602-5`.
- Hal L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs, vol. 41, American Mathematical
  Society, 1995 (reprinted 2008). DOI: `10.1090/surv/041`.
- E. Norman Dancer and Peter Hess, *Stability of fixed points for order-preserving discrete-time
  dynamical systems*, Journal für die reine und angewandte Mathematik 419 (1991), 125–139.
  DOI: `10.1515/crll.1991.419.125`.
-/



namespace OrthantCore

/-! ### 1. Discrete Basins of Attraction and Absorbing Sets -/

section DiscreteBasin

variable {X : Type*} [TopologicalSpace X]

/-- The discrete basin of attraction of `z : X` under a self-map `W : X → X`, consisting of all
initial points `x : X` whose forward iterate sequence `k ↦ W^[k] x` converges to `z`. -/
def discreteBasin (W : X → X) (z : X) : Set X :=
  {x : X | Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z)}

/-- Explicit set-builder formula for `PaperLib.Dynamics.discreteBasin`. -/
theorem discreteBasin_def (W : X → X) (z : X) :
    discreteBasin W z = {x : X | Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z)} := rfl

/-- Membership in `PaperLib.Dynamics.discreteBasin W z` is convergence of forward iterates to
`z`. -/
@[simp, grind =] theorem mem_discreteBasin_iff {W : X → X} {z x : X} :
    x ∈ discreteBasin W z ↔ Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds z) := Iff.rfl

/-- Every fixed point `z` of `W` belongs to its own discrete basin of attraction. -/
theorem mem_discreteBasin_of_isFixedPt {W : X → X} {z : X} (hz : Function.IsFixedPt W z) :
    z ∈ discreteBasin W z := by
  have heq : (fun k ↦ W^[k] z) = fun _ ↦ z := funext fun k ↦ (hz.iterate k).eq
  rw [mem_discreteBasin_iff, heq]
  exact tendsto_const_nhds

/-- For every `m : ℕ`, the `m`-th iterate `W^[m] x` lies in `discreteBasin W z` if and only if `x`
lies in `discreteBasin W z`. -/
theorem iterate_mem_discreteBasin_iff {W : X → X} {z x : X} (m : ℕ) :
    W^[m] x ∈ discreteBasin W z ↔ x ∈ discreteBasin W z := by
  simp only [mem_discreteBasin_iff, ← Function.iterate_add_apply]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun k ↦ W^[k] x) m

/-- Applying `W` once preserves and reflects membership in `discreteBasin W z`. -/
theorem apply_mem_discreteBasin_iff {W : X → X} {z x : X} :
    W x ∈ discreteBasin W z ↔ x ∈ discreteBasin W z := by
  simpa using iterate_mem_discreteBasin_iff (W := W) (z := z) (x := x) 1

/-- The discrete basin of attraction `discreteBasin W z` is forward invariant under `W`. -/
theorem mapsTo_discreteBasin (W : X → X) (z : X) :
    Set.MapsTo W (discreteBasin W z) (discreteBasin W z) :=
  fun x hx ↦ (apply_mem_discreteBasin_iff (x := x)).mpr hx

/-- In a Hausdorff space, discrete basins of attraction of distinct points are disjoint: if `x`
belongs to both `discreteBasin W z₁` and `discreteBasin W z₂`, then `z₁ = z₂`. -/
theorem eq_of_mem_discreteBasin [T2Space X] {W : X → X} {x z₁ z₂ : X}
    (h₁ : x ∈ discreteBasin W z₁) (h₂ : x ∈ discreteBasin W z₂) : z₁ = z₂ :=
  tendsto_nhds_unique h₁ h₂

end DiscreteBasin

section AbsorbingSet

/-- A subset `A : Set X` is an absorbing set for `W : X → X` relative to a domain `S : Set X` if
`W` maps `A` into `A` and every orbit starting in `S` enters `A` at some finite time `k₀` and
remains in `A` for all `k ≥ k₀`. -/
def IsAbsorbingSetOn {X : Type*} (W : X → X) (S A : Set X) : Prop :=
  Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A

/-- Explicit conjunction formula for `PaperLib.Dynamics.IsAbsorbingSetOn`. -/
theorem isAbsorbingSetOn_def {X : Type*} (W : X → X) (S A : Set X) :
    IsAbsorbingSetOn W S A = (Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A) := rfl

/-- Characterization of `PaperLib.Dynamics.IsAbsorbingSetOn` by forward invariance and eventual
orbit entry. -/
@[grind =] theorem isAbsorbingSetOn_iff {X : Type*} {W : X → X} {S A : Set X} :
    IsAbsorbingSetOn W S A ↔ Set.MapsTo W A A ∧ ∀ x ∈ S, ∃ k₀ : ℕ, ∀ k ≥ k₀, W^[k] x ∈ A :=
  Iff.rfl

/-- An absorbing set `A` relative to `S` is forward invariant under `W`. -/
theorem IsAbsorbingSetOn.mapsTo {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) : Set.MapsTo W A A := h.1

/-- Every point `x ∈ S` eventually enters `A` along its forward orbit under `W`. -/
theorem IsAbsorbingSetOn.eventually_mem {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) {x : X} (hx : x ∈ S) :
    ∀ᶠ k in Filter.atTop, W^[k] x ∈ A :=
  Filter.eventually_atTop.mpr (h.2 x hx)

/-- Every fixed point of `W` lying in `S` must belong to any absorbing set `A` for `W` relative to
`S`. -/
theorem IsAbsorbingSetOn.mem_of_isFixedPt {X : Type*} {W : X → X} {S A : Set X}
    (h : IsAbsorbingSetOn W S A) {x : X} (hx : x ∈ S) (hfix : Function.IsFixedPt W x) :
    x ∈ A := by
  obtain ⟨k₀, hk₀⟩ := h.2 x hx
  have hmem : W^[k₀] x ∈ A := hk₀ k₀ le_rfl
  rwa [hfix.iterate k₀] at hmem

/-- If `A` is an absorbing set for `W` relative to `S` and `A` is contained in `discreteBasin W z`,
then `S` is contained in `discreteBasin W z`. -/
theorem IsAbsorbingSetOn.subset_discreteBasin_of_subset {X : Type*} [TopologicalSpace X]
    {W : X → X} {S A : Set X} {z : X} (h : IsAbsorbingSetOn W S A)
    (hA : A ⊆ discreteBasin W z) : S ⊆ discreteBasin W z := by
  intro x hx
  obtain ⟨k₀, hk₀⟩ := h.2 x hx
  exact (iterate_mem_discreteBasin_iff k₀).mp (hA (hk₀ k₀ le_rfl))

/-- If `A` is an absorbing set for `W` relative to `S`, then `S` lies in `discreteBasin W z` if and
only if the absorbed forward-orbit trace `A ∩ ⋃ k, W^[k] '' S` lies in `discreteBasin W z`. -/
theorem IsAbsorbingSetOn.subset_discreteBasin_iff {X : Type*} [TopologicalSpace X]
    {W : X → X} {S A : Set X} {z : X} (h : IsAbsorbingSetOn W S A) :
    S ⊆ discreteBasin W z ↔ A ∩ (⋃ k : ℕ, W^[k] '' S) ⊆ discreteBasin W z := by
  constructor
  · rintro hS y ⟨-, hmem⟩
    rcases Set.mem_iUnion.mp hmem with ⟨k, x, hxS, rfl⟩
    exact (iterate_mem_discreteBasin_iff k).mpr (hS hxS)
  · intro hsub x hxS
    obtain ⟨k₀, hk₀⟩ := h.2 x hxS
    refine (iterate_mem_discreteBasin_iff k₀).mp (hsub ⟨hk₀ k₀ le_rfl, ?_⟩)
    exact Set.mem_iUnion.mpr ⟨k₀, x, hxS, rfl⟩

end AbsorbingSet

/-! ### 2. Generalized-Quadrant Cones, Partial Orders, and Order Intervals on `Fin n → ℝ` -/

section OrthantOrder

/-- Real sign `+1` or `-1` associated with a Boolean coordinate orientation (`true ↦ 1`,
`false ↦ -1`). -/
def orthantSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem orthantSign_def (b : Bool) : orthantSign b = if b then 1 else -1 := rfl

@[simp, grind =] theorem orthantSign_true : orthantSign true = 1 := rfl

@[simp, grind =] theorem orthantSign_false : orthantSign false = -1 := rfl

@[simp] theorem abs_orthantSign (b : Bool) : |orthantSign b| = 1 := by cases b <;> simp

@[simp] theorem orthantSign_mul_self (b : Bool) : orthantSign b * orthantSign b = 1 := by
  cases b <;> norm_num

@[simp] theorem orthantSign_ne_zero (b : Bool) : orthantSign b ≠ 0 := by cases b <;> norm_num

/-- The generalized-quadrant (orthant) cone in `Fin n → ℝ` determined by a sign orientation
`σ : Fin n → Bool`, consisting of vectors `z` with `0 ≤ orthantSign (σ i) * z i` for all `i`. -/
def orthantCone {n : ℕ} (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {z | ∀ i, 0 ≤ orthantSign (σ i) * z i}

theorem orthantCone_def {n : ℕ} (σ : Fin n → Bool) :
    orthantCone σ = {z | ∀ i, 0 ≤ orthantSign (σ i) * z i} := rfl

@[grind =] theorem mem_orthantCone_iff {n : ℕ} {σ : Fin n → Bool} {z : Fin n → ℝ} :
    z ∈ orthantCone σ ↔ ∀ i, 0 ≤ orthantSign (σ i) * z i := Iff.rfl

private lemma orthantCone_eq_pi {n : ℕ} (σ : Fin n → Bool) :
    orthantCone σ = Set.univ.pi (fun i ↦ if σ i then Set.Ici (0 : ℝ) else Set.Iic (0 : ℝ)) := by
  ext z
  simp only [mem_orthantCone_iff, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- The zero vector belongs to every orthant cone `orthantCone σ`. -/
theorem zero_mem_orthantCone {n : ℕ} (σ : Fin n → Bool) :
    (0 : Fin n → ℝ) ∈ orthantCone σ := by simp [mem_orthantCone_iff]

/-- Every orthant cone `orthantCone σ` is closed under vector addition. -/
theorem add_mem_orthantCone {n : ℕ} {σ : Fin n → Bool} {x y : Fin n → ℝ}
    (hx : x ∈ orthantCone σ) (hy : y ∈ orthantCone σ) : x + y ∈ orthantCone σ := by
  intro i
  simp only [Pi.add_apply, mul_add]
  exact add_nonneg (hx i) (hy i)

/-- Every orthant cone `orthantCone σ` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_orthantCone {n : ℕ} {σ : Fin n → Bool} {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ}
    (hx : x ∈ orthantCone σ) : c • x ∈ orthantCone σ := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_nonneg hc (hx i)

/-- Every orthant cone `orthantCone σ` is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_orthantCone {n : ℕ} (σ : Fin n → Bool) : IsClosed (orthantCone σ) := by
  rw [orthantCone_eq_pi]
  refine isClosed_set_pi fun i _ ↦ ?_
  cases σ i
  · exact isClosed_Iic
  · exact isClosed_Ici

/-- Every orthant cone `orthantCone σ` is a convex subset of `Fin n → ℝ`. -/
theorem convex_orthantCone {n : ℕ} (σ : Fin n → Bool) : Convex ℝ (orthantCone σ) := by
  rw [orthantCone_eq_pi]
  refine convex_pi fun i _ ↦ ?_
  cases σ i
  · exact convex_Iic 0
  · exact convex_Ici 0

/-- The topological interior of `orthantCone σ` consists of vectors `z` whose signed coordinates
`orthantSign (σ i) * z i` are strictly positive for every `i`. -/
theorem interior_orthantCone_eq {n : ℕ} (σ : Fin n → Bool) :
    interior (orthantCone σ) = {z | ∀ i, 0 < orthantSign (σ i) * z i} := by
  rw [orthantCone_eq_pi, interior_pi_set Set.finite_univ]
  ext z
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- The partial order on `Fin n → ℝ` induced by the orthant cone `orthantCone σ`: `z₁` precedes
`z₂` when `z₂ - z₁ ∈ orthantCone σ`. -/
def OrthantLE {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  z₂ - z₁ ∈ orthantCone σ

theorem orthantLE_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantLE σ z₁ z₂ = (z₂ - z₁ ∈ orthantCone σ) := rfl

/-- Coordinatewise signed-inequality characterization of `PaperLib.Dynamics.OrthantLE`. -/
@[grind =] theorem orthantLE_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE σ z₁ z₂ ↔ ∀ i, orthantSign (σ i) * z₁ i ≤ orthantSign (σ i) * z₂ i := by
  simp only [orthantLE_def, mem_orthantCone_iff, Pi.sub_apply, mul_sub, sub_nonneg]

/-- Coordinatewise branch-by-orientation characterization of `PaperLib.Dynamics.OrthantLE`. -/
theorem orthantLE_iff_ite {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE σ z₁ z₂ ↔ ∀ i, if σ i then z₁ i ≤ z₂ i else z₂ i ≤ z₁ i := by
  rw [orthantLE_iff]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- Reflexivity of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
@[refl] theorem orthantLE_refl {n : ℕ} (σ : Fin n → Bool) (z : Fin n → ℝ) :
    OrthantLE σ z z := by simp [orthantLE_iff]

/-- Transitivity of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
theorem OrthantLE.trans {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ z₃ : Fin n → ℝ}
    (h₁₂ : OrthantLE σ z₁ z₂) (h₂₃ : OrthantLE σ z₂ z₃) : OrthantLE σ z₁ z₃ := by
  rw [orthantLE_iff] at h₁₂ h₂₃ ⊢
  exact fun i ↦ (h₁₂ i).trans (h₂₃ i)

/-- Antisymmetry of the generalized-quadrant partial order `PaperLib.Dynamics.OrthantLE`. -/
theorem OrthantLE.antisymm {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h₁₂ : OrthantLE σ z₁ z₂) (h₂₁ : OrthantLE σ z₂ z₁) : z₁ = z₂ := by
  rw [orthantLE_iff] at h₁₂ h₂₁
  ext i
  exact mul_left_cancel₀ (orthantSign_ne_zero (σ i)) (le_antisymm (h₁₂ i) (h₂₁ i))

/-- For the all-`true` orientation, `PaperLib.Dynamics.OrthantLE` coincides with the standard
coordinatewise order `≤` on `Fin n → ℝ`. -/
theorem orthantLE_true_iff {n : ℕ} {z₁ z₂ : Fin n → ℝ} :
    OrthantLE (fun _ ↦ true) z₁ z₂ ↔ z₁ ≤ z₂ := by
  simp [orthantLE_iff, Pi.le_def]

/-- The strict generalized-quadrant partial order on `Fin n → ℝ`: `OrthantLE σ z₁ z₂` together with
`z₁ ≠ z₂`. -/
def OrthantLT {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂

theorem orthantLT_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantLT σ z₁ z₂ = (OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂) := rfl

@[simp, grind =] theorem orthantLT_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantLT σ z₁ z₂ ↔ OrthantLE σ z₁ z₂ ∧ z₁ ≠ z₂ := Iff.rfl

/-- Extract the weak orthant inequality from `PaperLib.Dynamics.OrthantLT`. -/
theorem OrthantLT.orthantLE {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantLT σ z₁ z₂) : OrthantLE σ z₁ z₂ := h.1

/-- Extract `z₁ ≠ z₂` from `PaperLib.Dynamics.OrthantLT`. -/
theorem OrthantLT.ne {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantLT σ z₁ z₂) : z₁ ≠ z₂ := h.2

/-- The strong generalized-quadrant order on `Fin n → ℝ`, requiring `z₂ - z₁` to lie in the
topological interior of `orthantCone σ`. -/
def OrthantStrongLT {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Prop :=
  z₂ - z₁ ∈ interior (orthantCone σ)

theorem orthantStrongLT_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    OrthantStrongLT σ z₁ z₂ = (z₂ - z₁ ∈ interior (orthantCone σ)) := rfl

/-- Coordinatewise strict signed-inequality characterization of
`PaperLib.Dynamics.OrthantStrongLT`. -/
@[grind =] theorem orthantStrongLT_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantStrongLT σ z₁ z₂ ↔ ∀ i, orthantSign (σ i) * z₁ i < orthantSign (σ i) * z₂ i := by
  simp only [orthantStrongLT_def, interior_orthantCone_eq, Set.mem_ofPred_eq, Pi.sub_apply,
    mul_sub, sub_pos]

/-- Coordinatewise branch-by-orientation characterization of
`PaperLib.Dynamics.OrthantStrongLT`. -/
theorem orthantStrongLT_iff_ite {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    OrthantStrongLT σ z₁ z₂ ↔ ∀ i, if σ i then z₁ i < z₂ i else z₂ i < z₁ i := by
  rw [orthantStrongLT_iff]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i <;> simp

/-- Strong orthant inequality implies weak orthant inequality. -/
theorem OrthantStrongLT.orthantLE {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : OrthantLE σ z₁ z₂ := by
  rw [orthantStrongLT_iff] at h
  exact orthantLE_iff.mpr fun i ↦ (h i).le

/-- In positive dimension `0 < n`, strong orthant inequality implies strict orthant inequality. -/
theorem OrthantStrongLT.orthantLT {n : ℕ} (hn : 0 < n) {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : OrthantLT σ z₁ z₂ := by
  refine ⟨h.orthantLE, fun heq ↦ ?_⟩
  subst heq
  exact lt_irrefl _ (orthantStrongLT_iff.mp h ⟨0, hn⟩)

/-- Every coordinate difference `z₂ i - z₁ i` is nonzero when `OrthantStrongLT σ z₁ z₂`. -/
theorem OrthantStrongLT.sub_ne_zero {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) (i : Fin n) : z₂ i - z₁ i ≠ 0 := by
  intro hsub
  have hi : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  rw [hsub, mul_zero] at hi
  exact lt_irrefl 0 hi

/-- The generalized-quadrant order interval between `z₁` and `z₂` with respect to `σ`, consisting
of all `z : Fin n → ℝ` satisfying `OrthantLE σ z₁ z` and `OrthantLE σ z z₂`. -/
def orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | OrthantLE σ z₁ z ∧ OrthantLE σ z z₂}

theorem orthantInterval_def {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    orthantInterval σ z₁ z₂ = {z | OrthantLE σ z₁ z ∧ OrthantLE σ z z₂} := rfl

@[simp, grind =] theorem mem_orthantInterval_iff {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ z : Fin n → ℝ} :
    z ∈ orthantInterval σ z₁ z₂ ↔ OrthantLE σ z₁ z ∧ OrthantLE σ z z₂ := Iff.rfl

private lemma orthantInterval_eq_pi {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    orthantInterval σ z₁ z₂ =
      Set.univ.pi (fun i ↦ if σ i then Set.Icc (z₁ i) (z₂ i) else Set.Icc (z₂ i) (z₁ i)) := by
  ext z
  simp only [mem_orthantInterval_iff, orthantLE_iff_ite, Set.mem_univ_pi]
  rw [← forall_and]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i
  · simp [Set.mem_Icc, and_comm]
  · simp [Set.mem_Icc]

/-- For the all-`true` orientation, `orthantInterval` coincides with the coordinatewise box
`Set.Icc z₁ z₂`. -/
theorem orthantInterval_true_eq_Icc {n : ℕ} (z₁ z₂ : Fin n → ℝ) :
    orthantInterval (fun _ ↦ true) z₁ z₂ = Set.Icc z₁ z₂ := by
  ext z
  simp [orthantLE_iff, Pi.le_def]

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is compact in `Fin n → ℝ`. -/
theorem isCompact_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    IsCompact (orthantInterval σ z₁ z₂) := by
  rw [orthantInterval_eq_pi]
  refine isCompact_univ_pi fun i ↦ ?_
  cases σ i <;> exact isCompact_Icc

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is closed in `Fin n → ℝ`. -/
theorem isClosed_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    IsClosed (orthantInterval σ z₁ z₂) :=
  (isCompact_orthantInterval σ z₁ z₂).isClosed

/-- Every orthant order interval `orthantInterval σ z₁ z₂` is convex over `ℝ`. -/
theorem convex_orthantInterval {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    Convex ℝ (orthantInterval σ z₁ z₂) := by
  rw [orthantInterval_eq_pi]
  refine convex_pi fun i _ ↦ ?_
  cases σ i <;> exact convex_Icc _ _

/-- The topological interior of `orthantInterval σ z₁ z₂` consists of all `z` satisfying
`OrthantStrongLT σ z₁ z` and `OrthantStrongLT σ z z₂`. -/
theorem interior_orthantInterval_eq {n : ℕ} (σ : Fin n → Bool) (z₁ z₂ : Fin n → ℝ) :
    interior (orthantInterval σ z₁ z₂) =
      {z | OrthantStrongLT σ z₁ z ∧ OrthantStrongLT σ z z₂} := by
  rw [orthantInterval_eq_pi, interior_pi_set Set.finite_univ]
  ext z
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, orthantStrongLT_iff_ite]
  rw [← forall_and]
  refine forall_congr' fun i ↦ ?_
  cases h : σ i
  · simp [Set.mem_Ioo, and_comm]
  · simp [Set.mem_Ioo]

/-- The interior of `orthantInterval σ z₁ z₂` is nonempty if and only if `OrthantStrongLT σ z₁ z₂`.
-/
theorem interior_orthantInterval_nonempty_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ} :
    (interior (orthantInterval σ z₁ z₂)).Nonempty ↔ OrthantStrongLT σ z₁ z₂ := by
  rw [interior_orthantInterval_eq]
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    rw [orthantStrongLT_iff] at hz₁ hz₂ ⊢
    exact fun i ↦ (hz₁ i).trans (hz₂ i)
  · intro h
    refine ⟨fun i ↦ (z₁ i + z₂ i) / 2, ?_, ?_⟩ <;>
    · rw [orthantStrongLT_iff] at h ⊢
      intro i
      have hi := h i
      linarith

/-- Coordinatewise affine homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)` associated with endpoints
satisfying `OrthantStrongLT σ z₁ z₂`, sending `u` to `fun i ↦ z₁ i + u i * (z₂ i - z₁ i)` with
inverse `z ↦ fun i ↦ (z i - z₁ i) / (z₂ i - z₁ i)`. -/
noncomputable def orthantCubeHomeomorph {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun u i := z₁ i + u i * (z₂ i - z₁ i)
  invFun z i := (z i - z₁ i) / (z₂ i - z₁ i)
  left_inv u := by
    ext i
    have hne : z₂ i - z₁ i ≠ 0 := h.sub_ne_zero i
    simp [mul_div_cancel_right₀ _ hne]
  right_inv z := by
    ext i
    have hne : z₂ i - z₁ i ≠ 0 := h.sub_ne_zero i
    simp [div_mul_cancel₀ _ hne]
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_const.add ((continuous_apply i).mul continuous_const)
  continuous_invFun :=
    continuous_pi fun i ↦ by
      have hsub : Continuous fun z : Fin n → ℝ ↦ z i - z₁ i :=
        (continuous_apply i).sub continuous_const
      have hmul : Continuous fun z : Fin n → ℝ ↦ (z i - z₁ i) * (z₂ i - z₁ i)⁻¹ :=
        hsub.mul continuous_const
      simpa only [div_eq_mul_inv] using hmul

@[simp, grind =] theorem orthantCubeHomeomorph_apply {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) (u : Fin n → ℝ) (i : Fin n) :
    orthantCubeHomeomorph h u i = z₁ i + u i * (z₂ i - z₁ i) := rfl

@[simp, grind =] theorem orthantCubeHomeomorph_symm_apply {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) (z : Fin n → ℝ) (i : Fin n) :
    (orthantCubeHomeomorph h).symm z i = (z i - z₁ i) / (z₂ i - z₁ i) := rfl

/-- `orthantCubeHomeomorph h` maps the origin `0` to the lower endpoint `z₁`. -/
@[simp] theorem orthantCubeHomeomorph_zero {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : orthantCubeHomeomorph h 0 = z₁ := by
  ext i
  simp

/-- `orthantCubeHomeomorph h` maps the all-ones vector `1` to the upper endpoint `z₂`. -/
@[simp] theorem orthantCubeHomeomorph_one {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) : orthantCubeHomeomorph h 1 = z₂ := by
  ext i
  simp

/-- `orthantCubeHomeomorph h` is an order isomorphism from `(Fin n → ℝ, ≤)` onto
`(Fin n → ℝ, OrthantLE σ)`. -/
theorem orthantLE_orthantCubeHomeomorph_iff {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) {u v : Fin n → ℝ} :
    OrthantLE σ (orthantCubeHomeomorph h u) (orthantCubeHomeomorph h v) ↔ u ≤ v := by
  rw [orthantLE_iff, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  simp only [orthantCubeHomeomorph_apply]
  constructor
  · intro hle
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) ≤
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  · intro huv
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) ≤
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) :=
      mul_le_mul_of_nonneg_right huv hpos.le
    linarith

private lemma orthantStrongLT_orthantCubeHomeomorph_iff {n : ℕ} {σ : Fin n → Bool}
    {z₁ z₂ : Fin n → ℝ} (h : OrthantStrongLT σ z₁ z₂) {u v : Fin n → ℝ} :
    OrthantStrongLT σ (orthantCubeHomeomorph h u) (orthantCubeHomeomorph h v) ↔
      ∀ i, u i < v i := by
  rw [orthantStrongLT_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < orthantSign (σ i) * (z₂ i - z₁ i) := by
    simpa only [mul_sub, sub_pos] using orthantStrongLT_iff.mp h i
  simp only [orthantCubeHomeomorph_apply]
  constructor
  · intro hlt
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) <
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) := by linarith
    exact lt_of_mul_lt_mul_right hmul hpos.le
  · intro huv
    have hmul : u i * (orthantSign (σ i) * (z₂ i - z₁ i)) <
        v i * (orthantSign (σ i) * (z₂ i - z₁ i)) :=
      mul_lt_mul_of_pos_right huv hpos
    linarith

/-- `orthantCubeHomeomorph h` maps the closed unit cube `Set.Icc 0 1` bijectively onto
`orthantInterval σ z₁ z₂`. -/
theorem orthantCubeHomeomorph_image_Icc {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) :
    orthantCubeHomeomorph h '' Set.Icc 0 1 = orthantInterval σ z₁ z₂ := by
  have h0 : ∀ u, OrthantLE σ z₁ (orthantCubeHomeomorph h u) ↔ 0 ≤ u := fun u ↦ by
    simpa only [orthantCubeHomeomorph_zero h] using
      orthantLE_orthantCubeHomeomorph_iff h (u := 0) (v := u)
  have h1 : ∀ u, OrthantLE σ (orthantCubeHomeomorph h u) z₂ ↔ u ≤ 1 := fun u ↦ by
    simpa only [orthantCubeHomeomorph_one h] using
      orthantLE_orthantCubeHomeomorph_iff h (u := u) (v := 1)
  ext z
  constructor
  · rintro ⟨u, ⟨hu₀, hu₁⟩, rfl⟩
    exact ⟨(h0 u).mpr hu₀, (h1 u).mpr hu₁⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨(orthantCubeHomeomorph h).symm z, ?_, (orthantCubeHomeomorph h).apply_symm_apply z⟩
    rw [Set.mem_Icc, ← h0, ← h1, (orthantCubeHomeomorph h).apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

/-- `orthantCubeHomeomorph h` maps the open unit cube `{u | ∀ i, 0 < u i ∧ u i < 1}` onto the
topological interior `interior (orthantInterval σ z₁ z₂)`. -/
theorem orthantCubeHomeomorph_image_openCube {n : ℕ} {σ : Fin n → Bool} {z₁ z₂ : Fin n → ℝ}
    (h : OrthantStrongLT σ z₁ z₂) :
    orthantCubeHomeomorph h '' {u | ∀ i, 0 < u i ∧ u i < 1} =
      interior (orthantInterval σ z₁ z₂) := by
  have h0 : ∀ u, OrthantStrongLT σ z₁ (orthantCubeHomeomorph h u) ↔ ∀ i, 0 < u i := fun u ↦ by
    simpa only [orthantCubeHomeomorph_zero h, Pi.zero_apply] using
      orthantStrongLT_orthantCubeHomeomorph_iff h (u := 0) (v := u)
  have h1 : ∀ u, OrthantStrongLT σ (orthantCubeHomeomorph h u) z₂ ↔ ∀ i, u i < 1 := fun u ↦ by
    simpa only [orthantCubeHomeomorph_one h, Pi.one_apply] using
      orthantStrongLT_orthantCubeHomeomorph_iff h (u := u) (v := 1)
  rw [interior_orthantInterval_eq]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(h0 u).mpr fun i ↦ (hu i).1, (h1 u).mpr fun i ↦ (hu i).2⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨(orthantCubeHomeomorph h).symm z, ?_, (orthantCubeHomeomorph h).apply_symm_apply z⟩
    have hu₀ : ∀ i, 0 < (orthantCubeHomeomorph h).symm z i := by
      rw [← h0, (orthantCubeHomeomorph h).apply_symm_apply]
      exact hz₁
    have hu₁ : ∀ i, (orthantCubeHomeomorph h).symm z i < 1 := by
      rw [← h1, (orthantCubeHomeomorph h).apply_symm_apply]
      exact hz₂
    exact fun i ↦ ⟨hu₀ i, hu₁ i⟩

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is `σ`-order-preserving on `s` if `OrthantLE σ z₁ z₂`
implies `OrthantLE σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
def IsOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂)

theorem isOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (s : Set (Fin n → ℝ)) :
    IsOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂)) := rfl

@[grind =] theorem isOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLE σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂) := Iff.rfl

/-- `IsOrthantMonotoneOn σ W s` is equivalent to requiring `OrthantLE σ (W z₁) (W z₂)` only on
strictly ordered pairs `OrthantLT σ z₁ z₂` in `s`. -/
theorem isOrthantMonotoneOn_iff_orthantLT {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLE σ (W z₁) (W z₂) := by
  constructor
  · intro h z₁ hz₁ z₂ hz₂ hlt
    exact h hz₁ hz₂ hlt.orthantLE
  · intro h z₁ hz₁ z₂ hz₂ hle
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · exact orthantLE_refl σ (W z₁)
    · exact h hz₁ hz₂ ⟨hle, hne⟩

/-- For the all-`true` orientation, `IsOrthantMonotoneOn` coincides with `MonotoneOn`. -/
theorem isOrthantMonotoneOn_true_iff {n : ℕ} {W : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} :
    IsOrthantMonotoneOn (fun _ ↦ true) W s ↔ MonotoneOn W s := by
  simp only [isOrthantMonotoneOn_iff, MonotoneOn, orthantLE_true_iff]

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is strictly `σ`-order-preserving on `s` if
`OrthantLT σ z₁ z₂` implies `OrthantLT σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
def IsStrictlyOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂)

theorem isStrictlyOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) :
    IsStrictlyOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂)) := rfl

@[grind =] theorem isStrictlyOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsStrictlyOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantLT σ (W z₁) (W z₂) := Iff.rfl

/-- Every strictly `σ`-order-preserving map on `s` is `σ`-order-preserving on `s`. -/
theorem IsStrictlyOrthantMonotoneOn.isOrthantMonotoneOn {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStrictlyOrthantMonotoneOn σ W s) : IsOrthantMonotoneOn σ W s :=
  isOrthantMonotoneOn_iff_orthantLT.mpr fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLE

/-- A map `W : (Fin n → ℝ) → (Fin n → ℝ)` is strongly `σ`-order-preserving on `s` if
`OrthantLT σ z₁ z₂` implies `OrthantStrongLT σ (W z₁) (W z₂)` for all `z₁, z₂ ∈ s`. -/
def IsStronglyOrthantMonotoneOn {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂)

theorem isStronglyOrthantMonotoneOn_def {n : ℕ} (σ : Fin n → Bool)
    (W : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)) :
    IsStronglyOrthantMonotoneOn σ W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂)) :=
  rfl

@[grind =] theorem isStronglyOrthantMonotoneOn_iff {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} :
    IsStronglyOrthantMonotoneOn σ W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → OrthantLT σ z₁ z₂ → OrthantStrongLT σ (W z₁) (W z₂) :=
  Iff.rfl

/-- Every strongly `σ`-order-preserving map on `s` is `σ`-order-preserving on `s`. -/
theorem IsStronglyOrthantMonotoneOn.isOrthantMonotoneOn {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStronglyOrthantMonotoneOn σ W s) : IsOrthantMonotoneOn σ W s :=
  isOrthantMonotoneOn_iff_orthantLT.mpr fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLE

/-- In positive dimension `0 < n`, every strongly `σ`-order-preserving map on `s` is strictly
`σ`-order-preserving on `s`. -/
theorem IsStronglyOrthantMonotoneOn.isStrictlyOrthantMonotoneOn {n : ℕ} (hn : 0 < n)
    {σ : Fin n → Bool} {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (h : IsStronglyOrthantMonotoneOn σ W s) : IsStrictlyOrthantMonotoneOn σ W s :=
  fun z₁ hz₁ z₂ hz₂ hlt ↦ (@h z₁ hz₁ z₂ hz₂ hlt).orthantLT hn

/-- If `W` is `σ`-order-preserving on `s` and fixes ordered endpoints `z₁` and `z₂` whose order
interval `orthantInterval σ z₁ z₂` is contained in `s`, then `W` maps `orthantInterval σ z₁ z₂`
into itself. -/
theorem IsOrthantMonotoneOn.mapsTo_orthantInterval {n : ℕ} {σ : Fin n → Bool}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)} (hmono : IsOrthantMonotoneOn σ W s)
    {z₁ z₂ : Fin n → ℝ} (hz : OrthantLE σ z₁ z₂) (hsub : orthantInterval σ z₁ z₂ ⊆ s)
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂) :
    Set.MapsTo W (orthantInterval σ z₁ z₂) (orthantInterval σ z₁ z₂) := by
  have hz₁_mem : z₁ ∈ s := hsub ⟨orthantLE_refl σ z₁, hz⟩
  have hz₂_mem : z₂ ∈ s := hsub ⟨hz, orthantLE_refl σ z₂⟩
  intro z hz_mem
  exact ⟨hz₁.symm ▸ hmono hz₁_mem (hsub hz_mem) hz_mem.1,
    hz₂.symm ▸ hmono (hsub hz_mem) hz₂_mem hz_mem.2⟩

end OrthantOrder

/-! ### 3. Planar North-East and South-East Specializations on `ℝ × ℝ` -/

section PlanarOrders

/-- The planar North-East partial order on `ℝ × ℝ`: `z₁.1 ≤ z₂.1` and `z₁.2 ≤ z₂.2`. -/
def NorthEastLE (z₁ z₂ : ℝ × ℝ) : Prop :=
  z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2

theorem northEastLE_def (z₁ z₂ : ℝ × ℝ) :
    NorthEastLE z₁ z₂ = (z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2) := rfl

@[simp, grind =] theorem northEastLE_iff {z₁ z₂ : ℝ × ℝ} :
    NorthEastLE z₁ z₂ ↔ z₁.1 ≤ z₂.1 ∧ z₁.2 ≤ z₂.2 := Iff.rfl

/-- `PaperLib.Dynamics.NorthEastLE` coincides with the standard product partial order `≤` on
`ℝ × ℝ`. -/
theorem northEastLE_iff_le {z₁ z₂ : ℝ × ℝ} : NorthEastLE z₁ z₂ ↔ z₁ ≤ z₂ :=
  Prod.le_def.symm

/-- The planar South-East partial order on `ℝ × ℝ`: `z₁.1 ≤ z₂.1` and `z₂.2 ≤ z₁.2`. -/
def SouthEastLE (z₁ z₂ : ℝ × ℝ) : Prop :=
  z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2

theorem southEastLE_def (z₁ z₂ : ℝ × ℝ) :
    SouthEastLE z₁ z₂ = (z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2) := rfl

@[simp, grind =] theorem southEastLE_iff {z₁ z₂ : ℝ × ℝ} :
    SouthEastLE z₁ z₂ ↔ z₁.1 ≤ z₂.1 ∧ z₂.2 ≤ z₁.2 := Iff.rfl

/-- The planar order interval `{z | NorthEastLE z₁ z ∧ NorthEastLE z z₂}` for the North-East
ordering. -/
def northEastInterval (z₁ z₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | NorthEastLE z₁ z ∧ NorthEastLE z z₂}

theorem northEastInterval_def (z₁ z₂ : ℝ × ℝ) :
    northEastInterval z₁ z₂ = {z | NorthEastLE z₁ z ∧ NorthEastLE z z₂} := rfl

@[simp, grind =] theorem mem_northEastInterval_iff {z₁ z₂ z : ℝ × ℝ} :
    z ∈ northEastInterval z₁ z₂ ↔ NorthEastLE z₁ z ∧ NorthEastLE z z₂ := Iff.rfl

/-- `northEastInterval z₁ z₂` is the Cartesian product rectangle
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2`. -/
theorem northEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    northEastInterval z₁ z₂ = Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2 := by
  ext ⟨x, y⟩
  simp only [mem_northEastInterval_iff, northEastLE_iff, Set.mem_prod, Set.mem_Icc]
  tauto

/-- The topological interior of `northEastInterval z₁ z₂` is the open rectangle
`Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2`. -/
theorem interior_northEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    interior (northEastInterval z₁ z₂) = Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2 := by
  rw [northEastInterval_eq_prod, interior_prod_eq, interior_Icc, interior_Icc]

/-- The planar order interval `{z | SouthEastLE z₁ z ∧ SouthEastLE z z₂}` for the South-East
ordering. -/
def southEastInterval (z₁ z₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | SouthEastLE z₁ z ∧ SouthEastLE z z₂}

theorem southEastInterval_def (z₁ z₂ : ℝ × ℝ) :
    southEastInterval z₁ z₂ = {z | SouthEastLE z₁ z ∧ SouthEastLE z z₂} := rfl

@[simp, grind =] theorem mem_southEastInterval_iff {z₁ z₂ z : ℝ × ℝ} :
    z ∈ southEastInterval z₁ z₂ ↔ SouthEastLE z₁ z ∧ SouthEastLE z z₂ := Iff.rfl

/-- `southEastInterval z₁ z₂` is the Cartesian product rectangle
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2`. -/
theorem southEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    southEastInterval z₁ z₂ = Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2 := by
  ext ⟨x, y⟩
  simp only [mem_southEastInterval_iff, southEastLE_iff, Set.mem_prod, Set.mem_Icc]
  tauto

/-- The topological interior of `southEastInterval z₁ z₂` is the open rectangle
`Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2`. -/
theorem interior_southEastInterval_eq_prod (z₁ z₂ : ℝ × ℝ) :
    interior (southEastInterval z₁ z₂) = Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2 := by
  rw [southEastInterval_eq_prod, interior_prod_eq, interior_Icc, interior_Icc]

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is cooperative on `s` if it preserves the North-East partial
order `PaperLib.Dynamics.NorthEastLE` on `s`. -/
def IsCooperativeOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂)

theorem isCooperativeOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsCooperativeOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂)) := rfl

@[grind =] theorem isCooperativeOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCooperativeOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → NorthEastLE (W z₁) (W z₂) := Iff.rfl

/-- `IsCooperativeOn W s` is equivalent to `MonotoneOn W s` with respect to the product partial
order on `ℝ × ℝ`. -/
theorem isCooperativeOn_iff_monotoneOn {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCooperativeOn W s ↔ MonotoneOn W s := by
  simp only [isCooperativeOn_iff, MonotoneOn, northEastLE_iff_le]

/-- Iterates of a cooperative map on a forward-invariant subset `s` remain cooperative on `s`. -/
theorem IsCooperativeOn.iterate {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hcoop : IsCooperativeOn W s) (hmaps : Set.MapsTo W s s) (k : ℕ) :
    IsCooperativeOn (W^[k]) s := by
  induction k with
  | zero => intro z₁ _ z₂ _ hle; exact hle
  | succ k ih =>
    intro z₁ hz₁ z₂ hz₂ hle
    simp only [Function.iterate_succ_apply']
    exact hcoop (hmaps.iterate k hz₁) (hmaps.iterate k hz₂) (ih hz₁ hz₂ hle)

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is strongly cooperative on `s` if whenever `z₁, z₂ ∈ s`
satisfy `NorthEastLE z₁ z₂` and `z₁ ≠ z₂`, both coordinates satisfy `(W z₁).1 < (W z₂).1` and
`(W z₁).2 < (W z₂).2`. -/
def IsStronglyCooperativeOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
    (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2

theorem isStronglyCooperativeOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsStronglyCooperativeOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
        (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2) := rfl

@[grind =] theorem isStronglyCooperativeOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsStronglyCooperativeOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → NorthEastLE z₁ z₂ → z₁ ≠ z₂ →
        (W z₁).1 < (W z₂).1 ∧ (W z₁).2 < (W z₂).2 := Iff.rfl

/-- Every strongly cooperative map on `s` is cooperative on `s`. -/
theorem IsStronglyCooperativeOn.isCooperativeOn {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (h : IsStronglyCooperativeOn W s) : IsCooperativeOn W s := by
  intro z₁ hz₁ z₂ hz₂ hle
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(h hz₁ hz₂ hle hne).1.le, (h hz₁ hz₂ hle hne).2.le⟩

/-- A planar map `W : ℝ × ℝ → ℝ × ℝ` is competitive on `s` if it preserves the South-East partial
order `PaperLib.Dynamics.SouthEastLE` on `s`. -/
def IsCompetitiveOn (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂)

theorem isCompetitiveOn_def (W : ℝ × ℝ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    IsCompetitiveOn W s =
      (∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂)) := rfl

@[grind =] theorem isCompetitiveOn_iff {W : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    IsCompetitiveOn W s ↔
      ∀ ⦃z₁⦄, z₁ ∈ s → ∀ ⦃z₂⦄, z₂ ∈ s → SouthEastLE z₁ z₂ → SouthEastLE (W z₁) (W z₂) := Iff.rfl

/-- Canonical coordinate homeomorphism `(Fin 2 → ℝ) ≃ₜ ℝ × ℝ` sending `v` to `(v 0, v 1)` with
inverse `p ↦ ![p.1, p.2]`. -/
def planarVecEquiv : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

@[simp, grind =] theorem planarVecEquiv_apply (v : Fin 2 → ℝ) :
    planarVecEquiv v = (v 0, v 1) := rfl

@[simp, grind =] theorem planarVecEquiv_symm_apply (p : ℝ × ℝ) :
    planarVecEquiv.symm p = ![p.1, p.2] := rfl

/-- `planarVecEquiv` transports `OrthantLE (fun _ ↦ true)` on `Fin 2 → ℝ` to `NorthEastLE` on
`ℝ × ℝ`. -/
theorem orthantLE_true_iff_northEastLE {v₁ v₂ : Fin 2 → ℝ} :
    OrthantLE (fun _ ↦ true) v₁ v₂ ↔ NorthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  simp [orthantLE_iff, Fin.forall_fin_two]

/-- `planarVecEquiv.symm` transports `NorthEastLE` on `ℝ × ℝ` to `OrthantLE (fun _ ↦ true)` on
`Fin 2 → ℝ`. -/
theorem northEastLE_iff_orthantLE_true {z₁ z₂ : ℝ × ℝ} :
    NorthEastLE z₁ z₂ ↔
      OrthantLE (fun _ ↦ true) (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂) := by
  simp [orthantLE_iff, Fin.forall_fin_two]

/-- `planarVecEquiv` transports `OrthantLE ![true, false]` on `Fin 2 → ℝ` to `SouthEastLE` on
`ℝ × ℝ`. -/
theorem orthantLE_true_false_iff_southEastLE {v₁ v₂ : Fin 2 → ℝ} :
    OrthantLE ![true, false] v₁ v₂ ↔ SouthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  simp only [orthantLE_iff_ite, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Bool.false_eq_true, planarVecEquiv_apply, southEastLE_iff]

/-- `planarVecEquiv.symm` transports `SouthEastLE` on `ℝ × ℝ` to `OrthantLE ![true, false]` on
`Fin 2 → ℝ`. -/
theorem southEastLE_iff_orthantLE_true_false {z₁ z₂ : ℝ × ℝ} :
    SouthEastLE z₁ z₂ ↔
      OrthantLE ![true, false] (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂) := by
  rw [orthantLE_true_false_iff_southEastLE, planarVecEquiv.apply_symm_apply,
    planarVecEquiv.apply_symm_apply]

/-- `planarVecEquiv` maps `orthantInterval (fun _ ↦ true) v₁ v₂` onto
`northEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂)`. -/
theorem planarVecEquiv_image_orthantInterval_true (v₁ v₂ : Fin 2 → ℝ) :
    planarVecEquiv '' orthantInterval (fun _ ↦ true) v₁ v₂ =
      northEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  ext z
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨orthantLE_true_iff_northEastLE.mp hv₁, orthantLE_true_iff_northEastLE.mp hv₂⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨planarVecEquiv.symm z, ?_, planarVecEquiv.apply_symm_apply z⟩
    rw [mem_orthantInterval_iff, orthantLE_true_iff_northEastLE, orthantLE_true_iff_northEastLE,
      planarVecEquiv.apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

/-- `planarVecEquiv` maps `orthantInterval ![true, false] v₁ v₂` onto
`southEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂)`. -/
theorem planarVecEquiv_image_orthantInterval_true_false (v₁ v₂ : Fin 2 → ℝ) :
    planarVecEquiv '' orthantInterval ![true, false] v₁ v₂ =
      southEastInterval (planarVecEquiv v₁) (planarVecEquiv v₂) := by
  ext z
  constructor
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨orthantLE_true_false_iff_southEastLE.mp hv₁,
      orthantLE_true_false_iff_southEastLE.mp hv₂⟩
  · rintro ⟨hz₁, hz₂⟩
    refine ⟨planarVecEquiv.symm z, ?_, planarVecEquiv.apply_symm_apply z⟩
    rw [mem_orthantInterval_iff, orthantLE_true_false_iff_southEastLE,
      orthantLE_true_false_iff_southEastLE, planarVecEquiv.apply_symm_apply]
    exact ⟨hz₁, hz₂⟩

end PlanarOrders

/-! ### 4. Monotone Box Global Convergence and Sharpness -/

section MonotoneBoxConvergence

private lemma isFixedPt_of_tendsto_iterate_on_Icc {n : ℕ} {a b : Fin n → ℝ}
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn W (Set.Icc a b)) {x p : Fin n → ℝ}
    (hmem : ∀ k, W^[k] x ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b)
    (htend : Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhds p)) :
    Function.IsFixedPt W p := by
  have hwithin : Filter.Tendsto (fun k ↦ W^[k] x) Filter.atTop (nhdsWithin p (Set.Icc a b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hmem)
  have hW : Filter.Tendsto (fun k ↦ W (W^[k] x)) Filter.atTop (nhds (W p)) :=
    (hcont p hp).tendsto.comp hwithin
  have hshift : Filter.Tendsto (fun k ↦ W (W^[k] x)) Filter.atTop (nhds p) := by
    simpa only [Function.iterate_succ_apply'] using (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hW hshift

/-- Global convergence on a compact coordinate box in `Fin n → ℝ`: if `a ≤ b` and `W` is
continuous on `Set.Icc a b`, maps `Set.Icc a b` into itself, is coordinatewise monotone on
`Set.Icc a b`, and has at most one fixed point in `Set.Icc a b`, then `W` has a unique fixed point
`zStar ∈ Set.Icc a b` and every orbit starting in `Set.Icc a b` converges to `zStar`. -/
theorem existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {W : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn W (Set.Icc a b))
    (hmaps : Set.MapsTo W (Set.Icc a b) (Set.Icc a b)) (hmono : MonotoneOn W (Set.Icc a b))
    (huniq : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b, Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hmono_iter : ∀ k : ℕ, MonotoneOn (W^[k]) (Set.Icc a b) := fun k ↦ by
    induction k with
    | zero => intro x _ y _ hxy; exact hxy
    | succ k ih =>
      intro x hx y hy hxy
      simp only [Function.iterate_succ_apply']
      exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)
  have hu_mem : ∀ k, W^[k] a ∈ Set.Icc a b := fun k ↦ hmaps.iterate k ha_mem
  have hv_mem : ∀ k, W^[k] b ∈ Set.Icc a b := fun k ↦ hmaps.iterate k hb_mem
  have hu_mono : Monotone (fun k ↦ W^[k] a) :=
    monotone_nat_of_le_succ fun k ↦ by
      simpa only [Function.iterate_succ_apply] using
        hmono_iter k ha_mem (hmaps ha_mem) (hmaps ha_mem).1
  have hv_anti : Antitone (fun k ↦ W^[k] b) :=
    antitone_nat_of_succ_le fun k ↦ by
      simpa only [Function.iterate_succ_apply] using
        hmono_iter k (hmaps hb_mem) hb_mem (hmaps hb_mem).2
  let p : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, W^[k] a i
  let q : Fin n → ℝ := fun i ↦ ⨅ k : ℕ, W^[k] b i
  have hu_tend : Filter.Tendsto (fun k ↦ W^[k] a) Filter.atTop (nhds p) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun k m hkm ↦ hu_mono hkm i)
      ⟨b i, by rintro y ⟨k, rfl⟩; exact (hu_mem k).2 i⟩
  have hv_tend : Filter.Tendsto (fun k ↦ W^[k] b) Filter.atTop (nhds q) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (fun k m hkm ↦ hv_anti hkm i)
      ⟨a i, by rintro y ⟨k, rfl⟩; exact (hv_mem k).1 i⟩
  have hp_mem : p ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hu_tend (Filter.Eventually.of_forall hu_mem)
  have hq_mem : q ∈ Set.Icc a b :=
    isClosed_Icc.mem_of_tendsto hv_tend (Filter.Eventually.of_forall hv_mem)
  have hp_fix : Function.IsFixedPt W p :=
    isFixedPt_of_tendsto_iterate_on_Icc hcont hu_mem hp_mem hu_tend
  have hq_fix : Function.IsFixedPt W q :=
    isFixedPt_of_tendsto_iterate_on_Icc hcont hv_mem hq_mem hv_tend
  have hpq : p = q := huniq p hp_mem q hq_mem hp_fix hq_fix
  refine ⟨p, ⟨hp_mem, hp_fix, fun z₀ hz₀ ↦ tendsto_pi_nhds.mpr fun i ↦ ?_⟩, ?_⟩
  · have hv_tend_p : Filter.Tendsto (fun k ↦ W^[k] b i) Filter.atTop (nhds (p i)) := by
      rw [hpq]
      exact (tendsto_pi_nhds.mp hv_tend) i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_pi_nhds.mp hu_tend) i) hv_tend_p
      (fun k ↦ hmono_iter k ha_mem hz₀ hz₀.1 i) (fun k ↦ hmono_iter k hz₀ hb_mem hz₀.2 i)
  · rintro z' ⟨hz'_mem, hz'_fix, -⟩
    exact huniq z' hz'_mem p hp_mem hz'_fix hp_fix

/-- Planar cooperative global convergence on a compact rectangle `R = Set.Icc a b ×ˢ Set.Icc c d`:
if `a ≤ b`, `c ≤ d`, and `W : ℝ × ℝ → ℝ × ℝ` is continuous on `R`, maps `R` into `R`, is
cooperative on `R`, and admits at most one fixed point in `R`, then `W` has a unique fixed point
`zStar ∈ R` and `W^[k] z₀ → zStar` for every `z₀ ∈ R`. -/
theorem existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps : Set.MapsTo W (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b ×ˢ Set.Icc c d))
    (hcoop : IsCooperativeOn W (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  let aVec : Fin 2 → ℝ := ![a, c]
  let bVec : Fin 2 → ℝ := ![b, d]
  let WVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := planarVecEquiv.symm ∘ W ∘ planarVecEquiv
  have hmem_box : ∀ v : Fin 2 → ℝ,
      v ∈ Set.Icc aVec bVec ↔ planarVecEquiv v ∈ Set.Icc a b ×ˢ Set.Icc c d := fun v ↦ by
    simp [aVec, bVec, Pi.le_def, Fin.forall_fin_two, and_left_comm]
  have habVec : aVec ≤ bVec := by simp [aVec, bVec, Pi.le_def, Fin.forall_fin_two, hab, hcd]
  have hmapsVec : Set.MapsTo WVec (Set.Icc aVec bVec) (Set.Icc aVec bVec) := fun v hv ↦ by
    rw [hmem_box] at hv ⊢
    simpa [WVec] using hmaps hv
  have hcontVec : ContinuousOn WVec (Set.Icc aVec bVec) :=
    planarVecEquiv.symm.continuous.comp_continuousOn <|
      hcont.comp planarVecEquiv.continuous.continuousOn fun v hv ↦ (hmem_box v).mp hv
  have hmonoVec : MonotoneOn WVec (Set.Icc aVec bVec) := fun v₁ hv₁ v₂ hv₂ hvle ↦ by
    have hz₁ : planarVecEquiv v₁ ∈ Set.Icc a b ×ˢ Set.Icc c d := (hmem_box v₁).mp hv₁
    have hz₂ : planarVecEquiv v₂ ∈ Set.Icc a b ×ˢ Set.Icc c d := (hmem_box v₂).mp hv₂
    have hne : NorthEastLE (planarVecEquiv v₁) (planarVecEquiv v₂) :=
      orthantLE_true_iff_northEastLE.mp (orthantLE_true_iff.mpr hvle)
    exact orthantLE_true_iff.mp (northEastLE_iff_orthantLE_true.mp (hcoop hz₁ hz₂ hne))
  have huniqVec : ∀ p ∈ Set.Icc aVec bVec, ∀ q ∈ Set.Icc aVec bVec,
      Function.IsFixedPt WVec p → Function.IsFixedPt WVec q → p = q :=
    fun p hp q hq hpfix hqfix ↦ by
      have hpW : Function.IsFixedPt W (planarVecEquiv p) := by
        simpa [WVec, Function.IsFixedPt] using congrArg planarVecEquiv hpfix
      have hqW : Function.IsFixedPt W (planarVecEquiv q) := by
        simpa [WVec, Function.IsFixedPt] using congrArg planarVecEquiv hqfix
      exact planarVecEquiv.injective
        (huniq (planarVecEquiv p) ((hmem_box p).mp hp) (planarVecEquiv q) ((hmem_box q).mp hq)
          hpW hqW)
  obtain ⟨vStar, ⟨hvStar_mem, hvStar_fix, hvStar_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc habVec hcontVec hmapsVec hmonoVec huniqVec
  have hsemiconj : Function.Semiconj planarVecEquiv WVec W := fun v ↦ by simp [WVec]
  have hzStar_fix : Function.IsFixedPt W (planarVecEquiv vStar) := by
    simpa [Function.IsFixedPt] using
      (hsemiconj vStar).symm.trans (congrArg planarVecEquiv hvStar_fix)
  refine ⟨planarVecEquiv vStar, ⟨(hmem_box vStar).mp hvStar_mem, hzStar_fix, ?_⟩, ?_⟩
  · intro z₀ hz₀
    have hv₀ : planarVecEquiv.symm z₀ ∈ Set.Icc aVec bVec := by
      rw [hmem_box, planarVecEquiv.apply_symm_apply]
      exact hz₀
    have hiter : ∀ k, W^[k] z₀ = planarVecEquiv (WVec^[k] (planarVecEquiv.symm z₀)) := fun k ↦ by
      simpa using (hsemiconj.iterate_right k (planarVecEquiv.symm z₀)).symm
    simp_rw [hiter]
    exact planarVecEquiv.continuous.tendsto vStar |>.comp (hvStar_tend _ hv₀)
  · rintro z' ⟨hz'_mem, hz'_fix, -⟩
    exact huniq z' hz'_mem (planarVecEquiv vStar) ((hmem_box vStar).mp hvStar_mem)
      hz'_fix hzStar_fix

/-- Componentwise planar global convergence on `R = Set.Icc a b ×ˢ Set.Icc c d`: if `f₁` and `f₂`
are continuous and coordinatewise non-decreasing on `R`, map `R` into `Set.Icc a b` and
`Set.Icc c d` respectively, and admit at most one simultaneous fixed point in `R`, then
`W = fun z ↦ (f₁ z, f₂ z)` has a unique fixed point `zStar ∈ R` and `W^[k] z₀ → zStar` for all
`z₀ ∈ R`. -/
theorem existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hcont₁ : ContinuousOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hcont₂ : ContinuousOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmaps₁ : Set.MapsTo f₁ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc a b))
    (hmaps₂ : Set.MapsTo f₂ (Set.Icc a b ×ˢ Set.Icc c d) (Set.Icc c d))
    (hmono₁ : MonotoneOn f₁ (Set.Icc a b ×ˢ Set.Icc c d))
    (hmono₂ : MonotoneOn f₂ (Set.Icc a b ×ˢ Set.Icc c d))
    (huniq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      f₁ p = p.1 ∧ f₂ p = p.2 → f₁ q = q.1 ∧ f₂ q = q.2 → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ×ˢ Set.Icc c d ∧
      Function.IsFixedPt (fun z ↦ (f₁ z, f₂ z)) zStar ∧
      ∀ z₀ ∈ Set.Icc a b ×ˢ Set.Icc c d,
        Filter.Tendsto (fun k ↦ (fun z ↦ (f₁ z, f₂ z))^[k] z₀) Filter.atTop (nhds zStar) := by
  refine existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box hab hcd
    (hcont₁.prodMk hcont₂) (fun z hz ↦ ⟨hmaps₁ hz, hmaps₂ hz⟩) ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ hle
    exact ⟨hmono₁ hz₁ hz₂ (northEastLE_iff_le.mp hle), hmono₂ hz₁ hz₂ (northEastLE_iff_le.mp hle)⟩
  · intro p hp q hq hpfix hqfix
    exact huniq p hp q hq (Prod.ext_iff.mp hpfix) (Prod.ext_iff.mp hqfix)

/-- Sharpness of fixed-point uniqueness in monotone box convergence: on the unit square
`Set.Icc 0 1 ×ˢ Set.Icc 0 1`, the continuous cooperative self-map `W(x, y) = (x^2, y^2)` maps the
unit square into itself and fixes both `(0, 0)` and `(1, 1)`, while `W^[k] (1/2, 1/2) → (0, 0)`
and `W^[k] (1, 1) → (1, 1)`, so no single point attracts the entire unit square. -/
theorem exists_isCooperativeOn_unitSquare_two_fixedPts_not_same_limit :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Function.IsFixedPt W (0, 0) ∧
      Function.IsFixedPt W (1, 1) ∧
      Filter.Tendsto (fun k ↦ W^[k] (1 / 2, 1 / 2)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun k ↦ W^[k] (1, 1)) Filter.atTop (nhds (1, 1)) ∧
      ¬ ∃ zStar, ∀ z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto (fun k ↦ W^[k] z₀) Filter.atTop (nhds zStar) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (g z.1, g z.2)
  have hiter : ∀ k (x y : ℝ), W^[k] (x, y) = (g^[k] x, g^[k] y) := fun k x y ↦ by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simpa only [Function.iterate_succ_apply] using ih (g x) (g y)
  have hg_bounds : ∀ k : ℕ,
      0 ≤ g^[k] (1 / 2) ∧ g^[k] (1 / 2) ≤ 1 / 2 ∧ g^[k] (1 / 2) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases ih with ⟨h0, hhalf, hpow⟩
      simp only [Function.iterate_succ_apply', g]
      refine ⟨sq_nonneg _, by nlinarith, ?_⟩
      calc
        (g^[k] (1 / 2)) ^ 2 = (1 / 2) * g^[k] (1 / 2) +
            (g^[k] (1 / 2) - 1 / 2) * g^[k] (1 / 2) := by ring
        _ ≤ (1 / 2) * g^[k] (1 / 2) := by nlinarith
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hg_tend : Filter.Tendsto (fun k ↦ g^[k] (1 / 2)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hg_bounds k).1) (fun k ↦ (hg_bounds k).2.2)
  have hW_half : Filter.Tendsto (fun k ↦ W^[k] (1 / 2, 1 / 2)) Filter.atTop (nhds (0, 0)) := by
    simp_rw [hiter]
    exact hg_tend.prodMk_nhds hg_tend
  have hfix1 : Function.IsFixedPt W (1, 1) := by ext <;> norm_num [W, g]
  have hW_one : Filter.Tendsto (fun k ↦ W^[k] (1, 1)) Filter.atTop (nhds (1, 1)) :=
    mem_discreteBasin_of_isFixedPt hfix1
  refine ⟨W, ((continuous_fst.pow 2).prodMk (continuous_snd.pow 2)).continuousOn, ?_, ?_,
    by ext <;> norm_num [W, g], hfix1, hW_half, hW_one, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨sq_nonneg x, by nlinarith⟩, ⟨sq_nonneg y, by nlinarith⟩⟩
  · rintro ⟨x₁, y₁⟩ ⟨⟨hx₁, -⟩, ⟨hy₁, -⟩⟩ ⟨x₂, y₂⟩ ⟨⟨hx₂, -⟩, ⟨hy₂, -⟩⟩ ⟨hxle, hyle⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨zStar, hzStar⟩
    have h0 : zStar = (0, 0) :=
      tendsto_nhds_unique (hzStar (1 / 2, 1 / 2) (by norm_num)) hW_half
    have h1 : zStar = (1, 1) :=
      tendsto_nhds_unique (hzStar (1, 1) (by norm_num)) hW_one
    exact zero_ne_one (congrArg Prod.fst (h0.symm.trans h1))

/-- Sharpness of monotonicity in monotone box convergence: on the unit square
`Set.Icc 0 1 ×ˢ Set.Icc 0 1`, the continuous non-cooperative self-map `W(x, y) = (1 - x, 1 - y)`
maps the unit square into itself and has a unique fixed point `(1/2, 1/2)`, yet the orbit of
`(0, 0)` alternates between `(0, 0)` and `(1, 1)` and fails to converge. -/
theorem exists_continuousOn_unitSquare_unique_fixedPt_not_convergent :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∃! zStar, zStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ Function.IsFixedPt W zStar) ∧
      ¬ ∃ zLim, Filter.Tendsto (fun k ↦ W^[k] (0, 0)) Filter.atTop (nhds zLim) := by
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (1 - z.1, 1 - z.2)
  have halt : ∀ m : ℕ, W^[2 * m] (0, 0) = (0, 0) ∧ W^[2 * m + 1] (0, 0) = (1, 1) := fun m ↦ by
    induction m with
    | zero => norm_num [W]
    | succ m ih =>
      have heven : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hodd : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
      constructor
      · rw [heven, Function.iterate_succ_apply', ih.2]
        norm_num [W]
      · rw [hodd, Function.iterate_add_apply, ih.2]
        norm_num [W]
  refine ⟨W, ((continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd)).continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hcoop
    have hbad := hcoop (z₁ := (0, 0)) (by norm_num) (z₂ := (1, 1)) (by norm_num) (by norm_num)
    norm_num [W] at hbad
  · refine ⟨(1 / 2, 1 / 2), ⟨by norm_num, by ext <;> norm_num [W]⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨-, hfix⟩
    rcases Prod.ext_iff.mp hfix with ⟨hx, hy⟩
    dsimp only [W] at hx hy
    ext <;> linarith
  · rintro ⟨zLim, htend⟩
    have heven_tend : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hodd_tend : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h0 : zLim = (0, 0) := by
      have ht := htend.comp heven_tend
      simp only [Function.comp_def, fun m ↦ (halt m).1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have h1 : zLim = (1, 1) := by
      have ht := htend.comp hodd_tend
      simp only [Function.comp_def, fun m ↦ (halt m).2] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    exact zero_ne_one (congrArg Prod.fst (h0.symm.trans h1))

end MonotoneBoxConvergence

end OrthantCore

/-! ### Ownership-GE Forward Dynamics Bridge -/

section OwnershipForwardDynamics

open Filter Topology

/-- **Global uniqueness and Picard convergence for non-contractive sublinear forward ownership maps:**
On any nonempty closed subset `S` of a complete metric space `X` (e.g., a compact positive price
or return box `Set.Icc a b ⊆ Fin n → ℝ`), if a forward ownership operator `T` maps `S` into `S`
and obeys the Boyd–Wong sublinear modulus `dist (T x) (T y) ≤ c * dist x y / (1 + a₀ * dist x y)`
with `c ≤ 1` and `a₀ > 0` (which need NOT satisfy any global Banach Lipschitz constant `K < 1`),
then `T` has a **unique** fixed point `xStar ∈ S` and `T^[k] x₀ → xStar` for EVERY `x₀ ∈ S`. -/
theorem forward_ownership_boydWong_unique {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set X} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    {T : X → X} (hMaps : Set.MapsTo T S S)
    {c a₀ : ℝ} (hc1 : c ≤ 1) (ha₀ : 0 < a₀)
    (hBound : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ c * dist x y / (1 + a₀ * dist x y)) :
    ∃! xStar, xStar ∈ S ∧ Function.IsFixedPt T xStar ∧
      ∀ x₀ ∈ S, Tendsto (fun k => T^[k] x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxS, hxF, hxU, hxT⟩ :=
    (BoydWongCore.isBoydWongGauge_mul_div_one_add hc1 ha₀).existsUnique_fixedPointOn
      hS_closed hS_ne hMaps hBound
  exact ⟨xStar, ⟨hxS, hxF, hxT⟩, fun y ⟨hyS, hyF, _⟩ => hxU y hyS hyF⟩

/-- **Global convergence on a strictly positive multi-fund / multi-state ownership box:**
If `0 < a i ≤ b i` for every fund/state `i : Fin n`, and a continuous coordinatewise-monotone
forward operator `W : (Fin n → ℝ) → (Fin n → ℝ)` maps `Set.Icc a b` into itself with at most one
fixed point in `Set.Icc a b`, then `W` has a **unique strictly positive** fixed point
`zStar ∈ Set.Icc a b` (`∀ i, 0 < zStar i`) and EVERY trajectory `W^[k] z₀` (`z₀ ∈ Set.Icc a b`)
converges to `zStar` without any contraction assumption. -/
theorem positive_monotone_forward_box_convergence {n : ℕ} {a b : Fin n → ℝ}
    (hapos : ∀ i, 0 < a i) (hab : a ≤ b) {W : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn W (Set.Icc a b))
    (hmaps : Set.MapsTo W (Set.Icc a b) (Set.Icc a b))
    (hmono : MonotoneOn W (Set.Icc a b))
    (huniq : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      Function.IsFixedPt W p → Function.IsFixedPt W q → p = q) :
    ∃! zStar, zStar ∈ Set.Icc a b ∧ (∀ i, 0 < zStar i) ∧ Function.IsFixedPt W zStar ∧
      ∀ z₀ ∈ Set.Icc a b, Tendsto (fun k => W^[k] z₀) atTop (𝓝 zStar) := by
  obtain ⟨zStar, ⟨hzMem, hzFix, hzTend⟩, hzUniq⟩ :=
    OrthantCore.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc hab hcont hmaps hmono huniq
  have hzPos : ∀ i, 0 < zStar i := fun i => lt_of_lt_of_le (hapos i) (hzMem.1 i)
  refine ⟨zStar, ⟨hzMem, hzPos, hzFix, hzTend⟩, ?_⟩
  rintro q ⟨hqMem, -, hqFix, -⟩
  exact hzUniq q ⟨hqMem, hqFix, fun z₀ hz₀ => by
    have hEq : q = zStar := huniq q hqMem zStar hzMem hqFix hzFix
    rw [hEq]; exact hzTend z₀ hz₀⟩

/-- **Concrete 2-fund cooperative return-adjustment convergence witness:**
For two complementary ownership funds whose gross returns `(r₁, r₂) ∈ [1, 2] × [1, 2]` adjust
cooperatively via `W(r₁, r₂) = (1 + (r₁ + r₂) / 6, 1 + (r₁ + r₂) / 6)`, the unique positive
2-fund equilibrium is `(3 / 2, 3 / 2)` and EVERY initial return pair in `[1, 2] × [1, 2]`
converges globally to `(3 / 2, 3 / 2)`. -/
theorem cooperative_two_fund_return_convergence :
    let W : ℝ × ℝ → ℝ × ℝ := fun z => (1 + (z.1 + z.2) / 6, 1 + (z.1 + z.2) / 6)
    ∃! zStar : ℝ × ℝ, zStar ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2 ∧
      Function.IsFixedPt W zStar ∧
      (∀ z₀ ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2,
        Tendsto (fun k => W^[k] z₀) atTop (𝓝 zStar)) ∧
      zStar = (3 / 2, 3 / 2) := by
  intro W
  let f : ℝ × ℝ → ℝ := fun z => 1 + (z.1 + z.2) / 6
  have hf_cont : ContinuousOn f (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) :=
    (continuous_const.add ((continuous_fst.add continuous_snd).div_const 6)).continuousOn
  have hf_maps : Set.MapsTo f (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) (Set.Icc (1 : ℝ) 2) := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hf_mono : MonotoneOn f (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) := by
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ ⟨hx, hy⟩
    dsimp [f]; linarith
  have huniq : ∀ p ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2,
      ∀ q ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2,
      f p = p.1 ∧ f p = p.2 → f q = q.1 ∧ f q = q.2 → p = q := by
    rintro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    dsimp [f] at hp1 hp2 hq1 hq2
    ext <;> linarith
  obtain ⟨zStar, ⟨hzMem, hzFix, hzTend⟩, hzUniq⟩ :=
    OrthantCore.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2)
      hf_cont hf_cont hf_maps hf_maps hf_mono hf_mono huniq
  have hfix32 : Function.IsFixedPt W (3 / 2, 3 / 2) := by
    ext <;> simp [W] <;> norm_num
  have hmem32 : ((3 / 2 : ℝ), (3 / 2 : ℝ)) ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2 := by
    constructor <;> constructor <;> norm_num
  have heq : zStar = (3 / 2, 3 / 2) :=
    huniq zStar hzMem (3 / 2, 3 / 2) hmem32 (Prod.ext_iff.mp hzFix) (Prod.ext_iff.mp hfix32)
  refine ⟨zStar, ⟨hzMem, hzFix, hzTend, heq⟩, ?_⟩
  rintro q ⟨hqMem, hqFix, -, -⟩
  exact huniq q hqMem zStar hzMem (Prod.ext_iff.mp hqFix) (Prod.ext_iff.mp hzFix)

end OwnershipForwardDynamics

end MonotoneBoxConvergence

#print axioms MonotoneBoxConvergence.BoydWongCore.IsBoydWongGauge.existsUnique_fixedPoint
#print axioms MonotoneBoxConvergence.BoydWongCore.IsBoydWongGauge.existsUnique_fixedPointOn
#print axioms MonotoneBoxConvergence.BoydWongCore.not_lipschitzWith_sublinearBoydWongMap
#print axioms MonotoneBoxConvergence.OrthantCore.existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc
#print axioms MonotoneBoxConvergence.OrthantCore.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box
#print axioms MonotoneBoxConvergence.forward_ownership_boydWong_unique
#print axioms MonotoneBoxConvergence.positive_monotone_forward_box_convergence
#print axioms MonotoneBoxConvergence.cooperative_two_fund_return_convergence
