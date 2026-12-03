import BoundedMixedLimit
import PowerTrap

/-! Stage 587: the exact equalisation boundary for two households under power costs.

Mixed payout rule with weight `lam` (stage 476): household `i` keeps the fraction
`k_i = lam + (1 − lam)·x_i` of its own contribution's output, and contributes
`g(k_i) = (b k_i)^r`. Stage 479 proved equalisation of shares when `lam (lam^{−r} − 1) < 1`.
Stage 485 showed that an initial lead can persist for `r = 4`, `lam = 1/10`, and recorded
the exact boundary as open, with the local value `r(1 − lam) = 1 + (n − 1) lam`.

For two households the boundary is exact. Write `a = (1 − lam)/(1 + lam)`.

(i) `mobius_le_rpow`: for `ρ ≥ 1`, `(lam + ρ)/(1 + lam ρ) ≤ ρ^a`. The proof is
    monotonicity of `a log ρ − log(lam + ρ) + log(1 + lam ρ)`, whose derivative is
    `(1 − lam) lam (ρ − 1)² / ((1 + lam) ρ (lam + ρ)(1 + lam ρ)) ≥ 0`.
(ii) `ratio_bound`: if `0 ≤ r a ≤ 1` then `((lam + ρ)/(1 + lam ρ))^r ≤ 1 + r a (ρ − 1)`.
     With holdings ratio `ρ = w_1/w_0 ≥ 1`, the left side is the ratio of the two
     households' contributions.
(iii) `PairBounded`, `ratio_tendsto_one`, `share_tendsto`: the two-household contraction
      argument of stage 479. The chord condition is replaced by the bound in (ii), which
      only has to hold along the curve `k_0 + k_1 = 1 + lam` that two households trace.
(iv) `power_share_tendsto`: if `r (1 − lam) < 1 + lam` (`r ≥ 0`, `0 < lam < 1`, `b > 0`),
     both shares tend to `1/2` from every positive start.
(v) `exists_trap_ratio`, `power_trap_share`, `power_not_equalise`: if
    `r (1 − lam) > 1 + lam` there is `ρ > 1` such that a start with `u_1 ≥ ρ u_0` keeps
    `x_1 ≥ ρ/(1 + ρ) > 1/2` at every date, so shares do not converge to `1/2`.

So for `n = 2` the local boundary of stage 485 is the global one, apart from the knife-edge
`r (1 − lam) = 1 + lam`, which is not covered. For `n ≥ 3` it is not the global boundary
(numerical, not formalised): a leader rest point appears below the local threshold and is
stable, so between the two thresholds both equal shares and a persistent leader attract. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace PairEqualisation
open HoldingsFeedback MixedGeneralLimit

/-! ### (i)–(ii) The Möbius bound -/

theorem deriv_formula {lam y : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hy : 0 < y) :
    (1 - lam) / (1 + lam) * y⁻¹ - 1 / (lam + y) + lam * 1 / (1 + lam * y)
      = (1 - lam) * lam * (y - 1) ^ 2 / ((1 + lam) * y * (lam + y) * (1 + lam * y)) := by
  have h1 : 0 < 1 + lam := by linarith
  have h2 : 0 < lam + y := by linarith
  have h3 : 0 < 1 + lam * y := by nlinarith
  field_simp
  ring

theorem hasDerivAt_F {lam y : ℝ} (hl0 : 0 ≤ lam) (hy : 0 < y) :
    HasDerivAt (fun z => (1 - lam) / (1 + lam) * Real.log z - Real.log (lam + z)
        + Real.log (1 + lam * z))
      ((1 - lam) / (1 + lam) * y⁻¹ - 1 / (lam + y) + lam * 1 / (1 + lam * y)) y := by
  have h1 := (Real.hasDerivAt_log hy.ne').const_mul ((1 - lam) / (1 + lam))
  have h2 := ((hasDerivAt_id' y).const_add lam).log (show (0 : ℝ) < lam + y by linarith).ne'
  have h3 := (((hasDerivAt_id' y).const_mul lam).const_add 1).log
    (show (0 : ℝ) < 1 + lam * y by nlinarith).ne'
  exact (h1.sub h2).add h3

/-- (i) For `ρ ≥ 1`, `(lam + ρ)/(1 + lam ρ) ≤ ρ^((1 − lam)/(1 + lam))`. -/
theorem mobius_le_rpow {lam ρ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hρ : 1 ≤ ρ) :
    (lam + ρ) / (1 + lam * ρ) ≤ ρ ^ ((1 - lam) / (1 + lam)) := by
  set F : ℝ → ℝ := fun z => (1 - lam) / (1 + lam) * Real.log z - Real.log (lam + z)
    + Real.log (1 + lam * z) with hF
  have hFd : ∀ y, 0 < y → HasDerivAt F
      ((1 - lam) / (1 + lam) * y⁻¹ - 1 / (lam + y) + lam * 1 / (1 + lam * y)) y :=
    fun y hy => hasDerivAt_F hl0 hy
  have hmono : MonotoneOn F (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro y hy
      exact (hFd y (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hFd y (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := lt_trans one_pos hy
      rw [(hFd y hy0).deriv, deriv_formula hl0 hl1 hy0]
      have h2 : 0 < lam + y := by linarith
      have h3 : 0 < 1 + lam * y := by nlinarith
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hl0) (sq_nonneg _)) (by positivity)
  have hF1 : F 1 = 0 := by
    simp only [hF, Real.log_one, mul_zero, mul_one, add_comm lam 1]; ring
  have hFρ : 0 ≤ F ρ := by
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hρ) hρ
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hn : 0 < lam + ρ := by linarith
  have hd : 0 < 1 + lam * ρ := by nlinarith
  rw [← Real.log_le_log_iff (div_pos hn hd) (Real.rpow_pos_of_pos hρ0 _),
    Real.log_div hn.ne' hd.ne', Real.log_rpow hρ0]
  simp only [hF] at hFρ
  linarith

/-- (ii) The contribution ratio of the two households is at most `1 + r a (ρ − 1)`. -/
theorem ratio_bound {lam ρ r : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hρ : 1 ≤ ρ) (hr : 0 ≤ r)
    (hK : r * ((1 - lam) / (1 + lam)) ≤ 1) :
    ((lam + ρ) / (1 + lam * ρ)) ^ r ≤ 1 + r * ((1 - lam) / (1 + lam)) * (ρ - 1) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hd : 0 < 1 + lam * ρ := by nlinarith
  have hq : 0 ≤ (lam + ρ) / (1 + lam * ρ) := div_nonneg (by linarith) hd.le
  have ha : 0 ≤ (1 - lam) / (1 + lam) := div_nonneg (by linarith) (by linarith)
  calc ((lam + ρ) / (1 + lam * ρ)) ^ r
      ≤ (ρ ^ ((1 - lam) / (1 + lam))) ^ r := Real.rpow_le_rpow hq (mobius_le_rpow hl0 hl1 hρ) hr
    _ = (1 + (ρ - 1)) ^ (r * ((1 - lam) / (1 + lam))) := by
        rw [← Real.rpow_mul hρ0, mul_comm r]; congr 1; ring
    _ ≤ 1 + r * ((1 - lam) / (1 + lam)) * (ρ - 1) :=
        Real.rpow_one_add_le_one_add_mul_self (by linarith) (mul_nonneg hr ha) hK

/-! ### (iii) The two-household contraction -/

/-- Bounds on the contribution function that every two-household argument uses. -/
structure PairBase (g : ℝ → ℝ) (lam gmin gmax : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  gmin_pos : 0 < gmin
  lower : ∀ a, lam ≤ a → a ≤ 1 → gmin ≤ g a
  upper : ∀ a, lam ≤ a → a ≤ 1 → g a ≤ gmax

structure PairBounded (g : ℝ → ℝ) (lam K gmin gmax : ℝ) : Prop
    extends PairBase g lam gmin gmax where
  K_nonneg : 0 ≤ K
  K_lt : K < 1
  pair : ∀ ρ, 1 ≤ ρ →
    g ((lam + ρ) / (1 + ρ)) ≤ g ((1 + lam * ρ) / (1 + ρ)) * (1 + K * (ρ - 1))

/-- The two indices of `Fin 2`, in either order. -/
def Opp (i j : Fin 2) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

theorem sum_opp {i j : Fin 2} (h : Opp i j) (w : Fin 2 → ℝ) : ∑ k, w k = w i + w j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two, add_comm]

variable {g : ℝ → ℝ} {lam K gmin gmax : ℝ}

theorem g_lower (hg : PairBase g lam gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    (k : Fin 2) : gmin ≤ g (kf lam (x w k)) :=
  hg.lower _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k))

theorem g_upper (hg : PairBase g lam gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    (k : Fin 2) : g (kf lam (x w k)) ≤ gmax :=
  hg.upper _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k))

theorem gmin_le_gmax (hg : PairBase g lam gmin gmax) : gmin ≤ gmax :=
  (hg.lower lam le_rfl hg.lam_le).trans (hg.upper lam le_rfl hg.lam_le)

theorem gstep_pos (hg : PairBase g lam gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    (k : Fin 2) : 0 < gstep g lam w k := by
  have := g_lower hg hpos k
  unfold gstep; linarith [hpos k, hg.gmin_pos]

theorem step_contract (hg : PairBounded g lam K gmin gmax) {w : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < w k) {i j : Fin 2} (hop : Opp i j) (hij : w i ≤ w j) :
    gstep g lam w j / gstep g lam w i - 1
      ≤ (w j / w i - 1)
        * (1 - (1 - K) * g (kf lam (x w i)) / (w i + g (kf lam (x w i)))) := by
  have hs := sum_opp hop w
  have hwi := hpos i
  set ρ := w j / w i with hρdef
  have hρ : 1 ≤ ρ := (one_le_div (hpos i)).2 hij
  have hwj : w j = ρ * w i := by rw [hρdef, div_mul_cancel₀ _ hwi.ne']
  have hki : kf lam (x w i) = (1 + lam * ρ) / (1 + ρ) := by
    unfold kf x; rw [hs, hwj]
    have : 0 < 1 + ρ := by linarith
    have : 0 < w i + ρ * w i := by nlinarith
    field_simp; ring
  have hkj : kf lam (x w j) = (lam + ρ) / (1 + ρ) := by
    unfold kf x; rw [hs, hwj]
    have : 0 < 1 + ρ := by linarith
    have : 0 < w i + ρ * w i := by nlinarith
    field_simp; ring
  have hB := hg.pair ρ hρ
  rw [← hki, ← hkj] at hB
  set Bi := g (kf lam (x w i)) with hBi
  set Bj := g (kf lam (x w j)) with hBj
  have hBi0 : 0 < Bi := lt_of_lt_of_le hg.gmin_pos (g_lower hg.toPairBase hpos i)
  have hden : 0 < w i + Bi := by linarith
  have hgi : gstep g lam w i = w i + Bi := rfl
  have hgj : gstep g lam w j = ρ * w i + Bj := by
    show w j + g (kf lam (x w j)) = _; rw [← hwj]
  rw [hgi, hgj]
  have key : (w i + Bi) * (1 + (ρ - 1) * (1 - (1 - K) * Bi / (w i + Bi)))
      = ρ * w i + Bi * (1 + K * (ρ - 1)) := by
    field_simp; ring
  have : (ρ * w i + Bj) / (w i + Bi) ≤ 1 + (ρ - 1) * (1 - (1 - K) * Bi / (w i + Bi)) := by
    rw [div_le_iff₀ hden, mul_comm _ (w i + Bi), key]; linarith
  linarith

theorem flip_bound (hg : PairBase g lam gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : Fin 2} (hij : w i ≤ w j) :
    gstep g lam w i / gstep g lam w j - 1 ≤ (gmax - gmin) / (w i + gmin) := by
  have hgi := g_upper hg hpos i
  have hgj := g_lower hg hpos j
  have hmm := gmin_le_gmax hg
  have hj : 0 < gstep g lam w j := gstep_pos hg hpos j
  have hden : 0 < w i + gmin := by linarith [hpos i, hg.gmin_pos]
  rw [div_sub_one hj.ne', div_le_div_iff₀ hj hden]
  have hjj : gstep g lam w j = w j + g (kf lam (x w j)) := rfl
  have hii : gstep g lam w i = w i + g (kf lam (x w i)) := rfl
  rw [hjj, hii]
  have h1 : (w i + g (kf lam (x w i)) - (w j + g (kf lam (x w j)))) * (w i + gmin)
      ≤ (gmax - gmin) * (w i + gmin) :=
    mul_le_mul_of_nonneg_right (by linarith) hden.le
  have h2 : (gmax - gmin) * (w i + gmin) ≤ (gmax - gmin) * (w j + g (kf lam (x w j))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem pair_step (hg : PairBounded g lam K gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : Fin 2} (hop : Opp i j) (hij : w i ≤ w j) {c M τ : ℝ} (hτ : 0 < τ)
    (hc : c ≤ (1 - K) * gmin / M) (hM : 0 < M) (hwM : w i + gmax ≤ M * τ)
    (hwt : τ * gmin ≤ w i + gmin) :
    max (gstep g lam w j / gstep g lam w i) (gstep g lam w i / gstep g lam w j) - 1
      ≤ max ((max (w j / w i) (w i / w j) - 1) * (1 - c / τ))
          ((gmax - gmin) / (gmin * τ)) := by
  have hwi := hpos i
  have hwj := hpos j
  have hr1 : 1 ≤ w j / w i := (one_le_div hwi).2 hij
  have hr2 : w i / w j ≤ 1 := (div_le_one hwj).2 hij
  rw [max_eq_left (hr2.trans hr1)]
  have hgi := gstep_pos hg.toPairBase hpos i
  have hgj := gstep_pos hg.toPairBase hpos j
  have hK : 0 < 1 - K := by linarith [hg.K_lt]
  have hmm := gmin_le_gmax hg.toPairBase
  have hg0 := hg.gmin_pos
  rcases le_total (gstep g lam w i) (gstep g lam w j) with h | h
  · have h1 : gstep g lam w i / gstep g lam w j ≤ 1 := (div_le_one hgj).2 h
    have h2 : 1 ≤ gstep g lam w j / gstep g lam w i := (one_le_div hgi).2 h
    rw [max_eq_left (h1.trans h2)]
    refine le_max_of_le_left ((step_contract hg hpos hop hij).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    set B := g (kf lam (x w i)) with hB
    have hBl : gmin ≤ B := g_lower hg.toPairBase hpos i
    have hBu : B ≤ gmax := g_upper hg.toPairBase hpos i
    have hD0 : 0 < w i + B := by linarith
    have hcd : c / τ ≤ (1 - K) * gmin / (M * τ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hc hτ.le
    have hfin : (1 - K) * gmin / (M * τ) ≤ (1 - K) * B / (w i + B) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have h1 : gmin * (w i + B) ≤ gmin * (M * τ) :=
        mul_le_mul_of_nonneg_left (by linarith) hg0.le
      have h2 : gmin * (M * τ) ≤ B * (M * τ) :=
        mul_le_mul_of_nonneg_right hBl (by positivity)
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hK.le
      nlinarith
    linarith
  · have h1 : gstep g lam w j / gstep g lam w i ≤ 1 := (div_le_one hgi).2 h
    have h2 : 1 ≤ gstep g lam w i / gstep g lam w j := (one_le_div hgj).2 h
    rw [max_eq_right (h1.trans h2)]
    refine le_max_of_le_right ((flip_bound hg.toPairBase hpos hij).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [hwt])

theorem pos_iter (hg : PairBase g lam gmin gmax) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k)
    (t : ℕ) : ∀ k, 0 < (gstep g lam)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact gstep_pos hg ih

theorem iter_ge (hg : PairBase g lam gmin gmax) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k)
    (t : ℕ) (k : Fin 2) : (t : ℝ) * gmin ≤ (gstep g lam)^[t] u k := by
  induction t with
  | zero => simp only [Nat.cast_zero, zero_mul, Function.iterate_zero, id]; exact (hpos k).le
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := g_lower hg (pos_iter hg hpos t) k
    show _ ≤ (gstep g lam)^[t] u k + g (kf lam (x ((gstep g lam)^[t] u) k))
    push_cast
    linarith

theorem sum_step_le (hg : PairBase g lam gmin gmax) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k) :
    ∑ k, gstep g lam w k ≤ ∑ k, w k + Fintype.card (Fin 2) * gmax := by
  simp only [gstep]
  rw [Finset.sum_add_distrib]
  have : ∑ k, g (kf lam (x w k)) ≤ ∑ _k : Fin 2, gmax :=
    Finset.sum_le_sum fun k _ => g_upper hg hpos k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_iter_le (hg : PairBase g lam gmin gmax) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k)
    (t : ℕ) : ∑ k, (gstep g lam)^[t] u k ≤ ∑ k, u k + t * (Fintype.card (Fin 2) * gmax) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le hg (pos_iter hg hpos t)
    push_cast
    linarith

/-- (iii) The holdings ratio of the two households tends to 1. -/
theorem ratio_tendsto_one (hg : PairBounded g lam K gmin gmax) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨0, Finset.mem_univ 0⟩
  have hg0 := hg.gmin_pos
  have hmm := gmin_le_gmax hg.toPairBase
  have hgmax : 0 < gmax := lt_of_lt_of_le hg0 hmm
  have hK : 0 < 1 - K := by linarith [hg.K_lt]
  have hcard : (0 : ℝ) < Fintype.card (Fin 2) := Nat.cast_pos.2 Fintype.card_pos
  set M := N0 + Fintype.card (Fin 2) * gmax + gmax with hM
  have hM0 : 0 < M := by positivity
  set C0 := (1 - K) * gmin / M with hC0
  have hC00 : 0 < C0 := by positivity
  set c := min C0 (1 / 2) with hc
  have hc0 : 0 < c := lt_min hC00 (by norm_num)
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcC : c ≤ C0 := min_le_left _ _
  set a : ℕ → ℝ := fun t => max ((gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)
    ((gstep g lam)^[t] u 0 / (gstep g lam)^[t] u 1) - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter hg.toPairBase hpos t
    simp only [ha]
    rcases le_total ((gstep g lam)^[t] u 0) ((gstep g lam)^[t] u 1) with h | h
    · have := (one_le_div (hp 0)).2 h
      have := le_max_left ((gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)
        ((gstep g lam)^[t] u 0 / (gstep g lam)^[t] u 1)
      linarith
    · have := (one_le_div (hp 1)).2 h
      have := le_max_right ((gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)
        ((gstep g lam)^[t] u 0 / (gstep g lam)^[t] u 1)
      linarith
  have hD : Tendsto (fun t : ℕ => (gmax - gmin) / (gmin * ((t : ℝ) + 1))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((gmax - gmin) / gmin)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    rw [div_mul_div_comm, mul_one]
  have hstep : ∀ t, a (t + 1) ≤ max (a t * (1 - c / ((t : ℝ) + 1)))
      ((gmax - gmin) / (gmin * ((t : ℝ) + 1))) := by
    intro t
    have hp := pos_iter hg.toPairBase hpos t
    have hNt := sum_iter_le hg.toPairBase hpos t
    set w := (gstep g lam)^[t] u with hw
    have hτ : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hwM : ∀ k, w k + gmax ≤ M * ((t : ℝ) + 1) := fun k => by
      have hwk : w k ≤ ∑ l, w l :=
        Finset.single_le_sum (fun l _ => (hp l).le) (Finset.mem_univ k)
      have hc' : 0 ≤ (Fintype.card (Fin 2) : ℝ) * gmax := by positivity
      simp only [hM]
      nlinarith
    have hwt : ∀ k, ((t : ℝ) + 1) * gmin ≤ w k + gmin := fun k => by
      have := iter_ge hg.toPairBase hpos t k
      linarith
    have hat : a (t + 1) = max (gstep g lam w 1 / gstep g lam w 0)
        (gstep g lam w 0 / gstep g lam w 1) - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    have hat0 : a t = max (w 1 / w 0) (w 0 / w 1) - 1 := by simp only [ha, hw]
    rw [hat, hat0]
    rcases le_total (w 0) (w 1) with h | h
    · exact pair_step hg hp (Or.inl ⟨rfl, rfl⟩) h hτ hcC hM0 (hwM 0) (hwt 0)
    · have := pair_step hg hp (Or.inr ⟨rfl, rfl⟩) h hτ hcC hM0 (hwM 1) (hwt 1)
      rwa [max_comm (gstep g lam w 0 / gstep g lam w 1), max_comm (w 0 / w 1)] at this
  have hlim := BoundedMixedLimit.max_contract_tendsto a _ hc0 hc1 ha0 hD hstep
  have hlo : ∀ t, -a t ≤ (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0 - 1 := fun t => by
    have hp := pos_iter hg.toPairBase hpos t
    set p := (gstep g lam)^[t] u 0
    set q := (gstep g lam)^[t] u 1
    have hp0 : 0 < p := hp 0
    have hq0 : 0 < q := hp 1
    have h2 : 2 - q / p ≤ p / q := by
      rw [sub_le_iff_le_add, div_add_div _ _ hq0.ne' hp0.ne', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (p - q)]
    have := le_max_right (q / p) (p / q)
    simp only [ha]
    linarith
  have hhi : ∀ t, (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0 - 1 ≤ a t := fun t => by
    have := le_max_left ((gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)
      ((gstep g lam)^[t] u 0 / (gstep g lam)^[t] u 1)
    simp only [ha]
    linarith
  have hneg := hlim.neg
  rw [neg_zero] at hneg
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hlim hlo hhi
  have := hsq.add_const 1
  simp only [zero_add, sub_add_cancel] at this
  exact this

/-- If the holdings ratio tends to 1, both shares tend to `1/2`. -/
theorem share_of_ratio (hg : PairBase g lam gmin gmax) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k)
    (hρ : Tendsto (fun t => (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) atTop (𝓝 1)) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun t => 1 + (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) atTop
      (𝓝 (1 + 1)) := tendsto_const_nhds.add hρ
  have h0 : Tendsto (fun t => (1 : ℝ) / (1 + (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0))
      atTop (𝓝 (1 / (1 + 1))) := tendsto_const_nhds.div hden (by norm_num)
  have h1 : Tendsto (fun t => (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0
      / (1 + (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)) atTop (𝓝 (1 / (1 + 1))) :=
    hρ.div hden (by norm_num)
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h0 h1
  have e0 : ∀ t, x ((gstep g lam)^[t] u) 0
      = 1 / (1 + (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) := fun t => by
    have hp := pos_iter hg hpos t
    have := hp 0; have := hp 1
    have : 0 < (gstep g lam)^[t] u 0 + (gstep g lam)^[t] u 1 := by linarith
    unfold x; rw [Fin.sum_univ_two]; field_simp
  have e1 : ∀ t, x ((gstep g lam)^[t] u) 1
      = (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0
        / (1 + (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) := fun t => by
    have hp := pos_iter hg hpos t
    have := hp 0; have := hp 1
    have : 0 < (gstep g lam)^[t] u 0 + (gstep g lam)^[t] u 1 := by linarith
    unfold x; rw [Fin.sum_univ_two]; field_simp
  exact ⟨h0.congr fun t => (e0 t).symm, h1.congr fun t => (e1 t).symm⟩

/-- (iii) Both shares tend to `1/2`. -/
theorem share_tendsto (hg : PairBounded g lam K gmin gmax) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2)) :=
  share_of_ratio hg.toPairBase hpos (ratio_tendsto_one hg hpos)

/-! ### (iv) Power costs below the boundary -/

theorem power_pairBounded {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) < 1 + lam) :
    PairBounded (fun k => (b * k) ^ r) lam (r * ((1 - lam) / (1 + lam))) ((b * lam) ^ r)
      (b ^ r) := by
  have hKlt : r * ((1 - lam) / (1 + lam)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]; exact hcond
  refine ⟨⟨hl0, hl1.le, Real.rpow_pos_of_pos (mul_pos hb hl0) r, ?_, ?_⟩,
    mul_nonneg hr (div_nonneg (by linarith) (by linarith)), hKlt, ?_⟩
  · intro a ha _
    exact Real.rpow_le_rpow (mul_nonneg hb.le hl0.le) (mul_le_mul_of_nonneg_left ha hb.le) hr
  · intro a ha ha1
    have : b * a ≤ b := by nlinarith
    exact Real.rpow_le_rpow (mul_nonneg hb.le (by linarith)) this hr
  · intro ρ hρ
    have h1 : 0 < 1 + ρ := by linarith
    have hd : 0 < 1 + lam * ρ := by nlinarith
    set A := b * ((1 + lam * ρ) / (1 + ρ)) with hA
    have hA0 : 0 < A := mul_pos hb (div_pos hd h1)
    have hq0 : 0 ≤ (lam + ρ) / (1 + lam * ρ) := div_nonneg (by linarith) hd.le
    have e : b * ((lam + ρ) / (1 + ρ)) = A * ((lam + ρ) / (1 + lam * ρ)) := by
      rw [hA]; field_simp
    show (b * ((lam + ρ) / (1 + ρ))) ^ r ≤ A ^ r * (1 + r * ((1 - lam) / (1 + lam)) * (ρ - 1))
    rw [e, Real.mul_rpow hA0.le hq0]
    exact mul_le_mul_of_nonneg_left (ratio_bound hl0.le hl1.le hρ hr hKlt.le)
      (Real.rpow_nonneg hA0.le r)

/-- (iv) If `r(1 − lam) < 1 + lam`, both shares tend to `1/2` from every positive start. -/
theorem power_share_tendsto {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) < 1 + lam) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2)) :=
  share_tendsto (power_pairBounded hb hr hl0 hl1 hcond) hpos

/-! ### (v) Power costs above the boundary -/

/-- (v) Above the boundary some ratio `ρ > 1` is amplified: `ρ ≤ ((lam + ρ)/(1 + lam ρ))^r`. -/
theorem exists_trap_ratio {r : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hcond : 1 + lam < r * (1 - lam)) :
    ∃ ρ, 1 < ρ ∧ ρ ≤ ((lam + ρ) / (1 + lam * ρ)) ^ r := by
  set f : ℝ → ℝ := fun z => r * (Real.log (lam + z) - Real.log (1 + lam * z)) - Real.log z
    with hf
  set D := r * (1 / (lam + 1) - lam * 1 / (1 + lam * 1)) - 1⁻¹ with hDdef
  have hfd : HasDerivAt f D 1 := by
    have h2 := ((hasDerivAt_id' (1 : ℝ)).const_add lam).log
      (show (0 : ℝ) < lam + 1 by linarith).ne'
    have h3 := (((hasDerivAt_id' (1 : ℝ)).const_mul lam).const_add 1).log
      (show (0 : ℝ) < 1 + lam * 1 by linarith).ne'
    exact ((h2.sub h3).const_mul r).sub (Real.hasDerivAt_log one_ne_zero)
  have hD : 0 < D := by
    have : (0 : ℝ) < 1 + lam := by linarith
    have : (0 : ℝ) < lam + 1 := by linarith
    have e : D = (r * (1 - lam) - (1 + lam)) / (1 + lam) := by
      rw [hDdef, mul_one, add_comm lam 1]; field_simp; ring
    rw [e]; exact div_pos (by linarith) (by linarith)
  have h1 := hfd.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (1 + t) - f 1) :=
    h1.eventually (lt_mem_nhds hD)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht2, ht3⟩ := (h2.and h3).exists
  rw [smul_eq_mul] at ht2
  have h4 : 0 < t * (t⁻¹ * (f (1 + t) - f 1)) := mul_pos ht3 ht2
  rw [← mul_assoc, mul_inv_cancel₀ ht3.ne', one_mul] at h4
  have hf1 : f 1 = 0 := by
    simp only [hf, mul_one, Real.log_one, add_comm lam 1, sub_self, mul_zero]
  rw [hf1, sub_zero] at h4
  set ρ := 1 + t with hρ
  have hρ1 : 1 < ρ := by linarith
  have hn : 0 < lam + ρ := by linarith
  have hd : 0 < 1 + lam * ρ := by nlinarith
  have hq : 0 < (lam + ρ) / (1 + lam * ρ) := div_pos hn hd
  refine ⟨ρ, hρ1, ?_⟩
  rw [← Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hq r), Real.log_rpow hq,
    Real.log_div hn.ne' hd.ne']
  simp only [hf] at h4
  linarith

/-- (v) The trap condition: a lead of ratio at least `ρ` is passed on to contributions. -/
theorem trap_condition {b r ρ : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hρ1 : 1 < ρ) (hamp : ρ ≤ ((lam + ρ) / (1 + lam * ρ)) ^ r) (x0 x1 : ℝ) (h0 : 0 ≤ x0)
    (hs : x0 + x1 = 1) (hrx : ρ * x0 ≤ x1) :
    ρ * (b * kf lam x0) ^ r ≤ (b * kf lam x1) ^ r := by
  have h1 : 0 < 1 + ρ := by linarith
  have hd : 0 < 1 + lam * ρ := by nlinarith
  have hx0 : x0 ≤ 1 / (1 + ρ) := by rw [le_div_iff₀ h1]; nlinarith
  set A0 := (1 + lam * ρ) / (1 + ρ) with hA0
  set A1 := (lam + ρ) / (1 + ρ) with hA1
  have hk0 : kf lam x0 ≤ A0 := by
    have : (1 - lam) * x0 ≤ (1 - lam) * (1 / (1 + ρ)) :=
      mul_le_mul_of_nonneg_left hx0 (by linarith)
    have e : A0 = lam + (1 - lam) * (1 / (1 + ρ)) := by rw [hA0]; field_simp; ring
    unfold kf; linarith
  have hk1 : A1 ≤ kf lam x1 := by
    have : (1 - lam) * (1 - 1 / (1 + ρ)) ≤ (1 - lam) * x1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : A1 = lam + (1 - lam) * (1 - 1 / (1 + ρ)) := by rw [hA1]; field_simp; ring
    unfold kf; linarith
  have hk00 : 0 ≤ b * kf lam x0 :=
    mul_nonneg hb.le (by unfold kf; nlinarith)
  have hA00 : 0 < b * A0 := mul_pos hb (div_pos hd h1)
  have hq0 : 0 ≤ (lam + ρ) / (1 + lam * ρ) := div_nonneg (by linarith) hd.le
  have e : b * A1 = b * A0 * ((lam + ρ) / (1 + lam * ρ)) := by
    rw [hA0, hA1]; field_simp
  have s1 : (b * kf lam x0) ^ r ≤ (b * A0) ^ r :=
    Real.rpow_le_rpow hk00 (mul_le_mul_of_nonneg_left hk0 hb.le) hr
  have s2 : (b * A1) ^ r ≤ (b * kf lam x1) ^ r :=
    Real.rpow_le_rpow (mul_nonneg hb.le (div_nonneg (by linarith) h1.le))
      (mul_le_mul_of_nonneg_left hk1 hb.le) hr
  have s3 : (b * A1) ^ r = (b * A0) ^ r * ((lam + ρ) / (1 + lam * ρ)) ^ r := by
    rw [e, Real.mul_rpow hA00.le hq0]
  have hA0r : 0 ≤ (b * A0) ^ r := Real.rpow_nonneg hA00.le r
  calc ρ * (b * kf lam x0) ^ r ≤ ρ * (b * A0) ^ r :=
        mul_le_mul_of_nonneg_left s1 (by linarith)
    _ ≤ ((lam + ρ) / (1 + lam * ρ)) ^ r * (b * A0) ^ r :=
        mul_le_mul_of_nonneg_right hamp hA0r
    _ = (b * A1) ^ r := by rw [s3, mul_comm]
    _ ≤ (b * kf lam x1) ^ r := s2

/-- (v) The lead ratio `ρ` is kept at every date. -/
theorem trap_invariant {b r ρ : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hρ1 : 1 < ρ) (hamp : ρ ≤ ((lam + ρ) / (1 + lam * ρ)) ^ r) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) (h : ρ * u 0 ≤ u 1) (t : ℕ) :
    (∀ k, 0 < (gstep (fun k => (b * k) ^ r) lam)^[t] u k) ∧
      ρ * (gstep (fun k => (b * k) ^ r) lam)^[t] u 0
        ≤ (gstep (fun k => (b * k) ^ r) lam)^[t] u 1 := by
  induction t with
  | zero => exact ⟨hpos, h⟩
  | succ t ih =>
    obtain ⟨hp, hrr⟩ := ih
    rw [Function.iterate_succ_apply']
    set w := (gstep (fun k => (b * k) ^ r) lam)^[t] u
    have hx0 : 0 ≤ x w 0 := (PowerCostFeedback.x_pos hp 0).le
    have hgk : ∀ k, 0 ≤ (b * kf lam (x w k)) ^ r := fun k =>
      Real.rpow_nonneg (mul_nonneg hb.le
        (by have := kf_ge hl1.le (PowerCostFeedback.x_pos hp k).le; linarith)) r
    refine ⟨fun k => ?_, ?_⟩
    · show 0 < w k + (b * kf lam (x w k)) ^ r
      linarith [hp k, hgk k]
    · have := trap_condition hb hr hl0 hl1 hρ1 hamp _ _ hx0 (PowerTrap.share_sum hp)
        (PowerTrap.share_ratio hp hrr)
      show ρ * (w 0 + (b * kf lam (x w 0)) ^ r) ≤ w 1 + (b * kf lam (x w 1)) ^ r
      nlinarith

/-- (v) Above the boundary there is `ρ > 1` such that a lead of ratio `ρ` keeps the larger
household's share at least `ρ/(1 + ρ) > 1/2` at every date. -/
theorem power_trap_share {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : 1 + lam < r * (1 - lam)) :
    ∃ ρ, 1 < ρ ∧ ∀ u : Fin 2 → ℝ, (∀ k, 0 < u k) → ρ * u 0 ≤ u 1 → ∀ t : ℕ,
      ρ / (1 + ρ) ≤ x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1 := by
  obtain ⟨ρ, hρ1, hamp⟩ := exists_trap_ratio hl0.le hl1 hcond
  refine ⟨ρ, hρ1, fun u hpos h t => ?_⟩
  obtain ⟨hp, hrr⟩ := trap_invariant hb hr hl0 hl1 hρ1 hamp hpos h t
  set w := (gstep (fun k => (b * k) ^ r) lam)^[t] u
  have hN : 0 < w 0 + w 1 := by linarith [hp 0, hp 1]
  unfold x; rw [Fin.sum_univ_two, div_le_div_iff₀ (by linarith) hN]; nlinarith

/-- (v) So shares do not converge to `1/2` from such a start. -/
theorem power_not_equalise {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : 1 + lam < r * (1 - lam)) :
    ∃ ρ, 1 < ρ ∧ ∀ u : Fin 2 → ℝ, (∀ k, 0 < u k) → ρ * u 0 ≤ u 1 →
      ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2)) := by
  obtain ⟨ρ, hρ1, htrap⟩ := power_trap_share hb hr hl0 hl1 hcond
  refine ⟨ρ, hρ1, fun u hpos h hT => ?_⟩
  have := ge_of_tendsto hT (Eventually.of_forall fun t => htrap u hpos h t)
  rw [div_le_iff₀ (by linarith)] at this
  linarith

end PairEqualisation

end

#print axioms PairEqualisation.deriv_formula
#print axioms PairEqualisation.hasDerivAt_F
#print axioms PairEqualisation.mobius_le_rpow
#print axioms PairEqualisation.ratio_bound
#print axioms PairEqualisation.sum_opp
#print axioms PairEqualisation.step_contract
#print axioms PairEqualisation.flip_bound
#print axioms PairEqualisation.pair_step
#print axioms PairEqualisation.ratio_tendsto_one
#print axioms PairEqualisation.share_of_ratio
#print axioms PairEqualisation.share_tendsto
#print axioms PairEqualisation.power_pairBounded
#print axioms PairEqualisation.power_share_tendsto
#print axioms PairEqualisation.exists_trap_ratio
#print axioms PairEqualisation.trap_condition
#print axioms PairEqualisation.trap_invariant
#print axioms PairEqualisation.power_trap_share
#print axioms PairEqualisation.power_not_equalise
