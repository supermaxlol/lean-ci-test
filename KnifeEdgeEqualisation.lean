import PairEqualisation

/-! Stage 588: the knife-edge `r (1 − lam) = 1 + lam` for two households, and the exact
equalisation criterion.

Stage 587 proved equalisation of the two shares when `r (1 − lam) < 1 + lam` and a persistent
lead when `r (1 − lam) > 1 + lam`, and left the knife-edge open. On the knife-edge the Möbius
bound of 587 holds with exponent `r a = 1`, so the contribution ratio is at most the holdings
ratio and there is no uniform contraction. The gap is still strict:

  `((lam + ρ)/(1 + lam ρ))^r = ρ · exp(−r F(ρ))`, with `F` the function of 587,

and `F` is strictly increasing on `[1, ∞)`, so `ρ − ((lam + ρ)/(1 + lam ρ))^r` is nondecreasing
in `ρ` and positive for `ρ > 1`.

(i) `slow_tendsto`: if `a_{t+1} ≤ max (a_t − c φ(a_t)/(t + 1), D_t)` with `D_t → 0`, `c > 0`, and
    `φ` nondecreasing, nonnegative, and positive on `(0, ∞)`, then `a_t → 0`. The step sizes
    `c/(t + 1)` sum to infinity (harmonic series), so the excess cannot stay above any `δ > 0`.
(ii) `PairEdge`, `ratio_tendsto_one`, `share_tendsto`: the two-household argument of 587 with
     the contraction `1 + K (ρ − 1)` replaced by `ρ − φ(ρ − 1)`.
(iii) `power_knife_share_tendsto`: on the knife-edge both shares tend to `1/2`.
(iv) `power_equalise_iff`: for `b > 0`, `r ≥ 0`, `0 < lam < 1`, the larger-indexed share tends
     to `1/2` from every positive start if and only if `r (1 − lam) ≤ 1 + lam`.

Numerically the convergence on the knife-edge is very slow (the excess ratio is still about
`0.28` after `4 · 10^6` steps from a start ratio of 20 at `lam = 0.3`); no rate is claimed. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace KnifeEdgeEqualisation
open HoldingsFeedback MixedGeneralLimit PairEqualisation

/-! ### (i) A slowly contracting sequence tends to zero -/

theorem slow_tendsto (a : ℕ → ℝ) (φ : ℝ → ℝ) (D : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (ha0 : ∀ t, 0 ≤ a t) (hφ0 : ∀ y, 0 ≤ y → 0 ≤ φ y)
    (hφm : ∀ y z, 0 ≤ y → y ≤ z → φ y ≤ φ z) (hφp : ∀ y, 0 < y → 0 < φ y)
    (hD : Tendsto D atTop (𝓝 0))
    (hstep : ∀ t : ℕ, a (t + 1) ≤ max (a t - c / ((t : ℝ) + 1) * φ (a t)) (D t)) :
    Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun t => lt_of_lt_of_le hl (ha0 t),
    fun δ hδ => ?_⟩
  set e := δ / 2 with he_def
  have he : 0 < e := by positivity
  set m := φ e with hm_def
  have hm : 0 < m := hφp e he
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds he))
  have hex : ∃ T1, T0 ≤ T1 ∧ a T1 < e := by
    by_contra hne
    push Not at hne
    have key : ∀ n : ℕ, a (T0 + n)
        ≤ a T0 - c * m * ∑ k ∈ Finset.range n, 1 / ((T0 : ℝ) + k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hstep (T0 + n)
        have hge : e ≤ a (T0 + n + 1) := hne _ (by omega)
        have hDl : D (T0 + n) < e := hT0 _ (by omega)
        have hφ : m ≤ φ (a (T0 + n)) := hφm _ _ he.le (hne _ (by omega))
        have hle : a (T0 + n + 1)
            ≤ a (T0 + n) - c / (((T0 + n : ℕ) : ℝ) + 1) * φ (a (T0 + n)) := by
          rcases le_max_iff.1 h1 with h | h
          · exact h
          · exact absurd (lt_of_le_of_lt h hDl) (not_lt.2 hge)
        have hpos : (0 : ℝ) < ((T0 + n : ℕ) : ℝ) + 1 := by positivity
        have hmul : c / (((T0 + n : ℕ) : ℝ) + 1) * m
            ≤ c / (((T0 + n : ℕ) : ℝ) + 1) * φ (a (T0 + n)) :=
          mul_le_mul_of_nonneg_left hφ (div_nonneg hc.le hpos.le)
        rw [show T0 + (n + 1) = T0 + n + 1 by omega, Finset.sum_range_succ, mul_add]
        push_cast at hle hmul
        have e2 : c * m * (1 / ((T0 : ℝ) + n + 1)) = c / ((T0 : ℝ) + n + 1) * m := by ring
        rw [e2]
        linarith
    have hlow : ∀ n : ℕ, 1 / ((T0 : ℝ) + 1) * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.range n, 1 / ((T0 : ℝ) + k + 1) := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_mul_div_comm, one_mul]
      have h0 : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hcm : 0 < c * m := mul_pos hc hm
    have hT1 : (0 : ℝ) < (T0 : ℝ) + 1 := by positivity
    obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      ((a T0 + 1) * ((T0 : ℝ) + 1) / (c * m))).exists
    have k1 := key n
    have k2 := hlow n
    have k3 := ha0 (T0 + n)
    set H := ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) with hH
    set S := ∑ k ∈ Finset.range n, 1 / ((T0 : ℝ) + k + 1) with hS
    rw [div_lt_iff₀ hcm] at hn
    rw [one_div, inv_mul_le_iff₀ hT1] at k2
    have p1 : H * (c * m) ≤ ((T0 : ℝ) + 1) * S * (c * m) :=
      mul_le_mul_of_nonneg_right k2 hcm.le
    have p2 : c * m * S ≤ a T0 := by linarith
    have p3 : ((T0 : ℝ) + 1) * (c * m * S) ≤ ((T0 : ℝ) + 1) * a T0 :=
      mul_le_mul_of_nonneg_left p2 hT1.le
    nlinarith
  obtain ⟨T1, hT1a, hT1b⟩ := hex
  have inv : ∀ n : ℕ, a (T1 + n) < δ := by
    intro n
    induction n with
    | zero => simpa using lt_trans hT1b (by linarith : e < δ)
    | succ n ih =>
      have h1 := hstep (T1 + n)
      have hDl : D (T1 + n) < e := hT0 _ (by omega)
      have hnn : 0 ≤ c / (((T1 + n : ℕ) : ℝ) + 1) * φ (a (T1 + n)) :=
        mul_nonneg (div_nonneg hc.le (by positivity)) (hφ0 _ (ha0 _))
      rw [show T1 + (n + 1) = T1 + n + 1 by omega]
      exact lt_of_le_of_lt h1 (max_lt (by linarith) (by linarith))
  exact eventually_atTop.2 ⟨T1, fun t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact inv n⟩

/-! ### (ii) The two-household argument with a slow contraction -/

structure PairEdge (g : ℝ → ℝ) (lam gmin gmax : ℝ) (φ : ℝ → ℝ) : Prop
    extends PairBase g lam gmin gmax where
  phi_nonneg : ∀ y, 0 ≤ y → 0 ≤ φ y
  phi_mono : ∀ y z, 0 ≤ y → y ≤ z → φ y ≤ φ z
  phi_pos : ∀ y, 0 < y → 0 < φ y
  pair : ∀ ρ, 1 ≤ ρ →
    g ((lam + ρ) / (1 + ρ)) ≤ g ((1 + lam * ρ) / (1 + ρ)) * (ρ - φ (ρ - 1))

variable {g : ℝ → ℝ} {lam gmin gmax : ℝ} {φ : ℝ → ℝ}

theorem edge_contract (hg : PairEdge g lam gmin gmax φ) {w : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < w k) {i j : Fin 2} (hop : Opp i j) (hij : w i ≤ w j) :
    gstep g lam w j / gstep g lam w i - 1
      ≤ (w j / w i - 1) - φ (w j / w i - 1)
        * (g (kf lam (x w i)) / (w i + g (kf lam (x w i)))) := by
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
  set P := φ (ρ - 1) with hP
  have hBi0 : 0 < Bi := lt_of_lt_of_le hg.gmin_pos (g_lower hg.toPairBase hpos i)
  have hden : 0 < w i + Bi := by linarith
  have hgi : gstep g lam w i = w i + Bi := rfl
  have hgj : gstep g lam w j = ρ * w i + Bj := by
    show w j + g (kf lam (x w j)) = _; rw [← hwj]
  rw [hgi, hgj]
  have key : (w i + Bi) * (ρ - P * (Bi / (w i + Bi))) = ρ * w i + Bi * (ρ - P) := by
    field_simp; ring
  have : (ρ * w i + Bj) / (w i + Bi) ≤ ρ - P * (Bi / (w i + Bi)) := by
    rw [div_le_iff₀ hden, mul_comm _ (w i + Bi), key]; linarith
  linarith

theorem edge_step (hg : PairEdge g lam gmin gmax φ) {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : Fin 2} (hop : Opp i j) (hij : w i ≤ w j) {c M τ : ℝ} (hτ : 0 < τ)
    (hc : c ≤ gmin / M) (hM : 0 < M) (hwM : w i + gmax ≤ M * τ)
    (hwt : τ * gmin ≤ w i + gmin) :
    max (gstep g lam w j / gstep g lam w i) (gstep g lam w i / gstep g lam w j) - 1
      ≤ max ((max (w j / w i) (w i / w j) - 1)
              - c / τ * φ (max (w j / w i) (w i / w j) - 1))
          ((gmax - gmin) / (gmin * τ)) := by
  have hb := hg.toPairBase
  have hwi := hpos i
  have hwj := hpos j
  have hr1 : 1 ≤ w j / w i := (one_le_div hwi).2 hij
  have hr2 : w i / w j ≤ 1 := (div_le_one hwj).2 hij
  rw [max_eq_left (hr2.trans hr1)]
  have hgi := gstep_pos hb hpos i
  have hgj := gstep_pos hb hpos j
  have hmm := gmin_le_gmax hb
  have hg0 := hg.gmin_pos
  rcases le_total (gstep g lam w i) (gstep g lam w j) with h | h
  · have h1 : gstep g lam w i / gstep g lam w j ≤ 1 := (div_le_one hgj).2 h
    have h2 : 1 ≤ gstep g lam w j / gstep g lam w i := (one_le_div hgi).2 h
    rw [max_eq_left (h1.trans h2)]
    refine le_max_of_le_left ((edge_contract hg hpos hop hij).trans ?_)
    set B := g (kf lam (x w i)) with hB
    have hBl : gmin ≤ B := g_lower hb hpos i
    have hD0 : 0 < w i + B := by linarith
    have hcd : c / τ ≤ gmin / (M * τ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hc hτ.le
    have hfin : gmin / (M * τ) ≤ B / (w i + B) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have h1 : gmin * (w i + B) ≤ gmin * (M * τ) :=
        mul_le_mul_of_nonneg_left (by linarith [g_upper hb hpos i]) hg0.le
      have h2 : gmin * (M * τ) ≤ B * (M * τ) :=
        mul_le_mul_of_nonneg_right hBl (by positivity)
      linarith
    have hP := hg.phi_nonneg (w j / w i - 1) (by linarith)
    have := mul_le_mul_of_nonneg_left (hcd.trans hfin) hP
    nlinarith
  · have h1 : gstep g lam w j / gstep g lam w i ≤ 1 := (div_le_one hgi).2 h
    have h2 : 1 ≤ gstep g lam w i / gstep g lam w j := (one_le_div hgj).2 h
    rw [max_eq_right (h1.trans h2)]
    refine le_max_of_le_right ((flip_bound hb hpos hij).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [hwt])

/-- (ii) The holdings ratio tends to 1. -/
theorem ratio_tendsto_one (hg : PairEdge g lam gmin gmax φ) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0) atTop (𝓝 1) := by
  have hb := hg.toPairBase
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨0, Finset.mem_univ 0⟩
  have hg0 := hg.gmin_pos
  have hmm := gmin_le_gmax hb
  have hgmax : 0 < gmax := lt_of_lt_of_le hg0 hmm
  have hcard : (0 : ℝ) < Fintype.card (Fin 2) := Nat.cast_pos.2 Fintype.card_pos
  set M := N0 + Fintype.card (Fin 2) * gmax + gmax with hM
  have hM0 : 0 < M := by positivity
  set c := gmin / M with hc
  have hc0 : 0 < c := by positivity
  set a : ℕ → ℝ := fun t => max ((gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0)
    ((gstep g lam)^[t] u 0 / (gstep g lam)^[t] u 1) - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter hb hpos t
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
  have hstep : ∀ t : ℕ, a (t + 1) ≤ max (a t - c / ((t : ℝ) + 1) * φ (a t))
      ((gmax - gmin) / (gmin * ((t : ℝ) + 1))) := by
    intro t
    have hp := pos_iter hb hpos t
    have hNt := sum_iter_le hb hpos t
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
      have := iter_ge hb hpos t k
      linarith
    have hat : a (t + 1) = max (gstep g lam w 1 / gstep g lam w 0)
        (gstep g lam w 0 / gstep g lam w 1) - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    have hat0 : a t = max (w 1 / w 0) (w 0 / w 1) - 1 := by simp only [ha, hw]
    rw [hat, hat0]
    rcases le_total (w 0) (w 1) with h | h
    · exact edge_step hg hp (Or.inl ⟨rfl, rfl⟩) h hτ le_rfl hM0 (hwM 0) (hwt 0)
    · have := edge_step hg hp (Or.inr ⟨rfl, rfl⟩) h hτ le_rfl hM0 (hwM 1) (hwt 1)
      rwa [max_comm (gstep g lam w 0 / gstep g lam w 1), max_comm (w 0 / w 1)] at this
  have hlim := slow_tendsto a φ _ hc0 ha0 hg.phi_nonneg hg.phi_mono hg.phi_pos hD hstep
  have hlo : ∀ t, -a t ≤ (gstep g lam)^[t] u 1 / (gstep g lam)^[t] u 0 - 1 := fun t => by
    have hp := pos_iter hb hpos t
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

/-- (ii) Both shares tend to `1/2`. -/
theorem share_tendsto (hg : PairEdge g lam gmin gmax φ) {u : Fin 2 → ℝ}
    (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep g lam)^[t] u) 1) atTop (𝓝 (1 / 2)) :=
  share_of_ratio hg.toPairBase hpos (ratio_tendsto_one hg hpos)

/-! ### (iii) Power costs on the knife-edge -/

/-- The function of stage 587's Möbius bound. -/
def F (lam z : ℝ) : ℝ :=
  (1 - lam) / (1 + lam) * Real.log z - Real.log (lam + z) + Real.log (1 + lam * z)

theorem F_one (lam : ℝ) : F lam 1 = 0 := by
  simp only [F, Real.log_one, mul_zero, mul_one, add_comm lam 1]; ring

theorem F_strict {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) : StrictMonoOn (F lam) (Set.Ici 1) := by
  have hFd : ∀ y, 0 < y → HasDerivAt (F lam)
      ((1 - lam) / (1 + lam) * y⁻¹ - 1 / (lam + y) + lam * 1 / (1 + lam * y)) y :=
    fun y hy => hasDerivAt_F hl0.le hy
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro y hy
    exact (hFd y (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := lt_trans one_pos hy1
    rw [(hFd y hy0).deriv, deriv_formula hl0.le hl1.le hy0]
    have h2 : 0 < lam + y := by linarith
    have h3 : 0 < 1 + lam * y := by nlinarith
    have hy1' : 0 < y - 1 := by linarith
    have h4 : 0 < (y - 1) ^ 2 := by positivity
    exact div_pos (mul_pos (mul_pos (by linarith) hl0) h4) (by positivity)

theorem F_nonneg {lam y : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hy : 0 ≤ y) : 0 ≤ F lam (1 + y) := by
  rw [← F_one lam]
  exact (F_strict hl0 hl1).monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith))
    (by linarith)

theorem F_pos {lam y : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hy : 0 < y) : 0 < F lam (1 + y) := by
  rw [← F_one lam]
  exact F_strict hl0 hl1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith)) (by linarith)

/-- The gap between the holdings ratio `1 + y` and the contribution ratio on the knife-edge. -/
def phiK (lam r y : ℝ) : ℝ := (1 + y) * (1 - Real.exp (-(r * F lam (1 + y))))

theorem knife_identity {lam r ρ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) = 1 + lam) (hρ : 1 ≤ ρ) :
    ((lam + ρ) / (1 + lam * ρ)) ^ r = ρ - phiK lam r (ρ - 1) := by
  have hρ0 : 0 < ρ := by linarith
  have hn : 0 < lam + ρ := by linarith
  have hd : 0 < 1 + lam * ρ := by nlinarith
  have hq : 0 < (lam + ρ) / (1 + lam * ρ) := div_pos hn hd
  have hra : r * ((1 - lam) / (1 + lam)) = 1 := by
    rw [mul_div_assoc', div_eq_one_iff_eq (by linarith)]; exact hcond
  have e1 : 1 + (ρ - 1) = ρ := by ring
  have e2 : ρ - phiK lam r (ρ - 1) = ρ * Real.exp (-(r * F lam ρ)) := by
    simp only [phiK, e1]; ring
  rw [e2, Real.rpow_def_of_pos hq, Real.log_div hn.ne' hd.ne']
  rw [show ρ * Real.exp (-(r * F lam ρ)) = Real.exp (Real.log ρ + -(r * F lam ρ)) by
    rw [Real.exp_add, Real.exp_log hρ0]]
  congr 1
  simp only [F]
  linear_combination (Real.log ρ) * hra

theorem power_base {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    PairBase (fun k => (b * k) ^ r) lam ((b * lam) ^ r) (b ^ r) := by
  refine ⟨hl0, hl1, Real.rpow_pos_of_pos (mul_pos hb hl0) r, ?_, ?_⟩
  · intro a ha _
    exact Real.rpow_le_rpow (mul_nonneg hb.le hl0.le) (mul_le_mul_of_nonneg_left ha hb.le) hr
  · intro a ha ha1
    have : b * a ≤ b := by nlinarith
    exact Real.rpow_le_rpow (mul_nonneg hb.le (by linarith)) this hr

theorem power_pairEdge {b r : ℝ} (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) = 1 + lam) :
    PairEdge (fun k => (b * k) ^ r) lam ((b * lam) ^ r) (b ^ r) (phiK lam r) := by
  have hr : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have hexp1 : ∀ y, 0 ≤ y → Real.exp (-(r * F lam (1 + y))) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le (F_nonneg hl0 hl1 hy)))
  refine ⟨power_base hb hr.le hl0 hl1.le, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact mul_nonneg (by linarith) (by linarith [hexp1 y hy])
  · intro y z hy hyz
    have hF : F lam (1 + y) ≤ F lam (1 + z) :=
      (F_strict hl0 hl1).monotoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
        (by linarith)
    have hE : Real.exp (-(r * F lam (1 + z))) ≤ Real.exp (-(r * F lam (1 + y))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hF hr.le))
    exact mul_le_mul (by linarith) (by linarith) (by linarith [hexp1 y hy]) (by linarith)
  · intro y hy
    have hE : Real.exp (-(r * F lam (1 + y))) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hr (F_pos hl0 hl1 hy)))
    exact mul_pos (by linarith) (by linarith)
  · intro ρ hρ
    have h1 : 0 < 1 + ρ := by linarith
    have hd : 0 < 1 + lam * ρ := by nlinarith
    set A := b * ((1 + lam * ρ) / (1 + ρ)) with hA
    have hA0 : 0 < A := mul_pos hb (div_pos hd h1)
    have hq0 : 0 ≤ (lam + ρ) / (1 + lam * ρ) := div_nonneg (by linarith) hd.le
    have e : b * ((lam + ρ) / (1 + ρ)) = A * ((lam + ρ) / (1 + lam * ρ)) := by
      rw [hA]; field_simp
    show (b * ((lam + ρ) / (1 + ρ))) ^ r ≤ A ^ r * (ρ - phiK lam r (ρ - 1))
    rw [e, Real.mul_rpow hA0.le hq0, knife_identity hl0 hl1 hcond hρ]

/-- (iii) On the knife-edge `r (1 − lam) = 1 + lam` both shares tend to `1/2`. -/
theorem power_knife_share_tendsto {b r : ℝ} (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) = 1 + lam) {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2)) :=
  share_tendsto (power_pairEdge hb hl0 hl1 hcond) hpos

/-! ### (iv) The exact criterion -/

/-- (iv) For two households with power costs, shares equalise from every positive start if and
only if `r (1 − lam) ≤ 1 + lam`. -/
theorem power_equalise_iff {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1) :
    (∀ u : Fin 2 → ℝ, (∀ k, 0 < u k) →
      Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) 1) atTop (𝓝 (1 / 2)))
      ↔ r * (1 - lam) ≤ 1 + lam := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨ρ, hρ1, hne⟩ := power_not_equalise hb hr hl0 hl1 hc
    have hu : ∀ k, 0 < (![1, ρ] : Fin 2 → ℝ) k := by
      intro k; fin_cases k
      · simp
      · simp; linarith
    exact hne ![1, ρ] hu (by simp) (h _ hu)
  · intro hc u hpos
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact (power_share_tendsto hb hr hl0 hl1 hlt hpos).2
    · exact (power_knife_share_tendsto hb hl0 hl1 heq hpos).2

end KnifeEdgeEqualisation

end

#print axioms KnifeEdgeEqualisation.slow_tendsto
#print axioms KnifeEdgeEqualisation.edge_contract
#print axioms KnifeEdgeEqualisation.edge_step
#print axioms KnifeEdgeEqualisation.ratio_tendsto_one
#print axioms KnifeEdgeEqualisation.share_tendsto
#print axioms KnifeEdgeEqualisation.F_one
#print axioms KnifeEdgeEqualisation.F_strict
#print axioms KnifeEdgeEqualisation.F_nonneg
#print axioms KnifeEdgeEqualisation.F_pos
#print axioms KnifeEdgeEqualisation.knife_identity
#print axioms KnifeEdgeEqualisation.power_base
#print axioms KnifeEdgeEqualisation.power_pairEdge
#print axioms KnifeEdgeEqualisation.power_knife_share_tendsto
#print axioms KnifeEdgeEqualisation.power_equalise_iff
