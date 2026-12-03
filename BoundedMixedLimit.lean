import MixedGeneralLimit

/-! Stage 479 (draft): equalisation under mixed payout rules without monotone contributions.

Stage 476 assumed the contribution response `g` is nondecreasing on `[lam, 1]` and that
`g(k)/k` is nonincreasing. That left two cases open when `lam > 0`: risk aversion with
`v > κ` (then `g(k) = θk/(κ + vk²)` falls on part of `[lam, 1]`) and power costs with
`1 < p < 2` (then `g(k) = (bk)^r` with `r > 1`, so `g(k)/k` rises).

`Bounded g lam L gmin gmax`: `0 < lam ≤ 1`; `0 < gmin ≤ g ≤ gmax` on `[lam, 1]`; and the chord
condition `g(b)·a ≤ g(a)·(a + L(b − a))` for `lam ≤ a ≤ b ≤ 1`, with `0 ≤ L` and
`L(1 − lam) < 1`. Monotonicity is not assumed, so the order of holdings can flip.

(i) `step_contract`: if `w_i ≤ w_j` then
    `w'_j/w'_i − 1 ≤ (w_j/w_i − 1)(1 − (1 − L(1−lam))·g(k_i)/(w_i + g(k_i)))`.
(ii) `flip_bound`: if `w_i ≤ w_j` then `w'_i/w'_j − 1 ≤ (gmax − gmin)/(w_i + gmin)`, so a flip
     can only leave the pair close to equal.
(iii) `max_contract_tendsto`: if `a_{t+1} ≤ max(a_t(1 − c/(t+1)), D_t)` with `0 < c < 1`,
      `a ≥ 0` and `D_t → 0`, then `a_t → 0`.
(iv) `ratio_tendsto_one`, `share_tendsto`: under `Bounded`, every holdings ratio tends to 1
     and every share to `1/n`.
(v) `risk_bounded`, `risk_share_tendsto`: mean-variance contributors with any `v ≥ 0`
    (including `v > κ`) and any `lam > 0`.
(vi) `power_bounded`, `power_share_tendsto`: power costs with `r ≥ 1` (`1 < p ≤ 2`) when
     `lam (lam^{−r} − 1) < 1`, which holds for `r` close enough to 1 given `lam`.

Not proved: power costs with `r > 1` when `lam (lam^{−r} − 1) ≥ 1`; rates. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace BoundedMixedLimit
open HoldingsFeedback MixedGeneralLimit

structure Bounded (g : ℝ → ℝ) (lam L gmin gmax : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  gmin_pos : 0 < gmin
  lower : ∀ a, lam ≤ a → a ≤ 1 → gmin ≤ g a
  upper : ∀ a, lam ≤ a → a ≤ 1 → g a ≤ gmax
  L_nonneg : 0 ≤ L
  L_lt : L * (1 - lam) < 1
  chord : ∀ a b, lam ≤ a → a ≤ b → b ≤ 1 → g b * a ≤ g a * (a + L * (b - a))

/-- If `a_{t+1} ≤ max(a_t(1 − c/(t+1)), D_t)` and `D_t → 0` then `a_t → 0`. -/
theorem max_contract_tendsto (a D : ℕ → ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ha : ∀ t, 0 ≤ a t) (hD : Tendsto D atTop (𝓝 0))
    (hstep : ∀ t, a (t + 1) ≤ max (a t * (1 - c / ((t : ℝ) + 1))) (D t)) :
    Tendsto a atTop (𝓝 0) := by
  set Q : ℕ → ℝ := fun t => ∏ s ∈ Finset.range t, (1 - c / ((s : ℝ) + 1)) with hQ
  have hfac : ∀ s : ℕ, 0 < 1 - c / ((s : ℝ) + 1) := fun s => by
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have : c / ((s : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hfac1 : ∀ s : ℕ, 1 - c / ((s : ℝ) + 1) ≤ 1 := fun s => by
    have : 0 ≤ c / ((s : ℝ) + 1) := by positivity
    linarith
  have hQpos : ∀ t, 0 < Q t := fun t => Finset.prod_pos fun s _ => hfac s
  have hQsucc : ∀ t, Q (t + 1) = Q t * (1 - c / ((t : ℝ) + 1)) := fun t => by
    simp only [hQ, Finset.prod_range_succ]
  have hQlim : Tendsto Q atTop (𝓝 0) :=
    RiskAverseLimit.contract_tendsto Q (fun t => c / ((t : ℝ) + 1)) hc0 (fun t => (hQpos t).le)
      (fun t => (hQsucc t).le) (fun t => le_rfl)
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun t => lt_of_lt_of_le hb (ha t), fun b hb => ?_⟩
  have hb2 : 0 < b / 2 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.1 hD).2 (b / 2) hb2)
  have hclaim : ∀ k, a (T + k) ≤ max (b / 2) (a T * (Q (T + k) / Q T)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, div_self (hQpos T).ne', mul_one]
      exact le_max_right _ _
    | succ k ih =>
      have hs := hstep (T + k)
      have hf := hfac (T + k)
      have hf1 := hfac1 (T + k)
      have hDT := hT (T + k) (Nat.le_add_right T k)
      have e : a T * (Q (T + k + 1) / Q T)
          = a T * (Q (T + k) / Q T) * (1 - c / (((T + k : ℕ) : ℝ) + 1)) := by
        rw [hQsucc]; ring
      rw [← Nat.add_assoc, e]
      refine hs.trans (max_le ?_ (le_max_of_le_left hDT.le))
      rcases le_total (b / 2) (a T * (Q (T + k) / Q T)) with h | h
      · rw [max_eq_right h] at ih
        exact le_max_of_le_right (mul_le_mul_of_nonneg_right ih hf.le)
      · rw [max_eq_left h] at ih
        refine le_max_of_le_left ?_
        have := mul_le_mul_of_nonneg_left hf1 (ha (T + k))
        linarith
  have hlim2 : Tendsto (fun t => a T * (Q t / Q T)) atTop (𝓝 0) := by
    have := (hQlim.div_const (Q T)).const_mul (a T)
    simpa using this
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 ((tendsto_order.1 hlim2).2 (b / 2) hb2)
  refine eventually_atTop.2 ⟨T + T2, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right T T2) ht)
  have h1 := hclaim k
  have h2 := hT2 (T + k) (by omega)
  exact lt_of_le_of_lt h1 (max_lt (by linarith) (by linarith))

variable {H : Type*} [Fintype H] {g : ℝ → ℝ} {lam L gmin gmax : ℝ}

theorem g_lower (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (k : H) :
    gmin ≤ g (kf lam (x w k)) :=
  hg.lower _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k))

theorem g_upper (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (k : H) :
    g (kf lam (x w k)) ≤ gmax :=
  hg.upper _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k))

theorem gmin_le_gmax (hg : Bounded g lam L gmin gmax) : gmin ≤ gmax :=
  (hg.lower lam le_rfl hg.lam_le).trans (hg.upper lam le_rfl hg.lam_le)

theorem gstep_pos (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (k : H) :
    0 < gstep g lam w k := by
  have := g_lower hg hpos k
  unfold gstep; linarith [hpos k, hg.gmin_pos]

theorem step_contract (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : H} (hij : w i ≤ w j) :
    gstep g lam w j / gstep g lam w i - 1
      ≤ (w j / w i - 1)
        * (1 - (1 - L * (1 - lam)) * g (kf lam (x w i)) / (w i + g (kf lam (x w i)))) := by
  have hxi : 0 < x w i := PowerCostFeedback.x_pos hpos i
  have hxi1 : x w i ≤ 1 := RiskAverseFeedback.x_le_one hpos i
  have hxj1 : x w j ≤ 1 := RiskAverseFeedback.x_le_one hpos j
  have hwi := hpos i
  have hxj : x w j = (w j / w i) * x w i := by
    unfold x; rw [div_mul_div_comm, mul_comm (w j) (w i), mul_div_mul_left _ _ (hpos i).ne']
  have hwj : w j = (w j / w i) * w i := by field_simp
  set ρ := w j / w i with hρdef
  have hρ : 1 ≤ ρ := (one_le_div (hpos i)).2 hij
  set ki := kf lam (x w i) with hki
  set kj := kf lam (x w j) with hkj
  have hki0 : lam ≤ ki := kf_ge hg.lam_le hxi.le
  have hkj1 : kj ≤ 1 := kf_le hg.lam_le hxj1
  have hkij : ki ≤ kj := kf_mono hg.lam_le (PowerCostFeedback.x_mono hpos hij)
  have hkr : kj ≤ ki * (1 + (1 - lam) * (ρ - 1)) := by
    rw [hkj, hxj]; exact k_ratio hg.lam_pos.le hg.lam_le hxi.le hxi1 hρ
  have hki_pos : 0 < ki := lt_of_lt_of_le hg.lam_pos hki0
  set Bi := g ki with hBi
  set Bj := g kj with hBj
  have hBi0 : 0 < Bi := lt_of_lt_of_le hg.gmin_pos (hg.lower _ hki0 (hkij.trans hkj1))
  have hch : Bj * ki ≤ Bi * (ki + L * (kj - ki)) := hg.chord _ _ hki0 hkij hkj1
  have hL := hg.L_nonneg
  have hBj : Bj ≤ Bi * (1 + L * ((1 - lam) * (ρ - 1))) := by
    have h2 : L * (kj - ki) ≤ L * (ki * ((1 - lam) * (ρ - 1))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hL
    have h3 : Bj * ki ≤ Bi * (1 + L * ((1 - lam) * (ρ - 1))) * ki := by
      have := mul_le_mul_of_nonneg_left h2 hBi0.le
      nlinarith
    exact le_of_mul_le_mul_right h3 hki_pos
  have hden : 0 < w i + Bi := by linarith
  have hgi : gstep g lam w i = w i + Bi := rfl
  have hgj : gstep g lam w j = ρ * w i + Bj := by
    show w j + g (kf lam (x w j)) = _; rw [← hwj]
  rw [hgi, hgj]
  have key : (w i + Bi) * (1 + (ρ - 1) * (1 - (1 - L * (1 - lam)) * Bi / (w i + Bi)))
      = ρ * w i + Bi * (1 + L * ((1 - lam) * (ρ - 1))) := by
    field_simp; ring
  have : (ρ * w i + Bj) / (w i + Bi)
      ≤ 1 + (ρ - 1) * (1 - (1 - L * (1 - lam)) * Bi / (w i + Bi)) := by
    rw [div_le_iff₀ hden, mul_comm _ (w i + Bi), key]; linarith
  linarith

theorem flip_bound (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : H} (hij : w i ≤ w j) :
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

/-- One date, for the pair `(i, j)` with `w_i ≤ w_j`, in terms of the symmetric gap
`max(w_j/w_i, w_i/w_j) − 1`. -/
theorem pair_step (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k)
    {i j : H} (hij : w i ≤ w j) {c M τ : ℝ} (hτ : 0 < τ)
    (hc : c ≤ (1 - L * (1 - lam)) * gmin / M) (hM : 0 < M) (hwM : w i + gmax ≤ M * τ)
    (hwt : τ * gmin ≤ w i + gmin) :
    max (gstep g lam w j / gstep g lam w i) (gstep g lam w i / gstep g lam w j) - 1
      ≤ max ((max (w j / w i) (w i / w j) - 1) * (1 - c / τ))
          ((gmax - gmin) / (gmin * τ)) := by
  have hwi := hpos i
  have hwj := hpos j
  have hr1 : 1 ≤ w j / w i := (one_le_div hwi).2 hij
  have hr2 : w i / w j ≤ 1 := (div_le_one hwj).2 hij
  rw [max_eq_left (hr2.trans hr1)]
  have hgi := gstep_pos hg hpos i
  have hgj := gstep_pos hg hpos j
  have hK : 0 < 1 - L * (1 - lam) := by linarith [hg.L_lt]
  have hmm := gmin_le_gmax hg
  have hg0 := hg.gmin_pos
  rcases le_total (gstep g lam w i) (gstep g lam w j) with h | h
  · have h1 : gstep g lam w i / gstep g lam w j ≤ 1 := (div_le_one hgj).2 h
    have h2 : 1 ≤ gstep g lam w j / gstep g lam w i := (one_le_div hgi).2 h
    rw [max_eq_left (h1.trans h2)]
    refine le_max_of_le_left ((step_contract hg hpos hij).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    set B := g (kf lam (x w i)) with hB
    have hBl : gmin ≤ B := g_lower hg hpos i
    have hBu : B ≤ gmax := g_upper hg hpos i
    have hD0 : 0 < w i + B := by linarith
    have hcd : c / τ ≤ (1 - L * (1 - lam)) * gmin / (M * τ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hc hτ.le
    have hfin : (1 - L * (1 - lam)) * gmin / (M * τ)
        ≤ (1 - L * (1 - lam)) * B / (w i + B) := by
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
    refine le_max_of_le_right ((flip_bound hg hpos hij).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [hwt])

theorem pos_iter (hg : Bounded g lam L gmin gmax) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ) :
    ∀ k, 0 < (gstep g lam)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact gstep_pos hg ih

theorem iter_ge (hg : Bounded g lam L gmin gmax) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ)
    (k : H) : (t : ℝ) * gmin ≤ (gstep g lam)^[t] u k := by
  induction t with
  | zero => simp only [Nat.cast_zero, zero_mul, Function.iterate_zero, id]; exact (hpos k).le
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := g_lower hg (pos_iter hg hpos t) k
    show _ ≤ (gstep g lam)^[t] u k + g (kf lam (x ((gstep g lam)^[t] u) k))
    push_cast
    linarith

theorem sum_step_le (hg : Bounded g lam L gmin gmax) {w : H → ℝ} (hpos : ∀ k, 0 < w k) :
    ∑ k, gstep g lam w k ≤ ∑ k, w k + Fintype.card H * gmax := by
  simp only [gstep]
  rw [Finset.sum_add_distrib]
  have : ∑ k, g (kf lam (x w k)) ≤ ∑ _k : H, gmax :=
    Finset.sum_le_sum fun k _ => g_upper hg hpos k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_iter_le (hg : Bounded g lam L gmin gmax) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (t : ℕ) : ∑ k, (gstep g lam)^[t] u k ≤ ∑ k, u k + t * (Fintype.card H * gmax) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le hg (pos_iter hg hpos t)
    push_cast
    linarith

theorem ratio_tendsto_one [Nonempty H] (hg : Bounded g lam L gmin gmax) {u : H → ℝ}
    (hpos : ∀ k, 0 < u k) (i j : H) :
    Tendsto (fun t => (gstep g lam)^[t] u j / (gstep g lam)^[t] u i) atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hg0 := hg.gmin_pos
  have hmm := gmin_le_gmax hg
  have hgmax : 0 < gmax := lt_of_lt_of_le hg0 hmm
  have hK : 0 < 1 - L * (1 - lam) := by linarith [hg.L_lt]
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  set M := N0 + Fintype.card H * gmax + gmax with hM
  have hM0 : 0 < M := by positivity
  set C0 := (1 - L * (1 - lam)) * gmin / M with hC0
  have hC00 : 0 < C0 := by positivity
  set c := min C0 (1 / 2) with hc
  have hc0 : 0 < c := lt_min hC00 (by norm_num)
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcC : c ≤ C0 := min_le_left _ _
  set a : ℕ → ℝ := fun t => max ((gstep g lam)^[t] u j / (gstep g lam)^[t] u i)
    ((gstep g lam)^[t] u i / (gstep g lam)^[t] u j) - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter hg hpos t
    simp only [ha]
    rcases le_total ((gstep g lam)^[t] u i) ((gstep g lam)^[t] u j) with h | h
    · have := (one_le_div (hp i)).2 h
      have := le_max_left ((gstep g lam)^[t] u j / (gstep g lam)^[t] u i)
        ((gstep g lam)^[t] u i / (gstep g lam)^[t] u j)
      linarith
    · have := (one_le_div (hp j)).2 h
      have := le_max_right ((gstep g lam)^[t] u j / (gstep g lam)^[t] u i)
        ((gstep g lam)^[t] u i / (gstep g lam)^[t] u j)
      linarith
  have hD : Tendsto (fun t : ℕ => (gmax - gmin) / (gmin * ((t : ℝ) + 1))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((gmax - gmin) / gmin)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    rw [div_mul_div_comm, mul_one]
  have hstep : ∀ t, a (t + 1) ≤ max (a t * (1 - c / ((t : ℝ) + 1)))
      ((gmax - gmin) / (gmin * ((t : ℝ) + 1))) := by
    intro t
    have hp := pos_iter hg hpos t
    have hNt := sum_iter_le hg hpos t
    set w := (gstep g lam)^[t] u with hw
    have hτ : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hwM : ∀ k, w k + gmax ≤ M * ((t : ℝ) + 1) := fun k => by
      have hwk : w k ≤ ∑ l, w l :=
        Finset.single_le_sum (fun l _ => (hp l).le) (Finset.mem_univ k)
      have hc' : 0 ≤ (Fintype.card H : ℝ) * gmax := by positivity
      simp only [hM]
      nlinarith
    have hwt : ∀ k, ((t : ℝ) + 1) * gmin ≤ w k + gmin := fun k => by
      have := iter_ge hg hpos t k
      linarith
    have hat : a (t + 1) = max (gstep g lam w j / gstep g lam w i)
        (gstep g lam w i / gstep g lam w j) - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    have hat0 : a t = max (w j / w i) (w i / w j) - 1 := by simp only [ha, hw]
    rw [hat, hat0]
    rcases le_total (w i) (w j) with h | h
    · exact pair_step hg hp h hτ hcC hM0 (hwM i) (hwt i)
    · have := pair_step hg hp h hτ hcC hM0 (hwM j) (hwt j)
      rwa [max_comm (gstep g lam w i / gstep g lam w j), max_comm (w i / w j)] at this
  have hlim := max_contract_tendsto a _ hc0 hc1 ha0 hD hstep
  have hlo : ∀ t, -a t ≤ (gstep g lam)^[t] u j / (gstep g lam)^[t] u i - 1 := fun t => by
    have hp := pos_iter hg hpos t
    set p := (gstep g lam)^[t] u i
    set q := (gstep g lam)^[t] u j
    have hp0 : 0 < p := hp i
    have hq0 : 0 < q := hp j
    have h2 : 2 - q / p ≤ p / q := by
      rw [sub_le_iff_le_add, div_add_div _ _ hq0.ne' hp0.ne', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (p - q)]
    have := le_max_right (q / p) (p / q)
    simp only [ha]
    linarith
  have hhi : ∀ t, (gstep g lam)^[t] u j / (gstep g lam)^[t] u i - 1 ≤ a t := fun t => by
    have := le_max_left ((gstep g lam)^[t] u j / (gstep g lam)^[t] u i)
      ((gstep g lam)^[t] u i / (gstep g lam)^[t] u j)
    simp only [ha]
    linarith
  have hneg := hlim.neg
  rw [neg_zero] at hneg
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hlim hlo hhi
  have := hsq.add_const 1
  simp only [zero_add, sub_add_cancel] at this
  exact this

theorem share_tendsto [Nonempty H] (hg : Bounded g lam L gmin gmax) {u : H → ℝ}
    (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (gstep g lam)^[t] u k / (gstep g lam)^[t] u i) atTop
      (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one hg hpos i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  unfold x
  rw [← Finset.sum_div, inv_div]

/-- Mean-variance contributors `θk/(κ + vk²)` with any `v ≥ 0`: `L = 1`. -/
theorem risk_bounded {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) :
    Bounded (fun k => θ * k / (κ + v * k ^ 2)) lam 1 (θ * lam / (κ + v)) (θ / κ) where
  lam_pos := hl0
  lam_le := hl1
  gmin_pos := by positivity
  lower a ha ha1 := by
    have ha0 : 0 < a := by linarith
    have h1 : 0 < κ + v * a ^ 2 := by positivity
    have h2 : 0 < κ + v := by linarith
    show θ * lam / (κ + v) ≤ θ * a / (κ + v * a ^ 2)
    rw [div_le_div_iff₀ h2 h1]
    have h3 : lam * a ^ 2 ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ θ * κ),
      mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ θ * v)]
  upper a ha ha1 := by
    have ha0 : 0 < a := by linarith
    have h1 : 0 < κ + v * a ^ 2 := by positivity
    show θ * a / (κ + v * a ^ 2) ≤ θ / κ
    rw [div_le_div_iff₀ h1 hκ]
    nlinarith [mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ θ * κ),
      mul_nonneg (mul_nonneg hθ.le hv) (sq_nonneg a)]
  L_nonneg := zero_le_one
  L_lt := by linarith
  chord a c ha hac hc1 := by
    have ha0 : 0 < a := by linarith
    have h1 : 0 < κ + v * a ^ 2 := by positivity
    have e0 : a + 1 * (c - a) = c := by ring
    rw [e0]
    have e1 : θ * c / (κ + v * c ^ 2) * a = θ * a * c / (κ + v * c ^ 2) := by ring
    have e2 : θ * a / (κ + v * a ^ 2) * c = θ * a * c / (κ + v * a ^ 2) := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left
      (by have := mul_pos (mul_pos hθ ha0) (lt_of_lt_of_le ha0 hac); linarith) h1
      (by nlinarith [mul_le_mul hac hac ha0.le (by linarith)])

/-- Convex chord for `u ↦ u^r`, `r ≥ 1`, on `[1, U]`. -/
theorem rpow_chord {r U u : ℝ} (hr : 1 ≤ r) (hU : 1 < U) (hu1 : 1 ≤ u) (huU : u ≤ U) :
    u ^ r ≤ 1 + (U ^ r - 1) / (U - 1) * (u - 1) := by
  have hU1 : 0 < U - 1 := by linarith
  have hα : 0 ≤ (U - u) / (U - 1) := div_nonneg (by linarith) hU1.le
  have hβ : 0 ≤ (u - 1) / (U - 1) := div_nonneg (by linarith) hU1.le
  have hαβ : (U - u) / (U - 1) + (u - 1) / (U - 1) = 1 := by
    field_simp; ring
  have h : ((U - u) / (U - 1) * 1 + (u - 1) / (U - 1) * U) ^ r
      ≤ (U - u) / (U - 1) * (1 : ℝ) ^ r + (u - 1) / (U - 1) * U ^ r :=
    (convexOn_rpow hr).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (by linarith)) hα hβ hαβ
  have e1 : (U - u) / (U - 1) * 1 + (u - 1) / (U - 1) * U = u := by
    field_simp; ring
  have e2 : (U - u) / (U - 1) * (1 : ℝ) ^ r + (u - 1) / (U - 1) * U ^ r
      = 1 + (U ^ r - 1) / (U - 1) * (u - 1) := by
    rw [Real.one_rpow]; field_simp; ring
  rw [e1, e2] at h
  exact h

/-- Power costs with `r ≥ 1` (`1 < p ≤ 2`): `L = (lam^{−r} − 1)/(lam^{−1} − 1)`. -/
theorem power_bounded {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : lam * ((1 / lam) ^ r - 1) < 1) :
    Bounded (fun k => (b * k) ^ r) lam (((1 / lam) ^ r - 1) / (1 / lam - 1))
      ((b * lam) ^ r) (b ^ r) := by
  have hr0 : 0 ≤ r := by linarith
  set U := 1 / lam with hUdef
  have hU : 1 < U := by rw [hUdef, lt_div_iff₀ hl0]; linarith
  have hUr : 1 ≤ U ^ r := Real.one_le_rpow hU.le hr0
  have hU1 : U - 1 = (1 - lam) / lam := by rw [hUdef]; field_simp
  refine ⟨hl0, hl1.le, Real.rpow_pos_of_pos (mul_pos hb hl0) r, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha _
    exact Real.rpow_le_rpow (mul_nonneg hb.le hl0.le) (mul_le_mul_of_nonneg_left ha hb.le) hr0
  · intro a ha ha1
    have : b * a ≤ b := by nlinarith
    exact Real.rpow_le_rpow (mul_nonneg hb.le (by linarith)) this hr0
  · exact div_nonneg (by linarith) (by linarith)
  · have hpos : 0 < (1 - lam) / lam := div_pos (by linarith) hl0
    rw [div_mul_eq_mul_div, div_lt_one (by linarith), hU1]
    have e : (U ^ r - 1) * (1 - lam) = (lam * (U ^ r - 1)) * ((1 - lam) / lam) := by
      field_simp
    rw [e]
    exact mul_lt_of_lt_one_left hpos hcond
  · intro a c ha hac hc1
    have ha0 : 0 < a := by linarith
    set u := c / a with hu
    have hcu : c = a * u := by rw [hu]; field_simp
    have hu1 : 1 ≤ u := (one_le_div ha0).2 hac
    have huU : u ≤ U := by
      rw [hu, hUdef, div_le_div_iff₀ ha0 hl0]; nlinarith
    have hcvx := rpow_chord hr hU hu1 huU
    have hpow : (b * c) ^ r = (b * a) ^ r * u ^ r := by
      rw [hcu, ← mul_assoc, Real.mul_rpow (mul_nonneg hb.le ha0.le) (by linarith)]
    show (b * c) ^ r * a ≤ (b * a) ^ r * (a + (U ^ r - 1) / (U - 1) * (c - a))
    have hba : 0 ≤ (b * a) ^ r := Real.rpow_nonneg (mul_nonneg hb.le ha0.le) r
    calc (b * c) ^ r * a = (b * a) ^ r * (u ^ r * a) := by rw [hpow]; ring
      _ ≤ (b * a) ^ r * ((1 + (U ^ r - 1) / (U - 1) * (u - 1)) * a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcvx ha0.le) hba
      _ = (b * a) ^ r * (a + (U ^ r - 1) / (U - 1) * (c - a)) := by rw [hcu]; ring

theorem risk_share_tendsto [Nonempty H] {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => θ * k / (κ + v * k ^ 2)) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H)) :=
  share_tendsto (risk_bounded hθ hκ hv hl0 hl1) hpos i

theorem power_share_tendsto [Nonempty H] {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hcond : lam * ((1 / lam) ^ r - 1) < 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H)) :=
  share_tendsto (power_bounded hb hr hl0 hl1 hcond) hpos i

end BoundedMixedLimit

end

#print axioms BoundedMixedLimit.max_contract_tendsto
#print axioms BoundedMixedLimit.step_contract
#print axioms BoundedMixedLimit.flip_bound
#print axioms BoundedMixedLimit.pair_step
#print axioms BoundedMixedLimit.ratio_tendsto_one
#print axioms BoundedMixedLimit.share_tendsto
#print axioms BoundedMixedLimit.risk_bounded
#print axioms BoundedMixedLimit.rpow_chord
#print axioms BoundedMixedLimit.power_bounded
#print axioms BoundedMixedLimit.risk_share_tendsto
#print axioms BoundedMixedLimit.power_share_tendsto
