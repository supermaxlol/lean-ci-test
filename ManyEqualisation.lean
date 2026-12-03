import KnifeEdgeEqualisation

/-! Stage 589: equalisation for any number of households below the two-household line.

Stages 587 and 588 proved, for two households under power costs `g(k) = (b k)^r` and the mixed
payout rule `k_i = lam + (1 − lam) x_i`, that shares equalise from every positive start if and
only if `r (1 − lam) ≤ 1 + lam`. Stage 485 gave the local value `r (1 − lam) = 1 + (n − 1) lam` for
`n` households, and numerically (587) the `n ≥ 3` dynamics are bistable between the two values.

This stage proves the lower half of the `n`-household boundary: **for any finite number of
households, `r (1 − lam) ≤ 1 + lam` implies every share tends to `1/n` from every positive start.**

(i) `k_ratio_le`: for any two households with holdings `w_i ≤ w_j`, ratio `ρ = w_j / w_i`, the
    payout-fraction ratio satisfies `k_j / k_i ≤ (lam + ρ)/(1 + lam ρ)`. The gap is
    `lam (1 − lam)(ρ − 1)(1 − x_i − x_j)` up to a positive factor, so the two-household case
    (`x_i + x_j = 1`) is the worst one.
(ii) `step_le`: with `PowerGap` (the 587/588 pair bound `((lam + ρ)/(1 + lam ρ))^r ≤ ρ − φ(ρ − 1)`),
     the excess ratio of any ordered pair falls by at least `c φ(excess)/(t + 1)` per date.
(iii) `order_iter`, `ratio_tendsto_one`: the dynamic keeps the holdings order, so the excess of
      every ordered pair stays nonnegative, and stage 588's `slow_tendsto` sends it to 0.
(iv) `share_tendsto`: every share tends to `1/n`.
(v) `strict_gap`, `edge_gap`, `power_share_tendsto`: the pair bound holds for
    `r (1 − lam) < 1 + lam` (587, `ratio_bound`) and on the line (588, `knife_identity`).

Not claimed: the exact boundary for `n ≥ 3`. Equalisation from every start fails above the
local value (linearisation, 485); in between, a stable leader rest point is found numerically. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ManyEqualisation
open HoldingsFeedback (x)
open MixedGeneralLimit (kf gstep kf_ge kf_le kf_mono)

/-- Power costs. -/
def pw (b r k : ℝ) : ℝ := (b * k) ^ r

/-- A pair bound with gap `φ`, as in stages 587 and 588. -/
structure PowerGap (b r lam : ℝ) (φ : ℝ → ℝ) : Prop where
  b_pos : 0 < b
  r_nonneg : 0 ≤ r
  lam_pos : 0 < lam
  lam_lt : lam < 1
  phi_nonneg : ∀ y, 0 ≤ y → 0 ≤ φ y
  phi_mono : ∀ y z, 0 ≤ y → y ≤ z → φ y ≤ φ z
  phi_pos : ∀ y, 0 < y → 0 < φ y
  pair : ∀ ρ, 1 ≤ ρ → ((lam + ρ) / (1 + lam * ρ)) ^ r ≤ ρ - φ (ρ - 1)

variable {H : Type*} [Fintype H] {b r lam : ℝ} {φ : ℝ → ℝ}

theorem k_ge (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i : H) :
    lam ≤ kf lam (x w i) :=
  kf_ge hg.lam_lt.le (PowerCostFeedback.x_pos hpos i).le

theorem k_le (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i : H) :
    kf lam (x w i) ≤ 1 :=
  kf_le hg.lam_lt.le (RiskAverseFeedback.x_le_one hpos i)

theorem gmin_pos (hg : PowerGap b r lam φ) : 0 < (b * lam) ^ r :=
  Real.rpow_pos_of_pos (mul_pos hg.b_pos hg.lam_pos) r

theorem g_lower (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i : H) :
    (b * lam) ^ r ≤ pw b r (kf lam (x w i)) :=
  Real.rpow_le_rpow (mul_nonneg hg.b_pos.le hg.lam_pos.le)
    (mul_le_mul_of_nonneg_left (k_ge hg hpos i) hg.b_pos.le) hg.r_nonneg

theorem g_upper (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (i : H) :
    pw b r (kf lam (x w i)) ≤ b ^ r := by
  have h1 := k_ge hg hpos i
  have h2 := k_le hg hpos i
  have hl := hg.lam_pos
  have hb := hg.b_pos
  have : b * kf lam (x w i) ≤ b := by nlinarith
  exact Real.rpow_le_rpow (mul_nonneg hb.le (by linarith)) this hg.r_nonneg

theorem gstep_pos (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) (k : H) :
    0 < gstep (pw b r) lam w k := by
  have := g_lower hg hpos k
  have := gmin_pos hg
  unfold gstep; linarith [hpos k]

theorem order_step (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) : gstep (pw b r) lam w i ≤ gstep (pw b r) lam w j := by
  have hk : kf lam (x w i) ≤ kf lam (x w j) :=
    kf_mono hg.lam_lt.le (PowerCostFeedback.x_mono hpos hij)
  have h1 := k_ge hg hpos i
  have hl := hg.lam_pos
  have : pw b r (kf lam (x w i)) ≤ pw b r (kf lam (x w j)) :=
    Real.rpow_le_rpow (mul_nonneg hg.b_pos.le (by linarith))
      (mul_le_mul_of_nonneg_left hk hg.b_pos.le) hg.r_nonneg
  unfold gstep; linarith

theorem pos_iter (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ) :
    ∀ k, 0 < (gstep (pw b r) lam)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact gstep_pos hg ih

theorem order_iter (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k) {i j : H}
    (hij : u i ≤ u j) (t : ℕ) :
    (gstep (pw b r) lam)^[t] u i ≤ (gstep (pw b r) lam)^[t] u j := by
  induction t with
  | zero => exact hij
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact order_step hg (pos_iter hg hpos t) ih

theorem sum_step_le (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) :
    ∑ k, gstep (pw b r) lam w k ≤ ∑ k, w k + Fintype.card H * b ^ r := by
  simp only [gstep]
  rw [Finset.sum_add_distrib]
  have : ∑ k, pw b r (kf lam (x w k)) ≤ ∑ _k : H, b ^ r :=
    Finset.sum_le_sum fun k _ => g_upper hg hpos k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_iter_le (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ) :
    ∑ k, (gstep (pw b r) lam)^[t] u k ≤ ∑ k, u k + t * (Fintype.card H * b ^ r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le hg (pos_iter hg hpos t)
    push_cast
    linarith

/-! ### (i) The two-household case is the worst pair -/

theorem k_ratio_le (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) :
    kf lam (x w j) / kf lam (x w i) ≤ (lam + w j / w i) / (1 + lam * (w j / w i)) := by
  classical
  have hwi := hpos i
  have hl0 := hg.lam_pos
  have hl1 := hg.lam_lt
  have hS0 : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hsum : w i + w j ≤ ∑ k, w k ∨ w j / w i = 1 := by
    by_cases h : i = j
    · right; rw [h, div_self (hpos j).ne']
    · left
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := w) (Finset.subset_univ {i, j})
        (fun k _ _ => (hpos k).le)
      rwa [Finset.sum_pair h] at this
  have hki0 : 0 < kf lam (x w i) := lt_of_lt_of_le hl0 (k_ge hg hpos i)
  set S := ∑ k, w k with hS
  set ρ := w j / w i with hρ
  have hρ1 : 1 ≤ ρ := (one_le_div hwi).2 hij
  have hwj : w j = ρ * w i := by rw [hρ, div_mul_cancel₀ _ hwi.ne']
  have hki : kf lam (x w i) = lam + (1 - lam) * (w i / S) := rfl
  have hkj : kf lam (x w j) = lam + (1 - lam) * (ρ * (w i / S)) := by
    show lam + (1 - lam) * (w j / S) = _
    rw [hwj, mul_div_assoc]
  have hd : 0 < 1 + lam * ρ := by nlinarith
  have hfac : 0 ≤ lam * (1 - lam) * (ρ - 1) * (1 - w i / S - ρ * (w i / S)) := by
    rcases hsum with h | h
    · have h2 : (w i + w j) / S ≤ 1 := (div_le_one hS0).2 h
      rw [add_div, hwj, mul_div_assoc] at h2
      exact mul_nonneg (mul_nonneg (mul_nonneg hl0.le (by linarith)) (by linarith))
        (by linarith)
    · rw [h]; simp
  have id : (lam + ρ) * (lam + (1 - lam) * (w i / S))
      - (lam + (1 - lam) * (ρ * (w i / S))) * (1 + lam * ρ)
      = lam * (1 - lam) * (ρ - 1) * (1 - w i / S - ρ * (w i / S)) := by ring
  rw [div_le_div_iff₀ hki0 hd, hki, hkj]
  linarith

theorem g_pair (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) :
    pw b r (kf lam (x w j)) ≤ pw b r (kf lam (x w i)) * (w j / w i - φ (w j / w i - 1)) := by
  have hq := k_ratio_le hg hpos hij
  have hρ1 : 1 ≤ w j / w i := (one_le_div (hpos i)).2 hij
  have hki0 : 0 < kf lam (x w i) := lt_of_lt_of_le hg.lam_pos (k_ge hg hpos i)
  have hkj0 : 0 ≤ kf lam (x w j) := le_trans hg.lam_pos.le (k_ge hg hpos j)
  have hb := hg.b_pos
  set ki := kf lam (x w i) with hki
  set kj := kf lam (x w j) with hkj
  have hq0 : 0 ≤ kj / ki := div_nonneg hkj0 hki0.le
  have e : b * kj = (b * ki) * (kj / ki) := by field_simp
  show (b * kj) ^ r ≤ (b * ki) ^ r * _
  rw [e, Real.mul_rpow (mul_nonneg hb.le hki0.le) hq0]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hq0 hq hg.r_nonneg).trans (hg.pair _ hρ1))
    (Real.rpow_nonneg (mul_nonneg hb.le hki0.le) r)

/-! ### (ii) One date -/

theorem step_contract (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) :
    gstep (pw b r) lam w j / gstep (pw b r) lam w i - 1
      ≤ (w j / w i - 1) - φ (w j / w i - 1)
        * (pw b r (kf lam (x w i)) / (w i + pw b r (kf lam (x w i)))) := by
  have hwi := hpos i
  have hB := g_pair hg hpos hij
  have hBi0 : 0 < pw b r (kf lam (x w i)) := lt_of_lt_of_le (gmin_pos hg) (g_lower hg hpos i)
  set ρ := w j / w i with hρdef
  have hwj : w j = ρ * w i := by rw [hρdef, div_mul_cancel₀ _ hwi.ne']
  set Bi := pw b r (kf lam (x w i)) with hBi
  set Bj := pw b r (kf lam (x w j)) with hBj
  set P := φ (ρ - 1) with hP
  have hden : 0 < w i + Bi := by linarith
  have hgi : gstep (pw b r) lam w i = w i + Bi := rfl
  have hgj : gstep (pw b r) lam w j = ρ * w i + Bj := by
    show w j + pw b r (kf lam (x w j)) = _
    rw [← hwj]
  rw [hgi, hgj]
  have key : (w i + Bi) * (ρ - P * (Bi / (w i + Bi))) = ρ * w i + Bi * (ρ - P) := by
    field_simp; ring
  have : (ρ * w i + Bj) / (w i + Bi) ≤ ρ - P * (Bi / (w i + Bi)) := by
    rw [div_le_iff₀ hden, mul_comm _ (w i + Bi), key]; linarith
  linarith

theorem step_le (hg : PowerGap b r lam φ) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) {c M τ : ℝ} (hτ : 0 < τ) (hc : c ≤ (b * lam) ^ r / M) (hM : 0 < M)
    (hwM : w i + b ^ r ≤ M * τ) :
    gstep (pw b r) lam w j / gstep (pw b r) lam w i - 1
      ≤ (w j / w i - 1) - c / τ * φ (w j / w i - 1) := by
  have hφ := hg.phi_nonneg (w j / w i - 1) (by linarith [(one_le_div (hpos i)).2 hij])
  refine (step_contract hg hpos hij).trans ?_
  have hBl := g_lower hg hpos i
  have hBu := g_upper hg hpos i
  have hg0 := gmin_pos hg
  have hwi := hpos i
  set B := pw b r (kf lam (x w i)) with hB
  have hD0 : 0 < w i + B := by linarith
  have hcd : c / τ ≤ (b * lam) ^ r / (M * τ) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hc hτ.le
  have hfin : (b * lam) ^ r / (M * τ) ≤ B / (w i + B) := by
    rw [div_le_div_iff₀ (mul_pos hM hτ) hD0]
    have h1 : (b * lam) ^ r * (w i + B) ≤ (b * lam) ^ r * (M * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) hg0.le
    have h2 : (b * lam) ^ r * (M * τ) ≤ B * (M * τ) :=
      mul_le_mul_of_nonneg_right hBl (mul_pos hM hτ).le
    linarith
  have := mul_le_mul_of_nonneg_left (hcd.trans hfin) hφ
  nlinarith

/-! ### (iii) Every ordered pair equalises -/

theorem ratio_tendsto_one (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    {i j : H} (hij : u i ≤ u j) :
    Tendsto (fun t => (gstep (pw b r) lam)^[t] u j / (gstep (pw b r) lam)^[t] u i)
      atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hg0 := gmin_pos hg
  have hbr : 0 < b ^ r := Real.rpow_pos_of_pos hg.b_pos r
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  set M := N0 + Fintype.card H * b ^ r + b ^ r with hM
  have hM0 : 0 < M := by positivity
  set c := (b * lam) ^ r / M with hc
  have hc0 : 0 < c := by positivity
  set a : ℕ → ℝ := fun t =>
    (gstep (pw b r) lam)^[t] u j / (gstep (pw b r) lam)^[t] u i - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have h := (one_le_div (pos_iter hg hpos t i)).2 (order_iter hg hpos hij t)
    simp only [ha]; linarith
  have hstep : ∀ t : ℕ, a (t + 1) ≤ max (a t - c / ((t : ℝ) + 1) * φ (a t))
      ((fun _ : ℕ => (0 : ℝ)) t) := by
    intro t
    refine le_max_of_le_left ?_
    have hp := pos_iter hg hpos t
    have hNt := sum_iter_le hg hpos t
    set w := (gstep (pw b r) lam)^[t] u with hw
    have hτ : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hwM : w i + b ^ r ≤ M * ((t : ℝ) + 1) := by
      have hwk : w i ≤ ∑ l, w l :=
        Finset.single_le_sum (fun l _ => (hp l).le) (Finset.mem_univ i)
      have hc' : 0 ≤ (Fintype.card H : ℝ) * b ^ r := by positivity
      simp only [hM]
      nlinarith
    have hat : a (t + 1) = gstep (pw b r) lam w j / gstep (pw b r) lam w i - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    have hat0 : a t = w j / w i - 1 := by simp only [ha, hw]
    rw [hat, hat0]
    exact step_le hg hp (order_iter hg hpos hij t) hτ le_rfl hM0 hwM
  have hlim := KnifeEdgeEqualisation.slow_tendsto a φ (fun _ => 0) hc0 ha0 hg.phi_nonneg
    hg.phi_mono hg.phi_pos tendsto_const_nhds hstep
  have h := hlim.add_const 1
  rw [zero_add] at h
  refine h.congr fun t => ?_
  simp only [ha, sub_add_cancel]

theorem ratio_tendsto_one' (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i j : H) :
    Tendsto (fun t => (gstep (pw b r) lam)^[t] u j / (gstep (pw b r) lam)^[t] u i)
      atTop (𝓝 1) := by
  rcases le_total (u i) (u j) with h | h
  · exact ratio_tendsto_one hg hpos h
  · have := (ratio_tendsto_one hg hpos h).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun t => ?_
    simp only [inv_div]

/-! ### (iv) Every share tends to `1/n` -/

theorem share_tendsto [Nonempty H] (hg : PowerGap b r lam φ) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (pw b r) lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (gstep (pw b r) lam)^[t] u k / (gstep (pw b r) lam)^[t] u i)
      atTop (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one' hg hpos i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  unfold x
  rw [← Finset.sum_div, inv_div]

/-! ### (v) Power costs at or below the two-household line -/

theorem strict_gap (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) < 1 + lam) :
    PowerGap b r lam (fun y => (1 - r * ((1 - lam) / (1 + lam))) * y) := by
  have hKlt : r * ((1 - lam) / (1 + lam)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]; exact hcond
  refine ⟨hb, hr, hl0, hl1, fun y hy => mul_nonneg (by linarith) hy,
    fun y z _ hyz => mul_le_mul_of_nonneg_left hyz (by linarith),
    fun y hy => mul_pos (by linarith) hy, fun ρ hρ => ?_⟩
  have h := PairEqualisation.ratio_bound hl0.le hl1.le hρ hr hKlt.le
  have e : ρ - (1 - r * ((1 - lam) / (1 + lam))) * (ρ - 1)
      = 1 + r * ((1 - lam) / (1 + lam)) * (ρ - 1) := by ring
  show _ ≤ ρ - (1 - r * ((1 - lam) / (1 + lam))) * (ρ - 1)
  rw [e]; exact h

theorem edge_gap (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hcond : r * (1 - lam) = 1 + lam) :
    PowerGap b r lam (KnifeEdgeEqualisation.phiK lam r) := by
  have hr : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have h := KnifeEdgeEqualisation.power_pairEdge hb hl0 hl1 hcond
  exact ⟨hb, hr.le, hl0, hl1, h.phi_nonneg, h.phi_mono, h.phi_pos,
    fun ρ hρ => (KnifeEdgeEqualisation.knife_identity hl0 hl1 hcond hρ).le⟩

/-- (v) For any finite set of households with power costs, if `r (1 − lam) ≤ 1 + lam` then every
share tends to `1/n` from every positive start. -/
theorem power_share_tendsto [Nonempty H] (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hcond : r * (1 - lam) ≤ 1 + lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H)) := by
  rcases lt_or_eq_of_le hcond with h | h
  · exact share_tendsto (strict_gap hb hr hl0 hl1 h) hpos i
  · exact share_tendsto (edge_gap hb hl0 hl1 h) hpos i

end ManyEqualisation

end

#print axioms ManyEqualisation.k_ge
#print axioms ManyEqualisation.k_le
#print axioms ManyEqualisation.gmin_pos
#print axioms ManyEqualisation.g_lower
#print axioms ManyEqualisation.g_upper
#print axioms ManyEqualisation.gstep_pos
#print axioms ManyEqualisation.order_step
#print axioms ManyEqualisation.pos_iter
#print axioms ManyEqualisation.order_iter
#print axioms ManyEqualisation.sum_step_le
#print axioms ManyEqualisation.sum_iter_le
#print axioms ManyEqualisation.k_ratio_le
#print axioms ManyEqualisation.g_pair
#print axioms ManyEqualisation.step_contract
#print axioms ManyEqualisation.step_le
#print axioms ManyEqualisation.ratio_tendsto_one
#print axioms ManyEqualisation.ratio_tendsto_one'
#print axioms ManyEqualisation.share_tendsto
#print axioms ManyEqualisation.strict_gap
#print axioms ManyEqualisation.edge_gap
#print axioms ManyEqualisation.power_share_tendsto
