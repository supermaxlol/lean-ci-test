import PowerCostFeedback
import RiskAverseLimit

/-! Stage 476 (draft): equalisation under any mixed payout rule with general contribution
responses.

Household `i` keeps `k_i = lam + (1 − lam) x_i` of what its contribution produces (stage 463)
and contributes `g(k_i)`. Stages 463–464 treated `g` linear (quadratic cost, risk neutral);
467 and 473 treated risk aversion and 468 and 474 power costs, but only for `lam = 0`.
Open were risk aversion and power costs with `lam > 0`.

`Admissible g lam`: `0 < lam ≤ 1` and, on `[lam, 1]`, `g > 0`, `g` is nondecreasing and
`g(k)/k` is nonincreasing.

(i) `k_ratio`: if `x_j = ρ x_i` with `ρ ≥ 1` then `k_j ≤ k_i (1 + (1−lam)(ρ−1))`.
(ii) `step_contract`: `ρ' − 1 ≤ (ρ − 1)(1 − lam·g(k_i)/(u_i + g(k_i)))`.
(iii) `ratio_tendsto_one`, `share_tendsto`: for every admissible `g`, every holdings ratio
     converges to 1 and every share to `1/n`.
(iv) `power_admissible`: `g(k) = (bk)^r` with `b > 0`, `0 ≤ r ≤ 1` (cost `κc^p/p`, `p ≥ 2`).
(v) `risk_admissible`: `g(k) = θk/(κ + vk²)` with `θ > 0` and `0 ≤ v ≤ κ` (mean-variance
    contributors).
(vi) `power_share_tendsto`, `risk_share_tendsto`: so under power costs with `p ≥ 2` and under
     risk aversion with `v ≤ κ`, any `lam > 0` equalises ownership in the limit.

Not proved: power costs with `1 < p < 2` (`r > 1`) when `lam > 0`; risk aversion with
`v > κ` when `lam > 0`; rates. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace MixedGeneralLimit
open HoldingsFeedback

/-- The fraction of its own contribution's output that a household keeps. -/
def kf (lam xi : ℝ) : ℝ := lam + (1 - lam) * xi

structure Admissible (g : ℝ → ℝ) (lam : ℝ) : Prop where
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  pos : ∀ a, lam ≤ a → a ≤ 1 → 0 < g a
  mono : ∀ a b, lam ≤ a → a ≤ b → b ≤ 1 → g a ≤ g b
  sub : ∀ a b, lam ≤ a → a ≤ b → b ≤ 1 → g b * a ≤ g a * b

theorem kf_ge {lam xi : ℝ} (hl1 : lam ≤ 1) (hx : 0 ≤ xi) : lam ≤ kf lam xi := by
  unfold kf; nlinarith

theorem kf_le {lam xi : ℝ} (hl1 : lam ≤ 1) (hx1 : xi ≤ 1) : kf lam xi ≤ 1 := by
  unfold kf; nlinarith

theorem kf_mono {lam xi xj : ℝ} (hl1 : lam ≤ 1) (h : xi ≤ xj) : kf lam xi ≤ kf lam xj := by
  unfold kf; nlinarith

theorem k_ratio {lam xi ρ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (_hx : 0 ≤ xi) (hx1 : xi ≤ 1)
    (hρ : 1 ≤ ρ) : kf lam (ρ * xi) ≤ kf lam xi * (1 + (1 - lam) * (ρ - 1)) := by
  have hxk : xi ≤ kf lam xi := by unfold kf; nlinarith
  have hc : 0 ≤ (1 - lam) * (ρ - 1) := mul_nonneg (by linarith) (by linarith)
  have e : kf lam (ρ * xi) = kf lam xi + (1 - lam) * (ρ - 1) * xi := by unfold kf; ring
  rw [e]
  nlinarith

variable {H : Type*} [Fintype H] {g : ℝ → ℝ} {lam : ℝ}

/-- One date of the dynamic. -/
def gstep (g : ℝ → ℝ) (lam : ℝ) (u : H → ℝ) : H → ℝ := fun i => u i + g (kf lam (x u i))

theorem gstep_pos (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (k : H) :
    0 < gstep g lam u k := by
  have := hg.pos _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k))
  unfold gstep; linarith [hpos k]

theorem order_step (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) {i j : H}
    (hij : u i ≤ u j) : gstep g lam u i ≤ gstep g lam u j := by
  have := hg.mono _ _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos i).le)
    (kf_mono hg.lam_le (PowerCostFeedback.x_mono hpos hij))
    (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos j))
  unfold gstep; linarith

theorem step_contract (hg : Admissible g lam) {w : H → ℝ} (hpos : ∀ k, 0 < w k) {i j : H}
    (hij : w i ≤ w j) :
    gstep g lam w j / gstep g lam w i - 1
      ≤ (w j / w i - 1)
        * (1 - lam * g (kf lam (x w i)) / (w i + g (kf lam (x w i)))) := by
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
  have hBi0 : 0 < Bi := hg.pos _ hki0 (hkij.trans hkj1)
  have hsub : Bj * ki ≤ Bi * kj := hg.sub _ _ hki0 hkij hkj1
  have hc : 0 ≤ (1 - lam) * (ρ - 1) := mul_nonneg (by linarith [hg.lam_le]) (by linarith)
  have hBj : Bj ≤ Bi * (1 + (1 - lam) * (ρ - 1)) := by
    have h2 : Bi * kj ≤ Bi * (ki * (1 + (1 - lam) * (ρ - 1))) :=
      mul_le_mul_of_nonneg_left hkr hBi0.le
    have h3 : Bj * ki ≤ Bi * (1 + (1 - lam) * (ρ - 1)) * ki := by nlinarith
    exact le_of_mul_le_mul_right h3 hki_pos
  have hden : 0 < w i + Bi := by linarith
  have hgi : gstep g lam w i = w i + Bi := rfl
  have hgj : gstep g lam w j = ρ * w i + Bj := by
    show w j + g (kf lam (x w j)) = _; rw [← hwj]
  rw [hgi, hgj]
  have key : (w i + Bi) * (1 + (ρ - 1) * (1 - lam * Bi / (w i + Bi)))
      = ρ * w i + Bi * (1 + (1 - lam) * (ρ - 1)) := by
    field_simp; ring
  have : (ρ * w i + Bj) / (w i + Bi) ≤ 1 + (ρ - 1) * (1 - lam * Bi / (w i + Bi)) := by
    rw [div_le_iff₀ hden, mul_comm _ (w i + Bi), key]; linarith
  linarith

theorem pos_iter (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ) :
    ∀ k, 0 < (gstep g lam)^[t] u k := by
  induction t with
  | zero => exact hpos
  | succ t ih => rw [Function.iterate_succ_apply']; exact gstep_pos hg ih

theorem order_iter (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) {i j : H}
    (hij : u i ≤ u j) (t : ℕ) : (gstep g lam)^[t] u i ≤ (gstep g lam)^[t] u j := by
  induction t with
  | zero => exact hij
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact order_step hg (pos_iter hg hpos t) ih

theorem sum_step_le (hg : Admissible g lam) {w : H → ℝ} (hpos : ∀ k, 0 < w k) :
    ∑ k, gstep g lam w k ≤ ∑ k, w k + Fintype.card H * g 1 := by
  simp only [gstep]
  rw [Finset.sum_add_distrib]
  have : ∑ k, g (kf lam (x w k)) ≤ ∑ _k : H, g 1 := Finset.sum_le_sum fun k _ =>
    hg.mono _ _ (kf_ge hg.lam_le (PowerCostFeedback.x_pos hpos k).le)
      (kf_le hg.lam_le (RiskAverseFeedback.x_le_one hpos k)) le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

theorem sum_iter_le (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (t : ℕ) :
    ∑ k, (gstep g lam)^[t] u k ≤ ∑ k, u k + t * (Fintype.card H * g 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := sum_step_le hg (pos_iter hg hpos t)
    push_cast
    linarith

variable [Nonempty H]

theorem ratio_tendsto_one (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) {i j : H}
    (hij : u i ≤ u j) :
    Tendsto (fun t => (gstep g lam)^[t] u j / (gstep g lam)^[t] u i) atTop (𝓝 1) := by
  set N0 := ∑ k, u k with hN0
  have hN : 0 < N0 := Finset.sum_pos (fun k _ => hpos k) ⟨i, Finset.mem_univ i⟩
  have hl0 := hg.lam_pos
  have hgl : 0 < g lam := hg.pos lam le_rfl hg.lam_le
  have hg1 : 0 < g 1 := hg.pos 1 hg.lam_le le_rfl
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  set M := N0 + Fintype.card H * g 1 + g 1 with hM
  have hM0 : 0 < M := by positivity
  set C := lam * g lam / M with hC
  have hC0 : 0 < C := by positivity
  set a : ℕ → ℝ := fun t => (gstep g lam)^[t] u j / (gstep g lam)^[t] u i - 1 with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    have hp := pos_iter hg hpos t
    have := (one_le_div (hp i)).2 (order_iter hg hpos hij t)
    simp only [ha]; linarith
  have hstep : ∀ t, a (t + 1) ≤ a t * (1 - C / ((t : ℝ) + 1)) := by
    intro t
    have hp := pos_iter hg hpos t
    have hsc := step_contract hg hp (order_iter hg hpos hij t)
    have hNt := sum_iter_le hg hpos t
    set w := (gstep g lam)^[t] u with hw
    have hwi : w i ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_univ i)
    have hk0 : lam ≤ kf lam (x w i) := kf_ge hg.lam_le (PowerCostFeedback.x_pos hp i).le
    have hk1 : kf lam (x w i) ≤ 1 := kf_le hg.lam_le (RiskAverseFeedback.x_le_one hp i)
    have hBl : g lam ≤ g (kf lam (x w i)) := hg.mono _ _ le_rfl hk0 hk1
    have hBu : g (kf lam (x w i)) ≤ g 1 := hg.mono _ _ hk0 hk1 le_rfl
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hD0 : 0 < w i + g (kf lam (x w i)) := by linarith [hp i]
    have hDle : w i + g (kf lam (x w i)) ≤ M * ((t : ℝ) + 1) := by
      have hK : 0 ≤ (Fintype.card H : ℝ) * g 1 := by positivity
      simp only [hM]
      nlinarith
    have hB : C / ((t : ℝ) + 1) ≤ lam * g (kf lam (x w i)) / (w i + g (kf lam (x w i))) := by
      rw [hC, div_div, div_le_div_iff₀ (by positivity) hD0]
      have h1 : lam * g lam * (w i + g (kf lam (x w i)))
          ≤ lam * g lam * (M * ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hDle (by positivity)
      have h2 : lam * g lam * (M * ((t : ℝ) + 1))
          ≤ lam * g (kf lam (x w i)) * (M * ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBl hl0.le) (by positivity)
      linarith
    have hat : a (t + 1) = gstep g lam w j / gstep g lam w i - 1 := by
      simp only [ha, hw, Function.iterate_succ_apply']
    rw [hat]
    calc _ ≤ (w j / w i - 1)
          * (1 - lam * g (kf lam (x w i)) / (w i + g (kf lam (x w i)))) := hsc
      _ ≤ a t * (1 - C / ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (ha0 t)
  have hlim := RiskAverseLimit.contract_tendsto a (fun t => C / ((t : ℝ) + 1)) hC0 ha0 hstep
    (fun t => le_rfl)
  have := hlim.add_const 1
  simp only [zero_add] at this
  refine this.congr fun t => ?_
  simp only [ha]; ring

theorem ratio_tendsto_one' (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k)
    (i j : H) :
    Tendsto (fun t => (gstep g lam)^[t] u j / (gstep g lam)^[t] u i) atTop (𝓝 1) := by
  rcases le_total (u i) (u j) with h | h
  · exact ratio_tendsto_one hg hpos h
  · have := (ratio_tendsto_one hg hpos h).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun t => ?_
    simp only [inv_div]

theorem share_tendsto (hg : Admissible g lam) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep g lam)^[t] u) i) atTop (𝓝 (1 / Fintype.card H)) := by
  have hs : Tendsto (fun t => ∑ k, (gstep g lam)^[t] u k / (gstep g lam)^[t] u i) atTop
      (𝓝 (∑ _k : H, (1 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => ratio_tendsto_one' hg hpos i k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hcard : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have := hs.inv₀ hcard
  rw [← one_div] at this
  refine this.congr fun t => ?_
  unfold x
  rw [← Finset.sum_div, inv_div]

/-- Power costs `κc^p/p` with `p ≥ 2`: contribution `(b k)^r`, `r = 1/(p−1) ≤ 1`. -/
theorem power_admissible {b r : ℝ} (hb : 0 < b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) : Admissible (fun k => (b * k) ^ r) lam where
  lam_pos := hl0
  lam_le := hl1
  pos a ha _ := Real.rpow_pos_of_pos (mul_pos hb (by linarith)) r
  mono a c ha hac _ := Real.rpow_le_rpow (mul_nonneg hb.le (by linarith))
    (mul_le_mul_of_nonneg_left hac hb.le) hr0
  sub a c ha hac _ := PowerCostFeedback.rpow_ratio_le hb (by linarith) hac hr0 hr1

/-- Mean-variance contributors: contribution `θk/(κ + vk²)`, with `v ≤ κ`. -/
theorem risk_admissible {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hvk : v ≤ κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) : Admissible (fun k => θ * k / (κ + v * k ^ 2)) lam where
  lam_pos := hl0
  lam_le := hl1
  pos a ha _ := by have : 0 < a := by linarith
                   positivity
  mono a c ha hac hc1 := by
    have ha0 : 0 < a := by linarith
    have h1 : 0 < κ + v * a ^ 2 := by positivity
    have h2 : 0 < κ + v * c ^ 2 := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have hac1 : a * c ≤ 1 := by nlinarith [mul_le_mul (hac.trans hc1) hc1 (by linarith) zero_le_one]
    have hk : 0 ≤ κ - v * (a * c) := by nlinarith
    have := mul_nonneg (mul_nonneg hθ.le (sub_nonneg.2 hac)) hk
    nlinarith
  sub a c ha hac hc1 := by
    have ha0 : 0 < a := by linarith
    have h1 : 0 < κ + v * a ^ 2 := by positivity
    have e1 : θ * c / (κ + v * c ^ 2) * a = θ * a * c / (κ + v * c ^ 2) := by ring
    have e2 : θ * a / (κ + v * a ^ 2) * c = θ * a * c / (κ + v * a ^ 2) := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left
      (by have := mul_pos (mul_pos hθ ha0) (lt_of_lt_of_le ha0 hac); linarith) h1
      (by nlinarith [mul_le_mul hac hac ha0.le (by linarith)])

theorem power_share_tendsto {b r : ℝ} (hb : 0 < b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H)) :=
  share_tendsto (power_admissible hb hr0 hr1 hl0 hl1) hpos i

theorem risk_share_tendsto {θ κ v : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hv : 0 ≤ v) (hvk : v ≤ κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) {u : H → ℝ} (hpos : ∀ k, 0 < u k) (i : H) :
    Tendsto (fun t => x ((gstep (fun k => θ * k / (κ + v * k ^ 2)) lam)^[t] u) i) atTop
      (𝓝 (1 / Fintype.card H)) :=
  share_tendsto (risk_admissible hθ hκ hv hvk hl0 hl1) hpos i

end MixedGeneralLimit

end

#print axioms MixedGeneralLimit.k_ratio
#print axioms MixedGeneralLimit.step_contract
#print axioms MixedGeneralLimit.sum_iter_le
#print axioms MixedGeneralLimit.ratio_tendsto_one
#print axioms MixedGeneralLimit.share_tendsto
#print axioms MixedGeneralLimit.power_admissible
#print axioms MixedGeneralLimit.risk_admissible
#print axioms MixedGeneralLimit.power_share_tendsto
#print axioms MixedGeneralLimit.risk_share_tendsto
