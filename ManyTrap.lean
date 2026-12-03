import ManyEqualisation

/-! Stage 590: a persistent lead for any number of households above the local value, and the
`n`-household bracket.

Stage 589 proved that for `n` households under power costs `g(k) = (b k)^r` and the mixed payout
rule `k_i = lam + (1 − lam) x_i`, `r (1 − lam) ≤ 1 + lam` implies equalisation. Stage 485 gave the
local value `r (1 − lam) = 1 + (n − 1) lam`. This stage proves that above the local value a lead
persists, so the global boundary for `n` households lies in `[1 + lam, 1 + (n − 1) lam]`. For
`n = 2` the two ends coincide (587, 588).

Write `m = n − 1` and `q(ρ) = (ρ + lam m)/(1 + lam (m − 1) + lam ρ)`.

(i) `exists_trap_ratio`: if `1 + m lam < r (1 − lam)` there is `ρ > 1` with `ρ ≤ q(ρ)^r`
    (`log q(ρ)^r − log ρ` vanishes at `ρ = 1` with positive slope).
(ii) `leader_share`, `follower_le`: if one household `L` holds at least `ρ` times every other
     household, its share is at least `ρ/(ρ + m)` and every other share is at most `x_L/ρ`.
(iii) `trap_condition`: then `k_L ≥ q(ρ) k_k` for every other `k`, so `g(k_L) ≥ ρ g(k_k)`. The
      slack is `lam (1 − lam)(ρ − 1)((ρ + m) x_L − ρ) ≥ 0` up to a positive factor. No symmetry
      among the other households is assumed.
(iv) `trap_invariant`, `power_trap_share`: the lead ratio `ρ` is kept at every date, so the
     leader's share stays at least `ρ/(ρ + m) > 1/n`.
(v) `power_not_equalise`, `power_bracket`: shares do not equalise from every start above the local
    value, and do equalise from every start at or below the two-household line.

Not claimed: the exact boundary inside the bracket for `n ≥ 3` (numerically bistable, 587). -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ManyTrap
open HoldingsFeedback (x)
open MixedGeneralLimit (kf gstep kf_ge)

/-- The number of other households, `n − 1`, as a real number. -/
def mm (H : Type*) [Fintype H] : ℝ := (Fintype.card H : ℝ) - 1

variable {H : Type*} [Fintype H] {lam : ℝ}

theorem mm_nonneg (L : H) : 0 ≤ mm H := by
  unfold mm
  have : (1 : ℝ) ≤ Fintype.card H := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨L⟩)
  linarith

/-! ### (i) A trap ratio exists above the local value -/

theorem exists_trap_ratio {m r : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hm : 0 ≤ m)
    (hcond : 1 + m * lam < r * (1 - lam)) :
    ∃ ρ, 1 < ρ ∧ ρ ≤ ((ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ)) ^ r := by
  have hA : 0 < 1 + lam * m := by nlinarith
  have hA' : (0 : ℝ) < 1 + lam * (m - 1) + lam * 1 := by nlinarith
  set f : ℝ → ℝ := fun z =>
    r * (Real.log (z + lam * m) - Real.log (1 + lam * (m - 1) + lam * z)) - Real.log z with hf
  set D := r * (1 / (1 + lam * m) - lam * 1 / (1 + lam * (m - 1) + lam * 1)) - 1⁻¹ with hDdef
  have hfd : HasDerivAt f D 1 := by
    have h2 := ((hasDerivAt_id' (1 : ℝ)).add_const (lam * m)).log
      (show (1 : ℝ) + lam * m ≠ 0 from hA.ne')
    have h3 := (((hasDerivAt_id' (1 : ℝ)).const_mul lam).const_add (1 + lam * (m - 1))).log
      hA'.ne'
    exact ((h2.sub h3).const_mul r).sub (Real.hasDerivAt_log one_ne_zero)
  have hD : 0 < D := by
    have e1 : (1 : ℝ) + lam * (m - 1) + lam * 1 = 1 + lam * m := by ring
    have e : D = (r * (1 - lam) - (1 + m * lam)) / (1 + lam * m) := by
      rw [hDdef, e1]; field_simp; ring
    rw [e]; exact div_pos (by linarith) hA
  have h1 := hfd.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (1 + t) - f 1) :=
    h1.eventually (lt_mem_nhds hD)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht2, ht3⟩ := (h2.and h3).exists
  rw [smul_eq_mul] at ht2
  have h4 : 0 < t * (t⁻¹ * (f (1 + t) - f 1)) := mul_pos ht3 ht2
  rw [← mul_assoc, mul_inv_cancel₀ ht3.ne', one_mul] at h4
  have hf1 : f 1 = 0 := by
    simp only [hf]
    rw [show (1 : ℝ) + lam * (m - 1) + lam * 1 = 1 + lam * m by ring]
    simp
  rw [hf1, sub_zero] at h4
  set ρ := 1 + t with hρ
  have hρ1 : 1 < ρ := by linarith
  have hn : 0 < ρ + lam * m := by nlinarith
  have hd : 0 < 1 + lam * (m - 1) + lam * ρ := by nlinarith
  have hq : 0 < (ρ + lam * m) / (1 + lam * (m - 1) + lam * ρ) := div_pos hn hd
  refine ⟨ρ, hρ1, ?_⟩
  rw [← Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hq r), Real.log_rpow hq,
    Real.log_div hn.ne' hd.ne']
  simp only [hf] at h4
  linarith

/-! ### (ii) Shares under a lead -/

theorem leader_share {w : H → ℝ} (hpos : ∀ k, 0 < w k) {L : H} {ρ : ℝ} (hρ : 1 < ρ)
    (hlead : ∀ k, k ≠ L → ρ * w k ≤ w L) : ρ / (ρ + mm H) ≤ x w L := by
  classical
  have hm0 := mm_nonneg L
  have hS : ∑ k, w k = w L + ∑ k ∈ Finset.univ.erase L, w k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ L)).symm
  have hE : ρ * ∑ k ∈ Finset.univ.erase L, w k ≤ mm H * w L := by
    rw [Finset.mul_sum]
    have := Finset.sum_le_sum (s := Finset.univ.erase L) (f := fun k => ρ * w k)
      (g := fun _ => w L) (fun k hk => hlead k (Finset.ne_of_mem_erase hk))
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ L), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨L⟩), Nat.cast_one] at this
    exact this
  have hS0 : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨L, Finset.mem_univ L⟩
  unfold x
  rw [div_le_div_iff₀ (by linarith) hS0, hS]
  nlinarith

theorem follower_le {w : H → ℝ} (hpos : ∀ k, 0 < w k) {L : H} {ρ : ℝ} (hρ : 1 < ρ)
    (hlead : ∀ k, k ≠ L → ρ * w k ≤ w L) (k : H) (hk : k ≠ L) : x w k ≤ x w L / ρ := by
  have hS0 : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hpos k) ⟨L, Finset.mem_univ L⟩
  have hρ0 : 0 < ρ := by linarith
  have h := mul_le_mul_of_nonneg_right (hlead k hk) hS0.le
  unfold x
  rw [div_div, div_le_div_iff₀ hS0 (mul_pos hS0 hρ0)]
  nlinarith

/-! ### (iii) The lead is passed on to contributions -/

theorem trap_condition {b r ρ : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hρ1 : 1 < ρ)
    (hamp : ρ ≤ ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r)
    {w : H → ℝ} (hpos : ∀ k, 0 < w k) {L : H} (hlead : ∀ k, k ≠ L → ρ * w k ≤ w L)
    (k : H) (hk : k ≠ L) :
    ρ * (b * kf lam (x w k)) ^ r ≤ (b * kf lam (x w L)) ^ r := by
  have hm0 := mm_nonneg L
  have hX := leader_share hpos hρ1 hlead
  have hxk := follower_le hpos hρ1 hlead k hk
  have hxk0 : 0 ≤ x w k := (PowerCostFeedback.x_pos hpos k).le
  have hρ0 : 0 < ρ := by linarith
  set m := mm H with hm
  set X := x w L with hXdef
  set den := 1 + lam * (m - 1) + lam * ρ with hden_def
  set num := ρ + lam * m with hnum_def
  have hden : 0 < den := by rw [hden_def]; nlinarith
  have hnum : 0 < num := by rw [hnum_def]; nlinarith
  set q := num / den with hq_def
  have hq0 : 0 < q := div_pos hnum hden
  have hpm : 0 < ρ + m := by linarith
  have hX' : ρ ≤ X * (ρ + m) := (div_le_iff₀ hpm).1 hX
  have id : den * ρ * (lam + (1 - lam) * X) - num * (lam * ρ + (1 - lam) * X)
      = lam * (1 - lam) * (ρ - 1) * ((ρ + m) * X - ρ) := by
    rw [hden_def, hnum_def]; ring
  have hfac : 0 ≤ lam * (1 - lam) * (ρ - 1) * ((ρ + m) * X - ρ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hl0.le (by linarith)) (by linarith)) (by nlinarith)
  have hXr : X / ρ * ρ = X := div_mul_cancel₀ X hρ0.ne'
  have hkL : q * (lam + (1 - lam) * (X / ρ)) ≤ kf lam X := by
    unfold kf
    rw [hq_def, div_mul_eq_mul_div, div_le_iff₀ hden]
    refine le_of_mul_le_mul_left ?_ hρ0
    have e : ρ * (num * (lam + (1 - lam) * (X / ρ)))
        = num * (lam * ρ + (1 - lam) * (X / ρ * ρ)) := by ring
    rw [e, hXr]
    nlinarith
  have hkk : kf lam (x w k) ≤ lam + (1 - lam) * (X / ρ) := by
    have := mul_le_mul_of_nonneg_left hxk (show (0 : ℝ) ≤ 1 - lam by linarith)
    unfold kf; linarith
  have hkk0 : 0 ≤ kf lam (x w k) := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - lam by linarith) hxk0
    unfold kf; linarith
  have s1 : (b * (q * kf lam (x w k))) ^ r ≤ (b * kf lam X) ^ r :=
    Real.rpow_le_rpow (mul_nonneg hb.le (mul_nonneg hq0.le hkk0))
      (mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hkk hq0.le) hkL) hb.le) hr
  have s2 : (b * (q * kf lam (x w k))) ^ r = q ^ r * (b * kf lam (x w k)) ^ r := by
    rw [mul_left_comm, Real.mul_rpow hq0.le (mul_nonneg hb.le hkk0)]
  calc ρ * (b * kf lam (x w k)) ^ r ≤ q ^ r * (b * kf lam (x w k)) ^ r :=
        mul_le_mul_of_nonneg_right hamp (Real.rpow_nonneg (mul_nonneg hb.le hkk0) r)
    _ = (b * (q * kf lam (x w k))) ^ r := s2.symm
    _ ≤ (b * kf lam X) ^ r := s1

/-! ### (iv) The lead is kept -/

theorem trap_invariant {b r ρ : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hρ1 : 1 < ρ)
    (hamp : ρ ≤ ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r)
    {u : H → ℝ} (hpos : ∀ k, 0 < u k) {L : H} (h : ∀ k, k ≠ L → ρ * u k ≤ u L) (t : ℕ) :
    (∀ k, 0 < (gstep (fun k => (b * k) ^ r) lam)^[t] u k) ∧
      ∀ k, k ≠ L → ρ * (gstep (fun k => (b * k) ^ r) lam)^[t] u k
        ≤ (gstep (fun k => (b * k) ^ r) lam)^[t] u L := by
  induction t with
  | zero => exact ⟨hpos, h⟩
  | succ t ih =>
    obtain ⟨hp, hrr⟩ := ih
    rw [Function.iterate_succ_apply']
    set w := (gstep (fun k => (b * k) ^ r) lam)^[t] u
    have hgk : ∀ k, 0 ≤ (b * kf lam (x w k)) ^ r := fun k =>
      Real.rpow_nonneg (mul_nonneg hb.le
        (by have := kf_ge hl1.le (PowerCostFeedback.x_pos hp k).le; linarith)) r
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · show 0 < w k + (b * kf lam (x w k)) ^ r
      linarith [hp k, hgk k]
    · have := trap_condition hb hr hl0 hl1 hρ1 hamp hp hrr k hk
      have h2 := hrr k hk
      show ρ * (w k + (b * kf lam (x w k)) ^ r) ≤ w L + (b * kf lam (x w L)) ^ r
      linarith

theorem power_trap_share {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (L : H) (hcond : 1 + mm H * lam < r * (1 - lam)) :
    ∃ ρ, 1 < ρ ∧ ∀ u : H → ℝ, (∀ k, 0 < u k) → (∀ k, k ≠ L → ρ * u k ≤ u L) → ∀ t : ℕ,
      ρ / (ρ + mm H) ≤ x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L := by
  obtain ⟨ρ, hρ1, hamp⟩ := exists_trap_ratio hl0.le hl1 (mm_nonneg L) hcond
  refine ⟨ρ, hρ1, fun u hpos h t => ?_⟩
  obtain ⟨hp, hrr⟩ := trap_invariant hb hr hl0 hl1 hρ1 hamp hpos h t
  exact leader_share hp hρ1 hrr

/-! ### (v) No equalisation above the local value, and the bracket -/

/-- (v) A start with lead ratio `ρ` does not equalise, whenever `ρ` is a trap ratio. -/
theorem not_equalise_of_trap {b r ρ : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hn : 1 < Fintype.card H) (L : H) (hρ1 : 1 < ρ)
    (hamp : ρ ≤ ((ρ + lam * mm H) / (1 + lam * (mm H - 1) + lam * ρ)) ^ r) :
    ∃ u : H → ℝ, (∀ k, 0 < u k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L) atTop
        (𝓝 (1 / Fintype.card H)) := by
  classical
  set u : H → ℝ := fun k => if k = L then ρ else 1 with hu
  have hpos : ∀ k, 0 < u k := fun k => by
    by_cases h : k = L
    · simp only [hu, h, if_true]; linarith
    · simp only [hu, h, if_false]; norm_num
  have hlead : ∀ k, k ≠ L → ρ * u k ≤ u L := fun k hk => by
    simp only [hu, hk, if_true, if_false]; linarith
  refine ⟨u, hpos, fun hT => ?_⟩
  have htrap : ∀ t : ℕ, ρ / (ρ + mm H) ≤ x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L :=
    fun t => by
      obtain ⟨hp, hrr⟩ := trap_invariant hb hr hl0 hl1 hρ1 hamp hpos hlead t
      exact leader_share hp hρ1 hrr
  have h := ge_of_tendsto hT (Eventually.of_forall htrap)
  have hm1 : 1 ≤ mm H := by
    unfold mm
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast hn
    linarith
  have hc : (Fintype.card H : ℝ) = mm H + 1 := by unfold mm; ring
  rw [hc, div_le_div_iff₀ (by linarith) (by linarith)] at h
  have := mul_lt_mul_of_pos_right hρ1 (show (0 : ℝ) < mm H by linarith)
  linarith

theorem power_not_equalise {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 1 < Fintype.card H) (L : H) (hcond : 1 + mm H * lam < r * (1 - lam)) :
    ∃ u : H → ℝ, (∀ k, 0 < u k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L) atTop
        (𝓝 (1 / Fintype.card H)) := by
  obtain ⟨ρ, hρ1, hamp⟩ := exists_trap_ratio hl0.le hl1 (mm_nonneg L) hcond
  exact not_equalise_of_trap hb hr hl0 hl1 hn L hρ1 hamp

/-- (v) The `n`-household bracket. At or below the two-household line every share tends to
`1/n` from every positive start (stage 589); above the local value `1 + (n − 1) lam`, some
positive start keeps a lead forever. -/
theorem power_bracket [Nonempty H] {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    (r * (1 - lam) ≤ 1 + lam → ∀ u : H → ℝ, (∀ k, 0 < u k) → ∀ i : H,
      Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
        (𝓝 (1 / Fintype.card H))) ∧
    (1 < Fintype.card H → 1 + mm H * lam < r * (1 - lam) → ∀ L : H,
      ∃ u : H → ℝ, (∀ k, 0 < u k) ∧
        ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L) atTop
          (𝓝 (1 / Fintype.card H))) :=
  ⟨fun h _ hpos i => ManyEqualisation.power_share_tendsto hb hr hl0 hl1 h hpos i,
    fun hn hc L => power_not_equalise hb hr hl0 hl1 hn L hc⟩

end ManyTrap

end

#print axioms ManyTrap.mm_nonneg
#print axioms ManyTrap.exists_trap_ratio
#print axioms ManyTrap.leader_share
#print axioms ManyTrap.follower_le
#print axioms ManyTrap.trap_condition
#print axioms ManyTrap.trap_invariant
#print axioms ManyTrap.power_trap_share
#print axioms ManyTrap.not_equalise_of_trap
#print axioms ManyTrap.power_not_equalise
#print axioms ManyTrap.power_bracket
