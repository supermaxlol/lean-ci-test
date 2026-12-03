import ManyTrap

/-! Stage 591: for three or more households a lead persists strictly below the local value, with an
explicit threshold.

Stage 590 gave the `n`-household bracket `[1 + lam, 1 + (n − 1) lam]` for the equalisation boundary
(in units of `r (1 − lam)`, power costs `g(k) = (b k)^r`, payout rule `k_i = lam + (1 − lam) x_i`).
This stage shows the upper end is not sharp for `n ≥ 3`. With `m = n − 1` and

  `rstar lam m = log m / log (m (1 + lam) / (1 + (2m − 1) lam))`,

(i) `hfun_strict`: at the local value `r0 = (1 + m lam)/(1 − lam)`, the function
    `h(z) = r0 (log(z + lam m) − log(1 + lam (m − 1) + lam z)) − log z` has derivative
    `lam (z − 1)(m + lam m (m − 1) − z)/(z (z + lam m)(1 + lam (m − 1) + lam z))`, so it is strictly
    increasing on `[1, m]` when `m > 1`.
(ii) `rstar_lt`: hence `h(m) > h(1) = 0`, that is `rstar < r0`.
(iii) `trap_of_rstar_le`: for `r ≥ rstar` the lead ratio `ρ = m` is a trap ratio of stage 590.
(iv) `power_not_equalise_rstar`, `power_bracket_sharp`: for `n ≥ 3` and `r ≥ rstar` some positive
     start keeps a lead forever, and the equalisation boundary lies in `[1 + lam, rstar (1 − lam)]`,
     with `rstar (1 − lam) < 1 + (n − 1) lam`.

Numerically `rstar` is within 0.3% of the best one-leader trap threshold for `n = 3` (e.g. `lam = 0.3`:
2.2099 against 2.2098). Not claimed: the exact boundary for `n ≥ 3`, which is still OPEN. -/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ManyThreshold
open HoldingsFeedback (x)
open MixedGeneralLimit (gstep)
open ManyTrap (mm)

/-- The explicit trap threshold. -/
def rstar (lam m : ℝ) : ℝ := Real.log m / Real.log (m * (1 + lam) / (1 + (2 * m - 1) * lam))

/-- The local value of `r`. -/
def r0 (lam m : ℝ) : ℝ := (1 + m * lam) / (1 - lam)

/-- The trap function at the local value. -/
def hfun (lam m z : ℝ) : ℝ :=
  r0 lam m * (Real.log (z + lam * m) - Real.log (1 + lam * (m - 1) + lam * z)) - Real.log z

variable {lam m : ℝ}

theorem q_gt_one (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m) :
    1 < m * (1 + lam) / (1 + (2 * m - 1) * lam) := by
  have hd : 0 < 1 + (2 * m - 1) * lam := by nlinarith
  rw [one_lt_div hd]; nlinarith

theorem q_eq (lam m : ℝ) :
    (m + lam * m) / (1 + lam * (m - 1) + lam * m) = m * (1 + lam) / (1 + (2 * m - 1) * lam) := by
  congr 1 <;> ring

theorem hfun_one (lam m : ℝ) : hfun lam m 1 = 0 := by
  unfold hfun
  rw [show (1 : ℝ) + lam * (m - 1) + lam * 1 = 1 + lam * m by ring]
  simp

theorem hasDerivAt_hfun (hl0 : 0 < lam) (hm : 1 < m) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (hfun lam m)
      (r0 lam m * (1 / (z + lam * m) - lam * 1 / (1 + lam * (m - 1) + lam * z)) - z⁻¹) z := by
  have hA : 0 < z + lam * m := by nlinarith
  have hB : 0 < 1 + lam * (m - 1) + lam * z := by nlinarith
  have h2 := ((hasDerivAt_id' z).add_const (lam * m)).log hA.ne'
  have h3 := (((hasDerivAt_id' z).const_mul lam).const_add (1 + lam * (m - 1))).log hB.ne'
  exact ((h2.sub h3).const_mul (r0 lam m)).sub (Real.hasDerivAt_log hz.ne')

theorem deriv_identity (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m) {z : ℝ} (hz : 0 < z) :
    r0 lam m * (1 / (z + lam * m) - lam * 1 / (1 + lam * (m - 1) + lam * z)) - z⁻¹
      = lam * (z - 1) * (m + lam * m * (m - 1) - z)
        / (z * (z + lam * m) * (1 + lam * (m - 1) + lam * z)) := by
  have hA : 0 < z + lam * m := by nlinarith
  have hB : 0 < 1 + lam * (m - 1) + lam * z := by nlinarith
  have hl : (1 : ℝ) - lam ≠ 0 := by linarith
  unfold r0
  field_simp
  ring

theorem hfun_strict (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m) :
    StrictMonoOn (hfun lam m) (Set.Icc 1 m) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 m) ?_ ?_
  · intro z hz
    exact (hasDerivAt_hfun hl0 hm (lt_of_lt_of_le one_pos hz.1)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    obtain ⟨hz1, hzm⟩ := hz
    have hz0 : 0 < z := lt_trans one_pos hz1
    rw [(hasDerivAt_hfun hl0 hm hz0).deriv, deriv_identity hl0 hl1 hm hz0]
    have hA : 0 < z + lam * m := by nlinarith
    have hB : 0 < 1 + lam * (m - 1) + lam * z := by nlinarith
    have hx : 0 < lam * m * (m - 1) := mul_pos (mul_pos hl0 (by linarith)) (by linarith)
    have hf : 0 < m + lam * m * (m - 1) - z := by linarith
    exact div_pos (mul_pos (mul_pos hl0 (by linarith)) hf) (by positivity)

/-- (ii) The explicit threshold is strictly below the local value. -/
theorem rstar_lt (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m) : rstar lam m < r0 lam m := by
  have hpos := hfun_strict hl0 hl1 hm (Set.left_mem_Icc.2 hm.le) (Set.right_mem_Icc.2 hm.le) hm
  rw [hfun_one lam m] at hpos
  have hA : 0 < m + lam * m := by nlinarith
  have hB : 0 < 1 + lam * (m - 1) + lam * m := by nlinarith
  have hq := q_gt_one hl0 hl1 hm
  have hlq : 0 < Real.log (m * (1 + lam) / (1 + (2 * m - 1) * lam)) := Real.log_pos hq
  have e : Real.log (m + lam * m) - Real.log (1 + lam * (m - 1) + lam * m)
      = Real.log (m * (1 + lam) / (1 + (2 * m - 1) * lam)) := by
    rw [← Real.log_div hA.ne' hB.ne', q_eq lam m]
  unfold hfun at hpos
  rw [e] at hpos
  unfold rstar
  rw [div_lt_iff₀ hlq]
  linarith

theorem rstar_pos (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m) : 0 < rstar lam m :=
  div_pos (Real.log_pos hm) (Real.log_pos (q_gt_one hl0 hl1 hm))

/-- (iii) For `r ≥ rstar` the lead ratio `m` is a trap ratio. -/
theorem trap_of_rstar_le {r : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hm : 1 < m)
    (hr : rstar lam m ≤ r) :
    m ≤ ((m + lam * m) / (1 + lam * (m - 1) + lam * m)) ^ r := by
  rw [q_eq lam m]
  have hq := q_gt_one hl0 hl1 hm
  have hq0 : 0 < m * (1 + lam) / (1 + (2 * m - 1) * lam) := by linarith
  have hlq : 0 < Real.log (m * (1 + lam) / (1 + (2 * m - 1) * lam)) := Real.log_pos hq
  rw [← Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hq0 r), Real.log_rpow hq0]
  unfold rstar at hr
  rwa [div_le_iff₀ hlq] at hr

/-! ### (iv) Three or more households -/

variable {H : Type*} [Fintype H]

theorem mm_gt_one (hn : 2 < Fintype.card H) : 1 < mm H := by
  unfold mm
  have : (3 : ℝ) ≤ Fintype.card H := by exact_mod_cast hn
  linarith

/-- (iv) For `n ≥ 3` and `r ≥ rstar`, some positive start keeps a lead forever. -/
theorem power_not_equalise_rstar {b r : ℝ} (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hn : 2 < Fintype.card H) (L : H) (hr : rstar lam (mm H) ≤ r) :
    ∃ u : H → ℝ, (∀ k, 0 < u k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L) atTop
        (𝓝 (1 / Fintype.card H)) := by
  have hm := mm_gt_one hn
  have hr0 : 0 ≤ r := le_trans (rstar_pos hl0 hl1 hm).le hr
  exact ManyTrap.not_equalise_of_trap hb hr0 hl0 hl1 (by omega) L hm
    (trap_of_rstar_le hl0 hl1 hm hr)

/-- (iv) The sharpened bracket for `n ≥ 3`: equalisation from every start at or below
`r (1 − lam) = 1 + lam`; a persistent lead from some start at `r ≥ rstar`; and `rstar` is strictly
below the local value `(1 + (n − 1) lam)/(1 − lam)`. -/
theorem power_bracket_sharp [Nonempty H] {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hn : 2 < Fintype.card H) :
    (r * (1 - lam) ≤ 1 + lam → ∀ u : H → ℝ, (∀ k, 0 < u k) → ∀ i : H,
      Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) i) atTop
        (𝓝 (1 / Fintype.card H))) ∧
    (rstar lam (mm H) ≤ r → ∀ L : H, ∃ u : H → ℝ, (∀ k, 0 < u k) ∧
      ¬ Tendsto (fun t => x ((gstep (fun k => (b * k) ^ r) lam)^[t] u) L) atTop
        (𝓝 (1 / Fintype.card H))) ∧
    rstar lam (mm H) < (1 + mm H * lam) / (1 - lam) :=
  ⟨(ManyTrap.power_bracket hb hr hl0 hl1).1,
    fun h L => power_not_equalise_rstar hb hl0 hl1 hn L h,
    rstar_lt hl0 hl1 (mm_gt_one hn)⟩

end ManyThreshold

end

#print axioms ManyThreshold.q_gt_one
#print axioms ManyThreshold.q_eq
#print axioms ManyThreshold.hfun_one
#print axioms ManyThreshold.hasDerivAt_hfun
#print axioms ManyThreshold.deriv_identity
#print axioms ManyThreshold.hfun_strict
#print axioms ManyThreshold.rstar_lt
#print axioms ManyThreshold.rstar_pos
#print axioms ManyThreshold.trap_of_rstar_le
#print axioms ManyThreshold.mm_gt_one
#print axioms ManyThreshold.power_not_equalise_rstar
#print axioms ManyThreshold.power_bracket_sharp
