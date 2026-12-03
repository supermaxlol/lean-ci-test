import BoundedMixedLimit

/-! Stage 485 (draft): mixed payout does not always equalise under strongly convex costs.

Stage 479 proved that under the mixed payout rule (each household keeps the fraction
`k = lam + (1 − lam)·x` of its own contribution's output) power costs with response
`g(k) = (bk)^r`, `r ≥ 1`, equalise shares when `lam (lam^{−r} − 1) < 1`. The case
`lam (lam^{−r} − 1) ≥ 1` was open. Here it is shown that equalisation can fail there.

(i) `ratio_invariant`: two households. Suppose `g ≥ 0` and, whenever shares satisfy
    `ρ x_0 ≤ x_1` with `x_0 + x_1 = 1`, the responses satisfy `ρ g(k_0) ≤ g(k_1)`. Then
    `ρ w_0 ≤ w_1` is preserved by every date of the dynamic.
(ii) `trap_condition`: with `g(k) = k^4` (`r = 4`, `b = 1`; `k^4 = k^(4:ℝ)` for `k ≥ 0`,
     `rpow_four`) and `lam = 1/10`, the hypothesis of (i) holds with `ρ = 2`. Here
     `lam (lam^{−r} − 1) = 999.9 ≥ 1`, so this is the region stage 479 left open.
(iii) `trap_share`, `trap_not_equalise`: starting from `u_1 ≥ 2u_0`, the larger household
      keeps a share of at least `2/3` at every date, so the shares do not converge to `1/2`.

So the stage-479 condition cannot simply be dropped: with strongly convex costs and a small
equal-sharing weight, an initial lead persists. Not proved: the exact boundary between
equalisation and persistence (a local calculation suggests `r(1 − lam) = 1 + (n − 1) lam`);
convergence of shares to an unequal limit. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace PowerTrap
open HoldingsFeedback MixedGeneralLimit

theorem share_sum {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k) : x w 0 + x w 1 = 1 := by
  have hN : 0 < w 0 + w 1 := by linarith [hpos 0, hpos 1]
  unfold x; rw [Fin.sum_univ_two, ← add_div, div_self hN.ne']

theorem share_ratio {w : Fin 2 → ℝ} (hpos : ∀ k, 0 < w k) {ρ : ℝ} (h : ρ * w 0 ≤ w 1) :
    ρ * x w 0 ≤ x w 1 := by
  have hN : 0 < w 0 + w 1 := by linarith [hpos 0, hpos 1]
  unfold x; rw [Fin.sum_univ_two, mul_div_assoc', div_le_div_iff_of_pos_right hN]; exact h

/-- (i) The ratio bound is invariant. -/
theorem ratio_invariant {g : ℝ → ℝ} {lam ρ : ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hg : ∀ x0 x1 : ℝ, 0 ≤ x0 → 0 ≤ x1 → x0 + x1 = 1 → ρ * x0 ≤ x1 →
      ρ * g (kf lam x0) ≤ g (kf lam x1))
    {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) (h : ρ * u 0 ≤ u 1) (t : ℕ) :
    (∀ k, 0 < (gstep g lam)^[t] u k) ∧ ρ * (gstep g lam)^[t] u 0 ≤ (gstep g lam)^[t] u 1 := by
  induction t with
  | zero => exact ⟨hpos, h⟩
  | succ t ih =>
    obtain ⟨hp, hr⟩ := ih
    rw [Function.iterate_succ_apply']
    set w := (gstep g lam)^[t] u
    have hN : 0 < w 0 + w 1 := by linarith [hp 0, hp 1]
    have hx0 : 0 ≤ x w 0 := div_nonneg (hp 0).le (by rw [Fin.sum_univ_two]; exact hN.le)
    have hx1 : 0 ≤ x w 1 := div_nonneg (hp 1).le (by rw [Fin.sum_univ_two]; exact hN.le)
    refine ⟨fun k => ?_, ?_⟩
    · unfold gstep; linarith [hp k, hg0 (kf lam (x w k))]
    · have := hg _ _ hx0 hx1 (share_sum hp) (share_ratio hp hr)
      unfold gstep; nlinarith

theorem rpow_four {k : ℝ} : k ^ (4 : ℝ) = k ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The open region of stage 479: `lam (lam^{−r} − 1) ≥ 1` at `lam = 1/10`, `r = 4`. -/
theorem in_open_region : (1 : ℝ) ≤ (1 / 10) * ((1 / 10 : ℝ) ^ (-(4 : ℝ)) - 1) := by
  rw [Real.rpow_neg (by norm_num), rpow_four]; norm_num

/-- (ii) The trap condition for `g(k) = k^4`, `lam = 1/10`, `ρ = 2`. -/
theorem trap_condition (x0 x1 : ℝ) (h0 : 0 ≤ x0) (_h1 : 0 ≤ x1) (hs : x0 + x1 = 1)
    (hr : 2 * x0 ≤ x1) :
    2 * (kf (1 / 10) x0) ^ 4 ≤ (kf (1 / 10) x1) ^ 4 := by
  unfold kf
  have ha0 : 0 ≤ 1 / 10 + (1 - 1 / 10) * x0 := by positivity
  have ha : 1 / 10 + (1 - 1 / 10) * x0 ≤ 4 / 10 := by nlinarith
  have hc : 7 / 10 ≤ 1 / 10 + (1 - 1 / 10) * x1 := by nlinarith
  have e1 := pow_le_pow_left₀ ha0 ha 4
  have e2 := pow_le_pow_left₀ (by norm_num) hc 4
  norm_num at e1 e2 ⊢
  linarith

/-- (iii) The larger household keeps at least two thirds at every date. -/
theorem trap_share {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) (h : 2 * u 0 ≤ u 1) (t : ℕ) :
    2 / 3 ≤ x ((gstep (fun k => k ^ 4) (1 / 10))^[t] u) 1 := by
  obtain ⟨hp, hr⟩ := ratio_invariant (g := fun k => k ^ 4) (lam := 1 / 10) (ρ := 2)
    (fun a => by positivity) (fun x0 x1 h0 h1 hs hr => trap_condition x0 x1 h0 h1 hs hr)
    hpos h t
  set w := (gstep (fun k : ℝ => k ^ 4) (1 / 10))^[t] u
  have hN : 0 < w 0 + w 1 := by linarith [hp 0, hp 1]
  unfold x; rw [Fin.sum_univ_two, le_div_iff₀ hN]; linarith

/-- (iii) So shares do not converge to `1/2`. -/
theorem trap_not_equalise {u : Fin 2 → ℝ} (hpos : ∀ k, 0 < u k) (h : 2 * u 0 ≤ u 1) :
    ¬ Tendsto (fun t => x ((gstep (fun k => k ^ 4) (1 / 10))^[t] u) 1) atTop (𝓝 (1 / 2)) := by
  intro hT
  have := ge_of_tendsto hT (Eventually.of_forall fun t => trap_share hpos h t)
  norm_num at this

end PowerTrap

end

#print axioms PowerTrap.ratio_invariant
#print axioms PowerTrap.rpow_four
#print axioms PowerTrap.in_open_region
#print axioms PowerTrap.trap_condition
#print axioms PowerTrap.trap_share
#print axioms PowerTrap.trap_not_equalise
