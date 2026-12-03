import TradeConvergence

/-! Stage 472 (draft): exact long-run ownership under secondary trading.

Stage 441 bounded the distance of a share from `1/n` by `ρ^t·(initial) + Eρ/(1−ρ)` when trade
moves the share by at most `E` per date. Whether shares converge EXACTLY to `1/n` under
persistent trade was open. Write `e_t` for the change in the share caused by date-`t` trade
and `d_t = x_t − 1/n`; the stage-435 law gives `d_{t+1} = ρ_t (d_t + e_t)`.

(i) `vanishing_trade`: with `lam < 1` and issuance rates `γ_t ≥ g0 > 0`, if `e_t → 0` then
    `x_t → 1/n`. Trade may last forever; only its size must shrink.
(ii) `grow_vanishing_trade`: the same for the actual shares of the stage-439 growing economy.
(iii) `constant_trade_limit`: with a constant rate `γ > 0` and constant trade `e`, shares
     converge to `1/n + ρ·e/(1−ρ)`;
(iv) `constant_trade_misses`: if `e ≠ 0` that limit is not `1/n`. So persistent trade of a
     fixed size moves the long-run share away from equality by exactly `ρe/(1−ρ)` (the
     stage-441 bound is attained).
(v) `exact_iff`: with a constant rate `γ > 0` and `0 ≤ lam < 1`, `x_t → 1/n` if and only if
    `e_t → 0`.

Not proved: whether real secondary trade vanishes. That depends on household behaviour,
which this file does not model. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace TradeLimit
open ShareConvergence GrowingState CanonicalState TradeConvergence

theorem vanishing_trade (γ e y : ℕ → ℝ) {g0 lam n : ℝ} (hg0 : 0 < g0)
    (hγ : ∀ t, g0 ≤ γ t) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : n ≠ 0)
    (hy : ∀ t, y (t + 1) = step (γ t) lam n (y t + e t))
    (he : Tendsto e atTop (𝓝 0)) : Tendsto y atTop (𝓝 (1 / n)) := by
  have hr0 : 0 ≤ rho g0 lam := rho_nonneg hg0.le hl0
  have hr1 : rho g0 lam < 1 := rho_lt_one hg0 hl1
  have h1r : 0 < 1 - rho g0 lam := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - rho g0 lam) / 2 := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 he _ hδ
  have hpow : Tendsto (fun s : ℕ => rho g0 lam ^ s * |y T - 1 / n|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |y T - 1 / n|
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hpow (ε / 2) (by linarith)
  refine ⟨T + M, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
  have hb := perturbed_bound (fun s => γ (T + s)) (fun s => e (T + s)) (fun s => y (T + s))
    hg0 (fun s => hγ _) hl0 hl1 hn (fun s => hy (T + s)) (E := ε * (1 - rho g0 lam) / 2)
    (fun s => by
      have := hT (T + s) (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le) s
  simp only [Nat.add_zero] at hb
  have hMs := hM s (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMs
  rw [Real.dist_eq]
  have hE' : ε * (1 - rho g0 lam) / 2 * rho g0 lam / (1 - rho g0 lam) ≤ ε / 2 := by
    rw [div_le_iff₀ h1r]
    nlinarith [mul_le_mul_of_nonneg_left hr1.le (mul_nonneg hε.le h1r.le)]
  linarith

theorem constant_trade_limit (y : ℕ → ℝ) {γ e lam n : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hn : n ≠ 0) (hy : ∀ t, y (t + 1) = step γ lam n (y t + e)) :
    Tendsto y atTop (𝓝 (1 / n + rho γ lam * (e / (1 - rho γ lam)))) := by
  have hr1 : rho γ lam < 1 := rho_lt_one hγ hl1
  have h1r : 1 - rho γ lam ≠ 0 := by linarith
  set c := 1 / n + rho γ lam * (e / (1 - rho γ lam)) with hc
  have hk : e / (1 - rho γ lam) * (1 - rho γ lam) = e := div_mul_cancel₀ e h1r
  have key : ∀ t, y t - c = rho γ lam ^ t * (y 0 - c) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := step_dev (x := y t + e) hγ.le hn (lam := lam)
      have h1 : y (t + 1) - c = rho γ lam * (y t - c) := by
        rw [hy t, hc, show step γ lam n (y t + e) - (1 / n + rho γ lam * (e / (1 - rho γ lam)))
          = (step γ lam n (y t + e) - 1 / n) - rho γ lam * (e / (1 - rho γ lam)) by ring, hs]
        linear_combination (-(rho γ lam)) * hk
      rw [h1, ih]; ring
  have hy' : y = fun t => c + rho γ lam ^ t * (y 0 - c) := by
    funext t; linarith [key t]
  rw [hy']
  have hr0 : 0 ≤ rho γ lam := rho_nonneg hγ.le hl0
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (y 0 - c)).const_add c

theorem constant_trade_misses {γ e lam n : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (he : e ≠ 0) : 1 / n + rho γ lam * (e / (1 - rho γ lam)) ≠ 1 / n := by
  have hr1 : rho γ lam < 1 := rho_lt_one hγ hl1
  have hr0 : 0 < rho γ lam := by unfold rho; positivity
  intro h
  have : rho γ lam * (e / (1 - rho γ lam)) = 0 := by linarith
  exact mul_ne_zero hr0.ne' (div_ne_zero he (by linarith)) this

theorem exact_iff (γ0 : ℝ) (e y : ℕ → ℝ) {lam n : ℝ} (hγ : 0 < γ0) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hn : n ≠ 0) (hy : ∀ t, y (t + 1) = step γ0 lam n (y t + e t)) :
    Tendsto y atTop (𝓝 (1 / n)) ↔ Tendsto e atTop (𝓝 0) := by
  constructor
  · intro hlim
    have hr0 : 0 < rho γ0 lam := by unfold rho; positivity
    have hfe : e = fun t => (y (t + 1) - 1 / n) / rho γ0 lam - (y t - 1 / n) := by
      funext t
      have hs := step_dev (x := y t + e t) hγ.le hn (lam := lam)
      rw [hy t, hs, mul_div_cancel_left₀ _ hr0.ne']
      ring
    have hy1 : Tendsto (fun t => y (t + 1)) atTop (𝓝 (1 / n)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h := ((hy1.sub_const (1 / n)).div_const (rho γ0 lam)).sub (hlim.sub_const (1 / n))
    rw [show (1 / n - 1 / n) / rho γ0 lam - (1 / n - 1 / n) = 0 by ring] at h
    rw [hfe]
    exact h
  · exact vanishing_trade (fun _ => γ0) e y hγ (fun _ => le_rfl) hl0 hl1 hn hy

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H]

theorem grow_vanishing_trade (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam : ℝ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (x : ℕ → Inputs H J S) (g0 : GState H J) (j : J) (i : H)
    {g0' : ℝ} (hg0 : 0 < g0') (hg : ∀ t, g0' ≤ γ t) (hlt : lam < 1)
    (he : Tendsto (fun t => sh (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t)) j i
      - sh (grow γ hγ lam hl0 hl1 x g0 t) j i) atTop (𝓝 0)) :
    Tendsto (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) atTop
      (𝓝 (1 / Fintype.card H)) := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  exact vanishing_trade γ
    (fun t => sh (mstep (x t) (grow γ hγ lam hl0 hl1 x g0 t)) j i
      - sh (grow γ hγ lam hl0 hl1 x g0 t) j i)
    (fun t => sh (grow γ hγ lam hl0 hl1 x g0 t) j i) hg0 hg hl0 hlt hn
    (fun t => by
      simp only [add_sub_cancel]
      exact grow_share γ hγ lam hl0 hl1 x g0 t j i) he

end TradeLimit

end

#print axioms TradeLimit.vanishing_trade
#print axioms TradeLimit.constant_trade_limit
#print axioms TradeLimit.constant_trade_misses
#print axioms TradeLimit.exact_iff
#print axioms TradeLimit.grow_vanishing_trade
