import GovernanceWelfare

/-! Stage 435: long-run ownership dynamics under mixed distribution rules.

Each period new ownership units equal to a fraction `γ t > 0` of outstanding units are issued
from reinvested payouts. A fraction `lam` of the new units is allocated pro rata to existing
holdings (ownership-rights rule) and `1 − lam` equally across the `n` households (equalizing
rule, stage 432). A household's share then moves as

  `x' = (x + γ (lam x + (1 − lam)/n)) / (1 + γ)`.

The issuance rate `γ t` may depend on the realized shock path (good years more, bad years less);
only a positive lower bound `g0` is assumed.

(i) `step_dev`: the deviation from the equal share contracts by `ρ(γ) = (1 + γ lam)/(1 + γ)`.
(ii) `step_sum`: shares still sum to 1.
(iii) `path_dev_bound`: on EVERY issuance path with `γ t ≥ g0`, `|x_t − 1/n| ≤ ρ(g0)^t |x_0 − 1/n|`.
(iv) `converges`: if `lam < 1`, every household's share converges to `1/n` (no permanent
     concentration or exclusion), geometrically.
(v) `pro_rata_fixed`: if `lam = 1` (pure ownership rights), shares never move: the initial
    distribution, however concentrated, persists forever.
(vi) `entry`: with `lam < 1` a household holding nothing gains a positive share after one period.

Trade-off with stage 432: a smaller `lam` gives faster convergence but a weaker reward for stake.
Not modeled: households changing contributions in response to `lam`. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace ShareConvergence

def step (γ lam n x : ℝ) : ℝ := (x + γ * (lam * x + (1 - lam) / n)) / (1 + γ)

def rho (γ lam : ℝ) : ℝ := (1 + γ * lam) / (1 + γ)

theorem step_dev {γ lam n x : ℝ} (hγ : 0 ≤ γ) (hn : n ≠ 0) :
    step γ lam n x - 1 / n = rho γ lam * (x - 1 / n) := by
  have : (1 + γ) ≠ 0 := by linarith
  unfold step rho; field_simp; ring

theorem step_sum {H : Type*} [Fintype H] [Nonempty H] {γ lam : ℝ} (hγ : 0 ≤ γ)
    (x : H → ℝ) (hx : ∑ i, x i = 1) :
    ∑ i, step γ lam (Fintype.card H) (x i) = 1 := by
  have hn : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (1 + γ) ≠ 0 := by linarith
  unfold step
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem rho_nonneg {γ lam : ℝ} (hγ : 0 ≤ γ) (hl : 0 ≤ lam) : 0 ≤ rho γ lam :=
  div_nonneg (by nlinarith) (by linarith)

theorem rho_lt_one {γ lam : ℝ} (hγ : 0 < γ) (hl : lam < 1) : rho γ lam < 1 := by
  unfold rho; rw [div_lt_one (by linarith)]; nlinarith

theorem rho_anti {γ g0 lam : ℝ} (hg0 : 0 ≤ g0) (hγ : g0 ≤ γ) (hl : lam ≤ 1) :
    rho γ lam ≤ rho g0 lam := by
  unfold rho
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Share path under an issuance-rate path `γ`. -/
def path (γ : ℕ → ℝ) (lam n x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => step (γ t) lam n (path γ lam n x0 t)

theorem path_dev_bound (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0) (hγ : ∀ t, g0 ≤ γ t)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hn : n ≠ 0) :
    ∀ t, |path γ lam n x0 t - 1 / n| ≤ rho g0 lam ^ t * |x0 - 1 / n|
  | 0 => by simp [path]
  | t + 1 => by
    have ih := path_dev_bound γ (x0 := x0) hg0 hγ hl0 hl1 hn t
    have hγt : 0 ≤ γ t := hg0.le.trans (hγ t)
    show |step (γ t) lam n (path γ lam n x0 t) - 1 / n| ≤ _
    rw [step_dev hγt hn, abs_mul, abs_of_nonneg (rho_nonneg hγt hl0), pow_succ]
    have hr := rho_anti hg0.le (hγ t) hl1
    have hr0 := rho_nonneg hg0.le hl0
    calc rho (γ t) lam * |path γ lam n x0 t - 1 / n|
        ≤ rho g0 lam * (rho g0 lam ^ t * |x0 - 1 / n|) :=
          mul_le_mul hr ih (abs_nonneg _) hr0
      _ = _ := by ring

theorem converges (γ : ℕ → ℝ) {g0 lam n x0 : ℝ} (hg0 : 0 < g0) (hγ : ∀ t, g0 ≤ γ t)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hn : n ≠ 0) :
    Tendsto (path γ lam n x0) atTop (𝓝 (1 / n)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℕ => rho g0 lam ^ t * |x0 - 1 / n|) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (rho_nonneg hg0.le hl0) (rho_lt_one hg0 hl1)
    simpa using this.mul_const |x0 - 1 / n|
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
  rw [Real.norm_eq_abs]
  exact path_dev_bound γ hg0 hγ hl0 hl1.le hn t

theorem pro_rata_fixed (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (n x0 : ℝ) :
    ∀ t, path γ 1 n x0 t = x0
  | 0 => rfl
  | t + 1 => by
    show step (γ t) 1 n (path γ 1 n x0 t) = x0
    rw [pro_rata_fixed γ hγ n x0 t]
    have : (1 + γ t) ≠ 0 := by linarith [hγ t]
    unfold step; field_simp; ring

theorem entry {γ lam n : ℝ} (hγ : 0 < γ) (hl : lam < 1) (hn : 0 < n) :
    0 < step γ lam n 0 := by
  unfold step
  apply div_pos _ (by linarith)
  have : 0 < (1 - lam) / n := div_pos (by linarith) hn
  nlinarith


/-- Witness (Stage 435): `converges` with issuance rate `γ = 1` at every
date, mixed rule `lam = 1 / 2`, `n = 3` households and initial share
`1 / 2`: the share converges to the equal share `1 / 3`. -/
theorem stage435_witness_converges :
    Tendsto (path (fun _ : ℕ => (1 : ℝ)) ((1 : ℝ) / 2) (3 : ℝ) ((1 : ℝ) / 2))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
  exact converges (fun _ : ℕ => (1 : ℝ)) (g0 := (1 : ℝ) / 2) (by norm_num)
    (fun _ : ℕ => by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE (Stage 435): dropping the named hypothesis `hl1`
(`lam < 1`) of `converges` in the same model: under pure pro rata
`lam = 1` the share stays at `1 / 2` forever and does not converge to
`1 / 3`. -/
theorem stage435_negative_drop_lam_lt_one :
    ¬ Tendsto (path (fun _ : ℕ => (1 : ℝ)) (1 : ℝ) (3 : ℝ) ((1 : ℝ) / 2))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
  intro hlim
  have hpath : ∀ t : ℕ,
      path (fun _ : ℕ => (1 : ℝ)) (1 : ℝ) (3 : ℝ) ((1 : ℝ) / 2) t = 1 / 2 :=
    pro_rata_fixed (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => by norm_num) (3 : ℝ)
      ((1 : ℝ) / 2)
  have hconst : Tendsto (path (fun _ : ℕ => (1 : ℝ)) (1 : ℝ) (3 : ℝ) ((1 : ℝ) / 2))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
    rw [funext hpath]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hconst
  norm_num at heq

end ShareConvergence

#print axioms ShareConvergence.step_dev
#print axioms ShareConvergence.step_sum
#print axioms ShareConvergence.rho_lt_one
#print axioms ShareConvergence.rho_anti
#print axioms ShareConvergence.path_dev_bound
#print axioms ShareConvergence.converges
#print axioms ShareConvergence.pro_rata_fixed
#print axioms ShareConvergence.entry
#print axioms ShareConvergence.stage435_witness_converges
#print axioms ShareConvergence.stage435_negative_drop_lam_lt_one
