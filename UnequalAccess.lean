import Mathlib

/-!
# Stage 362: unequal access to new units

New units are issued at rate `g`. A household that is *excluded* from pro rata issuance (it
cannot buy or receive the pro rata part) still receives the equal part `σ c` if the equal part
is universal.

* `excluded_next`: the excluded household's share evolves as `y ↦ (y + g σ c) / (1 + g)`.
* `excluded_dev`: after `n` periods its share is `σ c + (1 + g)⁻¹ ^ n (y0 − σ c)`.
* `excluded_tends`: for `g > 0` it converges to exactly `σ c`.
* `no_access_dilution`: with no equal part (`σ = 0`) its share is `y0 / (1 + g) ^ n`, which
  tends to zero: full exclusion means full dilution.
* `floor_needs`: a long-run floor of `f` for an excluded household requires and is delivered
  by `σ c ≥ f`; with `c = 1 / N` this is `σ ≥ N f`.
* `floor_example`: `N = 100` households and a floor of half the equal share (`f = 1/200`)
  needs `σ ≥ 1/2`.

Reading: universal equal issuance is what protects households shut out of the market for new
units; without it they are diluted to nothing, with it their share converges to `σ / N`.
-/

noncomputable section

open Filter Topology

namespace UnequalAccess

def excl (g σ c y : ℝ) : ℝ := (y + g * σ * c) / (1 + g)

def path (g σ c y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | n + 1 => excl g σ c (path g σ c y0 n)

theorem excluded_next (g σ c y : ℝ) (hg : 1 + g ≠ 0) :
    excl g σ c y - σ * c = (1 + g)⁻¹ * (y - σ * c) := by
  unfold excl
  field_simp
  ring

theorem excluded_dev (g σ c y0 : ℝ) (hg : 1 + g ≠ 0) (n : ℕ) :
    path g σ c y0 n = σ * c + (1 + g)⁻¹ ^ n * (y0 - σ * c) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    show excl g σ c (path g σ c y0 n) = _
    have := excluded_next g σ c (path g σ c y0 n) hg
    rw [ih] at this ⊢
    rw [pow_succ]
    linarith [this]

theorem excluded_tends (g σ c y0 : ℝ) (hg : 0 < g) :
    Tendsto (path g σ c y0) atTop (𝓝 (σ * c)) := by
  have h0 : 0 ≤ (1 + g)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (1 + g)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (y0 - σ * c)
  rw [zero_mul] at h
  have h2 := (tendsto_const_nhds (x := σ * c)).add h
  rw [add_zero] at h2
  have e : path g σ c y0 = fun n => σ * c + (1 + g)⁻¹ ^ n * (y0 - σ * c) :=
    funext fun n => excluded_dev g σ c y0 (by linarith) n
  rw [e]
  exact h2

/-- **Full exclusion means full dilution.** -/
theorem no_access_dilution (g c y0 : ℝ) (hg : 0 < g) (n : ℕ) :
    path g 0 c y0 n = y0 / (1 + g) ^ n := by
  rw [excluded_dev g 0 c y0 (by linarith) n, inv_pow]
  ring

theorem no_access_vanishes (g c y0 : ℝ) (hg : 0 < g) :
    Tendsto (path g 0 c y0) atTop (𝓝 0) := by
  have := excluded_tends g 0 c y0 hg
  rwa [zero_mul] at this

/-- **The floor an excluded household reaches** is `σ c`: any floor `f < σ c` is eventually
exceeded, and the long-run share is at most `σ c`, so `σ c ≥ f` is necessary. -/
theorem floor_needs (g σ c y0 f : ℝ) (hg : 0 < g) :
    (f < σ * c → ∀ᶠ n in atTop, f < path g σ c y0 n) ∧
    (σ * c < f → ∀ᶠ n in atTop, path g σ c y0 n < f) :=
  ⟨fun h => (excluded_tends g σ c y0 hg).eventually (lt_mem_nhds h),
   fun h => (excluded_tends g σ c y0 hg).eventually (gt_mem_nhds h)⟩

theorem floor_per_household (σ N f : ℝ) (hN : 0 < N) : f ≤ σ * (1 / N) ↔ N * f ≤ σ := by
  rw [mul_one_div, le_div_iff₀ hN, mul_comm]

theorem floor_example : (100:ℝ) * (1 / 200) = 1 / 2 := by norm_num

end UnequalAccess

end

#print axioms UnequalAccess.excluded_next
#print axioms UnequalAccess.excluded_dev
#print axioms UnequalAccess.excluded_tends
#print axioms UnequalAccess.no_access_dilution
#print axioms UnequalAccess.no_access_vanishes
#print axioms UnequalAccess.floor_needs
#print axioms UnequalAccess.floor_per_household
#print axioms UnequalAccess.floor_example
