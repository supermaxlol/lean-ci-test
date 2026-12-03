import Mathlib

/-!
# Stage 356: heterogeneous patience — the issuance rule decides long-run concentration

Stage 263 had a common saving rate. Here household `h` saves the fraction `β h` of wealth
(the infinite-horizon log rule with its own patience). With total units fixed in a period, the
market for units clears when the gross return is `1 / ∑ β k x k`, so after trade household
`h` holds the share

  `post β x h = β h * x h / ∑ k, β k * x k`.

New units are then issued at rate `g`: a fraction `σ` equally (share `c` each, `N c = 1`),
the rest pro rata (`next`, as in stage 263).

* `post_sum`, `step_sum`: shares keep summing to one.
* `pro_rata_closed`: with `σ = 0` the share after `n` periods is
  `β h ^ n * x0 h / ∑ k, β k ^ n * x0 k`.
* `less_patient_vanishes`: with `σ = 0`, a household less patient than some owner has
  share at most `(β k / β h) ^ n * x0 k / x0 h`, so its share tends to zero.
* `most_patient_takes_all`: if `h` is strictly the most patient and owns something, its
  share tends to one: pro rata issuance ends in complete concentration.
* `equal_floor`: with `σ > 0`, after one period every household holds at least
  `g σ c / (1 + g)`, whatever the patience profile, forever.
* `equal_cap`: hence no household ever holds more than `1 − (N − 1) g σ c / (1 + g)`.

Reading: under different patience, pro rata issuance concentrates ownership in the most
patient household without limit; any positive equal-issuance fraction guarantees a floor for
every household that no difference in patience can erode.
-/

noncomputable section

open Finset BigOperators Filter Topology

namespace PatienceConcentration

variable {H : Type*} [Fintype H]

/-- Share after trade when household `h` saves the fraction `β h` of wealth. -/
def post (β x : H → ℝ) (h : H) : ℝ := β h * x h / ∑ k, β k * x k

/-- Issuance: a fraction `σ` of new units equally, the rest pro rata (stage 263). -/
def next (g σ c y : ℝ) : ℝ := (y + g * (σ * c + (1 - σ) * y)) / (1 + g)

def step (g σ c : ℝ) (β x : H → ℝ) (h : H) : ℝ := next g σ c (post β x h)

def path (g σ c : ℝ) (β x0 : H → ℝ) : ℕ → H → ℝ
  | 0 => x0
  | n + 1 => step g σ c β (path g σ c β x0 n)

theorem post_sum (β x : H → ℝ) (hs : ∑ k, β k * x k ≠ 0) : ∑ h, post β x h = 1 := by
  unfold post
  rw [← Finset.sum_div, div_self hs]

theorem post_nonneg (β x : H → ℝ) (hβ : ∀ h, 0 ≤ β h) (hx : ∀ h, 0 ≤ x h) (h : H) :
    0 ≤ post β x h :=
  div_nonneg (mul_nonneg (hβ h) (hx h))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hβ k) (hx k))

theorem next_sum (g σ c : ℝ) (y : H → ℝ) (hg : 1 + g ≠ 0) (hc : (Fintype.card H : ℝ) * c = 1)
    (hy : ∑ h, y h = 1) : ∑ h, next g σ c (y h) = 1 := by
  unfold next
  rw [← Finset.sum_div, div_eq_one_iff_eq hg]
  have e : ∑ h, (y h + g * (σ * c + (1 - σ) * y h)) =
      (1 + g * (1 - σ)) * (∑ h, y h) + g * σ * ((Fintype.card H : ℝ) * c) := by
    have hh : ∀ h, y h + g * (σ * c + (1 - σ) * y h) = (1 + g * (1 - σ)) * y h + g * σ * c :=
      fun h => by ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [e, hy, hc]
  ring

theorem step_sum (g σ c : ℝ) (β x : H → ℝ) (hg : 1 + g ≠ 0)
    (hc : (Fintype.card H : ℝ) * c = 1) (hs : ∑ k, β k * x k ≠ 0) :
    ∑ h, step g σ c β x h = 1 :=
  next_sum g σ c _ hg hc (post_sum β x hs)

theorem next_zero (g c y : ℝ) (hg : 1 + g ≠ 0) : next g 0 c y = y := by
  unfold next
  rw [div_eq_iff hg]
  ring

/-- Normaliser of the pro rata path. -/
def S (β x0 : H → ℝ) (n : ℕ) : ℝ := ∑ k, β k ^ n * x0 k

theorem S_pos (β x0 : H → ℝ) (hβ : ∀ h, 0 < β h) (hx : ∀ h, 0 ≤ x0 h) (h : H)
    (hh : 0 < x0 h) (n : ℕ) : 0 < S β x0 n := by
  unfold S
  calc (0:ℝ) < β h ^ n * x0 h := mul_pos (pow_pos (hβ h) n) hh
    _ ≤ ∑ k, β k ^ n * x0 k :=
      Finset.single_le_sum (f := fun k => β k ^ n * x0 k)
        (fun k _ => mul_nonneg (pow_pos (hβ k) n).le (hx k)) (Finset.mem_univ h)

/-- **Closed form under pro rata issuance.** -/
theorem pro_rata_closed (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0) (hβ : ∀ h, 0 < β h)
    (hx : ∀ h, 0 ≤ x0 h) (h0 : H) (hh0 : 0 < x0 h0) (hsum : ∑ k, x0 k = 1) (n : ℕ) :
    path g 0 c β x0 n = fun h => β h ^ n * x0 h / S β x0 n := by
  induction n with
  | zero =>
    funext h
    simp [path, S, hsum]
  | succ n ih =>
    funext h
    show step g 0 c β (path g 0 c β x0 n) h = _
    rw [step, next_zero g c _ hg, ih]
    have hS := (S_pos β x0 hβ hx h0 hh0 n).ne'
    unfold post
    have e : ∑ k, β k * (β k ^ n * x0 k / S β x0 n) = S β x0 (n + 1) / S β x0 n := by
      unfold S
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have hS1 := (S_pos β x0 hβ hx h0 hh0 (n + 1)).ne'
    field_simp
    ring

/-- **A less patient household is diluted geometrically.** -/
theorem less_patient_bound (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0) (hβ : ∀ h, 0 < β h)
    (hx : ∀ h, 0 ≤ x0 h) (hsum : ∑ k, x0 k = 1) (h k : H) (hh : 0 < x0 h) (n : ℕ) :
    path g 0 c β x0 n k ≤ (β k / β h) ^ n * (x0 k / x0 h) := by
  rw [pro_rata_closed g c β x0 hg hβ hx h hh hsum n]
  have hS := S_pos β x0 hβ hx h hh n
  have hle : β h ^ n * x0 h ≤ S β x0 n :=
    Finset.single_le_sum (f := fun k => β k ^ n * x0 k)
      (fun k _ => mul_nonneg (pow_pos (hβ k) n).le (hx k)) (Finset.mem_univ h)
  have hpos : 0 < β h ^ n * x0 h := mul_pos (pow_pos (hβ h) n) hh
  rw [div_pow, div_le_iff₀ hS]
  have hbn : β h ^ n ≠ 0 := (pow_pos (hβ h) n).ne'
  calc β k ^ n * x0 k = β k ^ n / β h ^ n * (x0 k / x0 h) * (β h ^ n * x0 h) := by
        field_simp
    _ ≤ β k ^ n / β h ^ n * (x0 k / x0 h) * S β x0 n := by
        apply mul_le_mul_of_nonneg_left hle
        exact mul_nonneg (div_nonneg (pow_pos (hβ k) n).le (pow_pos (hβ h) n).le)
          (div_nonneg (hx k) hh.le)

theorem path_nonneg (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0) (hβ : ∀ h, 0 < β h)
    (hx : ∀ h, 0 ≤ x0 h) (hsum : ∑ k, x0 k = 1) (h0 : H) (hh0 : 0 < x0 h0) (n : ℕ) (k : H) :
    0 ≤ path g 0 c β x0 n k := by
  rw [pro_rata_closed g c β x0 hg hβ hx h0 hh0 hsum n]
  exact div_nonneg (mul_nonneg (pow_pos (hβ k) n).le (hx k))
    (S_pos β x0 hβ hx h0 hh0 n).le

/-- **Pro rata issuance: the less patient household's share tends to zero.** -/
theorem less_patient_vanishes (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0)
    (hβ : ∀ h, 0 < β h) (hx : ∀ h, 0 ≤ x0 h) (hsum : ∑ k, x0 k = 1) (h k : H)
    (hh : 0 < x0 h) (hlt : β k < β h) :
    Tendsto (fun n => path g 0 c β x0 n k) atTop (𝓝 0) := by
  have hr0 : 0 ≤ β k / β h := div_nonneg (hβ k).le (hβ h).le
  have hr1 : β k / β h < 1 := (div_lt_one (hβ h)).2 hlt
  have hup : Tendsto (fun n => (β k / β h) ^ n * (x0 k / x0 h)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (x0 k / x0 h)
    rwa [zero_mul] at this
  exact squeeze_zero (fun n => path_nonneg g c β x0 hg hβ hx hsum h hh n k)
    (fun n => less_patient_bound g c β x0 hg hβ hx hsum h k hh n) hup

theorem path_sum (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0) (hβ : ∀ h, 0 < β h)
    (hx : ∀ h, 0 ≤ x0 h) (hsum : ∑ k, x0 k = 1) (h0 : H) (hh0 : 0 < x0 h0) (n : ℕ) :
    ∑ k, path g 0 c β x0 n k = 1 := by
  rw [pro_rata_closed g c β x0 hg hβ hx h0 hh0 hsum n, ← Finset.sum_div]
  exact div_self (S_pos β x0 hβ hx h0 hh0 n).ne'

/-- **Pro rata issuance ends in complete concentration** in the strictly most patient owner. -/
theorem most_patient_takes_all [DecidableEq H] (g c : ℝ) (β x0 : H → ℝ) (hg : 1 + g ≠ 0)
    (hβ : ∀ h, 0 < β h) (hx : ∀ h, 0 ≤ x0 h) (hsum : ∑ k, x0 k = 1) (h : H)
    (hh : 0 < x0 h) (htop : ∀ k, k ≠ h → β k < β h) :
    Tendsto (fun n => path g 0 c β x0 n h) atTop (𝓝 1) := by
  have hrest : Tendsto (fun n => ∑ k ∈ Finset.univ.erase h, path g 0 c β x0 n k) atTop
      (𝓝 (∑ k ∈ Finset.univ.erase h, (0:ℝ))) :=
    tendsto_finsetSum _ fun k hk =>
      less_patient_vanishes g c β x0 hg hβ hx hsum h k hh (htop k (Finset.ne_of_mem_erase hk))
  rw [Finset.sum_const_zero] at hrest
  have e : (fun n => path g 0 c β x0 n h) =
      fun n => 1 - ∑ k ∈ Finset.univ.erase h, path g 0 c β x0 n k := by
    funext n
    have := path_sum g c β x0 hg hβ hx hsum h hh n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at this
    linarith
  rw [e]
  have := (tendsto_const_nhds (x := (1:ℝ))).sub hrest
  rwa [sub_zero] at this

/-- **Equal issuance gives a floor** that no difference in patience can erode. -/
theorem equal_floor (g σ c : ℝ) (β x : H → ℝ) (hg : 0 < g) (hσ1 : σ ≤ 1)
    (hβ : ∀ h, 0 ≤ β h) (hx : ∀ h, 0 ≤ x h) (h : H) :
    g * σ * c / (1 + g) ≤ step g σ c β x h := by
  unfold step next
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hp := post_nonneg β x hβ hx h
  nlinarith [mul_nonneg hg.le (mul_nonneg (sub_nonneg.2 hσ1) hp)]

theorem step_nonneg (g σ c : ℝ) (β x : H → ℝ) (hg : 0 < g) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hc : 0 ≤ c) (hβ : ∀ h, 0 ≤ β h) (hx : ∀ h, 0 ≤ x h) (h : H) :
    0 ≤ step g σ c β x h :=
  le_trans (div_nonneg (mul_nonneg (mul_nonneg hg.le hσ) hc) (by linarith))
    (equal_floor g σ c β x hg hσ1 hβ hx h)

/-- **No household can exceed the cap** left by everyone else's floor. -/
theorem equal_cap [DecidableEq H] (g σ c : ℝ) (β x : H → ℝ) (hg : 0 < g) (hσ1 : σ ≤ 1)
    (hc : (Fintype.card H : ℝ) * c = 1) (hβ : ∀ h, 0 ≤ β h) (hx : ∀ h, 0 ≤ x h)
    (hs : ∑ k, β k * x k ≠ 0) (h : H) :
    step g σ c β x h ≤ 1 - ((Fintype.card H : ℝ) - 1) * (g * σ * c / (1 + g)) := by
  have hsum := step_sum g σ c β x (by linarith) hc hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hsum
  have hlow : ∑ k ∈ Finset.univ.erase h, g * σ * c / (1 + g) ≤
      ∑ k ∈ Finset.univ.erase h, step g σ c β x k :=
    Finset.sum_le_sum fun k _ => equal_floor g σ c β x hg hσ1 hβ hx k
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨h⟩), Nat.cast_one] at hlow
  linarith

end PatienceConcentration

end

#print axioms PatienceConcentration.post_sum
#print axioms PatienceConcentration.step_sum
#print axioms PatienceConcentration.pro_rata_closed
#print axioms PatienceConcentration.less_patient_bound
#print axioms PatienceConcentration.less_patient_vanishes
#print axioms PatienceConcentration.most_patient_takes_all
#print axioms PatienceConcentration.equal_floor
#print axioms PatienceConcentration.equal_cap
