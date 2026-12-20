import CycleGovernance

/-! Stage 422: concentration, exclusion and convergence of ownership over cycles.

Ownership shares `x : H → ℝ` (summing to 1) are carried from cycle to cycle. Two forces are
studied separately.

Returns. If every unit earns the same gross return, shares do not change
(`proportional_returns_preserve_shares`). If returns differ, shares drift towards the
higher-return holder without bound: with returns 2 and 1 from equal starts, the first
household's share after `t` cycles is `2^t / (2^t + 1)`, within `1/2^t` of full ownership
(`differential_share`, `differential_gap`). Equal treatment per unit does not prevent
concentration when realised returns differ.

Turnover. Each cycle a fraction `l ∈ (0, 1]` of ownership is newly issued or turned over
and allocated by a contribution profile `e` (summing to 1):
`x' = (1 − l) x + l e`. Proved:

(i) `mix_sum`, `mix_nonneg`: shares stay a distribution;
(ii) `path_gap`: `x_t i − e i = (1 − l)^t (x_0 i − e i)`, geometric convergence;
(iii) `path_tendsto`: shares converge to `e` for every starting distribution;
(iv) `hhi_mix_le`, `hhi_path_le`: the Herfindahl concentration index after `t` cycles is at
     most `(1 − l)^t H(x_0) + (1 − (1 − l)^t) H(e)`. Concentration is bounded by the start and
     the contribution profile, and the start's weight decays;
(v) `access_floor`: after one cycle every household holds at least `l · e i`, so any
    household with a positive contribution has a positive stake;
(vi) `excluded_stays`: a household that starts with nothing and has zero contribution holds
     nothing at every date. Turnover alone does not include it;
(vii) `whole_lot_excluded` / `fraction_included`: with whole lots of price `p`, wealth below
      `p` buys nothing; with fractional units any positive wealth buys a positive stake.

Not proved: that any real economy follows the turnover rule, what `e` is, any welfare ranking
beyond these bounds, convergence when returns are random. -/
noncomputable section
open scoped BigOperators

namespace CycleOwnershipDynamics

variable {H : Type*} [Fintype H]

/-! ### Returns -/

omit [Fintype H] in
theorem proportional_returns_preserve_shares {N g : ℝ} (hg : 0 < g) (a : H → ℝ) (i : H) :
    CycleGovernance.share (g * N) (fun k => g * a k) i = CycleGovernance.share N a i := by
  unfold CycleGovernance.share
  exact mul_div_mul_left _ _ hg.ne'

/-- Two households with equal starting wealth and returns 2 and 1. -/
def wealth2 (t : ℕ) (i : Fin 2) : ℝ := if i = 0 then 2 ^ t else 1

theorem wealth2_total (t : ℕ) : ∑ i, wealth2 t i = 2 ^ t + 1 := by
  simp [wealth2, Fin.sum_univ_two]

theorem differential_share (t : ℕ) :
    CycleGovernance.share (2 ^ t + 1) (wealth2 t) 0 = 2 ^ t / (2 ^ t + 1) := by
  simp [CycleGovernance.share, wealth2]

theorem differential_gap (t : ℕ) : 1 - (2 : ℝ) ^ t / (2 ^ t + 1) ≤ 1 / 2 ^ t := by
  have h : (0 : ℝ) < 2 ^ t := by positivity
  have e : 1 - (2 : ℝ) ^ t / (2 ^ t + 1) = 1 / (2 ^ t + 1) := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [e]
  exact one_div_le_one_div_of_le h (by linarith)

/-! ### Turnover -/

/-- One cycle of turnover: a fraction `l` is reallocated by the profile `e`. -/
def mix (l : ℝ) (e x : H → ℝ) (i : H) : ℝ := (1 - l) * x i + l * e i

def path (l : ℝ) (e x0 : H → ℝ) : ℕ → H → ℝ
  | 0 => x0
  | t + 1 => mix l e (path l e x0 t)

theorem mix_sum (l : ℝ) {e x : H → ℝ} (hx : ∑ i, x i = 1) (he : ∑ i, e i = 1) :
    ∑ i, mix l e x i = 1 := by
  unfold mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, he]
  ring

omit [Fintype H] in
theorem mix_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {e x : H → ℝ} (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, 0 ≤ e i) (i : H) : 0 ≤ mix l e x i :=
  add_nonneg (mul_nonneg (by linarith) (hx i)) (mul_nonneg hl0 (he i))

omit [Fintype H] in
theorem path_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {e x0 : H → ℝ}
    (hx : ∀ i, 0 ≤ x0 i) (he : ∀ i, 0 ≤ e i) : ∀ t i, 0 ≤ path l e x0 t i
  | 0, i => hx i
  | t + 1, i => mix_nonneg hl0 hl1 (path_nonneg hl0 hl1 hx he t) he i

theorem path_sum (l : ℝ) {e x0 : H → ℝ} (hx : ∑ i, x0 i = 1) (he : ∑ i, e i = 1) :
    ∀ t, ∑ i, path l e x0 t i = 1
  | 0 => hx
  | t + 1 => mix_sum l (path_sum l hx he t) he

omit [Fintype H] in
theorem path_gap (l : ℝ) (e x0 : H → ℝ) (i : H) :
    ∀ t, path l e x0 t i - e i = (1 - l) ^ t * (x0 i - e i)
  | 0 => by simp [path]
  | t + 1 => by
    have ih := path_gap l e x0 i t
    show mix l e (path l e x0 t) i - e i = _
    unfold mix
    rw [pow_succ]
    linear_combination (1 - l) * ih

omit [Fintype H] in
theorem path_tendsto {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (e x0 : H → ℝ) (i : H) :
    Filter.Tendsto (fun t => path l e x0 t i) Filter.atTop (nhds (e i)) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - l)
    (by linarith : 1 - l < 1)).mul_const (x0 i - e i)).add_const (e i)
  rw [zero_mul, zero_add] at h
  refine Filter.Tendsto.congr (fun t => ?_) h
  have := path_gap l e x0 i t
  linarith

/-- Herfindahl concentration index. -/
def hhi (x : H → ℝ) : ℝ := ∑ i, x i ^ 2

theorem hhi_mix_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (e x : H → ℝ) :
    hhi (mix l e x) ≤ (1 - l) * hhi x + l * hhi e := by
  unfold hhi mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1)) (sq_nonneg (x i - e i))]

theorem hhi_path_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (e x0 : H → ℝ) :
    ∀ t, hhi (path l e x0 t) ≤ (1 - l) ^ t * hhi x0 + (1 - (1 - l) ^ t) * hhi e
  | 0 => by simp [path]
  | t + 1 => by
    have h1 := hhi_mix_le hl0 hl1 e (path l e x0 t)
    have h2 := mul_le_mul_of_nonneg_left (hhi_path_le hl0 hl1 e x0 t) (sub_nonneg.2 hl1)
    show hhi (mix l e (path l e x0 t)) ≤ _
    rw [pow_succ]
    nlinarith [h1, h2]

omit [Fintype H] in
theorem access_floor {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {e x0 : H → ℝ}
    (hx : ∀ i, 0 ≤ x0 i) (he : ∀ i, 0 ≤ e i) (t : ℕ) (i : H) :
    l * e i ≤ path l e x0 (t + 1) i := by
  show l * e i ≤ (1 - l) * path l e x0 t i + l * e i
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (path_nonneg hl0 hl1 hx he t i)]

omit [Fintype H] in
theorem excluded_stays (l : ℝ) {e x0 : H → ℝ} {i : H} (hx : x0 i = 0) (he : e i = 0)
    (t : ℕ) : path l e x0 t i = 0 := by
  have := path_gap l e x0 i t
  rw [hx, he] at this
  simpa using this

/-! ### Lot size -/

theorem whole_lot_excluded {w p : ℝ} (hp : 0 < p) (hw : w < p) : ⌊w / p⌋₊ = 0 :=
  Nat.floor_eq_zero.2 ((div_lt_one hp).2 hw)

theorem fraction_included {w p : ℝ} (hp : 0 < p) (hw : 0 < w) : 0 < w / p := div_pos hw hp

/-! ### Example: shares (1, 0, 0), profile (1/3, 1/3, 1/3), turnover 1/2. -/

def x0 (i : Fin 3) : ℝ := if i = 0 then 1 else 0
def e3 (_i : Fin 3) : ℝ := 1 / 3

theorem example_one_cycle : path (1 / 2) e3 x0 1 = fun i => if i = 0 then 2 / 3 else 1 / 6 := by
  funext i
  fin_cases i <;> norm_num [path, mix, x0, e3]

theorem example_hhi : hhi (path (1 / 2) e3 x0 1) = 1 / 2 := by
  rw [example_one_cycle]
  norm_num [hhi, Fin.sum_univ_three]


/-- Non-vacuity witness for `path_tendsto` and `access_floor` on the
stage's example (three households, turnover `l = 1 / 2`, equal
contribution profile `e3`, initial shares `x0` concentrated on
household `0`): shares converge to `e3` at every household, after one
cycle shares are `2 / 3, 1 / 6, 1 / 6` with Herfindahl index `1 / 2`,
and every household holds at least `(1 / 2) * e3 i` after each cycle. -/
theorem witness_path_tendsto :
    (∀ i : Fin 3, Filter.Tendsto (fun t : ℕ => path (1 / 2) e3 x0 t i)
      Filter.atTop (nhds (e3 i))) ∧
    path (1 / 2) e3 x0 1 = (fun i : Fin 3 => if i = 0 then (2 / 3 : ℝ) else 1 / 6) ∧
    hhi (path (1 / 2) e3 x0 1) = 1 / 2 ∧
    ∀ t : ℕ, ∀ i : Fin 3, (1 / 2 : ℝ) * e3 i ≤ path (1 / 2) e3 x0 (t + 1) i := by
  refine ⟨fun i => path_tendsto (by norm_num) (by norm_num) e3 x0 i,
    example_one_cycle, example_hhi, fun t i => access_floor (by norm_num)
      (by norm_num) (fun i => by fin_cases i <;> norm_num [x0])
      (fun _ => by norm_num [e3]) t i⟩

/-- NEGATIVE for `path_tendsto`, dropping the named hypothesis
`hl0 : 0 < l`. Same `e3` and `x0` with turnover `l = 0`: household
`0`'s share stays at `1` at every date (by `path_gap`), so it does
not converge to `e3 0 = 1 / 3`. No turnover, no convergence. -/
theorem path_tendsto_NEGATIVE :
    ¬ (0 < (0 : ℝ)) ∧
    (∀ t : ℕ, path 0 e3 x0 t 0 = 1) ∧
    ¬ Filter.Tendsto (fun t : ℕ => path 0 e3 x0 t 0) Filter.atTop
      (nhds (e3 0)) := by
  have hval : ∀ t : ℕ, path 0 e3 x0 t 0 = 1 := by
    intro t
    have h := path_gap 0 e3 x0 0 t
    norm_num [x0, e3] at h
    linarith
  refine ⟨by norm_num, hval, fun ht => ?_⟩
  have hfun : (fun t : ℕ => path 0 e3 x0 t 0) = fun _ : ℕ => (1 : ℝ) :=
    funext hval
  rw [hfun] at ht
  have huniq := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num [e3] at huniq
end CycleOwnershipDynamics

#print axioms CycleOwnershipDynamics.proportional_returns_preserve_shares
#print axioms CycleOwnershipDynamics.differential_share
#print axioms CycleOwnershipDynamics.differential_gap
#print axioms CycleOwnershipDynamics.mix_sum
#print axioms CycleOwnershipDynamics.path_sum
#print axioms CycleOwnershipDynamics.path_nonneg
#print axioms CycleOwnershipDynamics.path_gap
#print axioms CycleOwnershipDynamics.path_tendsto
#print axioms CycleOwnershipDynamics.hhi_mix_le
#print axioms CycleOwnershipDynamics.hhi_path_le
#print axioms CycleOwnershipDynamics.access_floor
#print axioms CycleOwnershipDynamics.excluded_stays
#print axioms CycleOwnershipDynamics.whole_lot_excluded
#print axioms CycleOwnershipDynamics.fraction_included
#print axioms CycleOwnershipDynamics.example_one_cycle
#print axioms CycleOwnershipDynamics.example_hhi
#print axioms CycleOwnershipDynamics.witness_path_tendsto
#print axioms CycleOwnershipDynamics.path_tendsto_NEGATIVE
