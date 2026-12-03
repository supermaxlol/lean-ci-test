import DynamicContribution

/-! Stage 458 (draft): contributions that depend on current holdings.

Stage 455 had constant contributions, and initial endowments washed out. Here household `i`
contributes `a_i + k u_i(t)` (a fixed part `a_i ≥ 0` plus a fraction `k > 0` of its current
units, e.g. reinvesting a share of ownership payouts), one new unit per unit contributed:
`u_i(t+1) = (1+k) u_i(t) + a_i`, with `u0 ≥ 0`, `N0 = Σ u0 > 0`, `A = Σ a`.

(i) `closed_form`: `k u_i(t) + a_i = (1+k)^t (k u0_i + a_i)`.
(ii) `share_limit`: `share_i(t) → (k u0_i + a_i) / (k N0 + A)`.
     The initial endowment does NOT wash out: it keeps a weight `k` against the fixed flows.
(iii) `proportional_preserves`: with no fixed part (`a = 0`), every share equals its initial
      value `u0_i / N0` at every date: reinvestment in proportion to holdings freezes the
      initial distribution of ownership exactly.
Compared with 455, how contributions are financed (fixed flows vs. returns on holdings) decides
whether initial inequality of ownership persists.

Not proved: contributions that are nonlinear in holdings, or market-priced issuance. -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace HoldingsContribution

variable {H : Type*} [Fintype H]

def u (k : ℝ) (u0 a : H → ℝ) : ℕ → H → ℝ
  | 0 => u0
  | t + 1 => fun i => (1 + k) * u k u0 a t i + a i

def share (k : ℝ) (u0 a : H → ℝ) (t : ℕ) (i : H) : ℝ := u k u0 a t i / ∑ j, u k u0 a t j

omit [Fintype H] in
theorem closed_form (k : ℝ) (u0 a : H → ℝ) (i : H) :
    ∀ t, k * u k u0 a t i + a i = (1 + k) ^ t * (k * u0 i + a i)
  | 0 => by simp [u]
  | t + 1 => by
    have ih := closed_form k u0 a i t
    show k * ((1 + k) * u k u0 a t i + a i) + a i = _
    rw [pow_succ]
    linear_combination (1 + k) * ih

theorem total_form (k : ℝ) (u0 a : H → ℝ) (t : ℕ) :
    k * ∑ j, u k u0 a t j + ∑ j, a j = (1 + k) ^ t * (k * ∑ j, u0 j + ∑ j, a j) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun j (_ : j ∈ Finset.univ) =>
    closed_form k u0 a j t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h

theorem share_eq {k : ℝ} (hk : 0 < k) {u0 a : H → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hN : 0 < ∑ j, u0 j) (t : ℕ) (i : H) :
    share k u0 a t i = (k * u0 i + a i - a i * ((1 + k) ^ t)⁻¹)
      / (k * ∑ j, u0 j + ∑ j, a j - (∑ j, a j) * ((1 + k) ^ t)⁻¹) := by
  have hp : 0 < (1 + k) ^ t := by positivity
  have hA : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have h1 := closed_form k u0 a i t
  have h2 := total_form k u0 a t
  have hT : 0 < ∑ j, u k u0 a t j := by
    have hge : 1 ≤ (1 + k) ^ t := one_le_pow₀ (by linarith)
    have : k * ∑ j, u0 j + ∑ j, a j ≤ (1 + k) ^ t * (k * ∑ j, u0 j + ∑ j, a j) :=
      le_mul_of_one_le_left (by positivity) hge
    have : 0 < k * ∑ j, u k u0 a t j := by nlinarith [mul_pos hk hN]
    exact pos_of_mul_pos_right this hk.le
  have hden : 0 < k * ∑ j, u0 j + ∑ j, a j - (∑ j, a j) * ((1 + k) ^ t)⁻¹ := by
    have : (∑ j, a j) * ((1 + k) ^ t)⁻¹ ≤ ∑ j, a j :=
      mul_le_of_le_one_right hA (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    nlinarith [mul_pos hk hN]
  unfold share
  rw [div_eq_div_iff hT.ne' hden.ne']
  have eu : u k u0 a t i = ((1 + k) ^ t * (k * u0 i + a i) - a i) / k := by
    field_simp; linarith
  have eT : ∑ j, u k u0 a t j = ((1 + k) ^ t * (k * ∑ j, u0 j + ∑ j, a j) - ∑ j, a j) / k := by
    field_simp; linarith
  rw [eu, eT]
  field_simp

theorem share_limit {k : ℝ} (hk : 0 < k) {u0 a : H → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hN : 0 < ∑ j, u0 j) (i : H) :
    Tendsto (fun t => share k u0 a t i) atTop
      (𝓝 ((k * u0 i + a i) / (k * ∑ j, u0 j + ∑ j, a j))) := by
  have hz : Tendsto (fun t : ℕ => ((1 + k) ^ t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have hA : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hnum : Tendsto (fun t : ℕ => k * u0 i + a i - a i * ((1 + k) ^ t)⁻¹) atTop
      (𝓝 (k * u0 i + a i)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)
  have hden : Tendsto (fun t : ℕ => k * ∑ j, u0 j + ∑ j, a j - (∑ j, a j) * ((1 + k) ^ t)⁻¹)
      atTop (𝓝 (k * ∑ j, u0 j + ∑ j, a j)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)
  have hpos : k * ∑ j, u0 j + ∑ j, a j ≠ 0 := by nlinarith [mul_pos hk hN]
  simp only [share_eq hk ha hN]
  exact hnum.div hden hpos

theorem proportional_preserves {k : ℝ} (hk : 0 < k) {u0 : H → ℝ} (hN : 0 < ∑ j, u0 j)
    (t : ℕ) (i : H) : share k u0 (fun _ => 0) t i = u0 i / ∑ j, u0 j := by
  rw [share_eq hk (fun _ => le_rfl) hN]
  simp only [Finset.sum_const_zero, add_zero, zero_mul, sub_zero]
  exact mul_div_mul_left _ _ hk.ne'

end HoldingsContribution

#print axioms HoldingsContribution.closed_form
#print axioms HoldingsContribution.total_form
#print axioms HoldingsContribution.share_eq
#print axioms HoldingsContribution.share_limit
#print axioms HoldingsContribution.proportional_preserves
