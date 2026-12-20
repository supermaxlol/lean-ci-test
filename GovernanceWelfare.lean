import CycleGovernance

/-! Stage 432: welfare comparison of distribution (governance) rules.

At the end of a cycle a total payout `T` is distributed among households with prior resources
`b`. A rule gives payouts `d` with `Σ d = T`. Compared rules: pro rata to ownership shares `x`
(`proRata`, the ownership-rights rule of stages 401–409) and equal split (`equalRule`).
Welfare of household `i` is `u (b i + d i)`.

(i) `full_payout_pareto`: with strictly increasing `u`, EVERY rule that pays out the whole `T`
    is Pareto efficient: no feasible alternative makes some household better off and none
    worse off. Pareto efficiency does not rank the rules; the differences are distributional.
(ii) `utilitarian_bound`, `equalizing_attains`: with concave `u`, total welfare under any rule
     is at most `n · u((Σ b + T)/n)`, and a rule that equalizes final resources attains it.
(iii) `pro_rata_not_utilitarian`, `equal_violates_rights`: the two criteria conflict. With
      log utility, equal prior resources and unequal shares, pro rata gives strictly lower
      total welfare than equal split; equal split pays the larger owner less than its pro-rata
      claim. Choosing between rights-respecting and welfare-maximising distribution is a
      normative choice; the mathematics states the trade-off, it does not settle it.
(iv) `pro_rata_incentive`: under pro rata a household's payout strictly increases with its
     stake (`T > 0`); under equal split it does not depend on the stake at all
     (`equal_no_incentive`), so equal split gives no reward for contributing capital.

Links: stage 422 shows pro rata with equal per-unit returns keeps shares fixed (stability) and
bounds concentration under turnover. Not proved: a social welfare function that society should
use, or welfare over many cycles with endogenous contribution responses. -/
noncomputable section
open scoped BigOperators

namespace GovernanceWelfare

variable {H : Type*} [Fintype H]

def proRata (T : ℝ) (x : H → ℝ) (i : H) : ℝ := x i * T

def equalRule (T : ℝ) (_i : H) : ℝ := T / Fintype.card H

theorem proRata_sum (T : ℝ) {x : H → ℝ} (hx : ∑ i, x i = 1) : ∑ i, proRata T x i = T := by
  unfold proRata; rw [← Finset.sum_mul, hx, one_mul]

theorem equalRule_sum [Nonempty H] (T : ℝ) : ∑ i : H, equalRule T i = T := by
  unfold equalRule
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  field_simp

/-- (i) Every full-payout rule is Pareto efficient. -/
theorem full_payout_pareto (u : ℝ → ℝ) (hu : StrictMono u) (b d d' : H → ℝ) {T : ℝ}
    (hd : ∑ i, d i = T) (hd' : ∑ i, d' i ≤ T)
    (hge : ∀ i, u (b i + d i) ≤ u (b i + d' i)) : ∀ i, u (b i + d' i) = u (b i + d i) := by
  have hle : ∀ i ∈ Finset.univ, d i ≤ d' i := fun i _ => by
    have := hu.le_iff_le.1 (hge i); linarith
  have heq : ∑ i, d i = ∑ i, d' i :=
    le_antisymm (Finset.sum_le_sum hle) (hd ▸ hd')
  have := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  intro i
  rw [this i (Finset.mem_univ i)]

/-- (ii) Utilitarian upper bound under concave utility (Jensen). -/
theorem utilitarian_bound [Nonempty H] (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (y : H → ℝ) :
    ∑ i, u (y i) ≤ Fintype.card H * u ((∑ i, y i) / Fintype.card H) := by
  set n : ℝ := ((Fintype.card H : ℕ) : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have h := hu.le_map_sum (t := Finset.univ) (w := fun _ => 1 / n) (p := y)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have e : 1 / n * ∑ i, y i = (∑ i, y i) / n := by ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hn0.le
  calc ∑ i, u (y i) = n * (1 / n * ∑ i, u (y i)) := by field_simp
    _ ≤ _ := this

/-- Any full-payout rule: welfare at most `n · u((Σ b + T)/n)`. -/
theorem rule_bound [Nonempty H] (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (b d : H → ℝ)
    {T : ℝ} (hd : ∑ i, d i = T) :
    ∑ i, u (b i + d i) ≤ Fintype.card H * u ((∑ i, b i + T) / Fintype.card H) := by
  have := utilitarian_bound u hu (fun i => b i + d i)
  rwa [Finset.sum_add_distrib, hd] at this

/-- A rule that equalizes final resources attains the bound. -/
theorem equalizing_attains [Nonempty H] (u : ℝ → ℝ) (b d : H → ℝ) {T : ℝ}
    (hd : ∑ i, d i = T) (m : ℝ) (heq : ∀ i, b i + d i = m) :
    ∑ i, u (b i + d i) = Fintype.card H * u ((∑ i, b i + T) / Fintype.card H) := by
  have hn0 : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hs : ∑ i, b i + T = Fintype.card H * m := by
    rw [← hd, ← Finset.sum_add_distrib]
    simp [heq, Finset.sum_const, Finset.card_univ]
  rw [hs, mul_div_cancel_left₀ _ hn0.ne']
  simp [heq, Finset.sum_const, Finset.card_univ]

/-! ### (iii) Rights versus welfare -/

def b2 (_i : Fin 2) : ℝ := 1
def x2 (i : Fin 2) : ℝ := if i = 0 then 1 else 0

theorem pro_rata_not_utilitarian :
    ∑ i, Real.log (b2 i + proRata 2 x2 i) < ∑ i, Real.log (b2 i + equalRule 2 i) := by
  simp only [Fin.sum_univ_two, b2, x2, proRata, equalRule, Fintype.card_fin]
  norm_num
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem equal_violates_rights : equalRule (H := Fin 2) 2 0 < proRata 2 x2 0 := by
  simp [equalRule, proRata, x2]

/-! ### (iv) Incentives -/

omit [Fintype H] in
theorem pro_rata_incentive {T : ℝ} (hT : 0 < T) {x x' : H → ℝ} {i : H} (h : x i < x' i) :
    proRata T x i < proRata T x' i :=
  mul_lt_mul_of_pos_right h hT

theorem equal_no_incentive (T : ℝ) (i : H) (x x' : H → ℝ) :
    (fun _ : H → ℝ => equalRule (H := H) T i) x = (fun _ : H → ℝ => equalRule (H := H) T i) x' :=
  rfl

/-- Connect witness (Stage 432): `proRata_sum` and `equalRule_sum` at two
households, payout `10`, shares `![1 / 4, 3 / 4]`: both rules pay out
exactly `10` in total. -/
theorem witness_proRata_sum :
    (∑ i : Fin 2, proRata (10 : ℝ) (![((1 : ℝ) / 4), 3 / 4] : Fin 2 → ℝ) i) = 10 ∧
      (∑ i : Fin 2, equalRule (10 : ℝ) i) = 10 := by
  exact ⟨proRata_sum (10 : ℝ) (by norm_num [Fin.sum_univ_two]),
    equalRule_sum (10 : ℝ)⟩

/-- Connect NEGATIVE (Stage 432): dropping the named hypothesis `hx`
(shares sum to one) in the same model breaks `proRata_sum`: shares
`![1, 1]` pay out `20`, not the payout `10`. -/
theorem proRata_sum_NEGATIVE :
    ¬ (∑ i : Fin 2, proRata (10 : ℝ) (![(1 : ℝ), 1] : Fin 2 → ℝ) i) = 10 := by
  norm_num [proRata, Fin.sum_univ_two]

end GovernanceWelfare

#print axioms GovernanceWelfare.proRata_sum
#print axioms GovernanceWelfare.equalRule_sum
#print axioms GovernanceWelfare.full_payout_pareto
#print axioms GovernanceWelfare.utilitarian_bound
#print axioms GovernanceWelfare.rule_bound
#print axioms GovernanceWelfare.equalizing_attains
#print axioms GovernanceWelfare.pro_rata_not_utilitarian
#print axioms GovernanceWelfare.equal_violates_rights
#print axioms GovernanceWelfare.pro_rata_incentive
#print axioms GovernanceWelfare.witness_proRata_sum
#print axioms GovernanceWelfare.proRata_sum_NEGATIVE
