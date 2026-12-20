import SecondaryJoint

/-! Stage 421: uniqueness of the log-household equilibria of stages 414 and 415.

Stages 414 and 415 proved existence. For log households both equilibria are also unique.

Proved:

(i) `revenue_strictMono`: issue proceeds `q · min (θ q) K` are strictly increasing in the
    price `q > 0` (for `θ, K > 0`);
(ii) `multi_log_unique`: in stage 414 with log demand `A j / q j`, any two joint equilibria
     have the same prices, hence the same capacities;
(iii) `secondary_log_unique`: in stage 415 with `∑ (1 − β i) a i > 0`, any two joint
      equilibria have the same secondary price and the same new-issue price.

Not proved: uniqueness for general (non-log) demand. Several equilibria are possible there
in general; nothing here rules them out. -/
noncomputable section
open scoped BigOperators
open Set

namespace LogUniqueness
open JointProduction MultiIssueEquilibrium SecondaryJoint

theorem supply_pos {θ K q : ℝ} (hθ : 0 < θ) (hK : 0 < K) (hq : 0 < q) :
    0 < supplyAt θ K q := lt_min (mul_pos hθ hq) hK

theorem revenue_strictMono {θ K q₁ q₂ : ℝ} (hθ : 0 < θ) (hK : 0 < K) (h1 : 0 < q₁)
    (h12 : q₁ < q₂) : q₁ * supplyAt θ K q₁ < q₂ * supplyAt θ K q₂ := by
  have hs1 := supply_pos hθ hK h1
  have hmono : supplyAt θ K q₁ ≤ supplyAt θ K q₂ :=
    min_le_min (by nlinarith) le_rfl
  calc q₁ * supplyAt θ K q₁ < q₂ * supplyAt θ K q₁ := by nlinarith
    _ ≤ q₂ * supplyAt θ K q₂ := mul_le_mul_of_nonneg_left hmono (by linarith)

theorem revenue_injective {θ K q₁ q₂ : ℝ} (hθ : 0 < θ) (hK : 0 < K) (h1 : 0 < q₁)
    (h2 : 0 < q₂) (h : q₁ * supplyAt θ K q₁ = q₂ * supplyAt θ K q₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd h (revenue_strictMono hθ hK h1 hlt).ne
  · exact heq
  · exact absurd h (revenue_strictMono hθ hK h2 hgt).ne'

theorem log_revenue {A q s : ℝ} (hq : 0 < q) (h : A / q = s) : q * s = A := by
  have := hq.ne'
  rw [← h]; field_simp

theorem multi_log_unique {J : Type*} [Fintype J] (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {q q' : J → ℝ} (h : MultiJoint θ K (logDemand A) q)
    (h' : MultiJoint θ K (logDemand A) q') : q = q' := by
  funext j
  have e1 := log_revenue (h.price_pos j) (h.clears j)
  have e2 := log_revenue (h'.price_pos j) (h'.clears j)
  exact revenue_injective (hθ j) (hK j) (h.price_pos j) (h'.price_pos j) (e1.trans e2.symm)

variable {I : Type*} [Fintype I]

theorem old_price_eq (H : Households I) (hR : 0 < ∑ i, (1 - H.β i) * H.a i) {qo : ℝ}
    (hqo : 0 < qo) (h : oldDemand H qo = oldSupply H) :
    qo = (∑ i, H.β i * H.c i) / ∑ i, (1 - H.β i) * H.a i := by
  unfold oldDemand at h
  rw [div_eq_iff hqo.ne', old_spending, supply_split] at h
  rw [eq_div_iff hR.ne']
  linear_combination -h

theorem secondary_log_unique (H : Households I) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 < K)
    (hR : 0 < ∑ i, (1 - H.β i) * H.a i) {qn qo qn' qo' : ℝ}
    (h : SecJoint H θ K qn qo) (h' : SecJoint H θ K qn' qo') : qo = qo' ∧ qn = qn' := by
  have ho : qo = qo' :=
    (old_price_eq H hR h.old_pos h.old_clears).trans
      (old_price_eq H hR h'.old_pos h'.old_clears).symm
  refine ⟨ho, ?_⟩
  subst ho
  have e1 := log_revenue h.new_pos h.new_clears
  have e2 := log_revenue h'.new_pos h'.new_clears
  exact revenue_injective hθ hK h.new_pos h'.new_pos (e1.trans e2.symm)


/-- Non-vacuity witness for `multi_log_unique` and
`secondary_log_unique`: on the stage-414 model (`θ = 1`, `K = 10`,
`A = 1`, two issues) every joint equilibrium price is `1` on both
issues, and on `exH` with `θ = 3 / 4`, `K = 10` every joint
new-issue/secondary equilibrium has `qo = 2 / 3` and `qn = 4 / 3`,
the prices identified in stages 414 and 415. -/
theorem witness_multi_log_unique :
    (∀ q : Fin 2 → ℝ, MultiJoint (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (10 : ℝ)) (logDemand (fun _ : Fin 2 => (1 : ℝ))) q →
      q = fun _ : Fin 2 => (1 : ℝ)) ∧
    (∀ qn qo : ℝ, SecJoint exH (3 / 4) 10 qn qo → qo = 2 / 3 ∧ qn = 4 / 3) := by
  refine ⟨fun q hq => multi_log_unique _ _ _ (fun _ => by norm_num)
      (fun _ => by norm_num) hq example_two_issues,
    fun qn qo h => secondary_log_unique exH (by norm_num) (by norm_num)
      (by norm_num [exH]) h example_joint⟩

/-- NEGATIVE for `revenue_injective`, dropping the named hypothesis
`h1 : 0 < q₁`. Same `θ = 1`, `K = 10` with `q₁ = -1`, `q₂ = 1`:
revenues agree, `(-1) * min (-1) 10 = 1 = 1 * min 1 10`, but
`q₁ ≠ q₂`. Revenue injectivity, the engine of both uniqueness
results, is a positive-price statement. -/
theorem revenue_injective_NEGATIVE :
    ¬ (0 < (-1 : ℝ)) ∧
    (-1 : ℝ) * supplyAt 1 10 (-1) = 1 * supplyAt 1 10 1 ∧
    (-1 : ℝ) ≠ 1 := by
  norm_num [supplyAt]
end LogUniqueness

#print axioms LogUniqueness.revenue_strictMono
#print axioms LogUniqueness.revenue_injective
#print axioms LogUniqueness.multi_log_unique
#print axioms LogUniqueness.old_price_eq
#print axioms LogUniqueness.secondary_log_unique
#print axioms LogUniqueness.witness_multi_log_unique
#print axioms LogUniqueness.revenue_injective_NEGATIVE
