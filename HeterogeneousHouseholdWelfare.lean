/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRAComputeHouseholds
import UnequalPatienceComputeGE
import HeteroCRRADebt
import DiminishingWelfare

/-!
# Heterogeneous household welfare (Stage 1353)

Stage 1178 (`CRRAComputeHouseholds`) made curvature type-relevant: the saving share and the
compute expenditure share respond to returns and prices with signs determined by curvature
against one. Stage 1181 (`UnequalPatienceComputeGE`) made patience type-relevant: ownership
shares concentrate on the most patient type under full sale, and the aggregate saving weight
depends on the distribution. Stage 354 (`HeteroCRRADebt`) showed curvature heterogeneity alone
makes a fixed claim traded. None of those stages ranks allocations across types. This stage
builds the comparison apparatus and states what each criterion does and does not deliver. The
Stage 1299 no-ranking exhibits are the regime-level companion; they are not imported here.

**Normative status, stated once and governing every result.** Pareto dominance, weighted
aggregate welfare, the compensation (potential Pareto) test and a utility floor are *chosen*
criteria, not derived truths. The weights in an aggregate are a normative choice; a zero weight
excludes a type from the criterion however badly that type fares, and the NEGATIVE below proves
exactly that. No theorem here says which criterion an economy should use, and none presents a
ranking as following from efficiency, equilibrium or the type parameters alone.

**Results.**

* `pareto_not_cycle`, `pareto_trans`: Pareto dominance in type utilities is transitive and never
  cycles. It is a partial order discipline, not a complete ranking.
* `pareto_implies_weighted_aggregate`: a Pareto improvement raises every nonnegative-weighted
  aggregate, strictly when the strictly gaining type carries positive weight.
  `consumption_pareto_implies_aggregate` is the consumption special case.
* `compensation_exists_of_surplus`: with strictly increasing type utilities and transferable
  consumption, a strict aggregate consumption surplus can be redistributed so the compensated
  allocation Pareto-dominates the baseline at the same aggregate. `potential_pareto_asymmetric`:
  the compensation test cannot pass in both directions at once under those hypotheses — no
  Scitovsky reversal in this restricted setting.
* `pareto_preserves_floor`: a Pareto (indeed weak Pareto) move preserves any utility floor the
  baseline met.
* `curvature_valuation_opposite_response`: two types with curvatures on opposite sides of one
  value the same return rise and the same compute price rise in opposite directions (Stage 1178
  `saving_elasticity_sign`, `compute_share_price_response`, cited). Type-dependent valuation is
  not a perturbation of a representative type; the sign itself is type-dependent.
* `share_weighted_welfare_concentrates`: if welfare weights are the Stage 1181 ownership shares
  under full sale, the weighted criterion tends to the uniquely most patient type's utility
  alone (Stage 1181 `patient_concentration`, cited). A share-weighted welfare rule
  asymptotically counts one type.
* `cited_heterogeneity_bundle`: Stage 1178 demand optimality, Euler factor and log-not-generic
  NEGATIVE; Stage 1181 aggregate patience bounds, distribution dependence and no-interior-
  stationary NEGATIVE; Stage 354 bond traded and issuer/holder; Stage 362 Pigou-Dalton and
  equal-maximises under a *common* concave utility, cited beside the heterogeneous NEGATIVE that
  breaks it.

**NEGATIVE results (headline).**

* `aggregate_improvement_not_pareto_NEGATIVE`: for every gain `a` and loss `b` with `0 < b < a`,
  the reform `(1 + a, 1 - b)` beats `(1, 1)` on aggregate consumption and on equal-weighted
  welfare while type two is strictly worse and Pareto dominance fails. Aggregate improvement
  does not imply Pareto improvement.
* `ranking_flips_with_weights_NEGATIVE`: whenever type one gains and type two loses, there are
  strictly positive weights ranking the reform above the baseline and strictly positive weights
  ranking it below. There is no type-independent aggregate ranking of a reform with a loser; the
  weights are the ranking.
* `compensation_possible_not_paid_NEGATIVE`: the same family passes the compensation test while
  the uncompensated reform leaves the loser strictly worse. Compensation possible in aggregate
  is not compensation paid.
* `aggregate_improvement_breaks_floor_NEGATIVE`: the same family breaks a utility floor of one
  that the baseline met, while aggregate consumption rises.
* `zero_weight_type_invisible_NEGATIVE`: a strict Pareto improvement confined to a zero-weight
  type leaves weighted aggregate welfare exactly unchanged.
* `equal_not_optimal_heterogeneous_NEGATIVE`: with type-dependent marginal valuation `a > 1` for
  type one, the unequal allocation `(2, 0)` beats the equal allocation `(1, 1)` at the same
  aggregate under equal weights. Stage 362's equal-maximises is a common-utility theorem, not a
  heterogeneous-household theorem.

**Supplied:** the type parameters (curvatures, patiences), the type utility functions, the
welfare weights, the allocations being compared, and the criterion itself. **Derived:** the
order properties of Pareto dominance, its implication for weighted aggregates and floors,
existence and asymmetry of compensation under a surplus, opposite valuation responses across the
curvature threshold, concentration of share-weighted welfare on the most patient type, and the
six NEGATIVE results.

**Built on.** Stage 1178 (`CRRAComputeHouseholds`: `share`, `savingShare`, `crra_demand`,
`euler_crra`, `saving_elasticity_sign`, `compute_share_price_response`, `log_not_generic`),
Stage 1181 (`UnequalPatienceComputeGE`: `sharePath`, `aggPatience`, `patient_concentration`,
`aggregate_saving_heterogeneous`, `no_interior_stationary_unequal`), Stage 354
(`HeteroCRRADebt`: `hetero_crra_debt_traded`, `issuer_and_holder`), Stage 362
(`DiminishingWelfare`: `pigou_dalton`, `equal_maximises`, `welfare`). Every cited statement is
used as proved there, not re-derived. The welfare comparison legs themselves (Pareto against
aggregate against compensation against floor, in the type space above) are proved directly here,
because no landed module states them.

**Status: PARTIAL.** The comparison is proved for a finite type space, one date, consumption
allocations and supplied type utilities. The map gap remains: welfare comparison across types
*inside the canonical economy* — allocations delivered by the canonical equilibrium, with its
prices, ownership path and issuance rule feeding the type utilities — is not proved here. The
share-weighted concentration leg joins Stage 1181's path to a criterion, but the consumption
path of the canonical economy is supplied, not derived, in that leg.

**Not claimed.** No welfare criterion is derived or endorsed; the weights, the floor and the
choice among Pareto, aggregate, compensation and floor criteria are normative inputs. No
interpersonal comparability beyond what a chosen criterion assumes, no ranking of regimes, no
claim that concentration of share-weighted welfare is desirable or undesirable, and no number
about a real economy.
 -/

noncomputable section

namespace HeterogeneousHouseholdWelfare

open scoped BigOperators

/-- A finite population of household types. Curvature and patience are the type parameters of Stages
1178 and 1181; the weight is the normative welfare weight chosen by whoever states the
criterion; the utility function is supplied per type. Each field on its own line with its own
type. -/
structure HouseholdTypes (I : Type*) where
  curvature : I → ℝ
  patience : I → ℝ
  weight : I → ℝ
  utility : I → ℝ → ℝ

#print axioms HeterogeneousHouseholdWelfare.HouseholdTypes

/-- Pareto dominance in type utilities: every type weakly better, some type strictly better. A
chosen criterion. -/
def ParetoDominates {I : Type*} (u : I → ℝ → ℝ)
    (c d : I → ℝ) : Prop :=
  (∀ i : I, u i (d i) ≤ u i (c i)) ∧
    ∃ i : I, u i (d i) < u i (c i)

#print axioms HeterogeneousHouseholdWelfare.ParetoDominates

/-- Weak Pareto dominance in type utilities: no type worse. -/
def WeakParetoDominates {I : Type*} (u : I → ℝ → ℝ)
    (c d : I → ℝ) : Prop :=
  ∀ i : I, u i (d i) ≤ u i (c i)

#print axioms HeterogeneousHouseholdWelfare.WeakParetoDominates

/-- Weighted aggregate welfare at chosen weights `w`. The weights are a normative input, not a
derived quantity. -/
def aggregateWelfare {I : Type*} [Fintype I] (w : I → ℝ)
    (u : I → ℝ → ℝ) (c : I → ℝ) : ℝ :=
  ∑ i : I, w i * u i (c i)

#print axioms HeterogeneousHouseholdWelfare.aggregateWelfare

/-- Aggregate consumption of an allocation. -/
def aggregateConsumption {I : Type*} [Fintype I]
    (c : I → ℝ) : ℝ :=
  ∑ i : I, c i

#print axioms HeterogeneousHouseholdWelfare.aggregateConsumption

/-- The compensation (potential Pareto) test: some allocation Pareto-dominating the baseline is
affordable at the reform's aggregate consumption. Passing the test says compensation is
possible, not that it is paid. -/
def PotentialPareto {I : Type*} [Fintype I] (u : I → ℝ → ℝ)
    (c d : I → ℝ) : Prop :=
  ∃ c' : I → ℝ, ParetoDominates u c' d ∧
    aggregateConsumption c' ≤ aggregateConsumption c

#print axioms HeterogeneousHouseholdWelfare.PotentialPareto

/-- A utility floor: every type's utility at the allocation is at least `m`. The level `m` is a
chosen normative input. -/
def FloorAtLeast {I : Type*} (u : I → ℝ → ℝ) (c : I → ℝ)
    (m : ℝ) : Prop :=
  ∀ i : I, m ≤ u i (c i)

#print axioms HeterogeneousHouseholdWelfare.FloorAtLeast

/-- **Pareto dominance never cycles.** Two allocations cannot each Pareto-dominate the other in type
utilities. -/
theorem pareto_not_cycle {I : Type*} {u : I → ℝ → ℝ} {c d : I → ℝ} : ¬ (ParetoDominates u c d ∧
    ParetoDominates u d c) := by
  rintro ⟨⟨hweak, i, hstrict⟩, hweak', -⟩
  have h := hweak' i
  linarith

#print axioms HeterogeneousHouseholdWelfare.pareto_not_cycle

/-- **Pareto dominance is transitive.** A Pareto improvement on a Pareto improvement is a Pareto
improvement on the baseline. -/
theorem pareto_trans {I : Type*} {u : I → ℝ → ℝ} {c d e : I → ℝ} (hcd : ParetoDominates u c d) (hde
    : ParetoDominates u d e) : ParetoDominates u c e := by
  obtain ⟨hweak₁, i, hstrict⟩ := hcd
  obtain ⟨hweak₂, -⟩ := hde
  refine ⟨fun j : I => le_trans (hweak₂ j) (hweak₁ j),
    i, lt_of_le_of_lt (hweak₂ i) hstrict⟩

#print axioms HeterogeneousHouseholdWelfare.pareto_trans

/-- **Pareto implies weighted aggregate, at any chosen nonnegative weights.** The aggregate rises
weakly, and strictly when every strictly gaining type carries positive weight. The converse is
false; see the NEGATIVE results. -/
theorem pareto_implies_weighted_aggregate {I : Type*} [Fintype I] {w : I → ℝ} {u : I → ℝ → ℝ} {c d :
    I → ℝ} (hw : ∀ i : I, 0 ≤ w i) (h : ParetoDominates u c d) : aggregateWelfare w u d ≤
    aggregateWelfare w u c ∧ ((∀ i : I, u i (d i) < u i (c i) → 0 < w i) → aggregateWelfare w u d <
    aggregateWelfare w u c) := by
  have hterm : ∀ i : I, w i * u i (d i) ≤ w i * u i (c i) :=
    fun i : I => mul_le_mul_of_nonneg_left (h.1 i) (hw i)
  refine ⟨Finset.sum_le_sum (fun i : I => fun _ : i ∈ Finset.univ =>
    hterm i), fun hpos : ∀ i : I, u i (d i) < u i (c i) → 0 < w i => ?_⟩
  obtain ⟨i, hi⟩ := h.2
  exact Finset.sum_lt_sum
    (fun j : I => fun _ : j ∈ Finset.univ => hterm j)
    ⟨i, Finset.mem_univ i,
      mul_lt_mul_of_pos_left hi (hpos i hi)⟩

#print axioms HeterogeneousHouseholdWelfare.pareto_implies_weighted_aggregate

/-- **Consumption Pareto implies aggregate consumption rises.** The special case of utility Pareto
dominance at identity utilities: a reform making no type consume less and one type consume more
has strictly larger aggregate consumption. -/
theorem consumption_pareto_implies_aggregate {I : Type*} [Fintype I] {c d : I → ℝ} (h :
    ParetoDominates (fun _ : I => fun x : ℝ => x) c d) : aggregateConsumption d <
    aggregateConsumption c := by
  obtain ⟨hweak, i, hstrict⟩ := h
  exact Finset.sum_lt_sum
    (fun j : I => fun _ : j ∈ Finset.univ => hweak j)
    ⟨i, Finset.mem_univ i, hstrict⟩

#print axioms HeterogeneousHouseholdWelfare.consumption_pareto_implies_aggregate

/-- **NEGATIVE: aggregate improvement does not imply Pareto improvement.** For every gain `a`
exceeding every loss `b > 0`, the reform `(1 + a, 1 - b)` beats `(1, 1)` on aggregate
consumption and on equal-weighted welfare, while type two consumes strictly less and Pareto
dominance fails. An aggregate criterion approves reforms with losers; that is a property of the
criterion, not an error in the arithmetic. -/
theorem aggregate_improvement_not_pareto_NEGATIVE {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    aggregateConsumption ![1 + a, 1 - b] = 2 + (a - b) ∧ aggregateConsumption ![1, 1] = 2 ∧
    aggregateWelfare ![1, 1] (fun _ : Fin 2 => fun x : ℝ => x) ![1, 1] < aggregateWelfare ![1, 1]
    (fun _ : Fin 2 => fun x : ℝ => x) ![1 + a, 1 - b] ∧ ![1 + a, 1 - b] 1 < ![1, 1] 1 ∧ ¬
    ParetoDominates (fun _ : Fin 2 => fun x : ℝ => x) ![1 + a, 1 - b] ![1, 1] := by
  have hsum : ∀ x y : ℝ,
      aggregateConsumption ![x, y] = x + y := by
    intro x y
    unfold aggregateConsumption
    rw [Fin.sum_univ_two]
    simp
  have hwelfare : ∀ x y : ℝ,
      aggregateWelfare ![1, 1]
          (fun _ : Fin 2 => fun z : ℝ => z) ![x, y] = x + y := by
    intro x y
    unfold aggregateWelfare
    rw [Fin.sum_univ_two]
    simp
  refine ⟨by rw [hsum]; ring, by rw [hsum]; norm_num,
    by rw [hwelfare, hwelfare]; linarith,
    by simp; linarith, fun h : ParetoDominates
      (fun _ : Fin 2 => fun x : ℝ => x) ![1 + a, 1 - b] ![1, 1] => ?_⟩
  have h1 := h.1 1
  simp at h1
  linarith

#print axioms HeterogeneousHouseholdWelfare.aggregate_improvement_not_pareto_NEGATIVE

/-- **NEGATIVE: no type-independent aggregate ranking.** If type one gains and type two loses in
utility, there are strictly positive weights ranking the reform above the baseline and strictly
positive weights ranking it below. The weights are not a technicality around a true ranking;
with a loser present, the weights are the ranking, and choosing them is a normative act. -/
theorem ranking_flips_with_weights_NEGATIVE {u : Fin 2 → ℝ → ℝ} {c d : Fin 2 → ℝ} (h0 : u 0 (d 0) <
    u 0 (c 0)) (h1 : u 1 (c 1) < u 1 (d 1)) : ∃ w w' : Fin 2 → ℝ, (∀ i : Fin 2, 0 < w i) ∧ (∀ i :
    Fin 2, 0 < w' i) ∧ aggregateWelfare w u d < aggregateWelfare w u c ∧ aggregateWelfare w' u c <
    aggregateWelfare w' u d := by
  have hgain : 0 < u 0 (c 0) - u 0 (d 0) := by linarith
  have hloss : 0 < u 1 (d 1) - u 1 (c 1) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((u 1 (d 1) - u 1 (c 1)) / (u 0 (c 0) - u 0 (d 0)))
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((u 0 (c 0) - u 0 (d 0)) / (u 1 (d 1) - u 1 (c 1)))
  have hn' : u 1 (d 1) - u 1 (c 1)
      < (n : ℝ) * (u 0 (c 0) - u 0 (d 0)) :=
    (div_lt_iff₀ hgain).mp hn
  have hm' : u 0 (c 0) - u 0 (d 0)
      < (m : ℝ) * (u 1 (d 1) - u 1 (c 1)) :=
    (div_lt_iff₀ hloss).mp hm
  have hsum : ∀ w : Fin 2 → ℝ, ∀ x : Fin 2 → ℝ,
      aggregateWelfare w u x
        = w 0 * u 0 (x 0) + w 1 * u 1 (x 1) := by
    intro w x
    unfold aggregateWelfare
    rw [Fin.sum_univ_two]
  refine ⟨![(n : ℝ) + 1, 1], ![1, (m : ℝ) + 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
    positivity
  · intro i
    fin_cases i <;> simp
    positivity
  · rw [hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hn', hgain, hnpos]
  · rw [hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmpos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [hm', hloss, hmpos]

#print axioms HeterogeneousHouseholdWelfare.ranking_flips_with_weights_NEGATIVE

/-- **Compensation exists under a strict aggregate surplus.** With strictly increasing type
utilities and transferable consumption, if the reform's aggregate exceeds the baseline's,
handing the whole surplus to one named type gives an allocation Pareto-dominating the baseline
at exactly the reform's aggregate. The compensation test therefore passes. Who receives the
surplus is a choice; the theorem only exhibits one recipient. -/
theorem compensation_exists_of_surplus {I : Type*} [Fintype I] [DecidableEq I] {u : I → ℝ → ℝ} {c d
    : I → ℝ} {i0 : I} (hsm : ∀ i : I, StrictMono (u i)) (hsurplus : aggregateConsumption d <
    aggregateConsumption c) : PotentialPareto u c d ∧ ∃ c' : I → ℝ, ParetoDominates u c' d ∧
    aggregateConsumption c' = aggregateConsumption c ∧ ∀ i : I, d i ≤ c' i := by
  set s : ℝ := aggregateConsumption c - aggregateConsumption d
    with hs_def
  have hs : 0 < s := by rw [hs_def]; linarith
  set c' : I → ℝ := fun i : I =>
    d i + (if i = i0 then s else 0) with hc'_def
  have hge : ∀ i : I, d i ≤ c' i := by
    intro i
    rw [hc'_def]
    by_cases hi : i = i0 <;> simp [hi, hs.le]
  have hpareto : ParetoDominates u c' d := by
    refine ⟨fun i : I => (hsm i).monotone (hge i), i0, ?_⟩
    apply hsm i0
    rw [hc'_def]
    simp [hs]
  have hagg : aggregateConsumption c'
      = aggregateConsumption c := by
    have hsplit : (∑ i : I, c' i)
        = (∑ i : I, d i)
          + ∑ i : I, (if i = i0 then s else 0) := by
      rw [← Finset.sum_add_distrib]
    have hite : (∑ i : I, (if i = i0 then s else 0)) = s := by
      simp
    simp only [aggregateConsumption]
    rw [hsplit, hite, hs_def]
    simp only [aggregateConsumption]
    ring
  exact ⟨⟨c', hpareto, le_of_eq hagg⟩, c', hpareto, hagg, hge⟩

#print axioms HeterogeneousHouseholdWelfare.compensation_exists_of_surplus

/-- **The compensation test is asymmetric in this setting.** With strictly increasing type
utilities, the test cannot pass for a reform against a baseline and also for the baseline
against the reform: each direction would force a strict aggregate inequality against the other.
Scitovsky reversal needs a setting richer than transferable consumption with monotone type
utilities; it is not available here. -/
theorem potential_pareto_asymmetric {I : Type*} [Fintype I] {u : I → ℝ → ℝ} {c d : I → ℝ} (hsm : ∀ i
    : I, StrictMono (u i)) : ¬ (PotentialPareto u c d ∧ PotentialPareto u d c) := by
  rintro ⟨⟨c', hpareto₁, hagg₁⟩, ⟨d', hpareto₂, hagg₂⟩⟩
  have hpoint₁ : ∀ i : I, d i ≤ c' i :=
    fun i : I => (hsm i).le_iff_le.mp (hpareto₁.1 i)
  have hpoint₂ : ∀ i : I, c i ≤ d' i :=
    fun i : I => (hsm i).le_iff_le.mp (hpareto₂.1 i)
  obtain ⟨i, hi⟩ := hpareto₁.2
  obtain ⟨j, hj⟩ := hpareto₂.2
  have hsum₁ : aggregateConsumption d
      < aggregateConsumption c' :=
    Finset.sum_lt_sum
      (fun k : I => fun _ : k ∈ Finset.univ => hpoint₁ k)
      ⟨i, Finset.mem_univ i, (hsm i).lt_iff_lt.mp hi⟩
  have hsum₂ : aggregateConsumption c
      < aggregateConsumption d' :=
    Finset.sum_lt_sum
      (fun k : I => fun _ : k ∈ Finset.univ => hpoint₂ k)
      ⟨j, Finset.mem_univ j, (hsm j).lt_iff_lt.mp hj⟩
  linarith

#print axioms HeterogeneousHouseholdWelfare.potential_pareto_asymmetric

/-- **NEGATIVE: compensation possible is not compensation paid.** The gain-loss family passes the
compensation test — the surplus could compensate the loser — while the reform as stated leaves
type two strictly worse and does not Pareto-dominate the baseline. A passed compensation test is
a statement about a hypothetical redistribution, not about the reform anyone actually receives. -/
theorem compensation_possible_not_paid_NEGATIVE {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    PotentialPareto (fun _ : Fin 2 => fun x : ℝ => x) ![1 + a, 1 - b] ![1, 1] ∧ ¬ ParetoDominates
    (fun _ : Fin 2 => fun x : ℝ => x) ![1 + a, 1 - b] ![1, 1] ∧ ![1 + a, 1 - b] 1 < ![1, 1] 1 := by
  have hagg : aggregateConsumption ![1, 1]
      < aggregateConsumption ![1 + a, 1 - b] := by
    unfold aggregateConsumption
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    linarith
  obtain ⟨hpotential, -⟩ := compensation_exists_of_surplus
    (u := fun _ : Fin 2 => fun x : ℝ => x)
    (c := ![1 + a, 1 - b]) (d := ![1, 1]) (i0 := 0)
    (fun i : Fin 2 => fun x y : ℝ => fun hxy : x < y => hxy)
    hagg
  obtain ⟨-, -, -, hloser, hnotpareto⟩ :=
    aggregate_improvement_not_pareto_NEGATIVE hb hba
  exact ⟨hpotential, hnotpareto, hloser⟩

#print axioms HeterogeneousHouseholdWelfare.compensation_possible_not_paid_NEGATIVE

/-- **Pareto moves preserve a utility floor.** If the baseline meets a floor and no type is worse
off under the reform, the reform meets the same floor. The floor criterion and the Pareto
criterion agree on this leg; the aggregate criterion does not, as the next NEGATIVE shows. -/
theorem pareto_preserves_floor {I : Type*} {u : I → ℝ → ℝ} {c d : I → ℝ} {m : ℝ} (hfloor :
    FloorAtLeast u d m) (hweak : WeakParetoDominates u c d) : FloorAtLeast u c m :=
  fun i : I => le_trans (hfloor i) (hweak i)

#print axioms HeterogeneousHouseholdWelfare.pareto_preserves_floor

/-- **NEGATIVE: aggregate improvement can break a floor.** The gain-loss family raises aggregate
consumption while breaking the floor of one that the baseline met exactly. A floor is a
constraint on the worst-off type; an aggregate is a sum, and a sum cannot see its smallest term. -/
theorem aggregate_improvement_breaks_floor_NEGATIVE {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    FloorAtLeast (fun _ : Fin 2 => fun x : ℝ => x) ![1, 1] 1 ∧ ¬ FloorAtLeast (fun _ : Fin 2 => fun
    x : ℝ => x) ![1 + a, 1 - b] 1 ∧ aggregateConsumption ![1, 1] < aggregateConsumption ![1 + a, 1 -
    b] := by
  refine ⟨fun i : Fin 2 => by fin_cases i <;> simp,
    fun hfloor : FloorAtLeast (fun _ : Fin 2 => fun x : ℝ => x)
        ![1 + a, 1 - b] 1 => ?_, ?_⟩
  · have h1 := hfloor 1
    simp at h1
    linarith
  · unfold aggregateConsumption
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp
    linarith

#print axioms HeterogeneousHouseholdWelfare.aggregate_improvement_breaks_floor_NEGATIVE

/-- **NEGATIVE: a zero-weight type is invisible to the aggregate.** A strict Pareto improvement
confined to a type carrying weight zero leaves weighted aggregate welfare exactly unchanged. The
aggregate criterion does not merely discount that type; it does not contain it. Any use of an
aggregate ranking is a decision about whose utility counts. -/
theorem zero_weight_type_invisible_NEGATIVE {I : Type*} [Fintype I] {w : I → ℝ} {u : I → ℝ → ℝ} {c d
    : I → ℝ} {i0 : I} (hw0 : w i0 = 0) (hsame : ∀ i : I, i ≠ i0 → c i = d i) (hgain : u i0 (d i0) <
    u i0 (c i0)) : ParetoDominates u c d ∧ aggregateWelfare w u c = aggregateWelfare w u d := by
  refine ⟨⟨fun i : I => ?_, i0, hgain⟩, ?_⟩
  · by_cases hi : i = i0
    · subst hi
      exact le_of_lt hgain
    · rw [hsame i hi]
  · unfold aggregateWelfare
    refine Finset.sum_congr rfl (fun i : I => fun _ : i ∈ Finset.univ => ?_)
    by_cases hi : i = i0
    · subst hi
      rw [hw0]
      ring
    · rw [hsame i hi]

#print axioms HeterogeneousHouseholdWelfare.zero_weight_type_invisible_NEGATIVE

/-- **NEGATIVE: equal allocation is not optimal under heterogeneous valuation.** If type one values
consumption at rate `a > 1` against type two's rate one, the unequal allocation `(2, 0)` beats
the equal allocation `(1, 1)` under equal weights at the same aggregate consumption. Stage 362's
equal-maximises result needs a common concave utility; with type-dependent valuation, equality
of consumption and maximality of a chosen aggregate part company. -/
theorem equal_not_optimal_heterogeneous_NEGATIVE {a : ℝ} (ha : 1 < a) : aggregateConsumption ![2, 0]
    = aggregateConsumption ![1, 1] ∧ aggregateWelfare ![1, 1] ![fun x : ℝ => a * x, fun x : ℝ => x]
    ![1, 1] < aggregateWelfare ![1, 1] ![fun x : ℝ => a * x, fun x : ℝ => x] ![2, 0] := by
  have hagg : ∀ x y : ℝ,
      aggregateConsumption ![x, y] = x + y := by
    intro x y
    unfold aggregateConsumption
    rw [Fin.sum_univ_two]
    simp
  have hwelfare : ∀ x y : ℝ,
      aggregateWelfare ![1, 1]
          ![fun z : ℝ => a * z, fun z : ℝ => z] ![x, y]
        = a * x + y := by
    intro x y
    unfold aggregateWelfare
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hagg, hagg, hwelfare, hwelfare]
  constructor <;> linarith

#print axioms HeterogeneousHouseholdWelfare.equal_not_optimal_heterogeneous_NEGATIVE

/-- **Type-dependent valuation has opposite signs across the curvature threshold.** A type with
curvature below one raises its saving share when the gross return rises and lowers its compute
expenditure share when the compute price rises; a type with curvature above one does the reverse
on both margins (Stage 1178 `saving_elasticity_sign` and `compute_share_price_response`, cited).
The same price and return movements are good news for opposite reasons to the two types, so no
representative-type valuation signs the welfare effect of either movement. -/
theorem curvature_valuation_opposite_response {σ₁ σ₂ β θ R₁ R₂ p₁ p₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁
    < 1) (hσ₂ : 1 < σ₂) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR :
    R₁ < R₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ < p₂) : CRRAComputeHouseholds.savingShare σ₁ β
    R₁ < CRRAComputeHouseholds.savingShare σ₁ β R₂ ∧ CRRAComputeHouseholds.savingShare σ₂ β R₂ <
    CRRAComputeHouseholds.savingShare σ₂ β R₁ ∧ CRRAComputeHouseholds.share σ₁ θ p₂ <
    CRRAComputeHouseholds.share σ₁ θ p₁ ∧ CRRAComputeHouseholds.share σ₂ θ p₁ <
    CRRAComputeHouseholds.share σ₂ θ p₂ := by
  have hσ₂pos : 0 < σ₂ := by linarith
  have hsaving₁ := CRRAComputeHouseholds.saving_elasticity_sign
    (σ := σ₁) (β := β) (R₁ := R₁) (R₂ := R₂)
    hσ₁ hβ hR₁ hR₂ hR
  have hsaving₂ := CRRAComputeHouseholds.saving_elasticity_sign
    (σ := σ₂) (β := β) (R₁ := R₁) (R₂ := R₂)
    hσ₂pos hβ hR₁ hR₂ hR
  have hshare₁ := CRRAComputeHouseholds.compute_share_price_response
    (σ := σ₁) (θ := θ) (p₁ := p₁) (p₂ := p₂)
    hσ₁ hθ0 hθ1 hp₁ hp₂ hp
  have hshare₂ := CRRAComputeHouseholds.compute_share_price_response
    (σ := σ₂) (θ := θ) (p₁ := p₁) (p₂ := p₂)
    hσ₂pos hθ0 hθ1 hp₁ hp₂ hp
  exact ⟨hsaving₁.1 hσ₁1, hsaving₂.2.1 hσ₂,
    hshare₁.1 hσ₁1, hshare₂.2.1 hσ₂⟩

#print axioms HeterogeneousHouseholdWelfare.curvature_valuation_opposite_response

open Classical in
/-- **Share-weighted welfare concentrates on the most patient type.** If the welfare weights are the
Stage 1181 ownership shares under full sale, and one type is uniquely most patient with positive
initial share, weighted aggregate welfare at any fixed allocation tends to that type's utility
alone (Stage 1181 `patient_concentration`, cited). A welfare rule weighted by ownership
asymptotically counts the most patient type and no other; whether that is acceptable is a
normative question the result does not answer. -/
theorem share_weighted_welfare_concentrates {I : Type*} [Fintype I] [Nonempty I] {γ : ℝ} {β x0 : I →
    ℝ} {i : I} {u : I → ℝ → ℝ} {c : I → ℝ} (hγ : 0 ≤ γ) (hβ : ∀ j : I, 0 < β j) (hx0 :
    VotedOwnership.Simplex x0) (hi0 : 0 < x0 i) (hmax : ∀ j : I, j ≠ i → β j < β i) : Filter.Tendsto
    (fun t : ℕ => aggregateWelfare (UnequalPatienceComputeGE.sharePath γ 1 β x0 t) u c) Filter.atTop
    (nhds (u i (c i))) := by
  obtain ⟨-, hvanish, hlimi⟩ :=
    UnequalPatienceComputeGE.patient_concentration
      (I := I) (γ := γ) (β := β) (x0 := x0) (i := i)
      hγ hβ hx0 hi0 hmax
  have hterm : ∀ j : I, Filter.Tendsto
      (fun t : ℕ =>
        UnequalPatienceComputeGE.sharePath γ 1 β x0 t j
          * u j (c j))
      Filter.atTop
      (nhds (if j = i then u i (c i) else 0)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have h := hlimi.mul_const (u j (c j))
      simpa using h
    · simp only [ite_eq_right hji]
      have h := (hvanish j hji).mul_const (u j (c j))
      simpa using h
  have hsum := tendsto_finsetSum Finset.univ
    (fun j : I => fun _ : j ∈ Finset.univ => hterm j)
  have hEq : (∑ j : I, (if j = i then u i (c i) else 0))
      = u i (c i) := by
    simp
  rw [hEq] at hsum
  exact hsum

#print axioms HeterogeneousHouseholdWelfare.share_weighted_welfare_concentrates

open Classical in
/-- **The cited heterogeneity legs, whole.** Stage 1178: CRRA demand optimality at the derived
share, the Euler growth factor, and log-not-generic. Stage 1181: aggregate patience trapped
between the extreme type weights, equal to a type's patience at the vertex on that type,
distribution-dependent under unequal patience, and no interior stationary division under unequal
patience at full sale. Stage 354: heterogeneous CRRA curvature makes some bond position nonzero,
and clearing then gives an issuer and a holder. Stage 362: Pigou-Dalton and equal-maximises
under a common concave utility — the common utility hypothesis is exactly what the heterogeneous
NEGATIVE above removes. Each leg is cited as proved in its stage. -/
theorem cited_heterogeneity_bundle : (∀ {σ θ p e : ℝ}, 0 < σ → σ ≠ 1 → 0 < θ → θ < 1 → 0 < p → 0 < e
    → CRRAComputeHouseholds.goodsDemand σ θ p e + p * CRRAComputeHouseholds.computeDemand σ θ p e =
    e ∧ 0 < CRRAComputeHouseholds.goodsDemand σ θ p e ∧ 0 < CRRAComputeHouseholds.computeDemand σ θ
    p e ∧ p * CRRAComputeHouseholds.computeDemand σ θ p e = CRRAComputeHouseholds.share σ θ p * e ∧
    ∀ g' c' : ℝ, 0 < g' → 0 < c' → g' + p * c' = e → CRRAComputeHouseholds.utility σ θ g' c' ≤
    CRRAComputeHouseholds.utility σ θ (CRRAComputeHouseholds.goodsDemand σ θ p e)
    (CRRAComputeHouseholds.computeDemand σ θ p e)) ∧ (∀ {σ β R x y : ℝ}, 0 < σ → 0 < β → 0 < R → 0 <
    x → 0 < y → (x ^ (-σ) = β * R * y ^ (-σ) ↔ y = (β * R) ^ (1 / σ) * x)) ∧ (∀ {σ θ e : ℝ}, 0 < σ →
    σ ≠ 1 → 0 < θ → θ < 1 → 0 < e → ∃ p : ℝ, 0 < p ∧ CRRAComputeHouseholds.share σ θ p ≠ θ ∧
    CRRAComputeHouseholds.computeDemand σ θ p e ≠ θ * e / p) ∧ (∀ {I : Type*} [Fintype I] {β : I →
    ℝ}, (∀ x : I → ℝ, VotedOwnership.Simplex x → ∀ B : ℝ, (∀ i : I, β i ≤ B) →
    UnequalPatienceComputeGE.aggPatience β x ≤ B) ∧ (∀ x : I → ℝ, VotedOwnership.Simplex x → ∀ b :
    ℝ, (∀ i : I, b ≤ β i) → b ≤ UnequalPatienceComputeGE.aggPatience β x) ∧ (∀ i : I,
    UnequalPatienceComputeGE.aggPatience β (fun j : I => if j = i then (1 : ℝ) else 0) = β i) ∧ (∀ i
    j : I, β i ≠ β j → UnequalPatienceComputeGE.aggPatience β (fun k : I => if k = i then (1 : ℝ)
    else 0) ≠ UnequalPatienceComputeGE.aggPatience β (fun k : I => if k = j then (1 : ℝ) else 0))) ∧
    (∀ {I : Type*} [Fintype I] [Nonempty I] {γ : ℝ} {β x : I → ℝ}, 0 ≤ γ → (∀ i : I, 0 < β i) →
    VotedOwnership.Simplex x → (∀ i : I, 0 < x i) → (∀ i j : I, β i ≠ β j → ConstrainedShares.stepK
    γ 1 β x ≠ x) ∧ (∀ i : I, UnequalPatienceComputeGE.aggPatience β x < β i → x i <
    ConstrainedShares.stepK γ 1 β x i)) ∧ (∀ {S : Type*} [Fintype S] {I : Type*} (π Y : S → ℝ), (∀ s
    : S, 0 ≤ π s) → (∀ s : S, 0 < Y s) → (∃ s t : S, 0 < π s ∧ 0 < π t ∧ Y s < Y t) → ∀ (qE qB : ℝ),
    0 < qB → ∀ (γ : I → ℝ) (u : I → ℝ → ℝ), (∀ i : I, ∀ c : ℝ, c > 0 → HasDerivAt (u i) (c ^ (-γ i))
    c) → ∀ (θ b : I → ℝ), (∀ i : I, ∀ s : S, 0 < θ i * Y s + b i) → (∀ (i : I) (θ' b' : ℝ), qE * θ'
    + qB * b' = qE * θ i + qB * b i → (∀ s : S, 0 < θ' * Y s + b') → ∑ s : S, π s * u i (θ' * Y s +
    b') ≤ ∑ s : S, π s * u i (θ i * Y s + b i)) → (∃ i j : I, γ i < γ j) → ∃ i : I, b i ≠ 0) ∧ (∀ {I
    : Type*} [Fintype I] (b : I → ℝ), ∑ i : I, b i = 0 → (∃ i : I, b i ≠ 0) → ∃ i j : I, b i < 0 ∧ 0
    < b j) ∧ (∀ (u : ℝ → ℝ), StrictConcaveOn ℝ (Set.Ici 0) u → ∀ (a b t : ℝ), 0 ≤ a → a < b → 0 < t
    → t < b - a → u a + u b < u (a + t) + u (b - t)) ∧ (∀ {H : Type*} [Fintype H] [Nonempty H] (u :
    ℝ → ℝ), ConcaveOn ℝ (Set.Ici 0) u → ∀ (C : ℝ), 0 ≤ C → ∀ (x : H → ℝ), (∀ h : H, 0 ≤ x h) → ∑ h :
    H, x h = 1 → DiminishingWelfare.welfare u C x ≤ (Fintype.card H : ℝ) * u (C / Fintype.card H))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ θ p e hσ hσ1 hθ0 hθ1 hp he
    exact CRRAComputeHouseholds.crra_demand
      (σ := σ) (θ := θ) (p := p) (e := e)
      hσ hσ1 hθ0 hθ1 hp he
  · intro σ β R x y hσ hβ hR hx hy
    exact CRRAComputeHouseholds.euler_crra
      (σ := σ) (β := β) (R := R) (x := x) (y := y)
      hσ hβ hR hx hy
  · intro σ θ e hσ hσ1 hθ0 hθ1 he
    exact CRRAComputeHouseholds.log_not_generic
      (σ := σ) (θ := θ) (e := e) hσ hσ1 hθ0 hθ1 he
  · intro I _ β
    obtain ⟨h1, h2, h3, h4, -⟩ :=
      UnequalPatienceComputeGE.aggregate_saving_heterogeneous
        (I := I) (β := β)
    exact ⟨h1, h2, h3, h4⟩
  · intro I _ _ γ β x hγ hβ hx hxpos
    exact UnequalPatienceComputeGE.no_interior_stationary_unequal
      (I := I) (γ := γ) (β := β) (x := x) hγ hβ hx hxpos
  · intro S _ I π Y hπ hY hvar qE qB hqB γ u hu θ b hpos hopt hγ
    exact HeteroCRRADebt.hetero_crra_debt_traded
      (S := S) (I := I) π Y hπ hY hvar qE qB hqB γ u hu θ b
      hpos hopt hγ
  · intro I _ b hb h
    exact HeteroCRRADebt.issuer_and_holder (I := I) b hb h
  · intro u hu a b t ha hab ht htb
    exact DiminishingWelfare.pigou_dalton u hu a b t ha hab ht htb
  · intro H _ _ u hu C hC x hx hs
    exact DiminishingWelfare.equal_maximises (H := H)
      u hu C hC x hx hs

#print axioms HeterogeneousHouseholdWelfare.cited_heterogeneity_bundle

/-- Witness curvatures: type one below one, type two above one, so the opposite-response leg applies
at these numbers. -/
def witnessCurvature : Fin 2 → ℝ := ![1 / 2, 2]

#print axioms HeterogeneousHouseholdWelfare.witnessCurvature

/-- Witness patiences: type two is the uniquely most patient type, so the concentration leg's
hypothesis holds here. -/
def witnessPatience : Fin 2 → ℝ := ![1 / 2, 3 / 4]

#print axioms HeterogeneousHouseholdWelfare.witnessPatience

/-- Witness utilities: identity, so utility comparisons are consumption comparisons and every number
is checkable. -/
def witnessUtility : Fin 2 → ℝ → ℝ :=
  fun _ : Fin 2 => fun x : ℝ => x

#print axioms HeterogeneousHouseholdWelfare.witnessUtility

/-- The witness type population: curvatures `(1 / 2, 2)`, patiences `(1 / 2, 3 / 4)`, equal chosen
weights, identity utilities. -/
def witnessTypes : HouseholdTypes (Fin 2) where
  curvature := witnessCurvature
  patience := witnessPatience
  weight := ![1, 1]
  utility := witnessUtility

#print axioms HeterogeneousHouseholdWelfare.witnessTypes

/-- Witness baseline allocation: one unit to each type. -/
def witnessBaseline : Fin 2 → ℝ := ![1, 1]

#print axioms HeterogeneousHouseholdWelfare.witnessBaseline

/-- Witness reform allocation: type one gains three halves, type two loses one half; aggregate rises
by one. -/
def witnessReform : Fin 2 → ℝ := ![5 / 2, 1 / 2]

#print axioms HeterogeneousHouseholdWelfare.witnessReform

/-- Witness compensated allocation: the reform's aggregate, redistributed so neither type is below
baseline and type two is strictly above. -/
def witnessCompensated : Fin 2 → ℝ := ![1, 2]

#print axioms HeterogeneousHouseholdWelfare.witnessCompensated

/-- **Non-vacuity witness, two types.** Curvatures `1 / 2` and `2` straddle one; patiences `1 / 2`
and `3 / 4` make type two uniquely most patient. The reform `(5 / 2, 1 / 2)` beats the baseline
`(1, 1)` on aggregate consumption (`3` against `2`) and on equal-weighted welfare, loses under
weights `(1, 4)` (`9 / 2` against `5`), is not a Pareto improvement (type two falls to `1 / 2`),
breaks the floor of one the baseline met, and passes the compensation test through `(1, 2)`. At
discount factor `3 / 4`, a return rise from `1` to `2` raises type one's saving share and lowers
type two's; at preference weight `1 / 2`, a compute price rise from `1` to `2` lowers type one's
expenditure share and raises type two's. Aggregate patience at equal shares is `5 / 8`, strictly
between the two patiences. Every headline hypothesis is discharged at these numbers. -/
theorem witness_two_types : witnessTypes.curvature 0 = 1 / 2 ∧ witnessTypes.curvature 1 = 2 ∧
    witnessTypes.patience 0 = 1 / 2 ∧ witnessTypes.patience 1 = 3 / 4 ∧ witnessTypes.patience 0 <
    witnessTypes.patience 1 ∧ aggregateConsumption witnessReform = 3 ∧ aggregateConsumption
    witnessBaseline = 2 ∧ aggregateWelfare witnessTypes.weight witnessTypes.utility witnessBaseline
    < aggregateWelfare witnessTypes.weight witnessTypes.utility witnessReform ∧ aggregateWelfare
    ![1, 4] witnessUtility witnessReform = 9 / 2 ∧ aggregateWelfare ![1, 4] witnessUtility
    witnessBaseline = 5 ∧ aggregateWelfare ![1, 4] witnessUtility witnessReform < aggregateWelfare
    ![1, 4] witnessUtility witnessBaseline ∧ ¬ ParetoDominates witnessUtility witnessReform
    witnessBaseline ∧ witnessReform 1 < witnessBaseline 1 ∧ FloorAtLeast witnessUtility
    witnessBaseline 1 ∧ ¬ FloorAtLeast witnessUtility witnessReform 1 ∧ ParetoDominates
    witnessUtility witnessCompensated witnessBaseline ∧ aggregateConsumption witnessCompensated =
    aggregateConsumption witnessReform ∧ PotentialPareto witnessUtility witnessReform
    witnessBaseline ∧ CRRAComputeHouseholds.savingShare (1 / 2) (3 / 4) 1 <
    CRRAComputeHouseholds.savingShare (1 / 2) (3 / 4) 2 ∧ CRRAComputeHouseholds.savingShare 2 (3 /
    4) 2 < CRRAComputeHouseholds.savingShare 2 (3 / 4) 1 ∧ CRRAComputeHouseholds.share (1 / 2) (1 /
    2) 2 < CRRAComputeHouseholds.share (1 / 2) (1 / 2) 1 ∧ CRRAComputeHouseholds.share 2 (1 / 2) 1 <
    CRRAComputeHouseholds.share 2 (1 / 2) 2 ∧ UnequalPatienceComputeGE.aggPatience witnessPatience
    ![1 / 2, 1 / 2] = 5 / 8 := by
  have hcurvature := curvature_valuation_opposite_response
    (σ₁ := 1 / 2) (σ₂ := 2) (β := 3 / 4) (θ := 1 / 2)
    (R₁ := 1) (R₂ := 2) (p₁ := 1) (p₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hagg : ∀ x y : ℝ,
      aggregateConsumption ![x, y] = x + y := by
    intro x y
    unfold aggregateConsumption
    rw [Fin.sum_univ_two]
    simp
  have hwelfare : ∀ w₀ w₁ x y : ℝ,
      aggregateWelfare ![w₀, w₁] witnessUtility ![x, y]
        = w₀ * x + w₁ * y := by
    intro w₀ w₁ x y
    unfold aggregateWelfare witnessUtility
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpareto_comp : ParetoDominates witnessUtility
      witnessCompensated witnessBaseline := by
    refine ⟨fun i : Fin 2 => by
      fin_cases i <;>
        norm_num [witnessUtility, witnessCompensated,
          witnessBaseline], 1, by
      norm_num [witnessUtility, witnessCompensated,
        witnessBaseline]⟩
  refine ⟨by norm_num [witnessTypes, witnessCurvature],
    by norm_num [witnessTypes, witnessCurvature],
    by norm_num [witnessTypes, witnessPatience],
    by norm_num [witnessTypes, witnessPatience],
    by norm_num [witnessTypes, witnessPatience],
    by
      rw [show witnessReform = ![5 / 2, 1 / 2] from rfl, hagg]
      norm_num,
    by
      rw [show witnessBaseline = ![1, 1] from rfl, hagg]
      norm_num,
    by
      have hbase : aggregateWelfare witnessTypes.weight
            witnessTypes.utility witnessBaseline = 2 := by
        rw [show witnessTypes.weight = ![1, 1] from rfl,
          show witnessTypes.utility = witnessUtility from rfl,
          show witnessBaseline = ![1, 1] from rfl, hwelfare]
        norm_num
      have hreform : aggregateWelfare witnessTypes.weight
            witnessTypes.utility witnessReform = 3 := by
        rw [show witnessTypes.weight = ![1, 1] from rfl,
          show witnessTypes.utility = witnessUtility from rfl,
          show witnessReform = ![5 / 2, 1 / 2] from rfl, hwelfare]
        norm_num
      rw [hbase, hreform]
      norm_num,
    by
      rw [show witnessReform = ![5 / 2, 1 / 2] from rfl, hwelfare]
      norm_num,
    by
      rw [show witnessBaseline = ![1, 1] from rfl, hwelfare]
      norm_num,
    by
      rw [show witnessReform = ![5 / 2, 1 / 2] from rfl,
        show witnessBaseline = ![1, 1] from rfl, hwelfare, hwelfare]
      norm_num,
    fun h : ParetoDominates witnessUtility witnessReform
        witnessBaseline => by
      have h1 := h.1 1
      norm_num [witnessUtility, witnessReform,
        witnessBaseline] at h1,
    by norm_num [witnessReform, witnessBaseline],
    fun i : Fin 2 => by
      fin_cases i <;>
        norm_num [witnessUtility, witnessBaseline],
    fun hfloor : FloorAtLeast witnessUtility witnessReform 1 => by
      have h1 := hfloor 1
      norm_num [witnessUtility, witnessReform] at h1,
    hpareto_comp,
    by
      rw [show witnessCompensated = ![1, 2] from rfl,
        show witnessReform = ![5 / 2, 1 / 2] from rfl, hagg, hagg]
      norm_num,
    ⟨witnessCompensated, hpareto_comp, le_of_eq (by
      rw [show witnessCompensated = ![1, 2] from rfl,
        show witnessReform = ![5 / 2, 1 / 2] from rfl, hagg, hagg]
      norm_num)⟩,
    hcurvature.1, hcurvature.2.1, hcurvature.2.2.1,
    hcurvature.2.2.2,
    by
      norm_num [UnequalPatienceComputeGE.aggPatience,
        witnessPatience, Fin.sum_univ_two]⟩

#print axioms HeterogeneousHouseholdWelfare.witness_two_types


/-- **Headline witness.** Pareto agreement and compensation
applied at the two type witness. The compensated allocation
dominates the baseline. Equal weights rank it strictly above.
The reform passes the compensation test. -/
theorem pareto_headline_witness :
    aggregateWelfare ![1, 1] witnessUtility witnessBaseline
        < aggregateWelfare ![1, 1] witnessUtility
            witnessCompensated ∧
      PotentialPareto witnessUtility witnessReform
        witnessBaseline ∧
      ∃ c' : Fin 2 → ℝ,
        ParetoDominates witnessUtility c' witnessBaseline ∧
          aggregateConsumption c'
            = aggregateConsumption witnessReform := by
  have hdom : ParetoDominates witnessUtility witnessCompensated
      witnessBaseline := by
    refine ⟨fun i => ?_, 1, ?_⟩
    · fin_cases i <;>
        norm_num [witnessUtility, witnessCompensated,
          witnessBaseline]
    · norm_num [witnessUtility, witnessCompensated,
        witnessBaseline]
  have hagg := pareto_implies_weighted_aggregate
    (w := ![1, 1]) (u := witnessUtility)
    (c := witnessCompensated) (d := witnessBaseline)
    (fun i => by fin_cases i <;> norm_num) hdom
  have hstrict := hagg.2 (fun i _ => by
    fin_cases i <;> norm_num)
  have hcomp := compensation_exists_of_surplus
    (u := witnessUtility) (c := witnessReform)
    (d := witnessBaseline) (i0 := 0)
    (fun i a b hab => hab)
    (by norm_num [aggregateConsumption, Fin.sum_univ_two,
      witnessBaseline, witnessReform])
  obtain ⟨c', hc'dom, hc'agg, -⟩ := hcomp.2
  exact ⟨hstrict, hcomp.1, c', hc'dom, hc'agg⟩

#print axioms HeterogeneousHouseholdWelfare.pareto_headline_witness

end HeterogeneousHouseholdWelfare
