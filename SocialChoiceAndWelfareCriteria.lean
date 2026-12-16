/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FloorDesignCosts
import ComputeResilienceWelfareBoundary
import AmendmentCycles
import GovernanceWelfare

/-!
# Social choice and welfare criteria (Stage 1354)

Milestone 8 compares regimes, and every comparison in it runs
through a criterion: Stage 1286 (`FloorDesignCosts`) showed the
welfare sign of the issuance floor flips between utilitarian log
welfare and a supplied patience-weighted criterion; Stage 1206
(`ComputeResilienceWelfareBoundary`) stated a three-objective
resilience frontier and claimed no scalar ranking across it;
draft Stage 1299 compared the two regimes by Pareto dominance
alone and found the ranking turns on what binds. This stage
states the criteria comparison once, over one common allocation
space, and separates what the mathematics settles from what it
cannot: when criteria must agree, when they provably disagree,
and where no scalar criterion represents the underlying ordering
at all.

**Normatively explicit.** The choice of criterion — utilitarian
sum, which weights, maximin floor, Pareto restraint, which voting
rule — is a value judgement supplied to the model. It is never
derived inside the model, and no theorem below derives it. What
is derived is the consequence of each supplied choice: agreement
under Pareto dominance, disagreement off it, the exact weight at
which a weighted ranking flips, and the non-existence of scalar
weights or scores representing certain frontier and majority
orderings. A ranking stated without naming its criterion is, by
the NEGATIVEs below, not a result.

The common space is allocations `c : ι → ℝ` over a finite agent
set `ι`. Four criteria are compared on it: the utilitarian sum,
a weighted sum with supplied weights, the maximin floor (the
worst-off agent's allocation), and Pareto dominance, which is a
partial order rather than a score. Majority rule over a menu
(Stages 1265, 1267) is the social-choice counterpart: a
collective ordering that need not be representable by any score
at all.

**Results.**

* `pareto_weak_agreement`, `pareto_strict_agreement`: agreement
  is forced exactly where Pareto speaks. If `c` is weakly better
  than `d` for every agent, every monotone criterion scores `c`
  at least as high as `d`; if `c` Pareto-dominates `d`, every
  strictly Pareto-respecting criterion scores `c` strictly
  higher. Criterion choice is irrelevant on Pareto-comparable
  pairs.
* `utilitarian_strict`, `weighted_strict`: the utilitarian sum
  and any weighted sum with strictly positive weights strictly
  respect Pareto dominance, so both belong to the agreeing class
  above. Zero or negative weights leave that class; positivity
  of the weights is a supplied normative choice, stated as a
  hypothesis wherever it is used.
* `floor_weak_not_strict_NEGATIVE` (NEGATIVE): the maximin floor
  is monotone but not strictly: raising an agent who is not the
  worst off is a Pareto improvement the floor cannot see. Floor
  criteria and sum criteria therefore already differ in what
  they count as an improvement, before any trade-off is priced.
* `weight_threshold_flip`: on a two-agent trade-off — `c` better
  for agent `0`, worse for agent `1` — the weighted ranking
  flips at the exact threshold weight
  `(d 1 - c 1) / (c 0 - d 0)` on agent `0` (agent `1` weighted
  `1`): below it `d` ranks above `c`, above it `c` ranks above
  `d`, at it they tie. The threshold is derived; which side of
  it society sits on is the supplied judgement.
* `criteria_disagree_NEGATIVE` (NEGATIVE, headline): on the same
  pair `c = ![4, 1]`, `d = ![2, 2]`, the utilitarian sum ranks
  `c` above `d` (`5 > 4`), the floor ranks `d` above `c`
  (`2 > 1`), weights `![1, 3]` rank `d` above `c` and weights
  `![3, 1]` rank `c` above `d`, and neither allocation
  Pareto-dominates the other. There is no criterion-free ranking
  of this pair, and Pareto silence is exactly where the supplied
  criterion does all the work.
* `disagreement_implies_incomparable`: the general form. If one
  monotone criterion strictly ranks `c` above `d` and another
  strictly ranks `d` above `c`, then neither allocation is
  weakly Pareto-better than the other. Strict disagreement
  between monotone criteria certifies Pareto incomparability;
  conversely, by the agreement theorems, incomparability is
  necessary for disagreement.
* `frontier_point_no_scalarisation_NEGATIVE` (NEGATIVE): the
  allocation `![1, 1]` is Pareto-incomparable with both
  `![3, 0]` and `![0, 3]`, yet no nonnegative weights rank it
  strictly above both: every weighted sum with nonnegative
  weights scores it weakly below at least one extreme. A
  nonconvex frontier point can be Pareto-undominated and still
  invisible to every scalarisation. This is the allocation-space
  form of Stage 1206's refusal to scalar-rank its frontier; the
  Stage 1206 frontier monotonicities and payment identity are
  cited whole in `cited_frontier_no_scalar_ranking`.
* `cited_welfare_sign_flip`: Stage 1286 cited and read as a
  criteria statement. Utilitarian log welfare ranks the interior
  split `![1 / 4, 3 / 4]` above the concentration vertex
  `![0, 1]` at every background `y > 0`; the supplied
  patience-weighted criterion agrees at background `1 / 10` and
  reverses at background `1`. Beside it, Stage 432: every
  full-payout rule is Pareto efficient, so Pareto does not rank
  distribution rules, while utilitarian log welfare ranks the
  equal rule above pro rata and the rights leg ranks pro rata
  above equal for the owner. Same allocations, opposite
  rankings, each correct under its named criterion.
* `majority_cycle_no_score_NEGATIVE` (NEGATIVE): the social-choice
  limit. Stage 1267's majority cycle — A beats B, B beats C,
  C beats A, nothing on the menu unbeaten — has no score
  function representing majority beats: scores would have to
  increase strictly around the cycle. No welfare function, of
  any of the forms above or any other, rationalises majority
  rule on that menu; agenda order, not a criterion, selects the
  winner. Stage 1265's rule-dependence leg is cited beside it:
  one menu, majority carries the challenger, supermajority
  carries neither, capped weights carry the status quo.
* `witness_criteria`: non-vacuity. Every headline hypothesis is
  discharged at concrete numbers: the disagreeing pair with all
  four criterion values computed, the flip threshold `1 / 2`
  with rankings on both sides and the tie at it, a
  Pareto-dominating allocation on which all criteria agree, and
  the nonconvex frontier triple.

**Supplied:** the criterion itself in every comparison — the
weights and their positivity, the floor as the object of
concern, Pareto restraint, the voting rule and quota — together
with the allocations being compared and, in the cited legs, the
patience profile, background, pool, policy space and payoff
matrix of the cited stages. **Derived:** forced agreement on
Pareto-comparable pairs, strictness of the sum criteria,
non-strictness of the floor, the exact flip threshold, the
headline disagreement, incomparability from disagreement,
non-scalarisability of the nonconvex frontier point, and
non-representability of the majority cycle by any score.

**Built on.** Stage 1286 (`FloorDesignCosts`:
`welfare_sign_not_unambiguous`, `utilWelfare`,
`patienceWelfare`), Stage 1206
(`ComputeResilienceWelfareBoundary`: `frontier`,
`resilience_frontier`, `no_free_resilience`), Stage 432
(`GovernanceWelfare`: `full_payout_pareto`,
`pro_rata_not_utilitarian`, `equal_violates_rights`), Stage 1265
(`VotingRulesOnMenu`: `Beats`, `majorityRule`,
`rule_choice_not_chosen`, reached through Stage 1267's imports),
Stage 1267 (`AmendmentCycles`: `majority_cycle`, `cycleA`,
`cycleB`, `cycleC`, `cyclePay`, `cycleShares`). Draft Stage
1299's Pareto comparison of the regimes is the context this
stage generalises; it is not imported and nothing below depends
on it. Every cited statement is used as proved in its stage,
not re-derived.

**Status: PARTIAL.** The comparison is stated once over finite
allocation spaces with the four criteria above and majority
rule on the Stage 1267 menu. Not included: an Arrow-style
impossibility theorem over all social welfare functions (only
the concrete cycle and its non-representability), leximin and
other refinements of the floor, criteria over lotteries or
intertemporal paths beyond the cited legs, endogenous formation
of the criterion or the weights, and any derivation of which
criterion a society should supply — that choice is normative
and remains outside the model by design.

**Not claimed.** That any one criterion is correct; that
utilitarian, weighted, floor or Pareto rankings coincide off
Pareto-comparable pairs (the NEGATIVEs show they do not); that
frontier points are scalarisable in general; that majority rule
is rationalisable; or any number about a real economy. The
criterion is supplied, never derived.
-/

namespace SocialChoiceAndWelfareCriteria

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A welfare criterion over allocations `ι → ℝ`: a score
function, supplied as a value judgement, together with the one
discipline every criterion here obeys — monotonicity in each
agent's allocation. The score itself is not derived anywhere;
monotonicity is the only property the agreement theorems use.
Each field on its own line with its own type. -/
structure Criterion (ι : Type*) [Fintype ι] where
  score : (ι → ℝ) → ℝ
  monotone : ∀ (c d : ι → ℝ), (∀ i : ι, d i ≤ c i) →
    score d ≤ score c

#print axioms SocialChoiceAndWelfareCriteria.Criterion

/-- Weak Pareto betterness: every agent weakly better off. The
partial order on allocations that no criterion choice can
override. -/
def ParetoWeak (c d : ι → ℝ) : Prop :=
  ∀ i : ι, d i ≤ c i

#print axioms SocialChoiceAndWelfareCriteria.ParetoWeak

/-- Pareto dominance: every agent weakly better off and some
agent strictly better off. -/
def ParetoDominates (c d : ι → ℝ) : Prop :=
  (∀ i : ι, d i ≤ c i) ∧ ∃ i : ι, d i < c i

#print axioms SocialChoiceAndWelfareCriteria.ParetoDominates

/-- Criterion `crit` strictly ranks allocation `c` above
allocation `d`. -/
def RanksAbove (crit : Criterion ι) (c d : ι → ℝ) : Prop :=
  crit.score d < crit.score c

#print axioms SocialChoiceAndWelfareCriteria.RanksAbove

/-- The utilitarian score: the unweighted sum of allocations.
Equal weight on every agent is the supplied judgement encoded
here. -/
def utilitarianScore (c : ι → ℝ) : ℝ :=
  ∑ i, c i

#print axioms SocialChoiceAndWelfareCriteria.utilitarianScore

/-- The weighted score with supplied weights `w`: the
`w`-weighted sum of allocations. Which agents count for how
much is exactly the normative content of `w`. -/
def weightedScore (w : ι → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, w i * c i

#print axioms SocialChoiceAndWelfareCriteria.weightedScore

/-- The maximin floor score: the worst-off agent's allocation.
Only the minimum counts; every other agent's allocation is
invisible to this criterion. -/
def floorScore (c : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty c

#print axioms SocialChoiceAndWelfareCriteria.floorScore

/-- The utilitarian criterion, as a `Criterion`: sum score,
monotone agent by agent. -/
def utilitarianCriterion : Criterion ι where
  score := utilitarianScore
  monotone := fun (c d : ι → ℝ) (h : ∀ i : ι, d i ≤ c i) =>
    Finset.sum_le_sum (fun (i : ι) (_ : i ∈ Finset.univ) => h i)

#print axioms SocialChoiceAndWelfareCriteria.utilitarianCriterion

/-- The weighted criterion with supplied nonnegative weights.
Nonnegativity is what keeps the weighted sum monotone; it is a
hypothesis supplied with the weights, not a derived fact. -/
def weightedCriterion (w : ι → ℝ) (hw : ∀ i : ι, 0 ≤ w i) :
    Criterion ι where
  score := weightedScore w
  monotone := fun (c d : ι → ℝ) (h : ∀ i : ι, d i ≤ c i) =>
    Finset.sum_le_sum (fun (i : ι) (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h i) (hw i))

#print axioms SocialChoiceAndWelfareCriteria.weightedCriterion

/-- The maximin floor criterion, as a `Criterion`: floor score,
monotone because raising every allocation weakly raises the
minimum. Strictness fails; see
`floor_weak_not_strict_NEGATIVE`. -/
def floorCriterion : Criterion ι where
  score := floorScore
  monotone := fun (c d : ι → ℝ) (h : ∀ i : ι, d i ≤ c i) =>
    Finset.le_inf' Finset.univ_nonempty c
      (fun (i : ι) (_ : i ∈ Finset.univ) =>
        le_trans
          (Finset.inf'_le d
            (Finset.mem_univ i))
          (h i))

#print axioms SocialChoiceAndWelfareCriteria.floorCriterion

/-- A criterion strictly respects Pareto dominance: every Pareto
improvement is a strict score improvement. The sum criteria
have this property at positive weights; the floor does not. -/
def StrictlyRespectsPareto (crit : Criterion ι) : Prop :=
  ∀ (c d : ι → ℝ), ParetoDominates c d →
    crit.score d < crit.score c

#print axioms SocialChoiceAndWelfareCriteria.StrictlyRespectsPareto

omit [Nonempty ι] in
/-- **Agreement is forced on Pareto-comparable pairs, weak
form.** If `c` is weakly better than `d` for every agent, then
every monotone criterion — utilitarian, weighted, floor, or any
other supplied score obeying the monotonicity discipline —
scores `c` at least as high as `d`. On such pairs the normative
choice of criterion cannot change the ranking; disagreement
requires a genuine trade-off. -/
theorem pareto_weak_agreement (c d : ι → ℝ)
    (h : ParetoWeak c d) :
    ∀ crit : Criterion ι, crit.score d ≤ crit.score c := by
  intro crit
  exact crit.monotone c d h

#print axioms SocialChoiceAndWelfareCriteria.pareto_weak_agreement

omit [Nonempty ι] in
/-- **Agreement is forced on Pareto-comparable pairs, strict
form.** If `c` Pareto-dominates `d`, every strictly
Pareto-respecting criterion strictly ranks `c` above `d`. The
strictness hypothesis is exactly what separates the sum
criteria from the floor. -/
theorem pareto_strict_agreement (c d : ι → ℝ)
    (h : ParetoDominates c d) :
    ∀ crit : Criterion ι, StrictlyRespectsPareto crit →
      RanksAbove crit c d := by
  intro crit hcrit
  exact hcrit c d h

#print axioms SocialChoiceAndWelfareCriteria.pareto_strict_agreement

omit [Nonempty ι] in
/-- **The utilitarian sum strictly respects Pareto dominance.**
A weak improvement for every agent with a strict improvement
for some agent strictly raises the sum. The utilitarian
criterion therefore agrees with every other strictly respecting
criterion on Pareto-comparable pairs. -/
theorem utilitarian_strict :
    StrictlyRespectsPareto (utilitarianCriterion (ι := ι)) := by
  intro c d h
  obtain ⟨hweak, i, hi⟩ := h
  exact Finset.sum_lt_sum
    (fun (j : ι) (_ : j ∈ Finset.univ) => hweak j)
    ⟨i, Finset.mem_univ i, hi⟩

#print axioms SocialChoiceAndWelfareCriteria.utilitarian_strict

omit [Nonempty ι] in
/-- **A weighted sum with strictly positive weights strictly
respects Pareto dominance.** Positivity of every weight is the
supplied judgement that every agent counts; at a zero weight
the strict improvement of that agent is invisible and the
conclusion fails in general. -/
theorem weighted_strict (w : ι → ℝ) (hw : ∀ i : ι, 0 < w i) :
    StrictlyRespectsPareto
      (weightedCriterion w (fun i : ι => (hw i).le)) := by
  intro c d h
  obtain ⟨hweak, i, hi⟩ := h
  exact Finset.sum_lt_sum
    (fun (j : ι) (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hweak j) (hw j).le)
    ⟨i, Finset.mem_univ i,
      mul_lt_mul_of_pos_left hi (hw i)⟩

#print axioms SocialChoiceAndWelfareCriteria.weighted_strict

/-- **The floor is bounded by every agent and bounds every
common floor.** Two elementary legs fixing what the maximin
score is: `floorScore c ≤ c i` for each agent `i`, and any
number weakly below every allocation is weakly below the floor
score. -/
theorem floorScore_bounds (c : ι → ℝ) (a : ℝ)
    (ha : ∀ i : ι, a ≤ c i) :
    (∀ i : ι, floorScore c ≤ c i) ∧ a ≤ floorScore c := by
  refine ⟨fun i : ι => Finset.inf'_le c
    (Finset.mem_univ i), ?_⟩
  exact Finset.le_inf' Finset.univ_nonempty c
    (fun (i : ι) (_ : i ∈ Finset.univ) => ha i)

#print axioms SocialChoiceAndWelfareCriteria.floorScore_bounds

/-- **NEGATIVE: the floor does not strictly respect Pareto
dominance.** The allocation `![2, 1]` Pareto-dominates `![1, 1]`
— agent `0` strictly better, agent `1` unchanged — while both
floor scores equal `1`. A maximin criterion counts no
improvement that leaves the worst-off agent where they were, so
floor and sum criteria disagree about what an improvement is,
before any trade-off between agents is even priced. Which
notion of improvement to use is supplied, not derived. -/
theorem floor_weak_not_strict_NEGATIVE :
    ParetoDominates (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ∧
    floorScore (![2, 1] : Fin 2 → ℝ) = 1 ∧
    floorScore (![1, 1] : Fin 2 → ℝ) = 1 ∧
    ¬ StrictlyRespectsPareto (floorCriterion (ι := Fin 2)) := by
  have hfloor1 : floorScore (![2, 1] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![2, 1] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![2, 1] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  have hfloor2 : floorScore (![1, 1] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![1, 1] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![1, 1] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  have hdom : ParetoDominates (![2, 1] : Fin 2 → ℝ)
      (![1, 1] : Fin 2 → ℝ) := by
    refine ⟨fun i : Fin 2 => by fin_cases i <;> norm_num, ?_⟩
    exact ⟨0, by norm_num⟩
  refine ⟨hdom, hfloor1, hfloor2, ?_⟩
  intro hstrict
  have hlt := hstrict (![2, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
    hdom
  change floorScore (![1, 1] : Fin 2 → ℝ)
    < floorScore (![2, 1] : Fin 2 → ℝ) at hlt
  rw [hfloor1, hfloor2] at hlt
  exact lt_irrefl 1 hlt

#print axioms SocialChoiceAndWelfareCriteria.floor_weak_not_strict_NEGATIVE

/-- **The weighted ranking flips at an exact threshold.** Two
agents, a genuine trade-off: `c` is strictly better for agent
`0` and strictly worse for agent `1`. With weight `t` on agent
`0` and weight `1` on agent `1`, the weighted ranking is
decided by comparing `t` with the threshold
`(d 1 - c 1) / (c 0 - d 0)`: below it `d` ranks strictly above
`c`, at it the scores tie, above it `c` ranks strictly above
`d`. The threshold is derived from the allocations; the weight
placed on agent `0` relative to agent `1` is the supplied
judgement that selects the ranking. -/
theorem weight_threshold_flip (c d : Fin 2 → ℝ)
    (h0 : d 0 < c 0) (_h1 : c 1 < d 1) :
    (∀ t : ℝ, t < (d 1 - c 1) / (c 0 - d 0) →
      weightedScore ![t, 1] c < weightedScore ![t, 1] d) ∧
    weightedScore ![(d 1 - c 1) / (c 0 - d 0), 1] c
      = weightedScore ![(d 1 - c 1) / (c 0 - d 0), 1] d ∧
    (∀ t : ℝ, (d 1 - c 1) / (c 0 - d 0) < t →
      weightedScore ![t, 1] d < weightedScore ![t, 1] c) := by
  have hpos : (0 : ℝ) < c 0 - d 0 := by linarith
  have hscore : ∀ (t : ℝ) (x : Fin 2 → ℝ),
      weightedScore ![t, 1] x = t * x 0 + x 1 := by
    intro t x
    simp [weightedScore, Fin.sum_univ_two]
  refine ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [hscore t c, hscore t d]
    have hkey : t * (c 0 - d 0) < d 1 - c 1 := by
      have h := mul_lt_mul_of_pos_right ht hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at h
    rw [mul_sub] at hkey
    linarith
  · rw [hscore _ c, hscore _ d]
    have hkey : (d 1 - c 1) / (c 0 - d 0) * (c 0 - d 0)
        = d 1 - c 1 := div_mul_cancel₀ _ hpos.ne'
    rw [mul_sub] at hkey
    linarith
  · rw [hscore t c, hscore t d]
    have hkey : d 1 - c 1 < t * (c 0 - d 0) := by
      have h := mul_lt_mul_of_pos_right ht hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at h
    rw [mul_sub] at hkey
    linarith

#print axioms SocialChoiceAndWelfareCriteria.weight_threshold_flip

omit [Nonempty ι] in
/-- **Strict disagreement certifies Pareto incomparability.** If
one monotone criterion strictly ranks `c` above `d` and another
strictly ranks `d` above `c`, then neither allocation is weakly
Pareto-better than the other: weak betterness would force every
monotone criterion to score the better allocation at least as
high, contradicting the strict ranking against it. Together
with `pareto_weak_agreement` this locates disagreement exactly:
monotone criteria can strictly disagree only off the Pareto
order, and there the supplied criterion decides. -/
theorem disagreement_implies_incomparable (c d : ι → ℝ)
    (crit₁ crit₂ : Criterion ι)
    (h₁ : RanksAbove crit₁ c d) (h₂ : RanksAbove crit₂ d c) :
    ¬ ParetoWeak c d ∧ ¬ ParetoWeak d c := by
  refine ⟨fun hweak => ?_, fun hweak => ?_⟩
  · have hle := crit₂.monotone c d hweak
    exact not_lt_of_ge hle h₂
  · have hle := crit₁.monotone d c hweak
    exact not_lt_of_ge hle h₁

#print axioms SocialChoiceAndWelfareCriteria.disagreement_implies_incomparable

/-- **NEGATIVE (headline): criteria disagree on the same pair of
allocations.** On `c = ![4, 1]` against `d = ![2, 2]`: the
utilitarian sum ranks `c` above `d` (`5 > 4`); the maximin
floor ranks `d` above `c` (`2 > 1`); weights `![1, 3]`, counting
agent `1` three times agent `0`, rank `d` above `c`
(`8 > 7`); weights `![3, 1]` rank `c` above `d` (`13 > 8`);
and neither allocation Pareto-dominates the other. Every ranking
is correct under its named criterion and no criterion-free
ranking exists. The choice among these criteria — equal
weights, unequal weights, worst-off first, Pareto restraint —
is a value judgement supplied to the model, never derived from
the allocations. -/
theorem criteria_disagree_NEGATIVE :
    utilitarianScore (![2, 2] : Fin 2 → ℝ)
      < utilitarianScore (![4, 1] : Fin 2 → ℝ) ∧
    floorScore (![4, 1] : Fin 2 → ℝ)
      < floorScore (![2, 2] : Fin 2 → ℝ) ∧
    weightedScore ![1, 3] (![4, 1] : Fin 2 → ℝ)
      < weightedScore ![1, 3] (![2, 2] : Fin 2 → ℝ) ∧
    weightedScore ![3, 1] (![2, 2] : Fin 2 → ℝ)
      < weightedScore ![3, 1] (![4, 1] : Fin 2 → ℝ) ∧
    ¬ ParetoDominates (![4, 1] : Fin 2 → ℝ) (![2, 2] : Fin 2 → ℝ) ∧
    ¬ ParetoDominates (![2, 2] : Fin 2 → ℝ) (![4, 1] : Fin 2 → ℝ) := by
  have hfloorc : floorScore (![4, 1] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![4, 1] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![4, 1] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  have hfloord : floorScore (![2, 2] : Fin 2 → ℝ) = 2 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![2, 2] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![2, 2] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  refine ⟨by norm_num [utilitarianScore, Fin.sum_univ_two],
    (by rw [hfloorc, hfloord]; norm_num),
    by norm_num [weightedScore, Fin.sum_univ_two],
    by norm_num [weightedScore, Fin.sum_univ_two],
    fun h => by
      have hle := h.1 1
      norm_num at hle,
    fun h => by
      have hle := h.1 0
      norm_num at hle⟩

#print axioms SocialChoiceAndWelfareCriteria.criteria_disagree_NEGATIVE

/-- **NEGATIVE: a Pareto-undominated frontier point that no
scalar weights select.** The balanced allocation `![1, 1]` is
Pareto-incomparable with each extreme `![3, 0]` and `![0, 3]` —
no one of the three dominates another — yet for every
nonnegative weight vector, the weighted score of `![1, 1]` is
weakly below that of at least one extreme: ranking it strictly
above `![3, 0]` needs agent `1` weighted more than twice agent
`0`, ranking it strictly above `![0, 3]` needs the reverse, and
nonnegative weights cannot do both. Scalarisation over a
nonconvex frontier is not a neutral representation of the
Pareto order; it silently discards undominated points. This is
the allocation-space content of Stage 1206's frontier without a
scalar ranking. -/
theorem frontier_point_no_scalarisation_NEGATIVE :
    ¬ ParetoDominates (![3, 0] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ∧
    ¬ ParetoDominates (![0, 3] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ∧
    ¬ ParetoDominates (![1, 1] : Fin 2 → ℝ) (![3, 0] : Fin 2 → ℝ) ∧
    ¬ ParetoDominates (![1, 1] : Fin 2 → ℝ) (![0, 3] : Fin 2 → ℝ) ∧
    ∀ w : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ w i) →
      weightedScore w (![1, 1] : Fin 2 → ℝ)
        ≤ weightedScore w (![3, 0] : Fin 2 → ℝ) ∨
      weightedScore w (![1, 1] : Fin 2 → ℝ)
        ≤ weightedScore w (![0, 3] : Fin 2 → ℝ) := by
  refine ⟨fun h => by
      have hle := h.1 1
      norm_num at hle,
    fun h => by
      have hle := h.1 0
      norm_num at hle,
    fun h => by
      have hle := h.1 0
      norm_num at hle,
    fun h => by
      have hle := h.1 1
      norm_num at hle,
    fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hC⟩ := hcon
  simp only [weightedScore, Fin.sum_univ_two] at hA hC
  norm_num at hA hC
  have hw0 : 0 ≤ w 0 := hw 0
  have hw1 : 0 ≤ w 1 := hw 1
  linarith

#print axioms SocialChoiceAndWelfareCriteria.frontier_point_no_scalarisation_NEGATIVE

/-- **Cited: the Stage 1286 sign flip and the Stage 432 Pareto
silence, read as criteria statements.** Stage 1286
`welfare_sign_not_unambiguous`: utilitarian log welfare ranks
the interior split above the concentration vertex at every
background `y > 0`, while the supplied patience-weighted
criterion ranks the interior split above the vertex at
background `1 / 10` and below it at background `1` — agreement
at one background, strict disagreement at another, same pair of
allocations. Stage 432 `full_payout_pareto`: every full-payout
distribution rule is Pareto efficient, so Pareto does not rank
the rules; `pro_rata_not_utilitarian` and
`equal_violates_rights`: utilitarian log welfare ranks the equal
rule above pro rata while the owner receives strictly less
under equal than under pro rata. In each leg the ranking is a
property of the named criterion, not of the allocations alone. -/
theorem cited_welfare_sign_flip :
    (∀ y : ℝ, 0 < y →
      FloorDesignCosts.utilWelfare y 1 ![0, 1]
        < FloorDesignCosts.utilWelfare y 1 ![1 / 4, 3 / 4]) ∧
    FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1
        ![0, 1]
      < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] (1 / 10) 1
        ![1 / 4, 3 / 4] ∧
    FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] 1 1
        ![1 / 4, 3 / 4]
      < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] 1 1
        ![0, 1] ∧
    FloorDesignCosts.utilWelfare 1 1 ![0, 1]
      < FloorDesignCosts.utilWelfare 1 1 ![1 / 4, 3 / 4] ∧
    (∀ (H : Type*) [Fintype H] (u : ℝ → ℝ), StrictMono u →
      ∀ (b d d' : H → ℝ) {T : ℝ}, (∑ i, d i) = T →
        (∑ i, d' i) ≤ T →
        (∀ i : H, u (b i + d i) ≤ u (b i + d' i)) →
        ∀ i : H, u (b i + d' i) = u (b i + d i)) ∧
    (∑ i, Real.log (GovernanceWelfare.b2 i
        + GovernanceWelfare.proRata 2 GovernanceWelfare.x2 i))
      < ∑ i, Real.log (GovernanceWelfare.b2 i
        + GovernanceWelfare.equalRule 2 i) ∧
    GovernanceWelfare.equalRule (H := Fin 2) 2 0
      < GovernanceWelfare.proRata 2 GovernanceWelfare.x2 0 := by
  obtain ⟨hutil, hpat1, hpat2⟩ :=
    FloorDesignCosts.welfare_sign_not_unambiguous
  refine ⟨hutil, hpat1, hpat2, hutil 1 one_pos, ?_,
    GovernanceWelfare.pro_rata_not_utilitarian,
    GovernanceWelfare.equal_violates_rights⟩
  intro H _ u hu b d d' T hd hd' hge
  exact GovernanceWelfare.full_payout_pareto (H := H) u hu b d d'
    hd hd' hge

#print axioms SocialChoiceAndWelfareCriteria.cited_welfare_sign_flip

/-- **Cited: the Stage 1206 frontier carries no scalar ranking.**
Stage 1206 `resilience_frontier`: raising the reserve weakly
lowers insolvent mass and worst-state shortfall, weakly raises
holding cost, expected consumption obeys the payment identity,
and past full cover extra reserve at positive holding cost
strictly lowers expected consumption with insolvent mass
already zero — that frontier segment improves no objective.
Stage 1206 `no_free_resilience`: any policy change weakly
raising consumption in every state pays for its shortfall
reduction state by state, and total incidence of an exhausting
allocation cannot fall below the loss. The three frontier
objectives — expected consumption, insolvent mass, worst-state
shortfall — move against each other along the frontier, and
Stage 1206 claims no scalar ranking across them; choosing
weights among the objectives is the same supplied judgement as
choosing welfare weights, and
`frontier_point_no_scalarisation_NEGATIVE` shows scalarisation
can additionally hide undominated points outright. -/
theorem cited_frontier_no_scalar_ranking :
    (∀ (S : Type*) [Fintype S] [Nonempty S] [DecidableEq S]
      (μ Y L : S → ℝ), (∀ s : S, 0 ≤ μ s) → (∑ s, μ s) = 1 →
      ∀ {κ : ℝ}, 0 ≤ κ →
      ∀ (pol pol' :
        ComputeResilienceWelfareBoundary.ResiliencePolicy),
      pol'.poolPrem = pol.poolPrem → pol.reserve ≤ pol'.reserve →
      (ComputeResilienceWelfareBoundary.frontier μ Y L κ pol').2.1
        ≤ (ComputeResilienceWelfareBoundary.frontier μ Y L κ
          pol).2.1 ∧
      (ComputeResilienceWelfareBoundary.frontier μ Y L κ pol').2.2
        ≤ (ComputeResilienceWelfareBoundary.frontier μ Y L κ
          pol).2.2 ∧
      κ * pol.reserve ≤ κ * pol'.reserve ∧
      (ComputeResilienceWelfareBoundary.frontier μ Y L κ pol).1
        = (∑ s, μ s * Y s) - κ * pol.reserve - pol.poolPrem
          - ∑ s, μ s * max (L s - pol.reserve) 0 ∧
      (0 < κ → pol.reserve < pol'.reserve →
        (∀ s : S, L s ≤ pol.reserve) →
        (ComputeResilienceWelfareBoundary.frontier μ Y L κ
            pol').1
          < (ComputeResilienceWelfareBoundary.frontier μ Y L κ
            pol).1 ∧
        (ComputeResilienceWelfareBoundary.frontier μ Y L κ
            pol).2.1 = 0 ∧
        (ComputeResilienceWelfareBoundary.frontier μ Y L κ
            pol').2.1 = 0)) ∧
    (∀ (S ι' : Type*) [Fintype S] [Fintype ι'] [Nonempty S]
      [DecidableEq S] (Y L : S → ℝ) (κ : ℝ)
      (pol pol' :
        ComputeResilienceWelfareBoundary.ResiliencePolicy),
      (∀ s : S, ComputeResilienceWelfareBoundary.consAt Y L κ pol s
        ≤ ComputeResilienceWelfareBoundary.consAt Y L κ pol' s) →
      (∀ s : S, κ * (pol'.reserve - pol.reserve)
          + (pol'.poolPrem - pol.poolPrem)
        ≤ max (L s - pol.reserve) 0
          - max (L s - pol'.reserve) 0) ∧
      (pol'.reserve = pol.reserve →
        pol'.poolPrem = pol.poolPrem →
        ∀ s : S,
          ComputeResilienceWelfareBoundary.consAt Y L κ pol' s
            = ComputeResilienceWelfareBoundary.consAt Y L κ pol s) ∧
      (0 < κ → pol.reserve < pol'.reserve →
        pol.poolPrem ≤ pol'.poolPrem →
        (∀ s : S, L s ≤ pol.reserve) →
        ∀ s : S,
          ComputeResilienceWelfareBoundary.consAt Y L κ pol' s
            < ComputeResilienceWelfareBoundary.consAt Y L κ pol s) ∧
      (∀ (inc : ComputeLossIncidence.Incidence S ι'),
        ComputeLossIncidence.Exhausts L inc →
        ∀ (_y : ComputeIncomeRiskSharing.Income S ι')
          (τ : ComputeIncomeRiskSharing.Transfer S ι'),
        ComputeIncomeRiskSharing.Balanced τ →
        ∀ s : S, ¬ ∑ k, inc k s < L s)) := by
  refine ⟨fun S _ _ _ μ Y L hμnn hμ1 κ hκ pol pol' hprem hR =>
    ComputeResilienceWelfareBoundary.resilience_frontier
      (S := S) (κ := κ) μ Y L hμnn hμ1 hκ pol pol' hprem hR,
    fun S ι' _ _ _ _ Y L κ pol pol' himprove =>
    ComputeResilienceWelfareBoundary.no_free_resilience
      (S := S) (ι := ι') Y L κ pol pol' himprove⟩

#print axioms SocialChoiceAndWelfareCriteria.cited_frontier_no_scalar_ranking

open Classical in
/-- **NEGATIVE: majority rule has no representing score.**
Stage 1267 `majority_cycle`: on the three-constitution menu at
equal shares, A majority-beats B, B majority-beats C, C
majority-beats A, and no constitution on the menu is unbeaten.
Derived here: there is no score function on constitutions —
utilitarian, weighted, floor, or any other — under which
majority-beating is strict score increase, since scores would
have to increase strictly around the cycle and return to their
starting value. Social choice by majority is therefore not a
welfare criterion in disguise; agenda order selects the winner.
Stage 1265 `rule_choice_not_chosen` is cited beside it: on one
menu at one share profile, majority carries the challenger,
supermajority carries neither side, and capped weights carry
the status quo — the collective ranking is a property of the
supplied rule, and nothing in the model derives the rule. -/
theorem majority_cycle_no_score_NEGATIVE :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA ∧
    (¬ ∃ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB,
        AmendmentCycles.cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        {AmendmentCycles.cycleA, AmendmentCycles.cycleB,
          AmendmentCycles.cycleC} c) ∧
    (¬ ∃ score :
        ComputeConstitutionalAmendments.Constitution → ℝ,
      ∀ (c' c : ComputeConstitutionalAmendments.Constitution),
        VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
            AmendmentCycles.cyclePay AmendmentCycles.cycleShares
            c' c →
          score c < score c') ∧
    (VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        VotingRulesOnMenu.witnessPay VotingRulesOnMenu.witnessShares
        VotingRulesOnMenu.witnessChallenger
        VotingRulesOnMenu.witnessStatusQuo ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule (3 / 4))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessChallenger
          VotingRulesOnMenu.witnessStatusQuo ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule (3 / 4))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessStatusQuo
          VotingRulesOnMenu.witnessChallenger ∧
      VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.cappedRule (1 / 4) (1 / 2))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessStatusQuo
          VotingRulesOnMenu.witnessChallenger ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.cappedRule (1 / 4) (1 / 2))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessChallenger
          VotingRulesOnMenu.witnessStatusQuo) := by
  obtain ⟨hAB, hBC, hCA, hunbeaten⟩ :=
    AmendmentCycles.majority_cycle
  refine ⟨hAB, hBC, hCA, hunbeaten, ?_,
    VotingRulesOnMenu.rule_choice_not_chosen.1⟩
  rintro ⟨score, hrep⟩
  have h1 := hrep AmendmentCycles.cycleA AmendmentCycles.cycleB hAB
  have h2 := hrep AmendmentCycles.cycleB AmendmentCycles.cycleC hBC
  have h3 := hrep AmendmentCycles.cycleC AmendmentCycles.cycleA hCA
  linarith

#print axioms SocialChoiceAndWelfareCriteria.majority_cycle_no_score_NEGATIVE

/-- **Non-vacuity witness, every headline hypothesis discharged
numerically.** The disagreeing pair `c = ![4, 1]`, `d = ![2, 2]`
with all criterion values computed: utilitarian `5` against
`4`, floor `1` against `2`, weights `![1, 3]` giving `7`
against `8`, weights `![3, 1]` giving `13` against `8`. The
flip threshold for the pair is `(2 - 1) / (4 - 2) = 1 / 2`:
weight `1 / 4` on agent `0` ranks `d` above `c`, weight `1`
ranks `c` above `d`, weight `1 / 2` ties them, all through
`weight_threshold_flip` at its stated hypotheses `2 < 4` and
`1 < 2`. The allocation `![3, 3]` Pareto-dominates `![2, 2]`
and every criterion agrees on that pair: utilitarian `6 > 4`,
floor `3 > 2`, weights `![1, 3]` giving `12 > 8`. The frontier
triple at equal weights: `![1, 1]` scores `2`, weakly below
`![3, 0]` at `3`, as
`frontier_point_no_scalarisation_NEGATIVE` requires at every
nonnegative weight vector. -/
theorem witness_criteria :
    utilitarianScore (![4, 1] : Fin 2 → ℝ) = 5 ∧
    utilitarianScore (![2, 2] : Fin 2 → ℝ) = 4 ∧
    floorScore (![4, 1] : Fin 2 → ℝ) = 1 ∧
    floorScore (![2, 2] : Fin 2 → ℝ) = 2 ∧
    weightedScore ![1, 3] (![4, 1] : Fin 2 → ℝ) = 7 ∧
    weightedScore ![1, 3] (![2, 2] : Fin 2 → ℝ) = 8 ∧
    weightedScore ![3, 1] (![4, 1] : Fin 2 → ℝ) = 13 ∧
    weightedScore ![3, 1] (![2, 2] : Fin 2 → ℝ) = 8 ∧
    ((![2, 2] : Fin 2 → ℝ) 1 - (![4, 1] : Fin 2 → ℝ) 1)
        / ((![4, 1] : Fin 2 → ℝ) 0 - (![2, 2] : Fin 2 → ℝ) 0)
      = 1 / 2 ∧
    weightedScore ![1 / 4, 1] (![4, 1] : Fin 2 → ℝ)
      < weightedScore ![1 / 4, 1] (![2, 2] : Fin 2 → ℝ) ∧
    weightedScore ![1 / 2, 1] (![4, 1] : Fin 2 → ℝ)
      = weightedScore ![1 / 2, 1] (![2, 2] : Fin 2 → ℝ) ∧
    weightedScore ![1, 1] (![2, 2] : Fin 2 → ℝ)
      < weightedScore ![1, 1] (![4, 1] : Fin 2 → ℝ) ∧
    ParetoDominates (![3, 3] : Fin 2 → ℝ) (![2, 2] : Fin 2 → ℝ) ∧
    utilitarianScore (![2, 2] : Fin 2 → ℝ)
      < utilitarianScore (![3, 3] : Fin 2 → ℝ) ∧
    floorScore (![2, 2] : Fin 2 → ℝ)
      < floorScore (![3, 3] : Fin 2 → ℝ) ∧
    weightedScore ![1, 3] (![2, 2] : Fin 2 → ℝ)
      < weightedScore ![1, 3] (![3, 3] : Fin 2 → ℝ) ∧
    weightedScore ![1, 1] (![1, 1] : Fin 2 → ℝ)
      ≤ weightedScore ![1, 1] (![3, 0] : Fin 2 → ℝ) := by
  have hfloorc : floorScore (![4, 1] : Fin 2 → ℝ) = 1 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![4, 1] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![4, 1] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  have hfloord : floorScore (![2, 2] : Fin 2 → ℝ) = 2 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![2, 2] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![2, 2] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  have hfloore : floorScore (![3, 3] : Fin 2 → ℝ) = 3 := by
    apply le_antisymm
    · exact le_trans
        (Finset.inf'_le (![3, 3] : Fin 2 → ℝ)
          (Finset.mem_univ (1 : Fin 2)))
        (by norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty (![3, 3] : Fin 2 → ℝ)
        (fun (i : Fin 2) (_ : i ∈ Finset.univ) => by
          fin_cases i <;> norm_num)
  obtain ⟨hbelow, htie, habove⟩ :=
    weight_threshold_flip (![4, 1] : Fin 2 → ℝ)
      (![2, 2] : Fin 2 → ℝ) (by norm_num) (by norm_num)
  have hthresh : ((![2, 2] : Fin 2 → ℝ) 1
        - (![4, 1] : Fin 2 → ℝ) 1)
        / ((![4, 1] : Fin 2 → ℝ) 0 - (![2, 2] : Fin 2 → ℝ) 0)
      = 1 / 2 := by norm_num
  refine ⟨by norm_num [utilitarianScore, Fin.sum_univ_two],
    by norm_num [utilitarianScore, Fin.sum_univ_two],
    hfloorc, hfloord,
    by norm_num [weightedScore, Fin.sum_univ_two],
    by norm_num [weightedScore, Fin.sum_univ_two],
    by norm_num [weightedScore, Fin.sum_univ_two],
    by norm_num [weightedScore, Fin.sum_univ_two],
    hthresh, ?_, ?_, ?_, ?_,
    by norm_num [utilitarianScore, Fin.sum_univ_two],
    (by rw [hfloord, hfloore]; norm_num),
    by norm_num [weightedScore, Fin.sum_univ_two],
    by norm_num [weightedScore, Fin.sum_univ_two]⟩
  · have h := hbelow (1 / 4) (by rw [hthresh]; norm_num)
    exact h
  · have h := htie
    rw [hthresh] at h
    exact h
  · have h := habove 1 (by rw [hthresh]; norm_num)
    exact h
  · refine ⟨fun i : Fin 2 => by fin_cases i <;> norm_num, ?_⟩
    exact ⟨0, by norm_num⟩

#print axioms SocialChoiceAndWelfareCriteria.witness_criteria

end SocialChoiceAndWelfareCriteria
