/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Automation transition path (Stage 1442)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1442: model
gradual automation from a conventional employment economy. The labour
share follows a stated geometric path from its initial value, shrinking
by a stated factor each period, while output is held at a stated level
so that the transition studied is distributional: who receives claims
on a given output as the labour share falls. The path, its bounds and
its limit are derived; why automation proceeds at that rate is not
derived here and is not claimed. The landed Stage 251 leg already shows
income at a vanishing labour share tends to the ownership share of
revenue; this stage supplies the dated path that leg is evaluated
along.

**Results.**

* `labour_share_path`: the labour share at date `t` is the initial
  share times the shrink factor to the `t`.
* `share_bounds`: at a non-negative initial share and a shrink factor
  in `[0, 1]`, every dated share lies between zero and the initial
  share.
* `share_step`: each period multiplies the share by the shrink factor,
  so the share never rises when the factor is at most one and the share
  is non-negative.
* `share_tendsto_zero`: at a shrink factor in `[0, 1)`, the labour
  share tends to zero -- the post-wage limit of the path.
* `automation_transition_path` (headline): path formula, bounds, step
  and limit jointly.
* `no_automation_NEGATIVE` (NEGATIVE): shrink factor `1` leaves the
  labour share at its initial value `3/5` at every date. A transition
  path with no automation in it transitions nowhere.
* `instant_collapse_NEGATIVE` (NEGATIVE): shrink factor `0` takes the
  labour share from `3/5` to `0` in one period. The mathematics allows
  a cliff; nothing here says households could adjust to one, which is
  why gradual paths and the income transition of Stage 1443 matter.
* `cited_transition_legs`: landed legs cited whole -- income tends to
  the ownership share of revenue as the labour share vanishes, and an
  assetless household's income tends to zero (`AutomationOwnership`,
  Stage 251); total wealth is labour income plus profit at shares
  summing to one (`OwnershipDistribution`, Stage 250).
* `witness_concrete`: initial share `3/5`, shrink factor `1/2`: shares
  `3/5`, `3/10`, `3/20`, `3/40` at dates `0` to `3`, halving each
  period toward the zero limit.

**Supplied:** the initial labour share and the per-period shrink
factor. No automation technology, firm choice, wage or employment
level is supplied in this layer.
**Derived:** the dated share path, its bounds and step, its zero limit,
and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), cited as proved there, not
re-derived. Stages 1417--1441 are prose-cited only; drafts are separate.

**Status: PARTIAL.** The geometric stated path is complete as stated.
Not yet joined: endogenous automation choice, output and wage responses
along the path, task-level substitution, and the income transition
(1443) and accumulation (1444) legs of this milestone.

**Not claimed.** No claim that automation follows a geometric path, at
any rate, in any real economy; no claim about employment levels; the
zero limit is a property of the stated path, not a forecast.
-/

namespace AutomationTransitionPath

noncomputable section

/-- One stated automation transition. Each field on its own line with
its own type. -/
structure TransitionSystem where
  initialLabourShare : ℝ
  shrinkFactor : ℝ
  output : ℝ
#print axioms AutomationTransitionPath.TransitionSystem

/-- Labour share at a stated date along the geometric path. -/
def labourShareAt (s : TransitionSystem) (t : ℕ) : ℝ :=
  s.initialLabourShare * s.shrinkFactor ^ t
#print axioms AutomationTransitionPath.labourShareAt

/-- Wage bill at a stated date: labour share of stated output. -/
def wageBillAt (s : TransitionSystem) (t : ℕ) : ℝ :=
  labourShareAt s t * s.output
#print axioms AutomationTransitionPath.wageBillAt

/-- Ownership pool at a stated date: the rest of stated output. -/
def ownershipPoolAt (s : TransitionSystem) (t : ℕ) : ℝ :=
  (1 - labourShareAt s t) * s.output
#print axioms AutomationTransitionPath.ownershipPoolAt

theorem labour_share_path (s : TransitionSystem) (t : ℕ) :
    labourShareAt s t = s.initialLabourShare * s.shrinkFactor ^ t ∧
    wageBillAt s t + ownershipPoolAt s t = s.output := by
  constructor
  · rfl
  · simp [wageBillAt, ownershipPoolAt]
    ring
#print axioms AutomationTransitionPath.labour_share_path

theorem share_bounds (s : TransitionSystem) (t : ℕ)
    (hinit : 0 ≤ s.initialLabourShare)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor ≤ 1) :
    0 ≤ labourShareAt s t ∧
    labourShareAt s t ≤ s.initialLabourShare := by
  have hpow0 : 0 ≤ s.shrinkFactor ^ t := pow_nonneg hq0 t
  have hpow1 : s.shrinkFactor ^ t ≤ 1 :=
    pow_le_one₀ hq0 hq1
  constructor
  · exact mul_nonneg hinit hpow0
  · simp [labourShareAt]
    calc s.initialLabourShare * s.shrinkFactor ^ t
        ≤ s.initialLabourShare * 1 :=
          mul_le_mul_of_nonneg_left hpow1 hinit
      _ = s.initialLabourShare := mul_one _
#print axioms AutomationTransitionPath.share_bounds

theorem share_step (s : TransitionSystem) (t : ℕ) :
    labourShareAt s (t + 1) = s.shrinkFactor * labourShareAt s t := by
  simp [labourShareAt, pow_succ]
  ring
#print axioms AutomationTransitionPath.share_step

theorem share_tendsto_zero (s : TransitionSystem)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1) :
    Filter.Tendsto (fun t => labourShareAt s t) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun t => s.shrinkFactor ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h := Filter.Tendsto.const_mul s.initialLabourShare hpow
  simpa [labourShareAt] using h
#print axioms AutomationTransitionPath.share_tendsto_zero

/-- Headline: path, bounds, step and zero limit jointly. -/
theorem automation_transition_path (s : TransitionSystem) (t : ℕ)
    (hinit : 0 ≤ s.initialLabourShare)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1) :
    (labourShareAt s t = s.initialLabourShare * s.shrinkFactor ^ t) ∧
    (0 ≤ labourShareAt s t ∧
      labourShareAt s t ≤ s.initialLabourShare) ∧
    (labourShareAt s (t + 1) = s.shrinkFactor * labourShareAt s t) ∧
    Filter.Tendsto (fun u => labourShareAt s u) Filter.atTop
      (nhds 0) := by
  exact ⟨rfl, share_bounds s t hinit hq0 hq1.le,
    share_step s t, share_tendsto_zero s hq0 hq1⟩
#print axioms AutomationTransitionPath.automation_transition_path

/-- NEGATIVE: a shrink factor of one is no transition at all. -/
theorem no_automation_NEGATIVE (t : ℕ) :
    labourShareAt ⟨3 / 5, 1, 100⟩ t = 3 / 5 := by
  simp [labourShareAt]
#print axioms AutomationTransitionPath.no_automation_NEGATIVE

/-- NEGATIVE: a shrink factor of zero is a one-period cliff, not a
gradual transition households can plan around. -/
theorem instant_collapse_NEGATIVE :
    labourShareAt ⟨3 / 5, 0, 100⟩ 0 = 3 / 5 ∧
    labourShareAt ⟨3 / 5, 0, 100⟩ 1 = 0 := by
  norm_num [labourShareAt]
#print axioms AutomationTransitionPath.instant_collapse_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_transition_legs :
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) ∧
    (∀ (L θ : Fin 2 → ℝ) (π : ℝ), (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) := by
  constructor
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
  · intro L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
#print axioms AutomationTransitionPath.cited_transition_legs

/-- Non-vacuity witness: the share halves each period. -/
def witnessSystem : TransitionSystem :=
  ⟨3 / 5, 1 / 2, 100⟩
#print axioms AutomationTransitionPath.witnessSystem

theorem witness_concrete :
    labourShareAt witnessSystem 0 = 3 / 5 ∧
    labourShareAt witnessSystem 1 = 3 / 10 ∧
    labourShareAt witnessSystem 2 = 3 / 20 ∧
    labourShareAt witnessSystem 3 = 3 / 40 ∧
    wageBillAt witnessSystem 2 = 15 ∧
    ownershipPoolAt witnessSystem 2 = 85 := by
  norm_num [witnessSystem, labourShareAt, wageBillAt, ownershipPoolAt]
#print axioms AutomationTransitionPath.witness_concrete

end

end AutomationTransitionPath
