/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares

/-!
# Kappa identification conditions (Stage 1679)

Roadmap closure 1667--1696, Milestone 47, Stage 1679:
`KappaIdentificationConditions`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit. Stage 1318
`HouseholdOptimalityBinding.kappa_pinned` derives `par.κ = par.βi`
only under the named identification `par.κ = weightsOf par`, and
`kappa_not_identified_on_path` shows successor shares alone pin
`κ` only up to scale. This stage states the exact extra conditions
under which the successor does identify `κ`: positive shares, a
nonzero normalising sum, and one level condition (equal total
weight) -- and proves identification from them, with the level
condition shown load-bearing.

**Results.** `kappa_eq_of_saveStep_eq`: if two weight profiles give
the same saving step at strictly positive shares, each is a common
rescaling of the other. `kappa_identified`: with additionally
equal total weight and nonzero total patience, the profiles are
equal -- `κ` is identified, not merely up to scale.

**Built on.** Stage 909 `ConstrainedShares.saveStep` unfolded in
proof; the on-path fibre and the named identification are Stage
1318 `kappa_not_identified_on_path` / `kappa_pinned`, bridged not
re-proved. Draft Stages 1630/1636 carry the tuple form.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Profiles `κ`, `β`; shares `x` strictly positive | Supplied |
| Equal saving steps `saveStep κ x = saveStep β x` | Supplied hypothesis (the observable) |
| Equal total weight `∑ κ = ∑ β`, `∑ β ≠ 0` | Supplied level condition; load-bearing by NEGATIVE |
| `κ` a rescaling of `β`; under the level condition `κ = β` | Derived |
| That an equilibrium tuple imposes equal total weight | Not claimed; that is the modelling choice Stage 1318 names |

**NEGATIVE.** `level_condition_load_bearing_NEGATIVE`: without the
level condition, `(2, 4)` and `(1, 2)` give the same saving step
at positive shares yet differ. Dropping the condition reopens
exactly the Stage 1318 scale fibre.

**Non-vacuity.** `witness_concrete`: at `κ = β = (1, 2)` and equal
shares every hypothesis holds and the conclusion is equality.

**Status: PROVED (COMPOSE), identification conditional.** `κ` is
identified from successor shares plus one level condition. The
Stage 1656 residual is thereby made exact: what remains supplied
is the level condition itself (equivalently Stage 1318's named
identification), not an unexplained gap.

**Not claimed.** Identification from successor shares alone, or
that the level condition holds in the Stage 1024/1321 tuple.
-/

namespace KappaIdentificationConditions

variable {I : Type*} [Fintype I]

/-- **Fibre characterisation.** Equal saving steps at strictly
positive shares make `κ` a common rescaling of `β`, the factor
being the ratio of normalising sums. -/
theorem kappa_eq_of_saveStep_eq {κ β x : I → ℝ}
    (hx : ∀ i, 0 < x i)
    (hβ : (∑ j, β j * x j) ≠ 0)
    (h : ConstrainedShares.saveStep κ x
      = ConstrainedShares.saveStep β x) :
    ∀ i, κ i = ((∑ j, κ j * x j) / (∑ j, β j * x j)) * β i := by
  have hκsum : (∑ j, κ j * x j) ≠ 0 := by
    intro hzero
    apply hβ
    have hβx : ∀ i, β i * x i = 0 := by
      intro i
      have hi := congrFun h i
      unfold ConstrainedShares.saveStep at hi
      rw [hzero, div_zero] at hi
      exact (div_eq_zero_iff.mp hi.symm).resolve_right hβ
    exact Finset.sum_eq_zero fun i _ => hβx i
  intro i
  have hi := congrFun h i
  unfold ConstrainedShares.saveStep at hi
  have hcross : κ i * x i * (∑ j, β j * x j)
      = β i * x i * (∑ j, κ j * x j) :=
    (div_eq_div_iff hκsum hβ).mp hi
  have hxi : x i ≠ 0 := (hx i).ne'
  have hcancel : κ i * (∑ j, β j * x j)
      = β i * (∑ j, κ j * x j) := by
    apply mul_right_cancel₀ hxi
    linarith [hcross]
  field_simp
  linarith [hcancel]

/-- **Headline.** Successor shares plus one level condition
identify `κ` exactly. -/
theorem kappa_identified {κ β x : I → ℝ}
    (hx : ∀ i, 0 < x i)
    (hβ : (∑ j, β j * x j) ≠ 0)
    (h : ConstrainedShares.saveStep κ x
      = ConstrainedShares.saveStep β x)
    (hlevel : ∑ i, κ i = ∑ i, β i)
    (hsumβ : (∑ i, β i) ≠ 0) :
    κ = β := by
  set lam := (∑ j, κ j * x j) / (∑ j, β j * x j) with hlam
  have hκ : ∀ i, κ i = lam * β i :=
    kappa_eq_of_saveStep_eq hx hβ h
  have hsum : lam * (∑ i, β i) = ∑ i, β i := by
    rw [Finset.mul_sum]
    rw [← hlevel]
    exact Finset.sum_congr rfl fun i _ => (hκ i).symm
  have hlam1 : lam = 1 := by
    apply mul_left_cancel₀ hsumβ
    rw [mul_comm (∑ i, β i) lam, hsum, mul_one]
  funext i
  rw [hκ i, hlam1, one_mul]

/-- **NEGATIVE.** Without the level condition the scale fibre
reopens: `(2, 4)` versus `(1, 2)` at equal positive shares. -/
theorem level_condition_load_bearing_NEGATIVE :
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 2 else 4)
        (fun _ => 1 / 2)
      = ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 1 else 2) (fun _ => 1 / 2) ∧
    (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 4)
      ≠ (fun i : Fin 2 => if i = 0 then 1 else 2) ∧
    (∑ i, (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 4) i)
      ≠ ∑ i, (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2) i := by
  refine ⟨?_, fun h => by
    have := congrFun h 0
    norm_num at this, by
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    norm_num⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- **Non-vacuity witness.** All hypotheses of `kappa_identified`
hold at `κ = β = (1, 2)`, equal shares. -/
theorem witness_concrete :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
      = (fun i : Fin 2 => if i = 0 then 1 else 2) :=
  kappa_identified (x := fun _ => 1 / 2) (fun _ => by norm_num)
    (by simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
        norm_num) rfl rfl
    (by simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
        norm_num)

end KappaIdentificationConditions

#print axioms KappaIdentificationConditions.kappa_eq_of_saveStep_eq
#print axioms KappaIdentificationConditions.kappa_identified
#print axioms
  KappaIdentificationConditions.level_condition_load_bearing_NEGATIVE
#print axioms KappaIdentificationConditions.witness_concrete
