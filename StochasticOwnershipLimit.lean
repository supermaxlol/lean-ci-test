/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticOwnership
import EqualPatienceFrozen
import CaptureConcentration
import StochasticContextFromChoices

/-!
# Stochastic ownership limit: luck concentrates (Stage 1282)

Milestone 6, general CRRA under shocks. The roadmap name for
this stage collides with the existing share-space module
`StochasticOwnership` (Stage 436 exhibits `equal_rule`,
`deconcentrates`, `entrant`); this file is therefore
`StochasticOwnershipLimit` and cites that module rather than
replacing it. The rename is recorded in the stage note.

Stage 1258 proved that at equal patience, with pro-rata
issuance and no grant, deterministic shares are frozen: the
saving step is the identity and issuance alone decides. This
stage adds the one ingredient that breaks the freeze without
any patience difference: realised returns that differ by type
across states. The stochastic share map is return-weighted
renormalisation, `x i ↦ x i * R i / ∑ j, x j * R j`, where
`R` is the state-dependent gross return profile generated in
the Stage 1279 stochastic context. Equal patience is retained
throughout; there is no floor and issuance is pro rata, so
neither patience, nor a grant, nor issuance design can be
credited with what happens. It is luck.

**Results.**

* `share_map_stochastic_simplex`: positive returns map the
  simplex to itself.
* `equal_returns_frozen`: if realised returns are equal across
  types the stochastic map is the identity, recovering the
  Stage 1258 freeze. Concentration below therefore comes from
  return dispersion, not from stochasticity as such.
* `luck_concentrates` (headline NEGATIVE): two types, two
  states, identical ex-ante shares `(1/2, 1/2)`, returns
  `(2, 1)` in one state and `(1, 2)` in the other. On every
  realised path the top share rises to `2/3` and the
  Herfindahl index (`CaptureConcentration.herf`, the single
  lineage used here) rises from `1/2` to `5/9`. The
  deterministic counterpart is frozen.
* `expected_share_frozen`: with equal state probabilities the
  expected share vector is exactly the initial split, while
  expected concentration is `5/9 > 1/2`. Expectation frozen,
  pathwise concentrated: the quantifier split is the theorem,
  in the Stage 1192 discipline.
* `concentration_probability_positive`: the probability that
  concentration exceeds its initial level by `1/36` is `1`,
  in particular positive. This is not a tail event.
* `floor_blocks_luck` (boundary NEGATIVE): any share floor
  strictly above `1/3` is violated by the luck step, so a
  binding floor at such a level must change the map itself.
  Floor existence is Milestone 7 (Stage 1285) and is not
  claimed here; this stage only prices what the floor must
  overcome.
* `deterministic_regression`: equal returns recover the
  identity, Stage 436 pro-rata issuance freezes its exhibit,
  and the Stage 1258 witness path is constant.
* `luck_witness`: non-vacuity. Equal patience at the Stage
  1258 witness parameters, the Stage 1279 stochastic context
  witness, and every number in the exhibit checked.

**Built on.** Stage 436 `StochasticOwnership` (share-space
exhibits), Stage 1257 `OwnershipShareMap` and Stage 1258
`EqualPatienceFrozen` via the witness and freeze legs, Stage
1279 `StochasticContextFromChoices` for the clearing context
in which state-dependent returns arise, and
`CaptureConcentration.herf` for concentration.

**Status.** PARTIAL, join stage. The return profile `R` is
supplied as the realised state-dependent object; deriving its
distribution from household portfolio choice inside the Stage
1279 context, and any long-run limit law for shares under
repeated luck, are not claimed. The exhibit is one step;
iteration compounds the same mechanism but no invariant-law
statement is made here (Stage 1281 is the capital law).

**Not claimed.** That luck must concentrate in every economy:
equal realised returns freeze shares (`equal_returns_frozen`),
and a grant rule deconcentrates (Stage 436). That a floor
exists or is optimal. Any welfare ranking of the concentrated
outcome. Uniqueness of anything.
-/

noncomputable section

namespace StochasticOwnershipLimit

open Finset
open DynamicComputeEquilibriumState

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The stochastic share map at a realised return profile
`R`: each type's holding grows at its realised gross return
and shares renormalise. Equal patience and pro-rata issuance
are already inside this form: with no grant and no floor,
relative holdings move only through relative realised
returns. -/
def returnStep (R x : I → ℝ) : I → ℝ :=
  fun i => x i * R i / ∑ j, x j * R j

#print axioms StochasticOwnershipLimit.returnStep

omit [DecidableEq I] [Nonempty I] in
/-- **The stochastic map preserves the simplex.** Positive
realised returns and a positive aggregate growth denominator
send shares to shares. -/
theorem share_map_stochastic_simplex {R x : I → ℝ}
    (hR : ∀ i, 0 < R i) (hx : VotedOwnership.Simplex x)
    (hden : 0 < ∑ j, x j * R j) :
    VotedOwnership.Simplex (returnStep R x) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold returnStep
    exact div_nonneg (mul_nonneg (hx.1 i) (hR i).le) hden.le
  · unfold returnStep
    rw [← Finset.sum_div]
    exact div_self hden.ne'

#print axioms StochasticOwnershipLimit.share_map_stochastic_simplex

omit [DecidableEq I] [Nonempty I] in
/-- **Equal realised returns freeze shares.** If every type
earns the same gross return `c > 0`, the stochastic map is
the identity at any split: the Stage 1258 freeze recovered
inside the stochastic map. Stochasticity alone does not
concentrate; return dispersion does. -/
theorem equal_returns_frozen {c : ℝ} (hc : 0 < c)
    {x : I → ℝ} (hx : VotedOwnership.Simplex x) :
    returnStep (fun _ => c) x = x := by
  funext i
  unfold returnStep
  rw [← Finset.sum_mul, hx.2, one_mul]
  exact mul_div_cancel_right₀ _ hc.ne'

#print axioms StochasticOwnershipLimit.equal_returns_frozen

/-- The luck exhibit's return profiles: in state `0` type `0`
earns double, in state `1` type `1` earns double. Ex ante
the types are identical; only the realised state differs. -/
def luckReturns : Fin 2 → Fin 2 → ℝ :=
  ![![2, 1], ![1, 2]]

#print axioms StochasticOwnershipLimit.luckReturns

/-- The luck exhibit's initial split: identical shares. -/
def luckStart : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

#print axioms StochasticOwnershipLimit.luckStart

/-- The luck step computed in both states. Whoever the state
favours ends with two thirds. -/
theorem luck_step_values :
    returnStep (luckReturns 0) luckStart = ![2 / 3, 1 / 3]
      ∧ returnStep (luckReturns 1) luckStart
        = ![1 / 3, 2 / 3] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [returnStep, luckReturns, luckStart,
      Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]

#print axioms StochasticOwnershipLimit.luck_step_values

/-- **Headline NEGATIVE: luck concentrates ownership at
equal patience.** Identical ex-ante shares, no grant, no
floor, pro-rata issuance: on every realised path the
Herfindahl index rises from `1/2` to `5/9` and some type
holds `2/3`. The deterministic equal-returns counterpart
(`equal_returns_frozen`) and the Stage 1258 economy are
frozen, so the concentration is luck, not patience. -/
theorem luck_concentrates :
    CaptureConcentration.herf luckStart = 1 / 2
      ∧ ∀ s : Fin 2,
        CaptureConcentration.herf
            (returnStep (luckReturns s) luckStart) = 5 / 9
          ∧ 1 / 2 < CaptureConcentration.herf
            (returnStep (luckReturns s) luckStart)
          ∧ ∃ i : Fin 2,
            returnStep (luckReturns s) luckStart i = 2 / 3 := by
  refine ⟨by
    norm_num [CaptureConcentration.herf, luckStart,
      Fin.sum_univ_two], fun s => ?_⟩
  have hs : s = 0 ∨ s = 1 :=
    Fin.exists_fin_two.mp ⟨s, rfl⟩
  obtain rfl | rfl := hs
  · rw [luck_step_values.1]
    refine ⟨by
      norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
      by norm_num [CaptureConcentration.herf,
        Fin.sum_univ_two], 0, by norm_num⟩
  · rw [luck_step_values.2]
    refine ⟨by
      norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
      by norm_num [CaptureConcentration.herf,
        Fin.sum_univ_two], 1, by norm_num⟩

#print axioms StochasticOwnershipLimit.luck_concentrates

/-- **Expectation frozen, pathwise concentrated.** With
equal state probabilities the expected share vector is the
initial split exactly, yet expected concentration is `5/9`,
strictly above the concentration of the expected shares.
Averaging over states hides the concentration that every
realised path exhibits. -/
theorem expected_share_frozen :
    (fun i => (1 / 2 : ℝ)
        * returnStep (luckReturns 0) luckStart i
        + (1 / 2 : ℝ)
          * returnStep (luckReturns 1) luckStart i)
      = luckStart
      ∧ (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 0) luckStart)
        + (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 1) luckStart) = 5 / 9
      ∧ CaptureConcentration.herf luckStart
        < (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 0) luckStart)
        + (1 / 2 : ℝ) * CaptureConcentration.herf
          (returnStep (luckReturns 1) luckStart) := by
  rw [luck_step_values.1, luck_step_values.2]
  refine ⟨?_, by
    norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
    by norm_num [CaptureConcentration.herf, luckStart,
      Fin.sum_univ_two]⟩
  funext i
  fin_cases i <;> norm_num [luckStart]

#print axioms StochasticOwnershipLimit.expected_share_frozen

/-- **Concentration is not a tail event.** The probability
that concentration exceeds its initial level by `1 / 36` is
exactly `1` at equal state probabilities, in particular
positive. -/
theorem concentration_probability_positive :
    (∑ s : Fin 2, (1 / 2 : ℝ)
      * (if 1 / 2 + 1 / 36
            < CaptureConcentration.herf
              (returnStep (luckReturns s) luckStart)
          then 1 else 0)) = 1
      ∧ 0 < ∑ s : Fin 2, (1 / 2 : ℝ)
        * (if 1 / 2 + 1 / 36
              < CaptureConcentration.herf
                (returnStep (luckReturns s) luckStart)
            then 1 else 0) := by
  have h : ∀ s : Fin 2, 1 / 2 + 1 / 36
      < CaptureConcentration.herf
        (returnStep (luckReturns s) luckStart) := by
    intro s
    rw [(luck_concentrates.2 s).1]
    norm_num
  have hsum : (∑ s : Fin 2, (1 / 2 : ℝ)
        * (if 1 / 2 + 1 / 36
              < CaptureConcentration.herf
                (returnStep (luckReturns s) luckStart)
            then 1 else 0))
      = ∑ _s : Fin 2, (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun s _ => by
      rw [ite_eq_left (h s)]
      norm_num
  rw [hsum]
  norm_num [Fin.sum_univ_two]

#print axioms StochasticOwnershipLimit.concentration_probability_positive

/-- **Boundary NEGATIVE: what a floor must overcome.** Any
share floor strictly above `1 / 3` is violated by the luck
step in every state, so a binding floor at such a level
cannot be appended to this map; it must change the map
(issuance design, Milestone 7). A floor at or below `1 / 3`
does not bind on this exhibit at all. Floor existence is
not claimed here. -/
theorem floor_blocks_luck {f : ℝ} (hf : 1 / 3 < f) :
    ∀ s : Fin 2,
      ¬ ∀ i : Fin 2,
        f ≤ returnStep (luckReturns s) luckStart i := by
  intro s hall
  have hs : s = 0 ∨ s = 1 :=
    Fin.exists_fin_two.mp ⟨s, rfl⟩
  obtain rfl | rfl := hs
  · have h := hall 1
    rw [luck_step_values.1] at h
    norm_num at h
    linarith
  · have h := hall 0
    rw [luck_step_values.2] at h
    norm_num at h
    linarith

#print axioms StochasticOwnershipLimit.floor_blocks_luck

/-- **Deterministic regression.** Equal realised returns
freeze the stochastic map; Stage 436 pro-rata issuance
freezes its exhibit on every path; the Stage 1258 equal-
patience witness path is constant. The stochastic stage
contains the deterministic freeze as its degenerate case and
departs from it only through return dispersion. -/
theorem deterministic_regression :
    (∀ (c : ℝ) (x : Fin 2 → ℝ), 0 < c
        → VotedOwnership.Simplex x
        → returnStep (fun _ => c) x = x)
      ∧ (∀ a b : Bool,
          StochasticOwnership.two 1 (1 / 2) a b = 1 / 2
            ∧ StochasticOwnership.two 1 0 a b = 0)
      ∧ ∀ t, EqualPatienceFrozen.sharePathOf
          EqualPatienceFrozen.witnessParams
          EqualPatienceFrozen.witnessConstitution (1 / 4)
          ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4] := by
  refine ⟨fun c x hc hx => equal_returns_frozen hc hx,
    fun a b => StochasticOwnership.pro_rata_rule a b, ?_⟩
  exact EqualPatienceFrozen.equal_patience_witness
    |>.2.2.2.2.2.2.1

#print axioms StochasticOwnershipLimit.deterministic_regression

/-- **Non-vacuity witness.** Every hypothesis behind the
headline holds at explicit instances: equal patience
`(2/3, 2/3)` and validity at the Stage 1258 witness
parameters; a Stage 1279 stochastic context witness exists,
so state-dependent returns arise in a clearing economy and
not in a vacuum; the initial split is on the simplex; both
return profiles are positive with positive aggregate growth;
and the concentration, expectation and probability numbers
are as stated. Nothing in `luck_concentrates` is vacuous. -/
theorem luck_witness :
    ParamsValid EqualPatienceFrozen.witnessParams
      ∧ (∀ i, EqualPatienceFrozen.witnessParams.βi i = 2 / 3)
      ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1)
              (Fin 1))
            (_V : ParamsValid par)
            (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
              (Fin 1))
            (b : InvariantDomainAndTruncation.DomainBounds)
            (sd : StochasticContextFromChoices.StochasticDerivedSelection (Fin 2) (Fin 1) Unit
              (Fin 1)),
          StochasticFiniteCRRA.Valid
              StochasticFiniteCRRA.witnessEconomy
            ∧ (∀ s, sd.state s
                ∈ InvariantDomainAndTruncation.InvariantStates
                  par menu b)
            ∧ 0 < b.Kmin ∧ 0 ≤ b.Kcmin
            ∧ (∀ s, EndogenousDateConsistency.DerivedRegime
                par b (sd.state s) (sd.sel s))
            ∧ StochasticContextFromChoices.PathwiseConsistent
                par b sd
            ∧ ∀ s, 0
                < (StochasticContextFromChoices.ctxOfStochastic
                    par sd s).expenditure)
      ∧ VotedOwnership.Simplex luckStart
      ∧ (∀ s i, 0 < luckReturns s i)
      ∧ (∀ s, 0 < ∑ j, luckStart j * luckReturns s j)
      ∧ CaptureConcentration.herf luckStart = 1 / 2
      ∧ ∀ s : Fin 2,
        CaptureConcentration.herf
            (returnStep (luckReturns s) luckStart) = 5 / 9 := by
  refine ⟨EqualPatienceFrozen.witness_valid,
    EqualPatienceFrozen.equal_patience_witness.2.1,
    StochasticContextFromChoices.stochastic_context_witness,
    ⟨fun i => by fin_cases i <;> norm_num [luckStart],
      by norm_num [luckStart, Fin.sum_univ_two]⟩,
    fun s i => by fin_cases s <;> fin_cases i <;>
      norm_num [luckReturns],
    fun s => by
      fin_cases s <;>
        norm_num [luckStart, luckReturns, Fin.sum_univ_two],
    luck_concentrates.1,
    fun s => (luck_concentrates.2 s).1⟩

#print axioms StochasticOwnershipLimit.luck_witness

end StochasticOwnershipLimit

end
