/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Stochastic partial depreciation, general (Stage 1720)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666:
Stage 1118 is Markov/full-depreciation, Stage 1193 is stochastic
partial depreciation. This file composes named published base
theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft.

**Kill criterion applied.** A general stochastic joint fixed point
with `σ ≠ 1`, heterogeneous patience and history-dependent
saving/ownership successors, identified with the deterministic /
Stage 1656 tuple, would require new supplied fields the base does
not carry (the `StochGE` paths, shocks and household population are
already supplied fields). Per the kill criterion those fields are
not introduced and no unidentified tuples are conjoined: every
headline leg lives on the one supplied `StochGE` economy `E` at
general `0 < δ < 1`, and the label is PARTIAL.

**Headline.** `stochastic_partial_depreciation_general_PARTIAL`:
factor payments exhaust output at every history/date, and at the
given history/date the state-contingent saving share equals
`α * β - (1 - β) * (1 - δ) * K / output`, strictly below the
full-depreciation constant `α * β` when `β < 1`. Composes Stage
1193 `clearing_every_history` and `saving_share_state_contingent`
at general `δ`, not only the `δ = 1` regression of Stage 1699.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `StochGE` economy `E` (shocks, parameters incl. `δ`, household population, `K/Kc/L/C` paths), `θ, p`, positivity hypotheses, history `h`, date `t` | Supplied (base structure fields / hypotheses) |
| Factor exhaustion every history/date; general-`δ` share formula and its strict deviation below `α * β` | Derived in-proof from the named Stage 1193 theorems |
| Identification with the deterministic / Stage 1656 tuple; `σ ≠ 1` or heterogeneous-patience stochastic joint fixed point; derivation of the supplied paths | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The constant share `α * β` is false at general
partial depreciation: the share is strictly below it whenever
`β < 1` and `δ < 1`.

**Non-vacuity.** Concrete `α = β = δ = 1 / 2` gives deviation
factor `(1 - β) * (1 - δ) = 1 / 4 > 0`.

**Status: PARTIAL (COMPOSE). General-`δ` stochastic legs at one
supplied economy proved; joint fixed point and tuple identification
not claimed.**
-/

namespace StochasticPartialDepreciationGeneral

open StochasticWorkerOwnerGEPartialDepreciation

/-- **Headline (COMPOSE, PARTIAL).** Factor exhaustion at every
history/date and the general-`δ` state-contingent saving share,
strictly below `α * β`, at one supplied stochastic economy. -/
theorem stochastic_partial_depreciation_general_PARTIAL
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) (h : ℕ → S) (t : ℕ) :
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = outPath E h t) ∧
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      = E.α * E.β - (1 - E.β) * (1 - E.δ) * E.K h t
          / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 ∧
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      < E.α * E.β := by
  have hshare := (saving_share_state_contingent E h t (hK h t)).1.2.1
  have hout : 0 < FactorPrices.output (E.tech.A (h t)) E.α
      (E.K h t) 1 := by
    unfold FactorPrices.output
    have hA := E.tech.hA (h t)
    have hKt := hK h t
    positivity
  refine ⟨fun h t =>
      (clearing_every_history E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2,
    hshare, ?_⟩
  rw [hshare]
  have hdev : 0 < (1 - E.β) * (1 - E.δ) * E.K h t
      / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hδ1)) (hK h t)) hout
  linarith

/-- **NEGATIVE.** Constant share `α * β` fails at general partial
depreciation with `β < 1`. -/
theorem constant_share_false_general_NEGATIVE
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochGE S ι) (hK : ∀ h t, 0 < E.K h t)
    (hβ1 : E.β < 1) (hδ1 : E.δ < 1) (h : ℕ → S) (t : ℕ) :
    (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
      ≠ E.α * E.β := by
  have hshare := (saving_share_state_contingent E h t (hK h t)).1.2.1
  have hout : 0 < FactorPrices.output (E.tech.A (h t)) E.α
      (E.K h t) 1 := by
    unfold FactorPrices.output
    have hA := E.tech.hA (h t)
    have hKt := hK h t
    positivity
  rw [hshare]
  have hdev : 0 < (1 - E.β) * (1 - E.δ) * E.K h t
      / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hδ1)) (hK h t)) hout
  intro heq
  linarith

/-- **Non-vacuity witness.** Concrete partial-depreciation
parameters with positive deviation factor. -/
theorem witness_concrete :
    ∃ α β δ : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      0 < δ ∧ δ < 1 ∧ (1 - β) * (1 - δ) = 1 / 4 := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end StochasticPartialDepreciationGeneral

#print axioms
  StochasticPartialDepreciationGeneral.stochastic_partial_depreciation_general_PARTIAL
#print axioms
  StochasticPartialDepreciationGeneral.constant_share_false_general_NEGATIVE
#print axioms StochasticPartialDepreciationGeneral.witness_concrete
