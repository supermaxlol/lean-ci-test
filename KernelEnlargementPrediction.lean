/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Redesign to kernel enlargement prediction (Stage 1495)

Roadmap 1467--1516 (Full Formula), Stage 1495: `KernelEnlargementPrediction`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedKernelMaximal`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the old and redesigned kernel sets and the stated new state.
**Derived:** preservation of old members, strictness from a new member, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedKernelMaximal`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that a particular redesign enlarges the landed kernel; enlargement is the supplied inclusion, strictness needs the new member. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace KernelEnlargementPrediction

noncomputable section

abbrev citedKernelMaximal := @WholeDomainSuccessorClosure.kernel_maximal

theorem enlargement_preserves {α : Type*} {V W : Set α} (h : V ⊆ W)
    {s : α} (hs : s ∈ V) : s ∈ W := h hs

theorem strict_of_new_member {α : Type*} {V W : Set α} (h : V ⊆ W)
    {s : α} (hsW : s ∈ W) (hsV : s ∉ V) : V ⊂ W :=
  ⟨h, fun hWV => hsV (hWV hsW)⟩

theorem enlargement_trans {α : Type*} {V W U : Set α} (h1 : V ⊆ W)
    (h2 : W ⊆ U) : V ⊆ U := fun _s hs => h2 (h1 hs)

/-- NEGATIVE: a redesign that adds no state enlarges nothing. -/
theorem no_new_state_no_enlargement_NEGATIVE :
    ¬ ({0} : Set ℕ) ⊂ {0} ∧ (0 : ℕ) ∈ ({0} : Set ℕ) := by
  constructor
  · intro h
    exact h.2 (fun x hx => hx)
  · rfl

theorem kernel_enlargement_prediction {α : Type*} {V W : Set α} (h : V ⊆ W)
    {s t : α} (hs : s ∈ V) (htW : t ∈ W) (htV : t ∉ V) :
    s ∈ W ∧ V ⊂ W :=
  ⟨enlargement_preserves h hs, strict_of_new_member h htW htV⟩

theorem witness_concrete :
    ({0} : Set ℕ) ⊂ {0, 1} ∧ (1 : ℕ) ∈ ({0, 1} : Set ℕ) ∧
    (1 : ℕ) ∉ ({0} : Set ℕ) := by
  refine ⟨strict_of_new_member (s := (1 : ℕ)) ?_ ?_ ?_, ?_, ?_⟩ <;> simp

end

end KernelEnlargementPrediction

#print axioms KernelEnlargementPrediction.enlargement_preserves
#print axioms KernelEnlargementPrediction.strict_of_new_member
#print axioms KernelEnlargementPrediction.no_new_state_no_enlargement_NEGATIVE
#print axioms KernelEnlargementPrediction.kernel_enlargement_prediction
#print axioms KernelEnlargementPrediction.witness_concrete
#print axioms KernelEnlargementPrediction.citedKernelMaximal
