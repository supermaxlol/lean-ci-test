/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IncompleteNegishi
import ConsumptionFloor
import IncompleteStatePrices

/-!
# Dynamic incomplete markets with changing asset availability (Stage 1044)

The assets open at a date form a set `J`. A portfolio on `J` pays `∑ j ∈ J, v j • d j` across
states. Assets can open or close from one date to the next.

* `span_mono`: opening assets never removes a payoff: the marketed span on `J` lies inside the
  span on any larger set.
* `value_mono`: so the best attainable value of any objective over marketed payoffs weakly rises
  when assets open, and weakly falls when they close.
* `closing_loses` (NEGATIVE): closing an asset can remove a payoff that nothing else replicates.
  With two states and an asset for each, dropping one leaves its payoff out of reach.

Built on earlier stages: Stage 386's `exists_equilibrium_incomplete` (`incomplete_existence_386`):
equilibrium exists with incomplete markets and heterogeneous CRRA, for any fixed asset set.
Stage 390's `exists_equilibrium` (`sequential_390`): a sequential incomplete-markets equilibrium
on an event tree exists for `γ > 1`. Stage 643's `state_prices` (`state_prices_643`): positive
state prices at any household optimum.

**Not claimed here.** Equilibrium when the set of open assets is itself chosen in equilibrium.
-/

namespace DynamicIncomplete

open Finset BigOperators

variable {Ω : Type*}

/-- The payoffs marketed by the assets in `J`. -/
def span (d : ℕ → Ω → ℝ) (J : Finset ℕ) : Set (Ω → ℝ) :=
  {x | ∃ v : ℕ → ℝ, x = ∑ j ∈ J, v j • d j}

theorem span_mono (d : ℕ → Ω → ℝ) {J J' : Finset ℕ} (h : J ⊆ J') : span d J ⊆ span d J' := by
  rintro x ⟨v, rfl⟩
  refine ⟨fun j => if j ∈ J then v j else 0, ?_⟩
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun j hj => by simp [hj]
  · intro j _ hj; simp [hj]

theorem value_mono (d : ℕ → Ω → ℝ) {J J' : Finset ℕ} (h : J ⊆ J') (V : (Ω → ℝ) → ℝ)
    (hb : BddAbove (V '' span d J')) :
    ∀ x ∈ span d J, V x ≤ sSup (V '' span d J') :=
  fun x hx => le_csSup hb ⟨x, span_mono d h hx, rfl⟩

/-- **Closing an asset can lose a payoff (NEGATIVE).** -/
theorem closing_loses :
    ∃ (d : ℕ → Fin 2 → ℝ), d 1 ∈ span d {0, 1} ∧ d 1 ∉ span d {0} := by
  refine ⟨fun j s => if (j : ℕ) = s.val then 1 else 0, ⟨fun j => if j = 1 then 1 else 0, ?_⟩, ?_⟩
  · funext s; fin_cases s <;> simp
  · rintro ⟨v, hv⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp at h0 h1

/-- Stage 386: equilibrium with incomplete markets and heterogeneous CRRA. -/
alias incomplete_existence_386 := IncompleteNegishi.exists_equilibrium_incomplete
/-- Stage 390: a sequential incomplete-markets equilibrium on an event tree. -/
alias sequential_390 := ConsumptionFloor.exists_equilibrium
/-- Stage 643: positive state prices at any household optimum. -/
alias state_prices_643 := IncompleteStatePrices.state_prices

end DynamicIncomplete

#print axioms DynamicIncomplete.span_mono
#print axioms DynamicIncomplete.value_mono
#print axioms DynamicIncomplete.closing_loses
#print axioms DynamicIncomplete.incomplete_existence_386
#print axioms DynamicIncomplete.sequential_390
#print axioms DynamicIncomplete.state_prices_643
