/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ViabilityForever

/-!
# ReproductiveFeasibilityGapTheorem (Stage 1595)

TEER roadmap 1517--1616, Stage 1595: `ReproductiveFeasibilityGapTheorem`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `reproductive_feasibility_gap_theorem` is wired directly to the audit-named existing
theorem `ViabilityForever.shock_below_upkeep_kills_forever` (imported from `ViabilityForever`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: a budget with unit maintenance every date, unit compute stock and zero depreciation, so net upkeep is one and viability must die; the NEGATIVE drops the upkeep bound (zero maintenance) and the same stock is viable at every horizon.

**Results.** `reproductive_feasibility_gap_theorem`, `witness_concrete`, `no_upkeep_NEGATIVE`.

**Supplied:** the hypotheses of `ViabilityForever.shock_below_upkeep_kills_forever` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `ViabilityForever`: `ViabilityForever.shock_below_upkeep_kills_forever`, applied in `reproductive_feasibility_gap_theorem`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `ViabilityForever.shock_below_upkeep_kills_forever`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace ReproductiveFeasibilityGapTheorem

/-- Headline bridge/interface corollary: applies `ViabilityForever.shock_below_upkeep_kills_forever` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem reproductive_feasibility_gap_theorem {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ} {Clearing : ℕ → Prop} {q B : ℝ} (h1 : (∀ (t : ℕ), Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t)) (h2 : (∀ (t : ℕ), b.capex t = q * I t)) (h3 : 0 ≤ q) (h4 : (∀ (t : ℕ), b.financeIn t = 0 ∧ b.distributions t = 0)) :
    ∀ {s : ℝ}, 0 < s → ∀ (t₀ : ℕ), (∀ t ≥ t₀, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc δw δr δo q t) → ∃ T, ¬ComputeProjectViabilityPath.Viable b Kc I δw δr δo Clearing B (t₀ + T) ∧ b.cash t₀ + q * (Kc t₀ - B) < ↑T * s :=
  (@ViabilityForever.shock_below_upkeep_kills_forever b Kc I δw δr δo Clearing q B h1 h2 h3 h4)
theorem witness_concrete :
    ∃ T : ℕ,
      ¬ ComputeProjectViabilityPath.Viable
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩
          (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 (0 + T) ∧
        (⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩ :
          ComputeFirmBudgetPath.Budget).cash 0 +
            0 * ((fun _ => (1 : ℝ)) 0 - 0) < (T : ℝ) * 1 := by
  have h : ∀ {s : ℝ}, 0 < s → ∀ (t₀ : ℕ),
      (∀ t ≥ t₀, s ≤ ComputeProjectViabilityPath.netUpkeep
        ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩
        (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 t) →
      ∃ T, ¬ ComputeProjectViabilityPath.Viable
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩
          (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 (t₀ + T) ∧
        (⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩ :
          ComputeFirmBudgetPath.Budget).cash t₀ +
            0 * ((fun _ => (1 : ℝ)) t₀ - 0) < (T : ℝ) * s :=
    reproductive_feasibility_gap_theorem
    (b := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩)
    (Kc := fun _ => 1) (I := fun _ => 0) (δw := fun _ => 0)
    (δr := fun _ => 0) (δo := fun _ => 0) (Clearing := fun _ => True)
    (q := 0) (B := 0)
    (fun t => by norm_num) (fun t => by norm_num) le_rfl
    (fun t => ⟨rfl, rfl⟩)
  exact h (s := 1) one_pos 0 (fun t _ => by
    simp [ComputeProjectViabilityPath.netUpkeep,
      ComputeReplacementPolicy.required])
/-- NEGATIVE: with maintenance dropped to zero the upkeep bound
fails, and the unit compute stock is viable at every horizon
instead of dying. -/
theorem no_upkeep_NEGATIVE :
    (∀ T : ℕ, ComputeProjectViabilityPath.Viable
        ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩
        (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 0 T) ∧
      ¬ (1 : ℝ) ≤ ComputeProjectViabilityPath.netUpkeep
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0⟩
          (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 := by
  constructor
  · intro T
    refine ⟨fun t _ => trivial, fun t _ => by norm_num, ?_, ?_⟩
    · intro t _
      simp [ComputeFirmBudgetPath.Budget.cash,
        ComputeFirmBudgetPath.Budget.net]
    · intro t _
      simp [ComputeFirmBudgetPath.Budget.reserve,
        ComputeFirmBudgetPath.Budget.cash,
        ComputeFirmBudgetPath.Budget.net]
  · simp [ComputeProjectViabilityPath.netUpkeep,
      ComputeReplacementPolicy.required]

end ReproductiveFeasibilityGapTheorem

#print axioms ReproductiveFeasibilityGapTheorem.reproductive_feasibility_gap_theorem
#print axioms ReproductiveFeasibilityGapTheorem.witness_concrete
#print axioms ReproductiveFeasibilityGapTheorem.no_upkeep_NEGATIVE
