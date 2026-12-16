/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership

/-!
# Household income without wages (Stage 1427) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1427.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `AutomationOwnership.income_floor`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `floor_above_share_NEGATIVE (NEGATIVE)`: dropping the floor hypothesis `m ≤ θ h` at `m = 1`, `θ h = 1 / 4`, `R = 100` makes the headline income floor fail.
* `headline_bridge_witness`: one household with wage share `1`, ownership share `1 / 2`, revenue `100` and floor `1 / 4` satisfies every headline hypothesis, and the proof applies `headline_bridge`.

**Supplied:** exactly the hypotheses of `AutomationOwnership.income_floor`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, its concrete witness
instance, and the NEGATIVE boundary stated above.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `AutomationOwnership.income_floor`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace HouseholdIncomeWithoutWages

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `AutomationOwnership.income_floor`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {H : Type*} [Fintype H] (wsh θ : H → ℝ) (R m : ℝ) (h : H),
    0 ≤ wsh h → 0 ≤ R → m ≤ θ h →
    m * R ≤ AutomationOwnership.income wsh θ R 0 h :=
  by
  intro H _ wsh θ R m h hw hR hm
  have hfloor := AutomationOwnership.income_floor wsh θ R 0 m h
    (le_refl 0) zero_le_one hw hR hm
  simpa using hfloor
#print axioms HouseholdIncomeWithoutWages.headline_bridge

/-- NEGATIVE (hypothesis drop): the floor hypothesis `m ≤ θ h`
cannot be dropped. With one household, wage share `1`, ownership
share `1 / 4`, revenue `100` and floor `m = 1`, the other hypotheses
hold, `m ≤ θ h` fails, and the headline conclusion
`m * R ≤ income wsh θ R 0 h` fails because income is `25`. -/
theorem floor_above_share_NEGATIVE :
    (0 : ℝ) ≤ (fun _ : Fin 1 => (1 : ℝ)) 0 ∧ (0 : ℝ) ≤ 100 ∧
      ¬ (1 : ℝ) ≤ (fun _ : Fin 1 => (1 / 4 : ℝ)) 0 ∧
      ¬ (1 : ℝ) * 100 ≤ AutomationOwnership.income
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
          100 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [AutomationOwnership.income]
#print axioms HouseholdIncomeWithoutWages.floor_above_share_NEGATIVE

/-- Non-vacuity witness: concrete values satisfying every headline
hypothesis, with the headline conclusion obtained by applying
`headline_bridge`. -/
theorem headline_bridge_witness :
    (0 : ℝ) ≤ (fun _ : Fin 1 => (1 : ℝ)) 0 ∧ (0 : ℝ) ≤ 100 ∧
      (1 / 4 : ℝ) ≤ (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 ∧
      (1 / 4 : ℝ) * 100 ≤ AutomationOwnership.income
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 2 : ℝ))
          100 0 0 :=
  ⟨by norm_num, by norm_num, by norm_num,
    headline_bridge (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => (1 / 2 : ℝ)) 100 (1 / 4) 0
      (by norm_num) (by norm_num) (by norm_num)⟩
#print axioms HouseholdIncomeWithoutWages.headline_bridge_witness

end HouseholdIncomeWithoutWages
