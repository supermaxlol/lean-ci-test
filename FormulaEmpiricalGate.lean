/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Empirical gate (Stage 1514)

Roadmap 1467--1516 (Full Formula), Stage 1514: `FormulaEmpiricalGate`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** stated persistence, detachment and enlargement scores with stated thresholds.
**Derived:** the gate implication from all legs passing and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the empirical gate is passed; this formalises the gate, the measurements that would pass it are not supplied here. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `gate_of_legs` is the scalar headline. `two_legs_not_gate_NEGATIVE` drops `he : 0 < e` only, now stated explicitly. `witness_concrete` applies `gate_of_legs`. `bridge_witness` applies `formula_empirical_gate` at the landed witness state. Status remains PARTIAL.
-/


namespace FormulaEmpiricalGate

noncomputable section

/-- Empirical gate: all three stated legs meet their thresholds. -/
def empiricalGate (persistence detachmentScore enlargement : ℝ) : Prop :=
  1 / 2 ≤ persistence ∧ detachmentScore ≤ 1 / 10 ∧ 0 < enlargement

theorem gate_legs {p d e : ℝ} (h : empiricalGate p d e) :
    1 / 2 ≤ p ∧ d ≤ 1 / 10 ∧ 0 < e := h

theorem gate_of_legs {p d e : ℝ} (hp : 1 / 2 ≤ p) (hd : d ≤ 1 / 10)
    (he : 0 < e) : empiricalGate p d e := ⟨hp, hd, he⟩

/-- NEGATIVE: `he : 0 < e` is dropped from `gate_of_legs`.
Persistence and detachment legs hold; the empirical gate fails. -/
theorem two_legs_not_gate_NEGATIVE :
    (1:ℝ) / 2 ≤ 3 / 4 ∧ (1:ℝ) / 20 ≤ 1 / 10 ∧ ¬ (0:ℝ) < 0 ∧
    ¬ empiricalGate (3 / 4) (1 / 20) 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  exact lt_irrefl 0 h.2.2

theorem formula_empirical_gate {p d e : ℝ} (h : empiricalGate p d e) {I P J : Type*} (sstate : CanonicalEconomicState.State I P J) :
    (1 / 2 ≤ p ∧ d ≤ 1 / 10 ∧ 0 < e) ∧
    (CanonicalEconomicState.capital sstate = sstate.K ∧ CanonicalEconomicState.computeCapacity sstate = sstate.Kc ∧ CanonicalEconomicState.cash sstate = sstate.stocks.cash ∧ CanonicalEconomicState.reserve sstate = sstate.stocks.reserve) := by
  refine ⟨?_, ?_⟩
  ·
    exact gate_legs h
  ·
    exact ⟨(CanonicalEconomicState.accessors_eq_fields sstate).1, (CanonicalEconomicState.accessors_eq_fields sstate).2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.1, (CanonicalEconomicState.accessors_eq_fields sstate).2.2.2.1⟩

/-- Witness: `gate_of_legs` at stated numbers. -/
theorem witness_concrete : empiricalGate (3 / 4) (1 / 20) 2 :=
  gate_of_legs (by norm_num) (by norm_num) (by norm_num)

/-- Bridge witness: `formula_empirical_gate` at stated numbers and
the landed witness state. -/
theorem bridge_witness :
    ((1:ℝ) / 2 ≤ 3 / 4 ∧ (1:ℝ) / 20 ≤ 1 / 10 ∧ (0:ℝ) < 2) ∧
    (CanonicalEconomicState.capital CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.K ∧
      CanonicalEconomicState.computeCapacity CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.Kc ∧
      CanonicalEconomicState.cash CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.cash ∧
      CanonicalEconomicState.reserve CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.stocks.reserve) :=
  formula_empirical_gate
    (gate_of_legs (by norm_num) (by norm_num) (by norm_num)) CanonicalEconomicState.witnessState

#print axioms FormulaEmpiricalGate.empiricalGate
#print axioms FormulaEmpiricalGate.gate_legs
#print axioms FormulaEmpiricalGate.gate_of_legs
#print axioms FormulaEmpiricalGate.two_legs_not_gate_NEGATIVE
#print axioms FormulaEmpiricalGate.formula_empirical_gate
#print axioms FormulaEmpiricalGate.witness_concrete

#print axioms FormulaEmpiricalGate.bridge_witness

end

end FormulaEmpiricalGate
