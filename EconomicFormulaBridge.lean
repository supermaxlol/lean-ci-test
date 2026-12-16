/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState

/-!
# Economic instantiation bridge (Stage 1497)

Roadmap 1467--1516 (Full Formula), Stage 1497: `EconomicFormulaBridge`. This is a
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

**Supplied:** the canonical state components, accessed through the landed accessors only.
**Derived:** the component total reading and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a redefinition of the canonical state; the state and its accessors are the landed ones, composed here. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `componentSum` is the scalar reading of `componentTotal`, tied by `componentTotal_eq_componentSum`. `reserve_le_componentSum` is the scalar headline. `reserve_le_total_K_necessary_NEGATIVE` replaces the off-model NEGATIVE and drops `hK : 0 ≤ K` only. `witness_concrete` applies the headline at the landed witness state. `bridge_witness` applies `economic_formula_bridge` there. Status remains PARTIAL.
-/


namespace EconomicFormulaBridge

noncomputable section

/-- Stated component total of a canonical state, via landed accessors. -/
def componentTotal {I P J : Type*} (s : CanonicalEconomicState.State I P J) : ℝ :=
  CanonicalEconomicState.capital s + CanonicalEconomicState.cash s +
    CanonicalEconomicState.reserve s

theorem component_total_eq_fields {I P J : Type*}
    (s : CanonicalEconomicState.State I P J) :
    componentTotal s = s.K + s.stocks.cash + s.stocks.reserve := by
  unfold componentTotal
  rw [(CanonicalEconomicState.accessors_eq_fields s).1,
    (CanonicalEconomicState.accessors_eq_fields s).2.2.1,
    (CanonicalEconomicState.accessors_eq_fields s).2.2.2.1]

/-- Stated component sum, the scalar reading of `componentTotal`. -/
def componentSum (K cash reserve : ℝ) : ℝ := K + cash + reserve

theorem componentTotal_eq_componentSum {I P J : Type*}
    (s : CanonicalEconomicState.State I P J) :
    componentTotal s = componentSum s.K s.stocks.cash s.stocks.reserve := by
  rw [component_total_eq_fields]
  rfl

/-- Scalar headline: non-negative capital and cash put the reserve
below the component sum. -/
theorem reserve_le_componentSum {K cash reserve : ℝ} (hK : 0 ≤ K)
    (hcash : 0 ≤ cash) : reserve ≤ componentSum K cash reserve := by
  unfold componentSum
  linarith

/-- NEGATIVE: `hK : 0 ≤ K` is dropped from `reserve_le_componentSum`.
Cash non-negativity holds; the reserve bound fails. -/
theorem reserve_le_total_K_necessary_NEGATIVE :
    (0:ℝ) ≤ 10 ∧ ¬ (0:ℝ) ≤ -100 ∧
    ¬ (5:ℝ) ≤ componentSum (-100) 10 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num [componentSum]⟩

theorem economic_formula_bridge {I P J : Type*}
    (s : CanonicalEconomicState.State I P J) :
    componentTotal s = s.K + s.stocks.cash + s.stocks.reserve ∧
    CanonicalEconomicState.capital s = s.K :=
  ⟨component_total_eq_fields s, (CanonicalEconomicState.accessors_eq_fields s).1⟩

/-- Witness: `reserve_le_componentSum` at the landed witness state
components, tied to `componentTotal` by `componentTotal_eq_componentSum`. -/
theorem witness_concrete :
    CanonicalEconomicState.witnessState.stocks.reserve ≤
        componentSum CanonicalEconomicState.witnessState.K
          CanonicalEconomicState.witnessState.stocks.cash
          CanonicalEconomicState.witnessState.stocks.reserve ∧
    componentTotal CanonicalEconomicState.witnessState =
      componentSum CanonicalEconomicState.witnessState.K
        CanonicalEconomicState.witnessState.stocks.cash
        CanonicalEconomicState.witnessState.stocks.reserve :=
  ⟨reserve_le_componentSum (by norm_num [CanonicalEconomicState.witnessState])
      (by norm_num [CanonicalEconomicState.witnessState]),
    componentTotal_eq_componentSum CanonicalEconomicState.witnessState⟩

/-- Bridge witness: `economic_formula_bridge` at the landed witness state. -/
theorem bridge_witness :
    componentTotal CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.K + CanonicalEconomicState.witnessState.stocks.cash +
        CanonicalEconomicState.witnessState.stocks.reserve ∧
    CanonicalEconomicState.capital CanonicalEconomicState.witnessState = CanonicalEconomicState.witnessState.K :=
  economic_formula_bridge CanonicalEconomicState.witnessState

#print axioms EconomicFormulaBridge.componentTotal
#print axioms EconomicFormulaBridge.component_total_eq_fields
#print axioms EconomicFormulaBridge.reserve_le_total_K_necessary_NEGATIVE
#print axioms EconomicFormulaBridge.economic_formula_bridge
#print axioms EconomicFormulaBridge.witness_concrete

#print axioms EconomicFormulaBridge.componentSum
#print axioms EconomicFormulaBridge.componentTotal_eq_componentSum
#print axioms EconomicFormulaBridge.reserve_le_componentSum
#print axioms EconomicFormulaBridge.bridge_witness

end

end EconomicFormulaBridge
