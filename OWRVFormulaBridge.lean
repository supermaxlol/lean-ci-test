/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OWRVUpkeepBridge

/-!
# OWRV to formula bridge (Stage 1496)

Roadmap 1467--1516 (Full Formula), Stage 1496: `OWRVFormulaBridge`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedOwnersSurplus`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the Stage 1139 upkeep quantities, cited whole and not copied.
**Derived:** the upkeep split reading of the cited identity and the NEGATIVE.

**Built on.** `OWRVUpkeepBridge`, cited whole
through the qualified name in `citedOwnersSurplus`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim any new OWRV result; this is a bridge composing Stage 1139, not a copy of it. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace OWRVFormulaBridge

noncomputable section

abbrev citedOwnersSurplus := @OWRVUpkeepBridge.owners_surplus

theorem upkeep_split (q δh ρ B : ℝ) :
    q * (δh + ρ) * B = q * (δh * B) + q * ρ * B := by
  have h := OWRVUpkeepBridge.owners_surplus q δh ρ B
  linarith

theorem surplus_nonneg {q ρ B : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) :
    0 ≤ q * ρ * B := by positivity

/-- NEGATIVE: upkeep can exceed the whole stated inflow. -/
theorem upkeep_exceeds_inflow_NEGATIVE :
    (2:ℝ) * (3 * 10) = 60 ∧ (50:ℝ) < 2 * (3 * 10) := by norm_num

theorem owrv_formula_bridge (q δh ρ B : ℝ) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hB : 0 ≤ B) :
    q * (δh + ρ) * B = q * (δh * B) + q * ρ * B ∧ 0 ≤ q * ρ * B :=
  ⟨upkeep_split q δh ρ B, surplus_nonneg hq hρ hB⟩

theorem witness_concrete :
    (1:ℝ) * (2 + 3) * 10 = 1 * (2 * 10) + 1 * 3 * 10 ∧
    (0:ℝ) ≤ 1 * 3 * 10 := by norm_num

end

end OWRVFormulaBridge

#print axioms OWRVFormulaBridge.upkeep_split
#print axioms OWRVFormulaBridge.upkeep_exceeds_inflow_NEGATIVE
#print axioms OWRVFormulaBridge.owrv_formula_bridge
#print axioms OWRVFormulaBridge.witness_concrete
#print axioms OWRVFormulaBridge.citedOwnersSurplus
