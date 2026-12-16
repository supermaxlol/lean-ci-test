/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import OwnerSavingPath

/-!
# Original Stage 1028 instantiation (Stage 1710)

Separate draft in `drafts-1667-closure/` (M49 stochastic+institutions /
M50 capstone, Stages 1697--1716); not integrated into the formal
library and not published. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no separate draft. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `original1028_instantiation_PARTIAL` restates Stage 1028 `productive_ownership` ten components. It is explicitly not unconditional: validity and `lam < 1` are supplied and `e.s/κ/m` inside validity are not derived, exactly the Stage 1618 audit residual.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Supplied constant share cannot be owner rule at two ratios (Stage 1117).

**Non-vacuity.** Stage 1028 uniqueness component form.

**Status: PARTIAL (BRIDGE). Unconditional instantiation NOT achieved; supplied primitives remain as tabled.**
-/

namespace Original1028Instantiation

/-- **Headline (BRIDGE, PARTIAL).** Ten Stage 1028 components at
supplied validity and grant regime. -/
theorem original1028_instantiation_PARTIAL {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) :
    EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
      EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
      EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
      EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
      EndToEnd.StationaryPlanner e ∧
      EndToEnd.RepresentativePlanner e :=
  EndToEnd.productive_ownership V hl

theorem constant_share_not_owner_rule_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem witness_concrete {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid) :
    EndToEnd.UniqueEquilibrium e :=
  EndToEnd.uniqueEquilibrium V

end Original1028Instantiation

#print axioms Original1028Instantiation.original1028_instantiation_PARTIAL
#print axioms Original1028Instantiation.constant_share_not_owner_rule_NEGATIVE
#print axioms Original1028Instantiation.witness_concrete
