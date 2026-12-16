/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import OwnerSavingPath

/-!
# Supplied-versus-derived final audit (Stage 1712)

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

**Headline.** `supplied_derived_final_audit_PARTIAL` composes Stage 1318 `kappa_not_identified_on_path` (κ only up to scale / alternative weights) with the constant-share obstruction: the final audit verdict is that `κ` and constant `s` are not derived on path.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Constant-share obstruction (Stage 1117).

**Non-vacuity.** Concrete alternative weights `![2,1]`.

**Status: PARTIAL (audit). κ/s not derived on path; audit does not close them.**
-/

namespace SuppliedDerivedFinalAudit

/-- **Headline (COMPOSE, PARTIAL audit).** Alternative positive
weights and any nonzero rescaling give the same saving step; a
constant share cannot be the owner rule at two ratios. -/
theorem supplied_derived_final_audit_PARTIAL {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T) :
    ((∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
        ConstrainedShares.saveStep w (eq.state t).x
          = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
      ∀ c : ℝ, c ≠ 0 →
        ConstrainedShares.saveStep (fun i => c * par.βi i)
            (eq.state t).x
          = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    ∀ α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ, β < 1 → δ < 1 →
      0 < Y1 → 0 < Y2 → r1 * K1 = α * Y1 → r2 * K2 = α * Y2 →
      K1 / Y1 ≠ K2 / Y2 →
      ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
        s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  refine ⟨HouseholdOptimalityBinding.kappa_not_identified_on_path
      (P := P) par V menu b T eq t ht, ?_⟩
  intro α s β δ K1 Y1 r1 K2 Y2 r2 hβ1 hδ1 hY1 hY2 h1 h2 hne ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem constant_share_not_owner_rule_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

theorem witness_concrete :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ w ≠ (fun _ => 1) := by
  refine ⟨![2, 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

end SuppliedDerivedFinalAudit

#print axioms SuppliedDerivedFinalAudit.supplied_derived_final_audit_PARTIAL
#print axioms SuppliedDerivedFinalAudit.constant_share_not_owner_rule_NEGATIVE
#print axioms SuppliedDerivedFinalAudit.witness_concrete
