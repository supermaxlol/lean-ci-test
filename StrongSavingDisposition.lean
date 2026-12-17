/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CorrectedSavingLeg

/-!
# Strong saving residual disposition (Stage 1784)

Status: PARTIAL. Disposition of the StrongSavingLeg residual
after Stages 1782 and 1783.

**Verdict.** The residual as stated, existence of a dated
path satisfying `sOf = ∑ kappa * x` with `kappa = beta` at
every date under interior primitives, is **false**, proved
in Stage 1782, with exact boundary
`(alpha = 1 or b = 0) and (b = 1 or delta = 1)`. It is
NEGATIVE-bounded, not open. What does hold on the dated path
at every date is the corrected owner-rule successor leg of
Stage 1783, and the original leg with proportional kappa
holds exactly at the pinned normalisation level
`c * aggPatience = sOf`.

**What closure now requires, exactly.** One of:
1. a statement change replacing canonical `s_eq` /
   `StrongSavingLeg` by the corrected successor leg, listed
   under Changed statements in the next release notes; or
2. a statement change pinning the kappa normalisation level
   to `sOf / aggPatience` instead of supplying it freely
   (Stage 1770 `kappaNorm` then constrained, not free); or
3. boundary primitives only.
No new supplied outcome field closes it; the kill criterion
is met and the residual is restated, not papered over.

**Headline** joins the three facts at one set of interior
primitives: dated path exists with corrected leg every date,
no dated path satisfies the original leg at any date, and
the pinned level is unique. Witness and NEGATIVE are the
Stage 1783 witness and Stage 1782 impossibility composed.

**Not claimed.** Canonical 1770 strong equilibrium
existence; heterogeneous-patience optimality beyond
aggregate form; closed-conditional label.
-/

namespace StrongSavingDisposition

open DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- **Headline (PARTIAL).** Interior primitives: corrected
leg holds on a dated path every date, original leg holds on
no dated path at any date. -/
theorem disposition_PARTIAL (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hβ1 : ∀ i, par.β i < 1)
    (hA : 0 < par.A) (hα : 0 < par.α) (hα1 : par.α < 1)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    (∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, CorrectedSavingLeg.CorrectedLeg par (z t)) ∧
    (∀ z : ℕ → JointState I κ J, JointEquilibrium par z →
      ∀ t, ¬ StrongSavingLeg par (z t)) := by
  refine ⟨CorrectedSavingLeg.dated_path_corrected_PARTIAL par
    hβ hA hα hδ hK0 hx0 hx0sum, fun z hz =>
    StrongSavingImpossibility.dated_path_no_strong_saving_NEGATIVE par hA hα1 hδ
        hβ hβ1 hz⟩

/-- **Witness.** Headline applied at witness primitives:
corrected leg every date, original leg no date. -/
theorem witness_concrete :
    (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      ∀ t, CorrectedSavingLeg.CorrectedLeg
        witnessPar (z t)) ∧
    (∀ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z →
      ∀ t, ¬ StrongSavingLeg witnessPar (z t)) :=
  disposition_PARTIAL witnessPar
    (fun _ => by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar]) (by simp [witnessPar])

/-- **NEGATIVE.** Dropping `alpha < 1` breaks the second
conjunct in the same model: at boundary primitives the
original leg holds every date (Stage 1782 witness). -/
theorem boundary_breaks_disposition_NEGATIVE :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium
        StrongSavingImpossibility.boundaryPar z ∧
      ∀ t, StrongSavingLeg
        StrongSavingImpossibility.boundaryPar (z t) :=
  StrongSavingImpossibility.boundary_path_strong_witness

end StrongSavingDisposition

#print axioms StrongSavingDisposition.disposition_PARTIAL
#print axioms StrongSavingDisposition.witness_concrete
#print axioms
  StrongSavingDisposition.boundary_breaks_disposition_NEGATIVE
