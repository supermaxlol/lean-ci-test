/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ShareConvergence

/-!
# Endogenous ownership issuance (Stage 1543)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1543: `EndogenousOwnershipIssuance`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Derive new ownership claims from investment and capital formation.

Overlap: landed `EquilibriumIssuance`, `FundedIssuance` and `ShareConvergence`, and the separate draft `EndogenousOwnershipExpansion`, already model issuance; this file is a bridge/interface layer stating the dilution accounting and joining it to the landed entry step.

**Results.**

* `oldFraction`
* `newFraction`
* `fractions_sum_one`
* `new_fraction_pos`
* `unbacked_issuance_dilutes_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** existing units, newly issued units, and the issuance parameters in the cited leg.
**Derived:** old and new ownership fractions, that they sum to one, dilution, and the NEGATIVE.

**Built on.** `ShareConvergence`: `ShareConvergence.entry`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that issuance is priced fairly, that new units correspond to real capital formation, or that dilution is compensated. Witness numbers are stated numbers, not measurements.
-/

namespace EndogenousOwnershipIssuance

noncomputable section

def oldFraction (existing issued : ℝ) : ℝ := existing / (existing + issued)

def newFraction (existing issued : ℝ) : ℝ := issued / (existing + issued)

theorem fractions_sum_one (existing issued : ℝ)
    (h : existing + issued ≠ 0) :
    oldFraction existing issued + newFraction existing issued = 1 := by
  unfold oldFraction newFraction
  rw [← add_div, div_self h]

theorem new_fraction_pos (existing issued : ℝ)
    (he : 0 < existing) (hi : 0 < issued) :
    0 < newFraction existing issued := by
  unfold newFraction
  exact div_pos hi (by linarith)

/-- NEGATIVE: issuing as many units as already exist halves the old
fraction; issuance without matching value dilutes existing owners. -/
theorem unbacked_issuance_dilutes_NEGATIVE :
    oldFraction 100 100 = 1 / 2 ∧ oldFraction 100 100 < 1 ∧
    newFraction 100 100 = 1 / 2 := by
  unfold oldFraction newFraction; norm_num

/-- Cited landed leg: a new entrant at zero share gains a positive share
under issuance (`ShareConvergence.entry`), cited whole. -/
theorem cited_leg {γ lam n : ℝ} (hγ : 0 < γ) (hl : lam < 1) (hn : 0 < n) :
    0 < ShareConvergence.step γ lam n 0 :=
  ShareConvergence.entry hγ hl hn

theorem headline (existing issued γ lam n : ℝ)
    (h : existing + issued ≠ 0) (hγ : 0 < γ) (hl : lam < 1) (hn : 0 < n) :
    oldFraction existing issued + newFraction existing issued = 1 ∧
    0 < ShareConvergence.step γ lam n 0 :=
  ⟨fractions_sum_one existing issued h, cited_leg hγ hl hn⟩

theorem witness_concrete :
    oldFraction 80 20 = 4 / 5 ∧ newFraction 80 20 = 1 / 5 ∧
    oldFraction 80 20 + newFraction 80 20 = 1 := by
  unfold oldFraction newFraction; norm_num

#print axioms EndogenousOwnershipIssuance.oldFraction
#print axioms EndogenousOwnershipIssuance.newFraction
#print axioms EndogenousOwnershipIssuance.fractions_sum_one
#print axioms EndogenousOwnershipIssuance.new_fraction_pos
#print axioms EndogenousOwnershipIssuance.unbacked_issuance_dilutes_NEGATIVE
#print axioms EndogenousOwnershipIssuance.cited_leg
#print axioms EndogenousOwnershipIssuance.headline
#print axioms EndogenousOwnershipIssuance.witness_concrete

end

end EndogenousOwnershipIssuance
