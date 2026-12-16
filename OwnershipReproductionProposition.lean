/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipComposition

/-!
# Ownership reproduction proposition (Stage 1546)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1546: `OwnershipReproductionProposition`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Characterise conditions under which ownership structures reproduce and evolve alongside productive assets.

Overlap: landed `IntergenerationalOwnershipReproduction`, `OwnershipDynamics` and `ControlInheritance` already characterise ownership reproduction; this file is a bridge/interface layer stating the levy-share fixed point and joining it to landed pro-rata persistence. Gate B content beyond this layer is not claimed.

**Results.**

* `shareNext`
* `equal_share_fixed`
* `gap_form`
* `zero_rate_persists_NEGATIVE`
* `headline` (proof uses `OwnershipComposition.vec_sum`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the current share, the redistribution rate, the household count, and the pro-rata parameters in the headline.
**Derived:** the next share, its fixed point and gap contraction form, and the NEGATIVE.

**Built on.** `OwnershipComposition.vec_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the redistribution rate is chosen, stable politically, or matched to productive-asset growth. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipReproductionProposition

noncomputable section

def shareNext (share rate households : ℝ) : ℝ :=
  (1 - rate) * share + rate / households

theorem equal_share_fixed (rate households : ℝ) (h : households ≠ 0) :
    shareNext (1 / households) rate households = 1 / households := by
  unfold shareNext
  field_simp
  ring

theorem gap_form (share rate households : ℝ) (h : households ≠ 0) :
    shareNext share rate households - 1 / households =
      (1 - rate) * (share - 1 / households) := by
  unfold shareNext
  field_simp
  ring

/-- NEGATIVE: with a zero redistribution rate an unequal share persists
unchanged; reproduction of the structure is not equalisation. -/
theorem zero_rate_persists_NEGATIVE :
    shareNext (4 / 5) 0 4 = 4 / 5 ∧ shareNext (4 / 5) 0 4 ≠ 1 / 4 := by
  unfold shareNext; norm_num

theorem headline {H : Type*} [Fintype H] [Nonempty H]
    (γ : ℕ → ℝ) (hγ : ∀ t, 0 ≤ γ t) (lam rate households : ℝ)
    (x0 : H → ℝ) (hx : ∑ i, x0 i = 1) (t : ℕ) :
    shareNext (∑ i, ShareConvergence.path γ lam (Fintype.card H : ℝ) (x0 i) t)
        rate households =
      (1 - rate) + rate / households := by
  have h := OwnershipComposition.vec_sum γ hγ lam x0 hx t
  unfold shareNext
  rw [h]
  ring

theorem witness_concrete :
    shareNext (1 / 4) (1 / 2) 4 = 1 / 4 ∧
    shareNext (4 / 5) (1 / 2) 4 = 21 / 40 := by
  unfold shareNext; norm_num

#print axioms OwnershipReproductionProposition.shareNext
#print axioms OwnershipReproductionProposition.equal_share_fixed
#print axioms OwnershipReproductionProposition.gap_form
#print axioms OwnershipReproductionProposition.zero_rate_persists_NEGATIVE
#print axioms OwnershipReproductionProposition.headline
#print axioms OwnershipReproductionProposition.witness_concrete

end

end OwnershipReproductionProposition
