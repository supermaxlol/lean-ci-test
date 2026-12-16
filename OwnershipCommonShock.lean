/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ShockSharing

/-!
# Ownership common shock (Stage 1485)

Full Formula roadmap 1467--1516, Stage 1485: `OwnershipCommonShock`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `ownershipLoss`
* `survivingValue`
* `loss_le_shock`
* `surviving_pos_of_loss_lt`
* `full_ownership_full_shock_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the ownership share, the common shock and the pre-shock value.
**Derived:** share loss, surviving value, and the NEGATIVE.

**Built on.** `ShockSharing`: `equity_conserves`, `debt_conserves`, `equity_proportional`, `debt_shifts_to_entrepreneur`. Shock incidence itself is imported; this stage states ownership-share loss under a common shock.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that ownership removes common-shock risk, or a measured shock. Witness numbers are stated
numbers, not measurements.
-/

namespace OwnershipCommonShock

noncomputable section

def ownershipLoss (share : ℝ) (shock : ℝ) : ℝ := share * shock

def survivingValue (value : ℝ) (share : ℝ) (shock : ℝ) : ℝ :=
  value - ownershipLoss share shock

theorem loss_le_shock (share : ℝ) (shock : ℝ)
    (h1 : share ≤ 1) (h2 : 0 ≤ shock) :
    ownershipLoss share shock ≤ shock := by
  unfold ownershipLoss
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - share by linarith) h2]

theorem surviving_pos_of_loss_lt (value : ℝ) (share : ℝ)
    (shock : ℝ) (h : ownershipLoss share shock < value) :
    0 < survivingValue value share shock := by
  unfold survivingValue; linarith

/-- NEGATIVE: full ownership of a fully shocked value survives at zero. -/
theorem full_ownership_full_shock_NEGATIVE :
    survivingValue 10 1 10 = 0 ∧ ownershipLoss 1 10 = 10 := by
  unfold survivingValue ownershipLoss; norm_num

theorem headline (value : ℝ) (share : ℝ) (shock : ℝ)
    (h1 : share ≤ 1) (h2 : 0 ≤ shock)
    (h3 : ownershipLoss share shock < value) :
    ownershipLoss share shock ≤ shock ∧
    0 < survivingValue value share shock :=
  ⟨loss_le_shock share shock h1 h2,
   surviving_pos_of_loss_lt value share shock h3⟩

theorem witness_concrete :
    ownershipLoss (1 / 2) 6 = 3 ∧ survivingValue 10 (1 / 2) 6 = 7 := by
  refine ⟨?_, ?_⟩
  · unfold ownershipLoss; norm_num
  · unfold survivingValue ownershipLoss; norm_num

/-- Cited landed leg: `ShockSharing.equity_conserves`. -/
theorem cited_leg (E : ℝ) (F : ℝ) (L : ℝ) :
    ShockSharing.eqOutsider E F L + ShockSharing.eqEntrepreneur E F L = L :=
  ShockSharing.equity_conserves E F L

#print axioms OwnershipCommonShock.ownershipLoss
#print axioms OwnershipCommonShock.survivingValue
#print axioms OwnershipCommonShock.loss_le_shock
#print axioms OwnershipCommonShock.surviving_pos_of_loss_lt
#print axioms OwnershipCommonShock.full_ownership_full_shock_NEGATIVE
#print axioms OwnershipCommonShock.headline
#print axioms OwnershipCommonShock.witness_concrete
#print axioms OwnershipCommonShock.cited_leg

end

end OwnershipCommonShock
