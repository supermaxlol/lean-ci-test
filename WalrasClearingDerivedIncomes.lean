/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing
import CRRAMultiplicity

/-!
# Walras clearing, derived incomes (Stage 1692)

Roadmap closure 1667--1696, Milestone 48, Stage 1692:
`WalrasClearingDerivedIncomes`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit. Stage 1320
`clearing_identities` already pins household spending and the
split; this stage reads them as Walras clearing with derived
incomes: factor incomes plus scarcity rent exactly fund
consumption plus goods investment, spending is the compute share
of output, and gross output is exhausted -- no income is supplied.

**Results.** `walras_clearing_derived_incomes`: at a clearing
tuple, `cons + invG = w * L + r * K + (p - unitCost) * C`,
`Mh = γ * Y`, `w * L + r * K + p * C = Y`, with positive factor
prices; in slack the rent term vanishes and the split divides
factor incomes alone.

**Built on.** Stage 1320 `clearing_identities` and
`clearing_regimes`; Stage 1283 `CRRAMultiplicity.walras_gap` for
the NEGATIVE, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives and clearing tuple | Supplied |
| Factor incomes, rent, spending level, split identity | Derived |
| Non-labour income `m_i` of Stage 1024 | Not derived here; dividend income is Stages 1248/1636, not this split |
| Walras law for arbitrary price vectors | Not claimed; clearing tuple only |

**NEGATIVE.** `walras_not_automatic_NEGATIVE`: at a Stage 1283
scalar zero, goods excess is `p / 2 > 0`. One market clearing in a
scalar exhibit does not imply the other clears; Walras here is a
theorem at the clearing tuple, not an identity everywhere.

**Non-vacuity.** `witness_concrete`: binding witness numbers --
spending `1 / 2`, output `1`, rent `1 / 4` (Stage 1320).

**Status: PROVED (COMPOSE).** Incomes funding the split are
derived at clearing, rent included. The Stage 1656 supplied-`m`
residual is not closed by this stage and is not claimed to be.

**Not claimed.** Derivation of household non-labour incomes, or a
general Walras law.
-/

namespace WalrasClearingDerivedIncomes

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **Headline (COMPOSE).** Derived incomes fund the split;
spending pinned; output exhausted; slack rent vanishes. -/
theorem walras_clearing_derived_incomes (A α γ K L : ℝ)
    (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hα : 0 < α) (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    cons + invG = w * L + r * K
        + (p - JointComputeFactorChoice.unitCost q a) * C ∧
      Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
      w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      0 < w ∧ 0 < r ∧
      (p = JointComputeFactorChoice.unitCost q a →
        cons + invG = w * L + r * K) := by
  obtain ⟨hex, hMh, hsplit, -, hw, hr⟩ :=
    clearing_identities A α γ K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 h
  refine ⟨hsplit, hMh, hex, hw, hr, fun hp => ?_⟩
  rw [hsplit, hp]
  simp

/-- **NEGATIVE.** Walras is not automatic: scalar zero, positive
goods excess (Stage 1283 composed). -/
theorem walras_not_automatic_NEGATIVE {p : ℝ} (hp : 0 < p)
    (h : CRRAMultiplicity.exhibitExcess p = 0) :
    CRRAMultiplicity.goodsExcess p = p / 2 ∧
      0 < CRRAMultiplicity.goodsExcess p :=
  CRRAMultiplicity.walras_gap hp h

/-- **Non-vacuity witness.** Binding witness: output `1`, rent
`1 / 4`, price above unit cost. -/
theorem witness_concrete :
    ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1 (1 / 4) = 1 ∧
      (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4) = 1 / 4 :=
  ⟨witness_clearing.2.2.2.1, witness_clearing.2.2.1⟩

end WalrasClearingDerivedIncomes

#print axioms
  WalrasClearingDerivedIncomes.walras_clearing_derived_incomes
#print axioms
  WalrasClearingDerivedIncomes.walras_not_automatic_NEGATIVE
#print axioms WalrasClearingDerivedIncomes.witness_concrete
