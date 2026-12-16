/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CaptureConcentration

/-!
# OwnershipPowerAndInfluence (Stage 1582)

TEER roadmap 1517--1616, Stage 1582: `OwnershipPowerAndInfluence`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `CaptureConcentration.herfindahl_ge` (imported from `CaptureConcentration`): it is the Herfindahl floor at equal shares. The earlier `+ 1` weakening, which made the conclusion hold for every share vector, has been removed. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: equal shares `1 / 2, 1 / 2`, index `1 / 2`.

**NEGATIVE.** `share_sum_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: zero shares give index `0`, below the floor `1 / 2`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `share_sum_dropped_NEGATIVE` above. Composition: the `headline` proof applies `CaptureConcentration.herfindahl_ge`. Hollow test: the earlier `+ 1` weakening was removed because it made the headline true without its hypothesis.

**Results.** `headline`, `share_sum_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `OwnershipPowerPosition`, `powerMargin`, `powerMargin_pos`, `threshold_lt_of_margin_pos`, `powerMargin_add_threshold`; replaced `below_decisiveness_NEGATIVE` with `share_sum_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; changed the `headline` statement as described above.

**Supplied:** the hypotheses of `CaptureConcentration.herfindahl_ge` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `CaptureConcentration`: `CaptureConcentration.herfindahl_ge`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving ownership shares and influence from the canonical economy.

**Not claimed.** No new proof of `CaptureConcentration.herfindahl_ge`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace OwnershipPowerAndInfluence

/-- Headline bridge/interface corollary: applies
`CaptureConcentration.herfindahl_ge` to the same objects. -/
theorem headline {ι : Type*} [inst : Fintype ι] [inst2 : Nonempty ι] {s : ι → ℝ} (h1 : ∑ i, s i = 1) :
    1 / ↑(Fintype.card ι) ≤ CaptureConcentration.herf s :=
  @CaptureConcentration.herfindahl_ge ι inst inst2 s h1
/-- NEGATIVE (hypothesis drop): zero shares over two holders break
the shares-sum-to-one hypothesis, and the Herfindahl index `0` is
below the equal-shares floor `1 / 2`. -/
theorem share_sum_dropped_NEGATIVE :
    (¬ (∑ i : Fin 2, (fun _ : Fin 2 => (0 : ℝ)) i) = 1) ∧
      ¬ (1 : ℝ) / (Fintype.card (Fin 2) : ℝ)
        ≤ CaptureConcentration.herf (fun _ : Fin 2 => (0 : ℝ)) := by
  constructor <;> norm_num [CaptureConcentration.herf, Fin.sum_univ_two]

/-- Non-vacuity witness: equal shares `1 / 2, 1 / 2` sum to one
and the Herfindahl index attains the floor `1 / 2`, as `headline`
states. -/
theorem witness_concrete :
    (1 : ℝ) / (Fintype.card (Fin 2) : ℝ)
        ≤ CaptureConcentration.herf (fun _ : Fin 2 => (1 : ℝ) / 2) ∧
      CaptureConcentration.herf (fun _ : Fin 2 => (1 : ℝ) / 2) = 1 / 2 := by
  refine ⟨headline (s := fun _ : Fin 2 => (1 : ℝ) / 2)
    (by norm_num [Fin.sum_univ_two]), ?_⟩
  norm_num [CaptureConcentration.herf, Fin.sum_univ_two]

end OwnershipPowerAndInfluence

#print axioms OwnershipPowerAndInfluence.headline
#print axioms OwnershipPowerAndInfluence.share_sum_dropped_NEGATIVE
#print axioms OwnershipPowerAndInfluence.witness_concrete
