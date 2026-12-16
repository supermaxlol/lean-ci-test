/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister

/-!
# FinancialClaimNoDoubleCounting (Stage 1574)

TEER roadmap 1517--1616, Stage 1574: `FinancialClaimNoDoubleCounting`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `ComputeAssetRegister.no_double_count` (imported from `ComputeAssetRegister`): it is the register no-double-counting bundle at a valid register. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: installed `12`, serviceable `10`, additions `3`, retired and resold `1` each, wear `1`.

**NEGATIVE.** `register_validity_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: next-date serviceable `12` breaks validity and the aggregate equals the naive transition `12`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `register_validity_dropped_NEGATIVE` above. Composition: the `headline` proof applies `ComputeAssetRegister.no_double_count`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `witnessRegister`, `badRegister`, `headline`, `register_validity_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `ClaimStack`, `residualCashFlow`; replaced `double_counted_claims_NEGATIVE` with `register_validity_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `ComputeAssetRegister.no_double_count` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `ComputeAssetRegister`: `ComputeAssetRegister.no_double_count`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving the register from the canonical economy; this remains a duplicate bridge.

**Not claimed.** No new proof of `ComputeAssetRegister.no_double_count`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace FinancialClaimNoDoubleCounting

/-- Headline bridge/interface corollary: applies
`ComputeAssetRegister.no_double_count` to the same objects. -/
theorem headline {J : Type*} [inst : Fintype J] {r : ComputeAssetRegister.Register J} {Kc I δc : ℕ → ℝ} (h1 : r.Valid) :
    ∀ (q : ℝ) (t : ℕ), r.Kreg t = Kc t → ∑ j, r.additions j t = I t → 0 < ∑ j, r.retired j t + ∑ j, r.resold j t → ∑ j, r.wear j t = δc t * Kc t → r.Kreg (t + 1) ≠ (1 - δc t) * Kc t + I t ∧ (1 - δc t) * Kc t + I t - r.Kreg (t + 1) = ∑ j, r.retired j t + ∑ j, r.resold j t ∧ q * ∑ j, r.installed j t - q * r.Kreg t = q * ∑ j, r.degraded j t ∧ q * r.Kreg t - q * ∑ j, r.dispatched j t = q * ∑ j, r.idle j t :=
  (@ComputeAssetRegister.no_double_count J inst r Kc I δc h1)
def witnessRegister : ComputeAssetRegister.Register (Fin 1) :=
  ⟨fun _ _ => 12, fun _ _ => 10, fun _ _ => 6, fun _ _ => 3,
    fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 2,
    fun _ _ => 1⟩

def badRegister : ComputeAssetRegister.Register (Fin 1) :=
  { witnessRegister with
    serviceable := fun _ t => if t = 0 then 10 else 12 }

/-- NEGATIVE (hypothesis drop): changing next-date serviceable
stock to `12` breaks register validity, and the aggregate stock
then equals the naive no-retirement, no-resale transition value
`12`, so the headline inequality fails. Date-zero additions,
retirement, resale and wear are unchanged. -/
theorem register_validity_dropped_NEGATIVE :
    ¬ badRegister.Valid ∧
      badRegister.Kreg 1 = (1 - 1 / 10) * 10 + 3 := by
  constructor
  · intro h
    have hstep := h.2.2.2.1 0 0
    norm_num [badRegister, witnessRegister] at hstep
  · norm_num [badRegister, witnessRegister,
      ComputeAssetRegister.Register.Kreg]

/-- Non-vacuity witness: one asset class, installed `12`,
serviceable `10`, dispatched `6`, additions `3`, retired `1`,
resold `1`, wear `1`, retired units `2`, resold units `1`, all
constant in time, is a valid register. At price `2`, date `0`,
aggregate stock `10`, additions `3` and wear rate `1 / 10`,
`headline` gives the no-double-counting bundle. -/
theorem witness_concrete :
    witnessRegister.Kreg 1 ≠ (1 - 1 / 10) * 10 + 3 ∧
      (1 - 1 / 10) * 10 + 3 - witnessRegister.Kreg 1
        = (∑ j : Fin 1, witnessRegister.retired j 0)
          + ∑ j : Fin 1, witnessRegister.resold j 0 ∧
      2 * (∑ j : Fin 1, witnessRegister.installed j 0)
          - 2 * witnessRegister.Kreg 0
        = 2 * ∑ j : Fin 1, witnessRegister.degraded j 0 ∧
      2 * witnessRegister.Kreg 0
          - 2 * (∑ j : Fin 1, witnessRegister.dispatched j 0)
        = 2 * ∑ j : Fin 1, witnessRegister.idle j 0 ∧
      witnessRegister.Kreg 1 = 10 := by
  have hvalid : witnessRegister.Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro j t <;>
      norm_num [witnessRegister]
  have h := headline (J := Fin 1) (r := witnessRegister)
    (Kc := fun _ => 10) (I := fun _ => 3) (δc := fun _ => 1 / 10)
    hvalid 2 0
    (by norm_num [witnessRegister, ComputeAssetRegister.Register.Kreg])
    (by norm_num [witnessRegister])
    (by norm_num [witnessRegister])
    (by norm_num [witnessRegister])
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by
    norm_num [witnessRegister, ComputeAssetRegister.Register.Kreg]⟩

end FinancialClaimNoDoubleCounting

#print axioms FinancialClaimNoDoubleCounting.witnessRegister
#print axioms FinancialClaimNoDoubleCounting.badRegister
#print axioms FinancialClaimNoDoubleCounting.headline
#print axioms FinancialClaimNoDoubleCounting.register_validity_dropped_NEGATIVE
#print axioms FinancialClaimNoDoubleCounting.witness_concrete
