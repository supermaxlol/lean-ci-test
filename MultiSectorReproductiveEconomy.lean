/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MultiSectorProductionNetwork

/-!
# MultiSectorReproductiveEconomy (Stage 1597)

TEER roadmap 1517--1616, Stage 1597: `MultiSectorReproductiveEconomy`. Integrated stage. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `multi_sector_reproductive_economy` is wired directly to the audit-named existing
theorem `MultiSectorProductionNetwork.gross_exists_unique` (imported from `MultiSectorProductionNetwork`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: a one-sector network with zero intermediate coefficients and final demand two, whose unique gross output serves demand; the NEGATIVE drops productivity (unit self-input), so gross output would have to exceed itself by the final demand.

**Results.** `multi_sector_reproductive_economy`, `witness_concrete`, `nonproductive_NEGATIVE`.

**Supplied:** the hypotheses of `MultiSectorProductionNetwork.gross_exists_unique` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `MultiSectorProductionNetwork`: `MultiSectorProductionNetwork.gross_exists_unique`, applied in `multi_sector_reproductive_economy`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `MultiSectorProductionNetwork.gross_exists_unique`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace MultiSectorReproductiveEconomy

/-- Headline bridge/interface corollary: applies `MultiSectorProductionNetwork.gross_exists_unique` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem multi_sector_reproductive_economy {ι : Type*} [inst : Fintype ι] {κ : Type*} (N : MultiSectorProductionNetwork.Network ι κ) (h1 : MultiSectorProductionNetwork.Admissible N) :
    ∃! x, (∀ (j : ι), 0 ≤ x j) ∧ MultiSectorProductionNetwork.Serves N x :=
  (@MultiSectorProductionNetwork.gross_exists_unique ι inst κ N h1)
theorem witness_concrete :
    (∃! x : Unit → ℝ, (∀ j : Unit, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        (⟨fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ => 2⟩ :
          MultiSectorProductionNetwork.Network Unit Unit) x) ∧
      MultiSectorProductionNetwork.Serves
        (⟨fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ => 2⟩ :
          MultiSectorProductionNetwork.Network Unit Unit)
        (fun _ => 2) := by
  constructor
  · exact multi_sector_reproductive_economy
      ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ => 2⟩
      ⟨fun _ _ => le_rfl,
        ⟨fun _ => 1, fun _ => one_pos, fun g => by
          simp [SelfReproduction.mulVec]⟩,
        fun _ _ => le_rfl, fun _ => by norm_num,
        fun _ => by norm_num⟩
  · intro j
    unfold MultiSectorProductionNetwork.intermediate
      SelfReproduction.mulVec
    simp
/-- NEGATIVE: with the productive-matrix hypothesis dropped
(unit self-input, final demand two), no gross output serves
demand, since it would equal itself plus two. -/
theorem nonproductive_NEGATIVE :
    ¬ ∃ x : Unit → ℝ, (∀ j : Unit, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        (⟨fun _ _ => 1, fun _ _ => 0, fun _ => 1, fun _ => 2⟩ :
          MultiSectorProductionNetwork.Network Unit Unit) x := by
  rintro ⟨x, -, hserves⟩
  have h := hserves ()
  unfold MultiSectorProductionNetwork.intermediate
    SelfReproduction.mulVec at h
  simp at h

end MultiSectorReproductiveEconomy

#print axioms MultiSectorReproductiveEconomy.multi_sector_reproductive_economy
#print axioms MultiSectorReproductiveEconomy.witness_concrete
#print axioms MultiSectorReproductiveEconomy.nonproductive_NEGATIVE
