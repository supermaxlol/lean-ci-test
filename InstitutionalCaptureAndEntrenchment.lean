/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Entrenchment

/-!
# InstitutionalCaptureAndEntrenchment (Stage 1584)

TEER roadmap 1517--1616, Stage 1584: `InstitutionalCaptureAndEntrenchment`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `Entrenchment.entrenchment_headline` (imported from `Entrenchment`): it is the entrenchment bundle: absorption, non-paralysis and no decisive singleton complement under a share floor. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: three equal holders, floor `1 / 3`, quota `3 / 4`, constant constitution path.

**NEGATIVE.** `share_floor_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: the no-floor exhibit at quota `3 / 4` has a decisive singleton.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `share_floor_dropped_NEGATIVE` above. Composition: the `headline` proof applies `Entrenchment.entrenchment_headline`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `share_floor_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `CapturePosition`, `captureMargin`; replaced `contestability_blocks_capture_NEGATIVE` with `share_floor_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `Entrenchment.entrenchment_headline` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `Entrenchment`: `Entrenchment.entrenchment_headline`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving share floors and quotas from primitives; this remains a duplicate bridge.

**Not claimed.** No new proof of `Entrenchment.entrenchment_headline`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace InstitutionalCaptureAndEntrenchment

/-- Headline bridge/interface corollary: applies
`Entrenchment.entrenchment_headline` to the same objects. -/
theorem headline {G : Type*} {I : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst2 : Nonempty I] (pay : G → I → ℝ) (x : ℕ → I → ℝ) (h1 : (∀ (t : ℕ), ∑ i, x t i = 1)) :
    ∀ (f q : ℝ), (∀ (t : ℕ) (i : I), f ≤ x t i) → 1 - f ≤ q → q < 1 → ∀ (c : ℕ → G), (Set.range c).Finite → (∀ (t : ℕ), c (t + 1) = c t ∨ ∃ S, VotingPower.Decisive (x t) q S ∧ ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i) → Entrenchment.Absorbing c ∧ (∀ (t : ℕ), Entrenchment.NonParalysing (x t) q) ∧ ∀ (t : ℕ) (i : I), ¬VotingPower.Decisive (x t) q (Finset.univ \ {i}) :=
  (@Entrenchment.entrenchment_headline G I inst inst_1 inst2 pay x h1)
/-- NEGATIVE (hypothesis drop): at quota `3 / 4` and floor
`1 / 3`, the imported no-floor exhibit gives two-holder shares on
the simplex with the small holder below `1 / 8`, so the floor
hypothesis fails, while holder `0` alone is decisive. Hence the
headline conclusion that no complement of a singleton is decisive
fails. The sum, quota-bound and quota-below-one hypotheses hold. -/
theorem share_floor_dropped_NEGATIVE :
    ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
      (¬ ∀ i : Fin 2, (1 : ℝ) / 3 ≤ x i) ∧
      VotingPower.Decisive x (3 / 4) {0} ∧
      ¬ ∀ i : Fin 2,
        ¬ VotingPower.Decisive x (3 / 4) (Finset.univ \ {i}) := by
  obtain ⟨x, hxsimplex, hxdec, hxsmall⟩ :=
    Entrenchment.no_floor_fixed_quota_fails (3 / 4) (by norm_num)
      (by norm_num)
  refine ⟨x, hxsimplex, ?_, hxdec, ?_⟩
  · intro hfloor
    have h1 := hfloor 1
    norm_num at hxsmall
    linarith
  · intro h
    apply h 1
    have hset : (Finset.univ \ {(1 : Fin 2)}) = {0} := by decide
    rwa [hset]

/-- Non-vacuity witness: three equal holders with shares `1 / 3`,
floor `1 / 3`, quota `3 / 4` and the constant constitution path.
`headline` gives absorption, non-paralysis at every date and no
decisive singleton complement. -/
theorem witness_concrete :
    Entrenchment.Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) ∧
      (∀ t : ℕ, Entrenchment.NonParalysing
        ((fun _ : ℕ => AmendmentCycles.cycleShares) t) (3 / 4)) ∧
      ∀ t : ℕ, ∀ i : Fin 3,
        ¬ VotingPower.Decisive
          ((fun _ : ℕ => AmendmentCycles.cycleShares) t) (3 / 4)
          (Finset.univ \ {i}) := by
  have hfloor : ∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i :=
    Entrenchment.entrenchment_witness.1
  have hsum : ∑ i, AmendmentCycles.cycleShares i = 1 :=
    Entrenchment.entrenchment_witness.2.1
  exact headline AmendmentCycles.cyclePay
    (fun _ : ℕ => AmendmentCycles.cycleShares) (fun _ => hsum)
    (1 / 3) (3 / 4) (fun _ => hfloor) (by norm_num) (by norm_num)
    (fun _ : ℕ => AmendmentCycles.cycleA) Set.finite_range_const
    (fun _ => Or.inl rfl)

end InstitutionalCaptureAndEntrenchment

#print axioms InstitutionalCaptureAndEntrenchment.headline
#print axioms InstitutionalCaptureAndEntrenchment.share_floor_dropped_NEGATIVE
#print axioms InstitutionalCaptureAndEntrenchment.witness_concrete
