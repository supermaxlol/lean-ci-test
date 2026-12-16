/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Entrenchment

/-!
# Contestability in the tuple (Stage 1704)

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

**Headline.** `contestability_in_tuple_PARTIAL` is the Stage 1659 boundary with the floor/quota interval carried in the conclusion so it cannot be dropped when quoted. Floor maintenance by the joint equilibrium is not proved.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Capture without a floor (Stage 1659 NEGATIVE).

**Non-vacuity.** Entrenchment witness at three equal holders (Stage 1659).

**Status: PARTIAL (BRIDGE). Contestability boundary at supplied floor; floor derivation open.**
-/

namespace ContestabilityInTuple

theorem contestability_in_tuple_PARTIAL {G I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
    (pay : G → I → ℝ) (x : ℕ → I → ℝ)
    (hsum : ∀ t : ℕ, ∑ i, x t i = 1)
    (f q : ℝ) (hf : ∀ t : ℕ, ∀ i : I, f ≤ x t i)
    (hqlo : 1 - f ≤ q) (hqhi : q < 1)
    (c : ℕ → G) (hfin : (Set.range c).Finite)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I, VotingPower.Decisive (x t) q S ∧
        ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i) :
    Entrenchment.Absorbing c ∧
      (∀ t : ℕ, Entrenchment.NonParalysing (x t) q) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (x t) q (Finset.univ \ {i})) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (x t) q {i}) ∧
      1 - f ≤ q ∧ q < 1 := by
  obtain ⟨habs, hnonpar, hcompl⟩ :=
    Entrenchment.entrenchment_headline pay x hsum f q hf hqlo hqhi
      c hfin hstep
  have hxnn : ∀ t : ℕ, ∀ i : I, 0 ≤ x t i :=
    fun t i => le_trans (by linarith) (hf t i)
  refine ⟨habs, hnonpar, hcompl, fun t i hdec => ?_, hqlo, hqhi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  exact hcompl t j
    (VotingPower.decisive_mono (hxnn t)
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun hij => hji (Finset.mem_singleton.mp hij).symm⟩))
      hdec)

theorem capture_without_floor_NEGATIVE :
    ∀ q : ℝ, 0 ≤ q → q < 1 →
      ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        VotingPower.Decisive x q {0} ∧
        x 1 < (1 - q) / 2 :=
  Entrenchment.no_floor_fixed_quota_fails

theorem witness_concrete :
    (∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i) ∧
    (∑ i, AmendmentCycles.cycleShares i = 1) ∧
    Entrenchment.NonParalysing AmendmentCycles.cycleShares (3 / 4) ∧
    Entrenchment.Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) := by
  obtain ⟨hfloor, hsum, -, hnonpar, -, habs, -⟩ :=
    Entrenchment.entrenchment_witness
  exact ⟨hfloor, hsum, hnonpar, habs⟩

end ContestabilityInTuple

#print axioms ContestabilityInTuple.contestability_in_tuple_PARTIAL
#print axioms ContestabilityInTuple.capture_without_floor_NEGATIVE
#print axioms ContestabilityInTuple.witness_concrete
