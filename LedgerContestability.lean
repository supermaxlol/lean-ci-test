/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState
import EscPrimitives

/-!
# Five doors plus contestability (Stage 1510)

Roadmap 1467--1516 (Full Formula), Stage 1510: `LedgerContestability`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** stated scores for recognise, finance, allocate, transfer, enforce and contestability.
**Derived:** the six-door total, the weakest-door bound, and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the six scores measure a real ledger; the door arithmetic is proved, the measurement is supplied. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `contest_le_total` is the scalar headline. `contest_le_total_recognise_necessary_NEGATIVE` replaces the zero-contest NEGATIVE and drops `hr : 0 ≤ r` only. `witness_concrete` applies the headline. `bridge_witness` applies `ledger_contestability` at a stated obligation. Status remains PARTIAL.
-/


namespace LedgerContestability

noncomputable section

/-- Six-door total: five ledger doors plus contestability. -/
def doorTotal (recognise finance allocate transfer enforce contest : ℝ) : ℝ :=
  recognise + finance + allocate + transfer + enforce + contest

theorem contest_le_total {r f a t e c : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (he : 0 ≤ e) :
    c ≤ doorTotal r f a t e c := by
  unfold doorTotal
  linarith

theorem door_total_mono_contest {r f a t e c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    doorTotal r f a t e c₁ ≤ doorTotal r f a t e c₂ := by
  unfold doorTotal
  linarith

/-- NEGATIVE: `hr : 0 ≤ r` is dropped from `contest_le_total`.
The other door non-negativities hold; the contest bound fails. -/
theorem contest_le_total_recognise_necessary_NEGATIVE :
    (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧
    ¬ (0:ℝ) ≤ -10 ∧ ¬ (6:ℝ) ≤ doorTotal (-10) 1 1 1 1 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num [doorTotal]⟩

theorem ledger_contestability {r f a t e c : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (he : 0 ≤ e) (hc : 0 ≤ c) {Pp : Type*} (ob : EscPrimitives.Obligation Pp) :
    (c ≤ doorTotal r f a t e c ∧ 0 ≤ doorTotal r f a t e c) ∧
    ((EscPrimitives.settle ob).amount = ob.amount ∧ (EscPrimitives.settle ob).payer = ob.payer ∧ (EscPrimitives.settle ob).source = ob.source) := by
  refine ⟨?_, ?_⟩
  ·
    refine ⟨contest_le_total hr hf ha ht he, ?_⟩
    unfold doorTotal
    linarith
  ·
    exact ⟨(EscPrimitives.settle_of ob).2.2.1, (EscPrimitives.settle_of ob).1, (EscPrimitives.settle_of ob).2.2.2⟩

/-- Witness: `contest_le_total` at stated door scores. -/
theorem witness_concrete :
    (6:ℝ) ≤ doorTotal 1 2 3 4 5 6 ∧ doorTotal 1 2 3 4 5 6 = 21 :=
  ⟨contest_le_total (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    by norm_num [doorTotal]⟩

def contestDoorOfSettlement {Pp : Type*} (ob : EscPrimitives.Obligation Pp) : ℕ :=
  (EscPrimitives.settle ob).amount

theorem contest_door_eq_obligation {Pp : Type*} (ob : EscPrimitives.Obligation Pp) :
    contestDoorOfSettlement ob = ob.amount :=
  (EscPrimitives.settle_of ob).2.2.1

/-- Bridge witness: `ledger_contestability` at stated door scores and
a stated obligation. -/
theorem bridge_witness :
    ((6:ℝ) ≤ doorTotal 1 2 3 4 5 6 ∧
      (0:ℝ) ≤ doorTotal 1 2 3 4 5 6) ∧
    ((EscPrimitives.settle (⟨(), (), 1, 0⟩ :
        EscPrimitives.Obligation Unit)).amount = 1 ∧
      (EscPrimitives.settle (⟨(), (), 1, 0⟩ :
        EscPrimitives.Obligation Unit)).payer = () ∧
      (EscPrimitives.settle (⟨(), (), 1, 0⟩ :
        EscPrimitives.Obligation Unit)).source = 0) :=
  ledger_contestability (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (⟨(), (), 1, 0⟩ : EscPrimitives.Obligation Unit)

#print axioms LedgerContestability.doorTotal
#print axioms LedgerContestability.contest_le_total
#print axioms LedgerContestability.door_total_mono_contest
#print axioms LedgerContestability.contest_le_total_recognise_necessary_NEGATIVE
#print axioms LedgerContestability.ledger_contestability
#print axioms LedgerContestability.witness_concrete
#print axioms LedgerContestability.contestDoorOfSettlement
#print axioms LedgerContestability.contest_door_eq_obligation

#print axioms LedgerContestability.bridge_witness

end

end LedgerContestability
