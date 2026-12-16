/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscReplacementAndDistribution

/-!
# Post-wage distributional viability (Stage 1459) -- bridge/interface

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy), Stage 1459.
Overlap audit classification: DUPLICATE. The duplicate scalar content of
the original draft has been removed; this file is now only a
bridge/interface to the existing result it restated.

**Results.**

* `headline_bridge`: corollary/instantiation of the existing
  `EscReplacementAndDistribution.distributions_only_free`, used as the proof. No parallel scalar
  state, kernel, ESC layer or organ architecture is defined here.
* `floor_paid_maintenance_starved_NEGATIVE (NEGATIVE)`: the same witness book and lines with later
  net flow `[-100]`: the distribution bound hypothesis fails (`40 ≤ 100 - 100` is false) and the
  `CashSafe` conclusion leg fails.
* `headline_bridge_witness`: witness book and lines with distribution `40`, free cash `100`, two
  half shares and empty later flows, satisfying every headline hypothesis and applying
  `headline_bridge`.

**Supplied:** exactly the hypotheses of `EscReplacementAndDistribution.distributions_only_free`
(including any supplied prices, shares, packages or parameters in its
statement). Nothing in this file derives those hypotheses.
**Derived:** the bridge conclusion, the NEGATIVE and the witness.

**Status: PARTIAL.** Complete only as a bridge to the existing theorem
named above. integrated into the formal library in the integrated library, and no joint
equilibrium, empirical or real-economy claim is made beyond that
theorem's own statement.

**Not claimed.** Any result beyond `EscReplacementAndDistribution.distributions_only_free`, any
number about a real economy, or that the supplied hypotheses hold in
any particular application.
-/

namespace PostWageDistributionalViability

/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `EscReplacementAndDistribution.distributions_only_free`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {P : Type*} {b : RecognisedReceipts.DatedBook P}
  {lines : ComputeFirmBudgetPath.Budget} {H : Type*} [Fintype H] (α : H → ℝ),
  (∀ (i : H), 0 ≤ α i) →
    ∑ i, α i = 1 →
      ∀ (t : ℕ) (xs : List ℝ),
        0 ≤ lines.distributions t →
          lines.distributions t ≤
              (EscFinancedProject.escBudget b lines).freeCash t - FormationLedgerCore.bufferNeeded xs →
            lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
              FormationLedgerCore.CashSafe ((EscFinancedProject.escBudget b lines).freeCash t - lines.distributions t)
                  xs ∧
                ∑ i, α i * lines.distributions t = lines.distributions t ∧ ∀ (i : H), 0 ≤ α i * lines.distributions t :=
  @EscReplacementAndDistribution.distributions_only_free
#print axioms PostWageDistributionalViability.headline_bridge

/-- The witness dated book: buyer `0`, operator `1`, price `5`,
penalty `2`, empty history and empty dispute record at every date.
Only the book object is needed; the headline hypotheses below are
about the budget lines, shares and later flows. -/
def headlineWitnessBook : RecognisedReceipts.DatedBook (Fin 2) where
  buyer := 0
  op := 1
  price := 5
  penalty := 2
  hist := fun _t : ℕ => []
  state := fun _t : ℕ => ⟨∅, ∅, ∅, ∅⟩
#print axioms PostWageDistributionalViability.headlineWitnessBook

/-- The witness budget lines: distribution `40` at every date,
opening cash `100`, opening reserve `0`, every other line `0`, so
free cash at date `0` on the ESC budget is `100`. -/
def headlineWitnessLines : ComputeFirmBudgetPath.Budget where
  receipts := fun _t : ℕ => 0
  resaleProceeds := fun _t : ℕ => 0
  financeIn := fun _t : ℕ => 0
  inputCost := fun _t : ℕ => 0
  wages := fun _t : ℕ => 0
  maintenance := fun _t : ℕ => 0
  capex := fun _t : ℕ => 0
  distributions := fun _t : ℕ => 40
  reserveIn := fun _t : ℕ => 0
  reserveDraw := fun _t : ℕ => 0
  cash0 := 100
  reserve0 := 0
#print axioms PostWageDistributionalViability.headlineWitnessLines

/-- Free cash of the witness ESC budget at date `0` is `100`. -/
theorem headlineWitness_freeCash :
    (EscFinancedProject.escBudget headlineWitnessBook
      headlineWitnessLines).freeCash 0 = 100 := by
  simp [headlineWitnessLines, EscFinancedProject.escBudget,
    ComputeFirmBudgetPath.Budget.freeCash,
    ComputeFirmBudgetPath.Budget.cash,
    ComputeFirmBudgetPath.Budget.reserve]
#print axioms PostWageDistributionalViability.headlineWitness_freeCash

/-- NEGATIVE (same model, hypothesis dropped): the witness book and
lines, distribution `40` and free cash `100`, but with a later net
flow of `-100` still to fund. The headline distribution bound fails,
since the buffer needed is `100` and `40 ≤ 100 - 100` is false, and
the `CashSafe` conclusion leg fails with it: paying `40` leaves `60`
against a later bill of `100`. -/
theorem floor_paid_maintenance_starved_NEGATIVE :
    ¬ headlineWitnessLines.distributions 0 ≤
        (EscFinancedProject.escBudget headlineWitnessBook
          headlineWitnessLines).freeCash 0 -
          FormationLedgerCore.bufferNeeded [(-100 : ℝ)] ∧
      ¬ FormationLedgerCore.CashSafe
          ((EscFinancedProject.escBudget headlineWitnessBook
            headlineWitnessLines).freeCash 0 -
            headlineWitnessLines.distributions 0) [(-100 : ℝ)] := by
  rw [headlineWitness_freeCash]
  constructor
  · show ¬ (40 : ℝ) ≤ 100 -
        FormationLedgerCore.bufferNeeded [(-100 : ℝ)]
    norm_num [FormationLedgerCore.bufferNeeded]
  · show ¬ FormationLedgerCore.CashSafe (100 - 40) [(-100 : ℝ)]
    rw [FormationLedgerCore.safe_iff_buffer]
    norm_num [FormationLedgerCore.bufferNeeded]
#print axioms PostWageDistributionalViability.floor_paid_maintenance_starved_NEGATIVE

/-- Non-vacuity witness: two half shares, distribution `40`, free
cash `100` and no later net flows satisfy every headline hypothesis;
`headline_bridge` gives the distribution bound, `CashSafe`, the
share split and non-negative owner payments. -/
theorem headline_bridge_witness :
    (∀ i : Fin 2, 0 ≤ (fun _i : Fin 2 => (1 / 2 : ℝ)) i) ∧
      (∑ i : Fin 2, (fun _i : Fin 2 => (1 / 2 : ℝ)) i) = 1 ∧
      0 ≤ headlineWitnessLines.distributions 0 ∧
      headlineWitnessLines.distributions 0 ≤
          (EscFinancedProject.escBudget headlineWitnessBook
            headlineWitnessLines).freeCash 0 -
            FormationLedgerCore.bufferNeeded [] ∧
        headlineWitnessLines.distributions 0 ≤
            (EscFinancedProject.escBudget headlineWitnessBook
              headlineWitnessLines).freeCash 0 ∧
          FormationLedgerCore.CashSafe
              ((EscFinancedProject.escBudget headlineWitnessBook
                headlineWitnessLines).freeCash 0 -
                headlineWitnessLines.distributions 0) [] ∧
            (∑ i : Fin 2, (fun _i : Fin 2 => (1 / 2 : ℝ)) i *
                headlineWitnessLines.distributions 0) =
              headlineWitnessLines.distributions 0 ∧
              ∀ i : Fin 2, 0 ≤ (fun _i : Fin 2 => (1 / 2 : ℝ)) i *
                headlineWitnessLines.distributions 0 := by
  have hα : ∀ i : Fin 2, 0 ≤ (fun _i : Fin 2 => (1 / 2 : ℝ)) i :=
    fun _i => by norm_num
  have hsum : (∑ i : Fin 2, (fun _i : Fin 2 => (1 / 2 : ℝ)) i) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  have hd0 : 0 ≤ headlineWitnessLines.distributions 0 := by
    show (0 : ℝ) ≤ 40
    norm_num
  have hd : headlineWitnessLines.distributions 0 ≤
      (EscFinancedProject.escBudget headlineWitnessBook
        headlineWitnessLines).freeCash 0 -
        FormationLedgerCore.bufferNeeded [] := by
    rw [headlineWitness_freeCash]
    show (40 : ℝ) ≤ 100 - FormationLedgerCore.bufferNeeded []
    norm_num [FormationLedgerCore.bufferNeeded]
  exact ⟨hα, hsum, hd0, hd,
    headline_bridge (fun _i : Fin 2 => (1 / 2 : ℝ)) hα hsum 0 []
      hd0 hd⟩
#print axioms PostWageDistributionalViability.headline_bridge_witness

end PostWageDistributionalViability
