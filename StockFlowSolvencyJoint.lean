/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ESCBookBudgetDynamics
import PathwiseSolvencyAndRiskSharing

/-!
# Stock-flow solvency, joint (Stage 1644)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1644:
`StockFlowSolvencyJoint`. Separate draft; not integrated into the
formal library and not published. Classified BRIDGE by the overlap
audit: the balance-sheet and no-double-counting interface over the
ESC book already exists, and solvency machinery is not rebuilt.
This file defines no stock, budget, reserve, liability or solvency
object. The headline reads the existing objects off at one tuple:
the same initial dated stocks, recognition path and
clearing-quantity path whose derived budget lines and successor
solvency Stage 1252 proves, identified with the cash path of the
Stage 1334 solvency and risk-sharing package. It composes, inside
its proof, `ESCBookBudgetDynamics.budget_lines_derived` and
`ESCBookBudgetDynamics.solvency_preserved` (Stage 1252) and
`PathwiseSolvencyAndRiskSharing.pathwise_solvency_and_risk_sharing`
(Stage 1334), with Stage 1252 `cumulative_solvency` carrying the
dated stocks to every date. Pathwise solvency of the package is
derived from the ESC cash path under the identification, not
supplied as a separate hypothesis.

**No double counting, stated as identities.** Reserve is an
earmarking inside cash (`reserve ≤ cash` at every date and at the
successor), never an addition to it; successor cash is unchanged
when escrow held is set to zero, so escrow outside cash is not
counted as reserve; receipts enter at the recognition haircut
`psi t * (q t).p * (q t).C + (q t).falseSettled`, not at par;
balanced transfers conserve aggregate income exactly; and loss
incidence exhausts the loss exactly, statewise and in expectation
under the package law, so each unit of loss is allocated once.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Initial dated stocks `s0`, recognition path `psi`, clearing-quantity path `q` | Supplied interface, exactly as Stage 1252 takes them; generating `q` from joint clearing is Stages 1643/1646, generating `psi` from gates is Stage 1252 `recognitionFraction` |
| Opening reserve inside cash, opening escrow non-negative | Supplied hypotheses `hres0`, `hresle`, `hesc0` |
| Reserve-first earmarking bound, draw bound, free-cash cap and escrow coverage at every date | Supplied policy hypothesis `hpol`, named exactly as Stage 1252 requires; no distribution or reserve policy is derived here (Stage 1645) |
| Stage 1334 package `pkg`: law, cash state and link, income, balanced transfer, loss, exhausting incidence, canonical interface field | Supplied package data, exactly as Stage 1334 takes them; the canonical field is carried through, not proved |
| Identification `pkg.cashPath h t = (stocksPath s0 psi q t).cash` for every history and date | Supplied hypothesis `hid`; the ESC path is deterministic, so this embeds it history-independently in the package and state-contingent clearing quantities are not claimed |
| Every derived budget line at every date, retained cash and net flow identities | Derived (Stage 1252 `budget_lines_derived`) |
| Reserve inside cash, cash and escrow non-negative at every date; derived budget solvent through every horizon | Derived (Stage 1252 `cumulative_solvency`) |
| Successor reserve inside successor cash, successor cash and escrow non-negative, successor cash independent of escrow held | Derived (Stage 1252 `solvency_preserved` at every date) |
| Pathwise solvency of `pkg.cashPath` | Derived from ESC cash non-negativity under `hid` |
| Law and expected solvency, zero insolvent mass, transfer conservation, incidence exhaustion statewise and in expectation, canonical interface | Derived (Stage 1334 `pathwise_solvency_and_risk_sharing` at the derived pathwise solvency) |
| Generation of `q`, `psi`, the package data or the identification inside the common fixed point; state-contingent ESC book | Not claimed; Stages 1646/1647 and the stochastic leg cited at Stage 1656 |

**NEGATIVE.** `recognition_gap_escrow_not_reserve_NEGATIVE` reuses
Stage 1252 `recognition_gap_unfundable`: at recognition fraction
`1 / 4` with escrow `10` held alongside, closing cash is negative
at every non-negative distribution and unchanged when escrow is
set to zero. A balance sheet that counted escrow as reserve would
report resources the cash stock does not have; joint solvency
cannot be stated that way.

**Non-vacuity.** `witness_concrete` exhibits the headline
hypotheses at stated numbers: cash `3`, reserve `1` inside cash,
escrow `2` outside cash, zero clearing quantities at full
recognition, so cash, reserve and escrow are constant along the
dated stocks and every policy bound holds; and a two-state,
two-household, two-bearer package with law `1 / 2` in each state,
constant cash `3` identified with the ESC cash path, balanced
transfer moving `1` against the state, and loss `2` and `4` split
evenly between the bearers.

**Status: PARTIAL (BRIDGE).** The stock-flow, reserve, escrow,
transfer and incidence accounting is read off jointly at one
identified cash path, as stated. It is not a new solvency theorem
and not the joint fixed point: clearing quantities, recognition,
policy bounds, package data and the cash identification are
supplied, and the deterministic ESC path does not yet carry
state-contingent quantities.
-/

namespace StockFlowSolvencyJoint

/-- **Headline (BRIDGE).** At one identified cash path, every ESC
budget line is its derived clearing bill, reserve stays inside
cash with cash and escrow non-negative at every date and at the
successor, successor cash does not count escrow, the package cash
path is pathwise solvent, and law and expected solvency, zero
insolvent mass, transfer conservation and exact loss-incidence
exhaustion follow at the same package. -/
theorem stock_flow_solvency_joint {J S ι κ : Type*}
    [Fintype S] [Fintype ι] [Fintype κ]
    (s0 : ESCBookBudgetDynamics.DatedStocks J)
    (psi : ℕ → ℝ)
    (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J)
    (pkg : PathwiseSolvencyAndRiskSharing.SolvencyRiskSharingPackage
      S ι κ)
    (hres0 : 0 ≤ s0.reserve) (hresle : s0.reserve ≤ s0.cash)
    (hesc0 : 0 ≤ s0.escrow)
    (hpol : ∀ t, (q t).reserveIn - (q t).reserveDraw
        ≤ ESCBookBudgetDynamics.netOf
            (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)) ∧
      (q t).reserveDraw
        ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve
          + (q t).reserveIn ∧
      -((ESCBookBudgetDynamics.stocksPath s0 psi q t).cash
          - (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve)
        ≤ ESCBookBudgetDynamics.netOf
            (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)) ∧
      (q t).escrowOut
        ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).escrow
          + (q t).escrowIn)
    (hid : ∀ (h : ℕ → S) (t : ℕ), pkg.cashPath h t
      = (ESCBookBudgetDynamics.stocksPath s0 psi q t).cash) :
    (∀ t, (ESCBookBudgetDynamics.budgetOf s0 psi q).receipts t
          = psi t * (q t).p * (q t).C + (q t).falseSettled ∧
        (ESCBookBudgetDynamics.budgetOf s0 psi q).wages t
          = (q t).wage * (q t).labour ∧
        (ESCBookBudgetDynamics.budgetOf s0 psi q).inputCost t
          = (q t).inputBill ∧
        (ESCBookBudgetDynamics.budgetOf s0 psi q).capex t
          = (q t).capex ∧
        (ESCBookBudgetDynamics.budgetOf s0 psi q).financeIn t
          = (q t).financeIn ∧
        (ESCBookBudgetDynamics.budgetOf s0 psi q).distributions t
          = (q t).distributions ∧
        FirmComputeInvestmentFunding.retainedOf
            (ESCBookBudgetDynamics.budgetOf s0 psi q) t
          = ESCBookBudgetDynamics.retainedOfLines
              (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t)) ∧
        ESCBookBudgetDynamics.netOf
            (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t))
          = ESCBookBudgetDynamics.retainedOfLines
              (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t))
            + (q t).financeIn - (q t).capex) ∧
      (∀ t, 0 ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve ∧
        (ESCBookBudgetDynamics.stocksPath s0 psi q t).reserve
          ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).cash ∧
        0 ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).cash ∧
        0 ≤ (ESCBookBudgetDynamics.stocksPath s0 psi q t).escrow) ∧
      (∀ T, (ESCBookBudgetDynamics.budgetOf s0 psi q).Solvent T) ∧
      (∀ t, 0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).reserve ∧
        (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).reserve
          ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
              (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash ∧
        0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash ∧
        0 ≤ (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            (ESCBookBudgetDynamics.stocksPath s0 psi q t)).escrow ∧
        (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
            { ESCBookBudgetDynamics.stocksPath s0 psi q t with
              escrow := 0 }).cash
          = (ESCBookBudgetDynamics.stepStocks (psi t) (q t)
              (ESCBookBudgetDynamics.stocksPath s0 psi q t)).cash) ∧
      StochasticComputeSolvency.PathwiseSolvent pkg.cashPath ∧
      StochasticComputeSolvency.LawSolvent pkg.law pkg.cashState ∧
      StochasticComputeSolvency.ExpectedSolvent
        pkg.law pkg.cashState ∧
      StochasticComputeSolvency.insolventMass
        pkg.law pkg.cashState = 0 ∧
      (∀ s : S, ∑ i, (pkg.income i s + pkg.transfer i s)
        = ∑ i, pkg.income i s) ∧
      (∀ s : S, ∑ k, pkg.incidence k s = pkg.loss s) ∧
      (∑ s, pkg.law s * ∑ k, pkg.incidence k s
        = ∑ s, pkg.law s * pkg.loss s) ∧
      pkg.canonical1317 := by
  have hcum := ESCBookBudgetDynamics.cumulative_solvency
    s0 psi q hres0 hresle hesc0 hpol
  have hpath : StochasticComputeSolvency.PathwiseSolvent
      pkg.cashPath := by
    intro h t
    rw [hid h t]
    exact (hcum.1 t).2.2.1
  have hpack :=
    PathwiseSolvencyAndRiskSharing.pathwise_solvency_and_risk_sharing
      pkg hpath
  refine ⟨fun t => ESCBookBudgetDynamics.budget_lines_derived
      s0 psi q t, hcum.1, hcum.2, fun t => ?_, hpath,
    hpack.1, hpack.2.1, hpack.2.2.1, hpack.2.2.2.1,
    hpack.2.2.2.2.2.1, hpack.2.2.2.2.2.2.1,
    hpack.2.2.2.2.2.2.2.2⟩
  exact ESCBookBudgetDynamics.solvency_preserved
    (psi t) (q t) (ESCBookBudgetDynamics.stocksPath s0 psi q t)
    (hcum.1 t).1 (hcum.1 t).2.1 (hpol t).1 (hpol t).2.1
    (hpol t).2.2.1 (hcum.1 t).2.2.2 (hpol t).2.2.2

/-- **NEGATIVE.** Escrow held alongside is not reserve: at
recognition fraction `1 / 4`, zero opening cash and escrow `10`,
closing cash is negative at every non-negative distribution and
is unchanged when escrow is set to zero, by Stage 1252
`recognition_gap_unfundable`. Counting escrow in cash would
double-count resources outside the cash stock. -/
theorem recognition_gap_escrow_not_reserve_NEGATIVE {J : Type*} :
    ∃ (g : ESCBookBudgetDynamics.GateParams)
      (q : ESCBookBudgetDynamics.ClearingQuantities J)
      (s : ESCBookBudgetDynamics.DatedStocks J),
      ESCBookBudgetDynamics.GateValid g ∧
      ESCBookBudgetDynamics.recognitionFraction g = 1 / 4 ∧
      s.cash = 0 ∧ s.escrow = 10 ∧
      ∀ D : ℝ, 0 ≤ D →
        (ESCBookBudgetDynamics.stepStocks
            (ESCBookBudgetDynamics.recognitionFraction g)
            { q with distributions := D } s).cash < 0 ∧
        ¬ 0 ≤ (ESCBookBudgetDynamics.stepStocks
            (ESCBookBudgetDynamics.recognitionFraction g)
            { q with distributions := D } s).cash ∧
        (ESCBookBudgetDynamics.stepStocks
            (ESCBookBudgetDynamics.recognitionFraction g)
            { q with distributions := D }
            { s with escrow := 0 }).cash
          = (ESCBookBudgetDynamics.stepStocks
              (ESCBookBudgetDynamics.recognitionFraction g)
              { q with distributions := D } s).cash := by
  obtain ⟨g, q, s, hg, hpsi, hcash, hescrow, hgap⟩ :=
    ESCBookBudgetDynamics.recognition_gap_unfundable (J := J)
  refine ⟨g, q, s, hg, hpsi, hcash, hescrow, fun D hD => ?_⟩
  obtain ⟨hneg, hindep⟩ := hgap D hD
  exact ⟨hneg, not_le.mpr hneg, hindep⟩

/-- Concrete clearing quantities for the witness: every bill zero. -/
noncomputable def witnessQuantities :
    ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ => 0, [], DisputeFinality.init⟩

/-- Concrete dated stocks for the witness: cash `3`, reserve `1`
inside cash, escrow `2` outside cash. -/
noncomputable def witnessStocks : ESCBookBudgetDynamics.DatedStocks (Fin 1) :=
  ⟨3, 1, 0, 2, fun _ => 0, [], DisputeFinality.init⟩

/-- Concrete package for the witness: law `1 / 2` in each state,
constant cash `3`, balanced transfer moving `1` against the state,
loss `2` and `4` split evenly between the two bearers. -/
noncomputable def witnessPackageJoint :
    PathwiseSolvencyAndRiskSharing.SolvencyRiskSharingPackage
      (Fin 2) (Fin 2) (Fin 2) where
  law := fun _ : Fin 2 => 1 / 2
  law_is_law := ⟨fun _ : Fin 2 => by norm_num,
    by norm_num [Fin.sum_univ_two]⟩
  cashPath := fun (_ : ℕ → Fin 2) (_ : ℕ) => 3
  cashState := fun _ : Fin 2 => 3
  cash_link := fun _ : Fin 2 => ⟨fun _ : ℕ => 0, 0, rfl⟩
  income := fun (_ : Fin 2) (s : Fin 2) =>
    if s = 0 then 2 else 4
  transfer := fun (i : Fin 2) (s : Fin 2) =>
    if i = s then 1 else -1
  transfer_balanced := fun s : Fin 2 => by
    fin_cases s <;> norm_num [Fin.sum_univ_two]
  loss := fun s : Fin 2 => if s = 0 then 2 else 4
  incidence := fun (_ : Fin 2) (s : Fin 2) =>
    (1 / 2) * (if s = 0 then 2 else 4)
  incidence_exhausts_loss := fun s : Fin 2 => by
    rw [Fin.sum_univ_two]
    dsimp only
    ring
  canonical1317 := ∀ _ : Fin 2, 0 ≤ (3 : ℝ)
  canonical1317_holds := fun _ : Fin 2 => by norm_num

/-- The witness dated stocks are constant at zero quantities and
full recognition: cash `3`, reserve `1`, escrow `2` at every date. -/
theorem witness_stocks_constant (t : ℕ) :
    (ESCBookBudgetDynamics.stocksPath witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities) t).cash = 3 ∧
      (ESCBookBudgetDynamics.stocksPath witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities) t).reserve = 1 ∧
      (ESCBookBudgetDynamics.stocksPath witnessStocks (fun _ => 1)
        (fun _ => witnessQuantities) t).escrow = 2 := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hcash, hreserve, hescrow⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · show (ESCBookBudgetDynamics.stocksPath witnessStocks
            (fun _ => 1) (fun _ => witnessQuantities) n).cash
          + ESCBookBudgetDynamics.netOf
              (ESCBookBudgetDynamics.budgetLinesOf 1
                witnessQuantities) = 3
      rw [hcash]
      norm_num [witnessQuantities, ESCBookBudgetDynamics.netOf,
        ESCBookBudgetDynamics.budgetLinesOf]
    · show (ESCBookBudgetDynamics.stocksPath witnessStocks
            (fun _ => 1) (fun _ => witnessQuantities) n).reserve
          + witnessQuantities.reserveIn
          - witnessQuantities.reserveDraw = 1
      rw [hreserve]
      norm_num [witnessQuantities]
    · show (ESCBookBudgetDynamics.stocksPath witnessStocks
            (fun _ => 1) (fun _ => witnessQuantities) n).escrow
          + witnessQuantities.escrowIn
          - witnessQuantities.escrowOut = 2
      rw [hescrow]
      norm_num [witnessQuantities]

/-- **Non-vacuity witness.** The headline hypotheses hold at the
witness stocks, quantities and package: opening reserve inside
cash, every policy bound at every date, and the package cash path
identified with the ESC cash path. -/
theorem witness_concrete :
    0 ≤ witnessStocks.reserve ∧
      witnessStocks.reserve ≤ witnessStocks.cash ∧
      0 ≤ witnessStocks.escrow ∧
      (∀ t, witnessQuantities.reserveIn
            - witnessQuantities.reserveDraw
          ≤ ESCBookBudgetDynamics.netOf
              (ESCBookBudgetDynamics.budgetLinesOf 1
                witnessQuantities) ∧
        witnessQuantities.reserveDraw
          ≤ (ESCBookBudgetDynamics.stocksPath witnessStocks
              (fun _ => 1) (fun _ => witnessQuantities) t).reserve
            + witnessQuantities.reserveIn ∧
        -((ESCBookBudgetDynamics.stocksPath witnessStocks
              (fun _ => 1) (fun _ => witnessQuantities) t).cash
            - (ESCBookBudgetDynamics.stocksPath witnessStocks
                (fun _ => 1) (fun _ => witnessQuantities) t).reserve)
          ≤ ESCBookBudgetDynamics.netOf
              (ESCBookBudgetDynamics.budgetLinesOf 1
                witnessQuantities) ∧
        witnessQuantities.escrowOut
          ≤ (ESCBookBudgetDynamics.stocksPath witnessStocks
              (fun _ => 1) (fun _ => witnessQuantities) t).escrow
            + witnessQuantities.escrowIn) ∧
      ∀ (h : ℕ → Fin 2) (t : ℕ), witnessPackageJoint.cashPath h t
        = (ESCBookBudgetDynamics.stocksPath witnessStocks
            (fun _ => 1) (fun _ => witnessQuantities) t).cash := by
  refine ⟨by norm_num [witnessStocks], by norm_num [witnessStocks],
    by norm_num [witnessStocks], fun t => ?_, fun _h t => ?_⟩
  · obtain ⟨hcash, hreserve, hescrow⟩ := witness_stocks_constant t
    rw [hcash, hreserve, hescrow]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [witnessQuantities, ESCBookBudgetDynamics.netOf,
        ESCBookBudgetDynamics.budgetLinesOf]
  · show (3 : ℝ) = _
    rw [(witness_stocks_constant t).1]

end StockFlowSolvencyJoint

#print axioms StockFlowSolvencyJoint.stock_flow_solvency_joint
#print axioms StockFlowSolvencyJoint.recognition_gap_escrow_not_reserve_NEGATIVE
#print axioms StockFlowSolvencyJoint.witness_concrete
