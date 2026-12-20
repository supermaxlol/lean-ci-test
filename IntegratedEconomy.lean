import CycleHandoff
import CycleIterate
import CycleWaterfall
import CycleResolution
import CycleReinvest
import IntegratedCycle
import IntegratedExample
import CycleGovernance
import CycleProduction
import JointProduction
import CanonicalState
import ControlledProduction
import ProtectionIncentives
import WriteOffIncidence
import DisputeAudit
import MultiIssueEquilibrium
import SecondaryJoint
import CreditorPriority
import RiskAverseProtection
import ArbiterIncentives
import PriorityWaterfall
import CorrelatedPool
import LogUniqueness
import CycleOwnershipDynamics
import MultiPeriodTrace
import AssetPriceDemand
import BeyondLogUniqueness
import CRRAMultiIssue
import UncertainRun
import EvidenceGate
import CrossPriceUniqueness
import EndToEndRun
import CESExistence
import GovernanceWelfare

/-! Stage 433: the integrated productive-ownership economy in one environment.

This file imports every stage 399–432 together, so all definitions and theorems are checked to
coexist in one Lean environment (no clashes, one shared canonical state from stage 409).

`integrated_economy` chains them from voluntary formation to every later date. Start from an
ACCEPTED voluntary CRRA formation equilibrium (subscription, escrow, release: stages 404, 409
`ofFormation`). Then run the economy under ANY shock path `ω`, ANY state-dependent governance
rule `P` and ANY evidence pattern `G` (stages 427, 428, 430). Proved:

(1) first-date loss accounting of the formation enterprise is exact;
(2) the date-0 ownership of the run is the formation holdings (hand-off, stage 399);
(3) at every certified date: date equilibrium (household optimality, market clearing), ownership
    carried forward, and exact loss absorption reserve → protection pool → owners (limited
    liability) → write-off;
(4) at every date: ownership shares form a distribution and every household's resources are
    positive;
(5) every change of state was certified, and an auditor replaying the append-only record
    from the formation state recomputes the current state;
(6) the date-`t` state uses no shocks after `t`.

What is supplied, not proved: the governance rule, the shock path and the evidence (who is
authorized, signatures, settlement). Truth of certified figures holds only under the stage-428
honest-quorum condition. Mathematical consistency is not legal, Shariah or social legitimacy. -/
noncomputable section
open scoped BigOperators

namespace IntegratedEconomy
open CanonicalState EvidenceGate EndToEndRun

theorem integrated_economy {H S S1 A Sh : Type*} [Fintype H] [Fintype S] [Nonempty H]
    [Fintype S1] (P : VoluntaryPrimaryMarket.Plan) (E : PrimaryCRRAFormation.Economy H S1)
    (q : ℝ) (a : H → ℝ) (he : PrimaryCRRAFormation.Equilibrium P E q a) (s : S1) (L : ℝ)
    (B0 : Unit → ℝ) (hB0 : ∀ j, 0 ≤ B0 j) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (G : Gate A Unit)
    (rule : State H Unit (fun _ => VoluntaryPrimaryMarket.supply P) → Sh → Inputs H Unit S)
    (ω : ℕ → Sh) :
    let hN : ∀ j : Unit, 0 < (fun _ => VoluntaryPrimaryMarket.supply P) j :=
      fun _ => VoluntaryPrimaryMarket.supply_pos P
    let s0 := ofFormation P E q a he s L B0 hB0 R0 hR0
    let run := e2eRun hN G rule ω s0
    let x := chosenIn hN G rule ω s0
    -- (1), (2)
    (min L P.buffer + IntegratedCycle.firstLoss P E s L + IntegratedCycle.firstWriteOff P E s L
        = L) ∧
      (run 0).ownership = CycleHandoff.handoffOwnership a ∧
      -- (3)
      (∀ t, Cert G t →
        OwnershipPositive.IsEquilibrium (x t).data (run t).resources (run t).ownership
            (fun _ => VoluntaryPrimaryMarket.supply P) (market hN (x t) (run t)).1
            (market hN (x t) (run t)).2.1 (market hN (x t) (run t)).2.2 ∧
          (run (t + 1)).ownership = (market hN (x t) (run t)).2.2 ∧
          (∀ j, CycleWaterfall.reserveUse (x t).loss (run t).reserve j
            + FundedProtection.payout
                (CycleWaterfall.pool (x t).loss (run t).reserve (run t).pool (run t).pool_nonneg) j
            + CycleResolution.limitedLoss (x t).loss (run t).reserve (x t).output
                (fun _ => VoluntaryPrimaryMarket.supply P) (run t).pool (run t).pool_nonneg j
            + CycleResolution.writeOff (x t).loss (run t).reserve (x t).output
                (fun _ => VoluntaryPrimaryMarket.supply P) (run t).pool (run t).pool_nonneg j
              = (x t).loss j)) ∧
      -- (4)
      (∀ t, (∀ j, ∑ i, CycleGovernance.share (VoluntaryPrimaryMarket.supply P)
          (fun i => (run t).ownership i j) i = 1) ∧ ∀ i, 0 < (run t).resources i) ∧
      -- (5)
      (∀ t, run (t + 1) ≠ run t → Cert G t) ∧
      (∀ t, replay hN s0 (log G x t) = run t) ∧
      -- (6)
      (∀ ω' : ℕ → Sh, ∀ t, (∀ k < t, ω k = ω' k) → run t = e2eRun hN G rule ω' s0 t) := by
  intro hN s0 run x
  exact ⟨IntegratedCycle.first_accounting P E s L, rfl,
    fun t hc => e2e_interface hN G rule ω s0 t hc,
    fun t => e2e_invariants hN G rule ω s0 t,
    fun t h => e2e_provenance hN G rule ω s0 t h,
    fun t => e2e_replay hN G rule ω s0 t,
    fun ω' t h => e2e_nonanticipating hN G rule ω ω' s0 t h⟩


/-- Witness (Stage 433): `integrated_economy` on the Stage 405 formation
(price `2`, holdings `3` each, loss `8`, reserves and pool `0`) with the
shared Stage 428 gate, constant rule and shock path: first-date loss
accounting is exact and at every date shares sum to `1` with positive
resources. Label remains PARTIAL: formation, rule, shocks and evidence are
supplied. -/
theorem stage433_witness_integrated :
    let run : ℕ → State (Fin 2) Unit
        (fun _ : Unit => VoluntaryPrimaryMarket.supply IntegratedExample.plan) :=
      e2eRun (fun j : Unit => VoluntaryPrimaryMarket.supply_pos IntegratedExample.plan)
        EvidenceGate.stage428Gate
        (fun (_ : State (Fin 2) Unit
            (fun _ : Unit => VoluntaryPrimaryMarket.supply IntegratedExample.plan))
            (_ : Fin 2) => UncertainRun.stage427Inputs)
        (fun _ : ℕ => 0)
        (ofFormation IntegratedExample.plan IntegratedExample.economy (2 : ℝ)
          (fun _ : Fin 2 => (3 : ℝ)) IntegratedExample.formation 0 (8 : ℝ)
          (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => by norm_num) (0 : ℝ)
          (by norm_num))
    (min (8 : ℝ) IntegratedExample.plan.buffer +
        IntegratedCycle.firstLoss IntegratedExample.plan IntegratedExample.economy 0 8 +
        IntegratedCycle.firstWriteOff IntegratedExample.plan IntegratedExample.economy
          0 8 = 8) ∧
      ∀ t : ℕ,
        (∀ j : Unit, ∑ i : Fin 2,
            CycleGovernance.share
              (VoluntaryPrimaryMarket.supply IntegratedExample.plan)
              (fun i : Fin 2 => (run t).ownership i j) i = 1) ∧
          ∀ i : Fin 2, 0 < (run t).resources i := by
  intro run
  have h := integrated_economy IntegratedExample.plan IntegratedExample.economy
    (2 : ℝ) (fun _ : Fin 2 => (3 : ℝ)) IntegratedExample.formation 0 (8 : ℝ)
    (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => by norm_num) (0 : ℝ) (by norm_num)
    EvidenceGate.stage428Gate
    (fun (_ : State (Fin 2) Unit
        (fun _ : Unit => VoluntaryPrimaryMarket.supply IntegratedExample.plan))
        (_ : Fin 2) => UncertainRun.stage427Inputs)
    (fun _ : ℕ => 0)
  exact ⟨h.1, h.2.2.2.1⟩

/-- NEGATIVE (Stage 433): dropping the named hypothesis `he`
(formation equilibrium, in particular clearing) in the same formation
model: holdings `4` each against supply `6` give ownership shares summing
to `4 / 3`, not `1`, so the date-`0` share invariant fails without it. -/
theorem stage433_negative_drop_formation_equilibrium :
    ¬ ∑ i : Fin 2,
      CycleGovernance.share (VoluntaryPrimaryMarket.supply IntegratedExample.plan)
        (fun i : Fin 2 =>
          CycleHandoff.handoffOwnership (fun _ : Fin 2 => (4 : ℝ)) i ()) i = 1 := by
  norm_num [CycleGovernance.share, VoluntaryPrimaryMarket.supply,
    IntegratedExample.plan, CycleHandoff.handoffOwnership, Fin.sum_univ_two]

end IntegratedEconomy

#print axioms IntegratedEconomy.integrated_economy
#print axioms IntegratedEconomy.stage433_witness_integrated
#print axioms IntegratedEconomy.stage433_negative_drop_formation_equilibrium
