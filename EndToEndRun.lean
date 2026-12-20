import EvidenceGate
import UncertainRun

/-! Stage 430: general end-to-end run: uncertainty, governance rule, protection,
evidence gating and audit, for any number of households, enterprises and dates.

Stage 423 checked one fixed three-household trace number by number. Here nothing is fixed:

* finitely many households `H` and enterprises `J` (any sizes, `H` nonempty);
* an outcome path `ω : ℕ → Sh` of shocks (losses, output, income may depend on it);
* a governance rule `P : State → Sh → Inputs` that chooses each date's inputs (reserves, pool,
  distributions) from the current state and the shock;
* evidence `G`: a date executes only when its loss and output figures carry a quorum of
  authorized signatures and settlement evidence (stage 428); otherwise the state is held.

`e2eRun` is this run. Proved, on every path, under every rule and every evidence pattern:

(i) `e2e_interface`: at every certified date, the stage-409 date equilibrium holds, ownership
    is carried forward, and losses are absorbed exactly by reserve, protection pool, owners
    (limited liability) and write-off;
(ii) `e2e_invariants`: at every date, shares sum to 1 and every household's resources are
     positive (no household is driven out by losses);
(iii) `e2e_provenance`: every change of state was certified;
(iv) `e2e_replay`, `e2e_log_prefix`: the record of executed steps is append-only and an
      auditor replaying it from the initial state gets the current state;
(v) `e2e_nonanticipating`: with the same shocks before date `t`, the date-`t` state is the
    same;
(vi) `e2e_eq_gated`: the run is the stage-428 gated run with the inputs the rule chose, so
     the stage-428 truth result (`quorum_truth`) and its limit (`certified_not_true`) apply.

Not proved: that any particular governance rule is good for welfare, the probability law of
shocks, or that the evidence reflects the world beyond the stage-428 honest-quorum condition. -/
noncomputable section
open scoped BigOperators

namespace EndToEndRun
open CanonicalState EvidenceGate

variable {H J S A Sh : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H] {N : J → ℝ}

/-- Closed-loop, evidence-gated run on shock path `ω`. -/
def e2eRun (hN : ∀ j, 0 < N j) (G : Gate A J) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) : ℕ → State H J N
  | 0 => s0
  | t + 1 => by
    classical
    exact if Cert G t then step hN (P (e2eRun hN G P ω s0 t) (ω t)) (e2eRun hN G P ω s0 t)
      else e2eRun hN G P ω s0 t

/-- Inputs the rule chose along the path. -/
def chosenIn (hN : ∀ j, 0 < N j) (G : Gate A J) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) (k : ℕ) : Inputs H J S :=
  P (e2eRun hN G P ω s0 k) (ω k)

/-- (vi) The end-to-end run is the stage-428 gated run with the chosen inputs. -/
theorem e2e_eq_gated (hN : ∀ j, 0 < N j) (G : Gate A J) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) :
    ∀ t, e2eRun hN G P ω s0 t = gatedRun hN G (chosenIn hN G P ω s0) s0 t
  | 0 => rfl
  | t + 1 => by
    have ih := e2e_eq_gated hN G P ω s0 t
    classical
    by_cases hc : Cert G t
    · rw [gated_step hN G _ s0 t hc, ← ih]
      show (if Cert G t then step hN (P (e2eRun hN G P ω s0 t) (ω t)) (e2eRun hN G P ω s0 t)
        else e2eRun hN G P ω s0 t) = _
      simp [hc, chosenIn]
    · have hold : gatedRun hN G (chosenIn hN G P ω s0) s0 (t + 1) =
          gatedRun hN G (chosenIn hN G P ω s0) s0 t := by
        by_contra hne
        exact hc (gated_executed_certified hN G _ s0 t hne)
      rw [hold, ← ih]
      show (if Cert G t then step hN (P (e2eRun hN G P ω s0 t) (ω t)) (e2eRun hN G P ω s0 t)
        else e2eRun hN G P ω s0 t) = _
      simp [hc]

/-- (i) Equilibrium, carry-forward and exact loss accounting at every certified date. -/
theorem e2e_interface (hN : ∀ j, 0 < N j) (G : Gate A J) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) (t : ℕ) (hc : Cert G t) :
    let x := chosenIn hN G P ω s0
    let s := e2eRun hN G P ω s0 t
    OwnershipPositive.IsEquilibrium (x t).data s.resources s.ownership N
        (market hN (x t) s).1 (market hN (x t) s).2.1 (market hN (x t) s).2.2 ∧
      (e2eRun hN G P ω s0 (t + 1)).ownership = (market hN (x t) s).2.2 ∧
      (∀ j, CycleWaterfall.reserveUse (x t).loss s.reserve j
        + FundedProtection.payout (CycleWaterfall.pool (x t).loss s.reserve s.pool s.pool_nonneg) j
        + CycleResolution.limitedLoss (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
        + CycleResolution.writeOff (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
          = (x t).loss j) := by
  intro x s
  have e0 : s = gatedRun hN G x s0 t := e2e_eq_gated hN G P ω s0 t
  have e1 : e2eRun hN G P ω s0 (t + 1) = gatedRun hN G x s0 (t + 1) :=
    e2e_eq_gated hN G P ω s0 (t + 1)
  rw [e1, e0]
  exact gated_interface hN G x s0 t hc

/-- (ii) Shares are a distribution and resources stay positive at every date. -/
theorem e2e_invariants (hN : ∀ j, 0 < N j) (G : Gate A J)
    (P : State H J N → Sh → Inputs H J S) (ω : ℕ → Sh) (s0 : State H J N) (t : ℕ) :
    (∀ j, ∑ i, CycleGovernance.share (N j) (fun i => (e2eRun hN G P ω s0 t).ownership i j) i
      = 1) ∧ (∀ i, 0 < (e2eRun hN G P ω s0 t).resources i) :=
  ⟨fun j => (shares_distribution hN _ j).2, fun i => (e2eRun hN G P ω s0 t).admissible.e_pos i⟩

/-- (iii) Every change of state was certified. -/
theorem e2e_provenance (hN : ∀ j, 0 < N j) (G : Gate A J)
    (P : State H J N → Sh → Inputs H J S) (ω : ℕ → Sh) (s0 : State H J N) (t : ℕ)
    (h : e2eRun hN G P ω s0 (t + 1) ≠ e2eRun hN G P ω s0 t) : Cert G t := by
  rw [e2e_eq_gated, e2e_eq_gated] at h
  exact gated_executed_certified hN G _ s0 t h

/-- (iv) Audit replay of the record reproduces the state. -/
theorem e2e_replay (hN : ∀ j, 0 < N j) (G : Gate A J) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) (t : ℕ) :
    replay hN s0 (log G (chosenIn hN G P ω s0) t) = e2eRun hN G P ω s0 t := by
  rw [replay_log, e2e_eq_gated]

theorem e2e_log_prefix (hN : ∀ j, 0 < N j) (G : Gate A J)
    (P : State H J N → Sh → Inputs H J S) (ω : ℕ → Sh) (s0 : State H J N) (t k : ℕ) :
    log G (chosenIn hN G P ω s0) t <+: log G (chosenIn hN G P ω s0) (t + k) :=
  log_prefix G _ t k

/-- (v) No use of future shocks. -/
theorem e2e_nonanticipating (hN : ∀ j, 0 < N j) (G : Gate A J)
    (P : State H J N → Sh → Inputs H J S) (ω ω' : ℕ → Sh) (s0 : State H J N) :
    ∀ t, (∀ k < t, ω k = ω' k) → e2eRun hN G P ω s0 t = e2eRun hN G P ω' s0 t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := e2e_nonanticipating hN G P ω ω' s0 t fun k hk => h k (Nat.lt_succ_of_lt hk)
    classical
    show (if Cert G t then step hN (P (e2eRun hN G P ω s0 t) (ω t)) (e2eRun hN G P ω s0 t)
        else e2eRun hN G P ω s0 t) =
      (if Cert G t then step hN (P (e2eRun hN G P ω' s0 t) (ω' t)) (e2eRun hN G P ω' s0 t)
        else e2eRun hN G P ω' s0 t)
    rw [ih, h t (Nat.lt_succ_self t)]


/-- Witness (Stage 430): `e2e_invariants` and `e2e_replay` on the shared
model (Stage 427 state and inputs, Stage 428 gate, constant rule and shock
path) at date `3`: shares sum to `1`, resources are positive, and replaying
the record reproduces the date-`3` state. -/
theorem stage430_witness_e2e_invariants_replay :
    let hN : ∀ j : Unit, 0 < (fun _ : Unit => (6 : ℝ)) j :=
      fun _ : Unit => by norm_num
    let P : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ)) → Fin 2 →
        Inputs (Fin 2) Unit Unit :=
      fun (_ : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ))) (_ : Fin 2) =>
        UncertainRun.stage427Inputs
    let ω : ℕ → Fin 2 := fun _ : ℕ => 0
    (∀ j : Unit, ∑ i : Fin 2,
        CycleGovernance.share ((fun _ : Unit => (6 : ℝ)) j)
          (fun i : Fin 2 =>
            (e2eRun hN EvidenceGate.stage428Gate P ω UncertainRun.stage427State 3).ownership
              i j) i = 1) ∧
      (∀ i : Fin 2,
        0 < (e2eRun hN EvidenceGate.stage428Gate P ω UncertainRun.stage427State 3).resources
          i) ∧
      replay hN UncertainRun.stage427State
          (log EvidenceGate.stage428Gate
            (chosenIn hN EvidenceGate.stage428Gate P ω UncertainRun.stage427State) 3) =
        e2eRun hN EvidenceGate.stage428Gate P ω UncertainRun.stage427State 3 := by
  intro hN P ω
  exact ⟨(e2e_invariants hN EvidenceGate.stage428Gate P ω
      UncertainRun.stage427State 3).1,
    (e2e_invariants hN EvidenceGate.stage428Gate P ω
      UncertainRun.stage427State 3).2,
    e2e_replay hN EvidenceGate.stage428Gate P ω UncertainRun.stage427State 3⟩

/-- NEGATIVE (Stage 430): dropping the named hypothesis `hc`
(`Cert G t`) of `e2e_interface` in the same model, with settlement evidence
removed from the shared gate: date `0` is not certified and the run is held
at the initial state instead of taking the market step (whose reserve would
be `3`, not the held reserve `5`). -/
theorem stage430_negative_drop_cert :
    let hN : ∀ j : Unit, 0 < (fun _ : Unit => (6 : ℝ)) j :=
      fun _ : Unit => by norm_num
    let G : Gate (Fin 2) Unit :=
      { EvidenceGate.stage428Gate with settled := fun _ : ℕ => False }
    let P : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ)) → Fin 2 →
        Inputs (Fin 2) Unit Unit :=
      fun (_ : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ))) (_ : Fin 2) =>
        UncertainRun.stage427Inputs
    let ω : ℕ → Fin 2 := fun _ : ℕ => 0
    ¬ Cert G 0 ∧
      e2eRun hN G P ω UncertainRun.stage427State 1 = UncertainRun.stage427State ∧
      e2eRun hN G P ω UncertainRun.stage427State 1 ≠
        step hN (P UncertainRun.stage427State (ω 0)) UncertainRun.stage427State := by
  intro hN G P ω
  have hcert : ¬ Cert G 0 := fun h => h.2.2
  have hheld : e2eRun hN G P ω UncertainRun.stage427State 1 =
      UncertainRun.stage427State := by
    classical
    show (if Cert G 0 then
        step hN (P (e2eRun hN G P ω UncertainRun.stage427State 0) (ω 0))
          (e2eRun hN G P ω UncertainRun.stage427State 0)
      else e2eRun hN G P ω UncertainRun.stage427State 0) =
        UncertainRun.stage427State
    simp [e2eRun, hcert]
  refine ⟨hcert, hheld, ?_⟩
  intro heq
  have hres := congrArg
    (fun s : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ)) => s.reserve ()) heq
  rw [hheld] at hres
  have hstep : (step hN (P UncertainRun.stage427State (ω 0))
      UncertainRun.stage427State).reserve () = 3 := rfl
  rw [hstep] at hres
  norm_num [UncertainRun.stage427State] at hres

end EndToEndRun

#print axioms EndToEndRun.e2e_eq_gated
#print axioms EndToEndRun.e2e_interface
#print axioms EndToEndRun.e2e_invariants
#print axioms EndToEndRun.e2e_provenance
#print axioms EndToEndRun.e2e_replay
#print axioms EndToEndRun.e2e_log_prefix
#print axioms EndToEndRun.e2e_nonanticipating
#print axioms EndToEndRun.stage430_witness_e2e_invariants_replay
#print axioms EndToEndRun.stage430_negative_drop_cert
