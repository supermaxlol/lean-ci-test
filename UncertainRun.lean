import CanonicalState

/-! Stage 427: uncertain outcomes and state-dependent governance in the canonical run.

Stage 409 runs the canonical state forward under a given sequence of date inputs (`Inputs`:
preferences, income, reported losses, output, next reserves and pool). Here the inputs are
random and may be chosen by a governance rule that reacts to the current state.

(i) Uncertainty. A scenario `X : Ω → ℕ → Inputs` gives the inputs on each outcome path `ω`.
    `every_path`: on EVERY path and at EVERY date, the stage-409 interface holds (date
    equilibrium, ownership and resources carried forward, exact loss accounting, shares sum
    to 1, positive resources). Nothing is assumed about which path occurs.
(ii) `run_congr`, `path_nonanticipating`: the state at date `t` depends only on inputs before
     `t`. Two paths with the same history up to `t` have the same date-`t` state, so the
     model never uses information about future outcomes.
(iii) `expected_accounting`: for any weights `p` on finitely many paths (for example
      probabilities), the expected reserve use + pool payout + owners' loss + write-off
      equals the expected reported loss, enterprise by enterprise.
(iv) Governance feedback. A rule `P : State → shock → Inputs` (for example: next reserve set
     as a function of today's ownership or resources) gives a closed-loop run `closedRun`.
     `closed_eq_run`: it is the stage-409 run with inputs `P (state t) (shock t)`, so
     `closed_interface` carries every invariant over to any state-dependent rule;
     `closed_nonanticipating`: with the same shocks before `t`, the date-`t` state is the
     same.

Not proved: which governance rule is good (welfare), what the shock distribution is, or that
reported inputs are true (they cross the evidence boundary, stage 409 `Inputs`). -/
noncomputable section
open scoped BigOperators

namespace UncertainRun
open CanonicalState CycleIterate CycleWaterfall CycleResolution

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H] {N : J → ℝ}

/-- (ii) The date-`t` state depends only on inputs before `t`. -/
theorem run_congr (hN : ∀ j, 0 < N j) (x x' : ℕ → Inputs H J S) (s0 : State H J N) :
    ∀ t, (∀ k < t, x k = x' k) → run hN x s0 t = run hN x' s0 t
  | 0, _ => rfl
  | t + 1, h => by
    show step hN (x t) (run hN x s0 t) = step hN (x' t) (run hN x' s0 t)
    rw [h t (Nat.lt_succ_self t), run_congr hN x x' s0 t fun k hk => h k (Nat.lt_succ_of_lt hk)]

/-- The run on outcome path `ω`. -/
def pathRun {Ω : Type*} (hN : ∀ j, 0 < N j) (X : Ω → ℕ → Inputs H J S) (s0 : State H J N)
    (ω : Ω) : ℕ → State H J N :=
  run hN (X ω) s0

theorem path_nonanticipating {Ω : Type*} (hN : ∀ j, 0 < N j) (X : Ω → ℕ → Inputs H J S)
    (s0 : State H J N) {ω ω' : Ω} (t : ℕ) (h : ∀ k < t, X ω k = X ω' k) :
    pathRun hN X s0 ω t = pathRun hN X s0 ω' t :=
  run_congr hN _ _ s0 t h

/-- (i) The full interface on every path, at every date. -/
theorem every_path {Ω : Type*} (hN : ∀ j, 0 < N j) (X : Ω → ℕ → Inputs H J S)
    (s0 : State H J N) (ω : Ω) (t : ℕ) :
    let s := pathRun hN X s0 ω t
    OwnershipPositive.IsEquilibrium (X ω t).data s.resources s.ownership N
        (market hN (X ω t) s).1 (market hN (X ω t) s).2.1 (market hN (X ω t) s).2.2 ∧
      (pathRun hN X s0 ω (t + 1)).ownership = (market hN (X ω t) s).2.2 ∧
      (pathRun hN X s0 ω (t + 1)).resources =
        next (X ω t).income (netOf (X ω t) s) (market hN (X ω t) s).2.2 ∧
      (∀ j, reserveUse (X ω t).loss s.reserve j
        + FundedProtection.payout (pool (X ω t).loss s.reserve s.pool s.pool_nonneg) j
        + limitedLoss (X ω t).loss s.reserve (X ω t).output N s.pool s.pool_nonneg j
        + writeOff (X ω t).loss s.reserve (X ω t).output N s.pool s.pool_nonneg j
          = (X ω t).loss j) ∧
      (∀ j, ∑ i, CycleGovernance.share (N j) (fun i => s.ownership i j) i = 1) ∧
      (∀ i, 0 < s.resources i) :=
  run_interface hN (X ω) s0 t

/-- (iii) Expected loss accounting over finitely many paths. -/
theorem expected_accounting {Ω : Type*} [Fintype Ω] (hN : ∀ j, 0 < N j)
    (X : Ω → ℕ → Inputs H J S) (s0 : State H J N) (p : Ω → ℝ) (t : ℕ) (j : J) :
    ∑ ω, p ω * (reserveUse (X ω t).loss (pathRun hN X s0 ω t).reserve j
        + FundedProtection.payout (pool (X ω t).loss (pathRun hN X s0 ω t).reserve
            (pathRun hN X s0 ω t).pool (pathRun hN X s0 ω t).pool_nonneg) j
        + limitedLoss (X ω t).loss (pathRun hN X s0 ω t).reserve (X ω t).output N
            (pathRun hN X s0 ω t).pool (pathRun hN X s0 ω t).pool_nonneg j
        + writeOff (X ω t).loss (pathRun hN X s0 ω t).reserve (X ω t).output N
            (pathRun hN X s0 ω t).pool (pathRun hN X s0 ω t).pool_nonneg j)
      = ∑ ω, p ω * (X ω t).loss j :=
  Finset.sum_congr rfl fun ω _ => by
    rw [step_accounting (X ω t) (pathRun hN X s0 ω t) j]

/-! ### (iv) State-dependent governance rules -/

/-- Closed-loop run: today's inputs are chosen by the rule `P` from today's state and shock. -/
def closedRun {Sh : Type*} (hN : ∀ j, 0 < N j) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) : ℕ → State H J N
  | 0 => s0
  | t + 1 => step hN (P (closedRun hN P ω s0 t) (ω t)) (closedRun hN P ω s0 t)

/-- The inputs the rule actually chose along the closed-loop path. -/
def chosen {Sh : Type*} (hN : ∀ j, 0 < N j) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) (k : ℕ) : Inputs H J S :=
  P (closedRun hN P ω s0 k) (ω k)

theorem closed_eq_run {Sh : Type*} (hN : ∀ j, 0 < N j) (P : State H J N → Sh → Inputs H J S)
    (ω : ℕ → Sh) (s0 : State H J N) :
    ∀ t, closedRun hN P ω s0 t = run hN (chosen hN P ω s0) s0 t
  | 0 => rfl
  | t + 1 => by
    show step hN (P (closedRun hN P ω s0 t) (ω t)) (closedRun hN P ω s0 t) =
      step hN (chosen hN P ω s0 t) (run hN (chosen hN P ω s0) s0 t)
    rw [← closed_eq_run hN P ω s0 t]
    rfl

/-- Every stage-409 invariant holds under any state-dependent governance rule. -/
theorem closed_interface {Sh : Type*} (hN : ∀ j, 0 < N j)
    (P : State H J N → Sh → Inputs H J S) (ω : ℕ → Sh) (s0 : State H J N) (t : ℕ) :
    let x := chosen hN P ω s0
    let s := closedRun hN P ω s0 t
    OwnershipPositive.IsEquilibrium (x t).data s.resources s.ownership N
        (market hN (x t) s).1 (market hN (x t) s).2.1 (market hN (x t) s).2.2 ∧
      (closedRun hN P ω s0 (t + 1)).ownership = (market hN (x t) s).2.2 ∧
      (closedRun hN P ω s0 (t + 1)).resources =
        next (x t).income (netOf (x t) s) (market hN (x t) s).2.2 ∧
      (∀ j, reserveUse (x t).loss s.reserve j
        + FundedProtection.payout (pool (x t).loss s.reserve s.pool s.pool_nonneg) j
        + limitedLoss (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
        + writeOff (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j = (x t).loss j) ∧
      (∀ j, ∑ i, CycleGovernance.share (N j) (fun i => s.ownership i j) i = 1) ∧
      (∀ i, 0 < s.resources i) := by
  intro x s
  have e0 : s = run hN x s0 t := closed_eq_run hN P ω s0 t
  have e1 : closedRun hN P ω s0 (t + 1) = run hN x s0 (t + 1) := closed_eq_run hN P ω s0 (t + 1)
  rw [e1, e0]
  exact run_interface hN x s0 t

theorem closed_nonanticipating {Sh : Type*} (hN : ∀ j, 0 < N j)
    (P : State H J N → Sh → Inputs H J S) (ω ω' : ℕ → Sh) (s0 : State H J N) :
    ∀ t, (∀ k < t, ω k = ω' k) → closedRun hN P ω s0 t = closedRun hN P ω' s0 t
  | 0, _ => rfl
  | t + 1, h => by
    show step hN (P (closedRun hN P ω s0 t) (ω t)) (closedRun hN P ω s0 t) =
      step hN (P (closedRun hN P ω' s0 t) (ω' t)) (closedRun hN P ω' s0 t)
    rw [h t (Nat.lt_succ_self t),
      closed_nonanticipating hN P ω ω' s0 t fun k hk => h k (Nat.lt_succ_of_lt hk)]


/-- Shared concrete model for Stages 427--449: two households, one enterprise
with `6` units, resources `![10, 12]`, holdings `![3, 3]`, reserve `5`,
pool `4`. -/
def stage427Data : OwnershipCRRA.Data Unit Unit where
  delta := (1 : ℝ)
  gamma := (2 : ℝ)
  eta := fun _ : Unit => (1 : ℝ)
  income := fun _ : Unit => (3 : ℝ)
  weight := fun _ : Unit => (1 : ℝ)
  payoff := fun (_ : Unit) (_ : Unit) => (2 : ℝ)
  delta_pos := by norm_num
  gamma_pos := by norm_num
  eta_pos := fun _ : Unit => by norm_num
  income_pos := fun _ : Unit => by norm_num
  weight_pos := fun _ : Unit => by norm_num
  payoff_nonneg := fun (_ : Unit) (_ : Unit) => by norm_num
  payoff_injective := by
    intro a b h
    funext u
    cases u
    have h0 := congrFun h ()
    simp at h0
    linarith

def stage427State : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ)) where
  resources := ![(10 : ℝ), 12]
  ownership := fun (i : Fin 2) (_ : Unit) => ![(3 : ℝ), 3] i
  admissible :=
    ⟨fun i : Fin 2 => by fin_cases i <;> norm_num,
     fun (i : Fin 2) (_ : Unit) => by fin_cases i <;> norm_num,
     fun _ : Unit => by norm_num [Fin.sum_univ_two]⟩
  reserve := fun _ : Unit => (5 : ℝ)
  reserve_nonneg := fun _ : Unit => by norm_num
  pool := (4 : ℝ)
  pool_nonneg := by norm_num

def stage427Inputs : Inputs (Fin 2) Unit Unit where
  data := fun _ : Fin 2 => stage427Data
  income := ![(8 : ℝ), 9]
  income_pos := fun i : Fin 2 => by fin_cases i <;> norm_num
  loss := fun _ : Unit => (8 : ℝ)
  output := fun _ : Unit => (2 : ℝ)
  nextReserve := fun _ : Unit => (3 : ℝ)
  nextReserve_nonneg := fun _ : Unit => by norm_num
  nextPool := (2 : ℝ)
  nextPool_nonneg := by norm_num

/-- Witness (Stage 427): `every_path` on the shared model, on path `1`
(loss `14`, against loss `8` on path `0`) at date `2`: ownership shares
sum to `1` and every household's resources are positive. -/
theorem stage427_witness_every_path :
    let hN : ∀ j : Unit, 0 < (fun _ : Unit => (6 : ℝ)) j :=
      fun _ : Unit => by norm_num
    let X : Fin 2 → ℕ → Inputs (Fin 2) Unit Unit :=
      fun (ω : Fin 2) (_ : ℕ) =>
        { stage427Inputs with loss := fun _ : Unit => ![(8 : ℝ), 14] ω }
    (∀ j : Unit, ∑ i : Fin 2,
        CycleGovernance.share ((fun _ : Unit => (6 : ℝ)) j)
          (fun i : Fin 2 => (pathRun hN X stage427State 1 2).ownership i j) i = 1) ∧
      ∀ i : Fin 2, 0 < (pathRun hN X stage427State 1 2).resources i := by
  intro hN X
  exact ⟨(every_path hN X stage427State 1 2).2.2.2.2.1,
    (every_path hN X stage427State 1 2).2.2.2.2.2⟩

/-- NEGATIVE (Stage 427): dropping the named hypothesis `h`
(paths agree before date `t`) of `path_nonanticipating` in the same model:
paths whose date-`0` next reserves are `5` and `7` have different
date-`1` states, seen in their reserves. -/
theorem stage427_negative_drop_path_agreement :
    let hN : ∀ j : Unit, 0 < (fun _ : Unit => (6 : ℝ)) j :=
      fun _ : Unit => by norm_num
    let X : Fin 2 → ℕ → Inputs (Fin 2) Unit Unit :=
      fun (ω : Fin 2) (_ : ℕ) =>
        { stage427Inputs with
          nextReserve := fun _ : Unit => ![(5 : ℝ), 7] ω,
          nextReserve_nonneg := fun _ : Unit => by fin_cases ω <;> norm_num }
    pathRun hN X stage427State 0 1 ≠ pathRun hN X stage427State 1 1 := by
  intro hN X heq
  have hres := congrArg
    (fun s : State (Fin 2) Unit (fun _ : Unit => (6 : ℝ)) => s.reserve ()) heq
  have e0 : (pathRun hN X stage427State 0 1).reserve () = 5 := by
    simp only [pathRun, CanonicalState.run, CanonicalState.step]
    show (![(5 : ℝ), 7] (0 : Fin 2)) = 5
    norm_num
  have e1 : (pathRun hN X stage427State 1 1).reserve () = 7 := by
    simp only [pathRun, CanonicalState.run, CanonicalState.step]
    show (![(5 : ℝ), 7] (1 : Fin 2)) = 7
    norm_num
  rw [e0, e1] at hres
  norm_num at hres

end UncertainRun

#print axioms UncertainRun.run_congr
#print axioms UncertainRun.path_nonanticipating
#print axioms UncertainRun.every_path
#print axioms UncertainRun.expected_accounting
#print axioms UncertainRun.closed_eq_run
#print axioms UncertainRun.closed_interface
#print axioms UncertainRun.closed_nonanticipating
#print axioms UncertainRun.stage427_witness_every_path
#print axioms UncertainRun.stage427_negative_drop_path_agreement
