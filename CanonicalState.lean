import IntegratedCycle
import CycleGovernance

/-! Stage 409: one canonical economic state with verified interfaces.

`State H J N` is the single date state of the productive-ownership economy:
household resources, ownership, enterprise reserves and the protection pool, with the
admissibility invariant (resources > 0, ownership ≥ 0, ownership clears supply `N`) and
nonnegativity of reserves and pool carried *inside the type*.

`Inputs` is everything the model does not produce: preferences and payoffs, income,
reported losses, output, and next reserves / pool resources. These are the evidence
boundary: the software takes them as data and never proves them true in the world.

`step` is the one transition. Proved interfaces of every step:
* `step_equilibrium`: the date's ownership market is in equilibrium at the state;
* `step_ownership`, `step_resources`: equilibrium holdings become next ownership; next
  resources are income plus the limited-liability net distribution;
* `step_accounting`: reserve + pool + owners + write-off = reported loss, exactly;
* `shares_distribution`: ownership shares are a distribution in every state.
`run` iterates `step`; `run_interface` gives all of these at every date.
`ofFormation` builds the date-0 state from an accepted voluntary formation, so formation,
execution (stage 404) and the cycle share one state type.

Not proved: anything about `Inputs` (they are supplied), uniqueness of the selected
equilibrium, legal or Shariah validity. -/
noncomputable section
open scoped BigOperators

namespace CanonicalState
open CycleIterate CycleWaterfall CycleResolution

/-- The canonical date state. -/
structure State (H J : Type*) [Fintype H] [Fintype J] (N : J → ℝ) where
  resources : H → ℝ
  ownership : H → J → ℝ
  admissible : Admissible N resources ownership
  reserve : J → ℝ
  reserve_nonneg : ∀ j, 0 ≤ reserve j
  pool : ℝ
  pool_nonneg : 0 ≤ pool

/-- Exogenous inputs of one date (the evidence boundary). -/
structure Inputs (H J S : Type*) [Fintype J] where
  data : H → OwnershipCRRA.Data J S
  income : H → ℝ
  income_pos : ∀ i, 0 < income i
  loss : J → ℝ
  output : J → ℝ
  nextReserve : J → ℝ
  nextReserve_nonneg : ∀ j, 0 ≤ nextReserve j
  nextPool : ℝ
  nextPool_nonneg : 0 ≤ nextPool

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H] {N : J → ℝ}

def toAdm (s : State H J N) : Adm (H := H) N := ⟨(s.resources, s.ownership), s.admissible⟩

/-- The selected date equilibrium (prices, consumption, holdings). -/
def market (hN : ∀ j, 0 < N j) (x : Inputs H J S) (s : State H J N) :
    (J → ℝ) × (H → ℝ) × (H → J → ℝ) :=
  eqOf x.data hN (toAdm s)

/-- Per-unit net distribution under the limited-liability waterfall. -/
def netOf (x : Inputs H J S) (s : State H J N) : J → ℝ :=
  netLimited x.loss s.reserve x.output N s.pool s.pool_nonneg

/-- The one transition. -/
def step (hN : ∀ j, 0 < N j) (x : Inputs H J S) (s : State H J N) : State H J N where
  resources := next x.income (netOf x s) (market hN x s).2.2
  ownership := (market hN x s).2.2
  admissible := next_admissible (eqOf_spec x.data hN (toAdm s)) x.income (netOf x s)
    x.income_pos (fun j => netLimited_nonneg x.loss s.reserve x.output N s.pool s.pool_nonneg hN j)
  reserve := x.nextReserve
  reserve_nonneg := x.nextReserve_nonneg
  pool := x.nextPool
  pool_nonneg := x.nextPool_nonneg

theorem step_equilibrium (hN : ∀ j, 0 < N j) (x : Inputs H J S) (s : State H J N) :
    OwnershipPositive.IsEquilibrium x.data s.resources s.ownership N
      (market hN x s).1 (market hN x s).2.1 (market hN x s).2.2 :=
  eqOf_spec x.data hN (toAdm s)

theorem step_ownership (hN : ∀ j, 0 < N j) (x : Inputs H J S) (s : State H J N) :
    (step hN x s).ownership = (market hN x s).2.2 := rfl

theorem step_resources (hN : ∀ j, 0 < N j) (x : Inputs H J S) (s : State H J N) :
    (step hN x s).resources = next x.income (netOf x s) (market hN x s).2.2 := rfl

omit [Fintype S] [Nonempty H] in
theorem step_accounting (x : Inputs H J S) (s : State H J N) (j : J) :
    reserveUse x.loss s.reserve j
      + FundedProtection.payout (pool x.loss s.reserve s.pool s.pool_nonneg) j
      + limitedLoss x.loss s.reserve x.output N s.pool s.pool_nonneg j
      + writeOff x.loss s.reserve x.output N s.pool s.pool_nonneg j = x.loss j :=
  full_accounting x.loss s.reserve x.output N s.pool s.pool_nonneg j

omit [Nonempty H] in
theorem shares_distribution (hN : ∀ j, 0 < N j) (s : State H J N) (j : J) :
    (∀ i, 0 ≤ CycleGovernance.share (N j) (fun i => s.ownership i j) i) ∧
      ∑ i, CycleGovernance.share (N j) (fun i => s.ownership i j) i = 1 :=
  ⟨CycleGovernance.share_nonneg (hN j) (fun i => s.admissible.a0_nonneg i j),
    CycleGovernance.share_sum (hN j) _ (s.admissible.clears j)⟩

/-- The path of canonical states. -/
def run (hN : ∀ j, 0 < N j) (x : ℕ → Inputs H J S) (s0 : State H J N) : ℕ → State H J N
  | 0 => s0
  | t + 1 => step hN (x t) (run hN x s0 t)

theorem run_interface (hN : ∀ j, 0 < N j) (x : ℕ → Inputs H J S) (s0 : State H J N) (t : ℕ) :
    let s := run hN x s0 t
    OwnershipPositive.IsEquilibrium (x t).data s.resources s.ownership N
        (market hN (x t) s).1 (market hN (x t) s).2.1 (market hN (x t) s).2.2 ∧
      (run hN x s0 (t + 1)).ownership = (market hN (x t) s).2.2 ∧
      (run hN x s0 (t + 1)).resources = next (x t).income (netOf (x t) s) (market hN (x t) s).2.2 ∧
      (∀ j, reserveUse (x t).loss s.reserve j
        + FundedProtection.payout (pool (x t).loss s.reserve s.pool s.pool_nonneg) j
        + limitedLoss (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j
        + writeOff (x t).loss s.reserve (x t).output N s.pool s.pool_nonneg j = (x t).loss j) ∧
      (∀ j, ∑ i, CycleGovernance.share (N j) (fun i => s.ownership i j) i = 1) ∧
      (∀ i, 0 < s.resources i) :=
  ⟨step_equilibrium hN (x t) _, rfl, rfl, step_accounting (x t) _,
    fun j => (shares_distribution hN _ j).2, (run hN x s0 t).admissible.e_pos⟩

/-- Date-0 canonical state built from an accepted voluntary formation (one enterprise). -/
def ofFormation {S1 : Type*} [Fintype S1] (P : VoluntaryPrimaryMarket.Plan)
    (E : PrimaryCRRAFormation.Economy H S1) (q : ℝ) (a : H → ℝ)
    (he : PrimaryCRRAFormation.Equilibrium P E q a) (s : S1) (L : ℝ)
    (B0 : Unit → ℝ) (hB0 : ∀ j, 0 ≤ B0 j) (R0 : ℝ) (hR0 : 0 ≤ R0) :
    State H Unit (fun _ => VoluntaryPrimaryMarket.supply P) where
  resources := IntegratedCycle.firstResources P E a s L
  ownership := CycleHandoff.handoffOwnership a
  admissible := ⟨fun i => IntegratedCycle.firstResources_pos P E he s L i,
    fun i _ => (he.feasible i).1,
    fun _ => by simpa [CycleHandoff.handoffOwnership] using he.clearing⟩
  reserve := B0
  reserve_nonneg := hB0
  pool := R0
  pool_nonneg := hR0

/-- From formation to every later date, through one state type. -/
theorem formation_run {S1 : Type*} [Fintype S1] (P : VoluntaryPrimaryMarket.Plan)
    (E : PrimaryCRRAFormation.Economy H S1) (q : ℝ) (a : H → ℝ)
    (he : PrimaryCRRAFormation.Equilibrium P E q a) (s : S1) (L : ℝ)
    (B0 : Unit → ℝ) (hB0 : ∀ j, 0 ≤ B0 j) (R0 : ℝ) (hR0 : 0 ≤ R0)
    (x : ℕ → Inputs H Unit S) :
    let hN : ∀ j : Unit, 0 < (fun _ => VoluntaryPrimaryMarket.supply P) j :=
      fun _ => VoluntaryPrimaryMarket.supply_pos P
    let s0 := ofFormation P E q a he s L B0 hB0 R0 hR0
    min L P.buffer + IntegratedCycle.firstLoss P E s L + IntegratedCycle.firstWriteOff P E s L = L ∧
      (run hN x s0 0).ownership = CycleHandoff.handoffOwnership a ∧
      ∀ t, OwnershipPositive.IsEquilibrium (x t).data (run hN x s0 t).resources
        (run hN x s0 t).ownership (fun _ => VoluntaryPrimaryMarket.supply P) (market hN (x t) (run hN x s0 t)).1
        (market hN (x t) (run hN x s0 t)).2.1 (market hN (x t) (run hN x s0 t)).2.2 :=
  ⟨IntegratedCycle.first_accounting P E s L, rfl,
    fun t => step_equilibrium _ (x t) _⟩


/-- Non-vacuity witness for `run_interface`: two households, one
enterprise of supply `2`; initial state with resources `3` each,
ownership `1` each, reserve `1`, pool `1`; inputs at every date with
unit CRRA data, income `1`, loss `3`, output `2`, next reserve `1`,
next pool `1`. The headline gives, at every date, the market
equilibrium at the run state, the ownership and resource transitions,
exact loss accounting, shares summing to `1`, and positive resources. -/
theorem witness_run_interface :
    ∃ (s0 : State (Fin 2) Unit (fun _ : Unit => (2 : ℝ)))
      (x : ℕ → Inputs (Fin 2) Unit (Fin 2)),
      s0.resources = (fun _ : Fin 2 => (3 : ℝ)) ∧
      s0.ownership = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
      s0.reserve = (fun _ : Unit => (1 : ℝ)) ∧ s0.pool = 1 ∧
      (∀ t : ℕ, ∀ i : Fin 2, (x t).income i = 1 ∧ (x t).loss () = 3 ∧
        (x t).output () = 2) ∧
      ∀ t : ℕ,
        OwnershipPositive.IsEquilibrium (x t).data
            (run (fun _ => by norm_num) x s0 t).resources
            (run (fun _ => by norm_num) x s0 t).ownership
            (fun _ : Unit => (2 : ℝ))
            (market (fun _ => by norm_num) (x t)
              (run (fun _ => by norm_num) x s0 t)).1
            (market (fun _ => by norm_num) (x t)
              (run (fun _ => by norm_num) x s0 t)).2.1
            (market (fun _ => by norm_num) (x t)
              (run (fun _ => by norm_num) x s0 t)).2.2 ∧
          (run (fun _ => by norm_num) x s0 (t + 1)).ownership =
            (market (fun _ => by norm_num) (x t)
              (run (fun _ => by norm_num) x s0 t)).2.2 ∧
          (run (fun _ => by norm_num) x s0 (t + 1)).resources =
            CycleIterate.next (x t).income
              (netOf (x t) (run (fun _ => by norm_num) x s0 t))
              (market (fun _ => by norm_num) (x t)
                (run (fun _ => by norm_num) x s0 t)).2.2 ∧
          (∀ j : Unit, CycleWaterfall.reserveUse (x t).loss
              (run (fun _ => by norm_num) x s0 t).reserve j
            + FundedProtection.payout
              (CycleWaterfall.pool (x t).loss
                (run (fun _ => by norm_num) x s0 t).reserve
                (run (fun _ => by norm_num) x s0 t).pool
                (run (fun _ => by norm_num) x s0 t).pool_nonneg) j
            + CycleResolution.limitedLoss (x t).loss
                (run (fun _ => by norm_num) x s0 t).reserve (x t).output
                (fun _ : Unit => (2 : ℝ))
                (run (fun _ => by norm_num) x s0 t).pool
                (run (fun _ => by norm_num) x s0 t).pool_nonneg j
            + CycleResolution.writeOff (x t).loss
                (run (fun _ => by norm_num) x s0 t).reserve (x t).output
                (fun _ : Unit => (2 : ℝ))
                (run (fun _ => by norm_num) x s0 t).pool
                (run (fun _ => by norm_num) x s0 t).pool_nonneg j
            = (x t).loss j) ∧
          (∀ j : Unit, ∑ i : Fin 2, CycleGovernance.share (2 : ℝ)
            (fun i : Fin 2 =>
              (run (fun _ => by norm_num) x s0 t).ownership i j) i = 1) ∧
          (∀ i : Fin 2, 0 < (run (fun _ => by norm_num) x s0 t).resources i) := by
  refine ⟨⟨fun _ : Fin 2 => (3 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
      ⟨fun _ => by norm_num, fun _ _ => by norm_num,
        fun _ => by norm_num [Fin.sum_univ_two]⟩,
      fun _ : Unit => (1 : ℝ), fun _ => by norm_num, 1, by norm_num⟩,
    fun _ : ℕ => ⟨fun _ : Fin 2 =>
        ⟨1, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
          fun _ : Fin 2 => (1 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
          by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
          fun _ => by norm_num, fun _ _ => by norm_num, by
            intro a b h
            funext j
            cases j
            have h0 := congrFun h 0
            simpa using h0⟩,
      fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num,
      fun _ : Unit => (3 : ℝ), fun _ : Unit => (2 : ℝ),
      fun _ : Unit => (1 : ℝ), fun _ => by norm_num, 1, by norm_num⟩,
    rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun t => ?_⟩
  exact run_interface (H := Fin 2) (J := Unit) (S := Fin 2)
    (N := fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun _ : ℕ => ⟨fun _ : Fin 2 =>
        ⟨1, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
          fun _ : Fin 2 => (1 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
          by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
          fun _ => by norm_num, fun _ _ => by norm_num, by
            intro a b h
            funext j
            cases j
            have h0 := congrFun h 0
            simpa using h0⟩,
      fun _ : Fin 2 => (1 : ℝ), fun _ => by norm_num,
      fun _ : Unit => (3 : ℝ), fun _ : Unit => (2 : ℝ),
      fun _ : Unit => (1 : ℝ), fun _ => by norm_num, 1, by norm_num⟩)
    ⟨fun _ : Fin 2 => (3 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
      ⟨fun _ => by norm_num, fun _ _ => by norm_num,
        fun _ => by norm_num [Fin.sum_univ_two]⟩,
      fun _ : Unit => (1 : ℝ), fun _ => by norm_num, 1, by norm_num⟩ t

/-- NEGATIVE for `shares_distribution`, dropping the named hypothesis
`hN : ∀ j, 0 < N j`. The same resources `3`, reserve `1` and pool `1`
as in the witness, but supply `N = 0` and ownership `0` each (the only
admissible ownership at zero supply): every share is `0 / 0 = 0`, so
shares sum to `0 ≠ 1` and the distribution conclusion fails. Supply
positivity is exactly where the share interface needs it; inside `run`
it enters as a proof argument and cannot be dropped there. -/
theorem shares_distribution_NEGATIVE :
    ∃ s : State (Fin 2) Unit (fun _ : Unit => (0 : ℝ)),
      s.resources = (fun _ : Fin 2 => (3 : ℝ)) ∧
      s.ownership = (fun (_ : Fin 2) (_ : Unit) => (0 : ℝ)) ∧
      s.reserve = (fun _ : Unit => (1 : ℝ)) ∧ s.pool = 1 ∧
      ¬ (∀ _j : Unit, 0 < (0 : ℝ)) ∧
      ¬ ((∀ i : Fin 2, 0 ≤ CycleGovernance.share (0 : ℝ)
            (fun i : Fin 2 => s.ownership i ()) i) ∧
        ∑ i : Fin 2, CycleGovernance.share (0 : ℝ)
          (fun i : Fin 2 => s.ownership i ()) i = 1) := by
  refine ⟨⟨fun _ : Fin 2 => (3 : ℝ), fun (_ : Fin 2) (_ : Unit) => (0 : ℝ),
      ⟨fun _ => by norm_num, fun _ _ => by norm_num,
        fun _ => by norm_num [Fin.sum_univ_two]⟩,
      fun _ : Unit => (1 : ℝ), fun _ => by norm_num, 1, by norm_num⟩,
    rfl, rfl, rfl, rfl, by norm_num, ?_⟩
  rintro ⟨-, hsum⟩
  norm_num [CycleGovernance.share, Fin.sum_univ_two] at hsum
end CanonicalState

#print axioms CanonicalState.step_equilibrium
#print axioms CanonicalState.step_accounting
#print axioms CanonicalState.shares_distribution
#print axioms CanonicalState.run_interface
#print axioms CanonicalState.formation_run
#print axioms CanonicalState.witness_run_interface
#print axioms CanonicalState.shares_distribution_NEGATIVE
