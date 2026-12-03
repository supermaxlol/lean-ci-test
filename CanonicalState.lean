import IntegratedCycle
import CycleGovernance

/-! Stage 409 (draft): one canonical economic state with verified interfaces.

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

end CanonicalState

#print axioms CanonicalState.step_equilibrium
#print axioms CanonicalState.step_accounting
#print axioms CanonicalState.shares_distribution
#print axioms CanonicalState.run_interface
#print axioms CanonicalState.formation_run
