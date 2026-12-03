import CycleHandoff

/-! Stage 400 (draft): the ownership cycle repeated for every period.

State at date `t`: household resources `e t` and initial ownership `a0 t` of a fixed
issue family `J` with positive supply. At each date an actual equilibrium of the
accepted nonnegative-initial-ownership market is selected. Equilibrium holdings become
next date's initial ownership. Next date's resources are realised income plus each
unit's net distribution `net t j` = output less the per-unit loss left after reserves.

Proved: if every date has positive income and nonnegative net distribution, an
equilibrium path exists at every date, ownership supply is conserved at every date,
and every household keeps positive resources. Starting from voluntary formation
(Stage 399), the same holds from formation onward.

Not proved: that preferences, income or payoffs evolve endogenously (they are supplied
per date), uniqueness of the selected path, any welfare or distribution property, or
what happens when a net distribution is negative (insolvency; the stage 399 boundary
shows the hypotheses then fail). -/
noncomputable section
open scoped BigOperators

namespace CycleIterate

variable {H J S : Type*} [Fintype H] [Fintype J] [Fintype S]

/-- The hypotheses of the accepted period market. -/
structure Admissible (supply : J → ℝ) (e : H → ℝ) (a0 : H → J → ℝ) : Prop where
  e_pos : ∀ i, 0 < e i
  a0_nonneg : ∀ i j, 0 ≤ a0 i j
  clears : ∀ j, ∑ i, a0 i j = supply j

/-- Next-date resources: income plus net distribution on holdings. -/
def next (inc : H → ℝ) (net : J → ℝ) (a : H → J → ℝ) : H → ℝ :=
  fun i => inc i + ∑ j, a i j * net j

theorem next_admissible {D : H → OwnershipCRRA.Data J S} {supply : J → ℝ}
    {e : H → ℝ} {a0 : H → J → ℝ} {q : J → ℝ} {c : H → ℝ} {a : H → J → ℝ}
    (heq : OwnershipPositive.IsEquilibrium D e a0 supply q c a)
    (inc : H → ℝ) (net : J → ℝ) (hinc : ∀ i, 0 < inc i) (hnet : ∀ j, 0 ≤ net j) :
    Admissible supply (next inc net a) a where
  e_pos i := by
    unfold next
    have : 0 ≤ ∑ j, a i j * net j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (heq.holdings_nonneg i j) (hnet j)
    linarith [hinc i]
  a0_nonneg := heq.holdings_nonneg
  clears := heq.ownership_clears

/-- An admissible date state. -/
def Adm (supply : J → ℝ) : Type _ :=
  {p : (H → ℝ) × (H → J → ℝ) // Admissible supply p.1 p.2}

variable [Nonempty H]

theorem exists_eq (D : H → OwnershipCRRA.Data J S) {supply : J → ℝ}
    (hs : ∀ j, 0 < supply j) (p : Adm (H := H) supply) :
    ∃ x : (J → ℝ) × (H → ℝ) × (H → J → ℝ),
      OwnershipPositive.IsEquilibrium D p.1.1 p.1.2 supply x.1 x.2.1 x.2.2 := by
  obtain ⟨q, c, a, h⟩ := OwnershipLimit.nonnegative_initial_ownership_equilibrium D p.1.1 p.1.2
    supply p.2.e_pos p.2.a0_nonneg hs p.2.clears
  exact ⟨(q, c, a), h⟩

/-- The selected equilibrium at an admissible state. -/
def eqOf (D : H → OwnershipCRRA.Data J S) {supply : J → ℝ}
    (hs : ∀ j, 0 < supply j) (p : Adm (H := H) supply) :
    (J → ℝ) × (H → ℝ) × (H → J → ℝ) :=
  (exists_eq D hs p).choose

theorem eqOf_spec (D : H → OwnershipCRRA.Data J S) {supply : J → ℝ}
    (hs : ∀ j, 0 < supply j) (p : Adm (H := H) supply) :
    OwnershipPositive.IsEquilibrium D p.1.1 p.1.2 supply
      (eqOf D hs p).1 (eqOf D hs p).2.1 (eqOf D hs p).2.2 :=
  (exists_eq D hs p).choose_spec

/-- One date of the cycle. -/
def advance (D : H → OwnershipCRRA.Data J S) {supply : J → ℝ} (hs : ∀ j, 0 < supply j)
    (inc : H → ℝ) (net : J → ℝ) (hinc : ∀ i, 0 < inc i) (hnet : ∀ j, 0 ≤ net j)
    (p : Adm (H := H) supply) : Adm (H := H) supply :=
  ⟨(next inc net (eqOf D hs p).2.2, (eqOf D hs p).2.2),
    next_admissible (eqOf_spec D hs p) inc net hinc hnet⟩

/-- The whole path of states. -/
def path (D : ℕ → H → OwnershipCRRA.Data J S) {supply : J → ℝ} (hs : ∀ j, 0 < supply j)
    (inc : ℕ → H → ℝ) (net : ℕ → J → ℝ)
    (hinc : ∀ t i, 0 < inc t i) (hnet : ∀ t j, 0 ≤ net t j)
    (p0 : Adm (H := H) supply) : ℕ → Adm (H := H) supply
  | 0 => p0
  | t + 1 => advance (D t) hs (inc t) (net t) (hinc t) (hnet t)
      (path D hs inc net hinc hnet p0 t)

/-- The repeated ownership cycle: an equilibrium at every date, holdings carried
forward as next date's ownership, resources updated by income and net distribution,
supply conserved and resources positive at every date. -/
theorem perpetual_cycle (D : ℕ → H → OwnershipCRRA.Data J S) (supply : J → ℝ)
    (hs : ∀ j, 0 < supply j) (inc : ℕ → H → ℝ) (net : ℕ → J → ℝ)
    (hinc : ∀ t i, 0 < inc t i) (hnet : ∀ t j, 0 ≤ net t j)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : Admissible supply e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) supply (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧ e (t + 1) = next (inc t) (net t) (a t) ∧
          (∀ j, ∑ i, a0 t i j = supply j) ∧ (∀ i, 0 < e t i) := by
  let P := path D hs inc net hinc hnet ⟨(e0, a00), h0⟩
  refine ⟨fun t => (P t).1.1, fun t => (P t).1.2, fun t => (eqOf (D t) hs (P t)).1,
    fun t => (eqOf (D t) hs (P t)).2.1, fun t => (eqOf (D t) hs (P t)).2.2,
    rfl, rfl, fun t => ⟨eqOf_spec (D t) hs (P t), rfl, rfl, (P t).2.clears, (P t).2.e_pos⟩⟩

end CycleIterate

namespace CycleIterate
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation CycleHandoff

variable {I S : Type*} [Fintype I] [Fintype S] [Nonempty I]

/-- From voluntary formation onward: formation, then a loss absorbed by the buffer
first, then an equilibrium cycle at every later date. -/
theorem formation_then_perpetual_cycle {S2 : Type*} [Fintype S2]
    (P : Plan) (E : Economy I S) (hc : supply P ≤ aggregate E (floorPrice P))
    (s : S) (L : ℝ) (hL : max (L - P.buffer) 0 ≤ supply P * E.output s)
    (D : ℕ → I → OwnershipCRRA.Data Unit S2) (inc : ℕ → I → ℝ) (net : ℕ → Unit → ℝ)
    (hinc : ∀ t i, 0 < inc t i) (hnet : ∀ t j, 0 ≤ net t j) :
    ∃ q1 a1, Equilibrium P E q1 a1 ∧
      ∃ e : ℕ → I → ℝ, ∃ a0 : ℕ → I → Unit → ℝ, ∃ q : ℕ → Unit → ℝ, ∃ c : ℕ → I → ℝ,
        ∃ a : ℕ → I → Unit → ℝ,
          e 0 = resources P E a1 s L ∧ a0 0 = handoffOwnership a1 ∧
          ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) (fun _ => supply P)
              (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧ e (t + 1) = next (inc t) (net t) (a t) ∧
            (∀ j, ∑ i, a0 t i j = supply P) ∧ (∀ i, 0 < e t i) := by
  obtain ⟨q1, a1, he⟩ := voluntary_formation_exists P E hc
  refine ⟨q1, a1, he, ?_⟩
  exact perpetual_cycle D (fun _ => supply P) (fun _ => CycleHandoff.supply_pos P) inc net hinc hnet
    (resources P E a1 s L) (handoffOwnership a1)
    ⟨fun i => resources_pos P E he s L hL i, fun i _ => (he.feasible i).1,
      fun _ => by simpa [handoffOwnership] using he.clearing⟩

end CycleIterate

#print axioms CycleIterate.next_admissible
#print axioms CycleIterate.perpetual_cycle
#print axioms CycleIterate.formation_then_perpetual_cycle
