import CycleHandoff

/-! Stage 400: the ownership cycle repeated for every period.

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


/-- Non-vacuity witness for `perpetual_cycle`: two households, one issue
with supply `2`, unit CRRA data (discount, curvature, income, weight and
payoff all `1` in both states), income `1` and net distribution `1 / 2`
per unit at every date, initial resources `3` each and initial ownership
`1` each. Every hypothesis is checked and the headline is applied. -/
theorem witness_perpetual_cycle :
    ∃ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
      (∀ t : ℕ, ∀ i : Fin 2, (D t i).delta = 1 ∧ (D t i).gamma = 1 ∧
        ∀ s : Fin 2, (D t i).payoff s () = 1) ∧
      ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = next (fun _ : Fin 2 => (1 : ℝ))
              (fun _ : Unit => (1 / 2 : ℝ)) (a t) ∧
            (∀ j : Unit, ∑ i : Fin 2, a0 t i j = 2) ∧ (∀ i : Fin 2, 0 < e t i) := by
  refine ⟨fun (_ : ℕ) (_ : Fin 2) =>
    { delta := 1
      gamma := 1
      eta := fun _ : Fin 2 => (1 : ℝ)
      income := fun _ : Fin 2 => (1 : ℝ)
      weight := fun _ : Fin 2 => (1 : ℝ)
      payoff := fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)
      delta_pos := by norm_num
      gamma_pos := by norm_num
      eta_pos := fun _ => by norm_num
      income_pos := fun _ => by norm_num
      weight_pos := fun _ => by norm_num
      payoff_nonneg := fun _ _ => by norm_num
      payoff_injective := by
        intro a b h
        funext j
        cases j
        have h0 := congrFun h 0
        simpa using h0 }, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  exact perpetual_cycle _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `perpetual_cycle`, dropping the named hypothesis
`hnet : ∀ t j, 0 ≤ net t j`. The same two-household, one-issue model
with income `1`, initial resources `3` and ownership `1` each, but net
distribution `-2` per unit: date-1 resources sum to
`∑ i : Fin 2, (1 - 2 * a 0 i ()) = 2 - 2 * 2 = -2` at any date-0
equilibrium (clearing `∑ i : Fin 2, a 0 i () = 2`), so they cannot both
be positive and no path satisfies the conclusion, for any data `D`. -/
theorem perpetual_cycle_NEGATIVE :
    (∀ _t : ℕ, ∀ _i : Fin 2, 0 < (1 : ℝ)) ∧
    ¬ (∀ _t : ℕ, ∀ _j : Unit, 0 ≤ (-2 : ℝ)) ∧
    Admissible (fun _ : Unit => (2 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
      (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
    ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
      ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = next (fun _ : Fin 2 => (1 : ℝ))
              (fun _ : Unit => (-2 : ℝ)) (a t) ∧
            (∀ j : Unit, ∑ i : Fin 2, a0 t i j = 2) ∧ (∀ i : Fin 2, 0 < e t i) := by
  refine ⟨fun _ _ => by norm_num, by norm_num,
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  rintro D ⟨e, a0, q, c, a, -, -, ht⟩
  have hclear : a 0 0 () + a 0 1 () = 2 := by
    have h := (ht 0).1.ownership_clears ()
    simpa [Fin.sum_univ_two] using h
  have he1 : ∀ i : Fin 2, e 1 i = 1 - 2 * a 0 i () := by
    intro i
    have h := congrFun (ht 0).2.2.1 i
    have h2 : e 1 i = 1 + -(a 0 i () * 2) := by simpa [next] using h
    linarith
  have h0 := (ht 1).2.2.2.2 0
  have h1 := (ht 1).2.2.2.2 1
  rw [he1 0] at h0
  rw [he1 1] at h1
  linarith
end CycleIterate

#print axioms CycleIterate.next_admissible
#print axioms CycleIterate.perpetual_cycle
#print axioms CycleIterate.formation_then_perpetual_cycle
#print axioms CycleIterate.witness_perpetual_cycle
#print axioms CycleIterate.perpetual_cycle_NEGATIVE
