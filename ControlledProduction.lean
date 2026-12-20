import CycleGovernance
import CycleProduction

/-! Stage 410: control with economic effect -- owners vote on production.

At each date the capacity `k` of each enterprise is chosen by its owners from the finite
menu of stage 407. Household `i` with ownership share `s i` values capacity `k` at
`s i * profit k + b i k`, where `b i k` is a private benefit of control (a perk, a
related-party contract, local employment it cares about; supplied data, possibly zero).
A voting rule gives weights `w`; the chosen capacity maximises the weighted objective
`∑ w i * (s i * profit k + b i k)`. Stage 406's rules (share, capped, equal) are
instances, as is any other function of the ownership shares.

Proved:

(i) a chosen capacity exists for every rule and every benefit profile;
(ii) unanimity: with no private benefits and `∑ w i * s i > 0`, the chosen capacities are
     exactly the profit-maximising ones, so the voting rule does not matter; this holds
     for share voting and for equal voting whenever shares sum to one;
(iii) control matters: an explicit two-owner economy where share voting picks a
     loss-making capacity (because the 90% owner has a private benefit), equal voting
     picks shutdown, and the 10% owner's payoff is strictly lower under share voting;
(iv) the governed cycle: at every date the capacity of every enterprise is the one chosen
     by the rule applied to that date's ownership shares, an ownership-market equilibrium
     exists, holdings carry forward and next resources are income plus the produced
     distribution. Ownership therefore feeds back into production and production into
     the next date's wealth and ownership.

Not proved: which rule is welfare-maximising, strategic voting, coalition formation,
that private benefits are observable, or any welfare comparison across rules beyond the
counterexample. -/
noncomputable section
open scoped BigOperators

namespace ControlledProduction
open CycleProduction CycleGovernance

variable {H : Type*} [Fintype H]

/-- Weighted owner objective for capacity `k`. -/
def objective (M : Menu) (q : ℝ) (w s : H → ℝ) (b : H → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i * (s i * profit M q k + b i k)

/-- A capacity chosen by the vote. -/
def Chosen (M : Menu) (q : ℝ) (w s : H → ℝ) (b : H → ℕ → ℝ) (k : ℕ) : Prop :=
  k ∈ M.caps ∧ ∀ k' ∈ M.caps, objective M q w s b k' ≤ objective M q w s b k

theorem chosen_exists (M : Menu) (q : ℝ) (w s : H → ℝ) (b : H → ℕ → ℝ) :
    ∃ k, Chosen M q w s b k := by
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image M.caps (objective M q w s b) M.nonempty
  exact ⟨k, hk, hmax⟩

/-- A chosen capacity, selected classically. -/
def gchoose (M : Menu) (q : ℝ) (w s : H → ℝ) (b : H → ℕ → ℝ) : ℕ :=
  (chosen_exists M q w s b).choose

theorem gchoose_spec (M : Menu) (q : ℝ) (w s : H → ℝ) (b : H → ℕ → ℝ) :
    Chosen M q w s b (gchoose M q w s b) :=
  (chosen_exists M q w s b).choose_spec

theorem objective_no_benefit (M : Menu) (q : ℝ) (w s : H → ℝ) (k : ℕ) :
    objective M q w s (fun _ _ => 0) k = (∑ i, w i * s i) * profit M q k := by
  unfold objective
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Unanimity: without private benefits every rule with `∑ w i s i > 0` chooses exactly
the profit-maximising capacities. -/
theorem unanimity (M : Menu) (q : ℝ) (w s : H → ℝ) (hpos : 0 < ∑ i, w i * s i) (k : ℕ) :
    Chosen M q w s (fun _ _ => 0) k ↔ Optimal M q k := by
  unfold Chosen Optimal
  simp only [objective_no_benefit]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun k' hk' => le_of_mul_le_mul_left (h k' hk') hpos⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun k' hk' => mul_le_mul_of_nonneg_left (h k' hk') hpos.le⟩

omit [Fintype H] in
theorem exists_pos_of_sum_one {s : H → ℝ} [Fintype H] (hs : ∑ i, s i = 1) :
    ∃ i, s i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  simp [h] at hs

/-- Share voting satisfies the unanimity condition whenever shares sum to one. -/
theorem share_rule_pos {s : H → ℝ} (hs : ∑ i, s i = 1) : 0 < ∑ i, s i * s i := by
  obtain ⟨i, hi⟩ := exists_pos_of_sum_one hs
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (s j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Equal voting satisfies the unanimity condition whenever shares sum to one. -/
theorem equal_rule_pos [Nonempty H] {s : H → ℝ} (hs : ∑ i, s i = 1) :
    0 < ∑ i, equalVote i * s i := by
  unfold equalVote
  rw [← Finset.mul_sum, hs, mul_one]
  have : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  positivity

/-! ### Control matters: an explicit counterexample -/

/-- Menu {0, 1}: capacity 1 costs 2, and at price 1 it loses 1. -/
def menu : Menu where
  caps := {0, 1}
  nonempty := ⟨0, by simp⟩
  cost := fun k => if k = 1 then 2 else 0

/-- Ownership: 90% / 10%. -/
def own (i : Bool) : ℝ := if i then 9 / 10 else 1 / 10

/-- The majority owner has a private benefit 19/20 from capacity 1. -/
def perk (i : Bool) (k : ℕ) : ℝ := if i ∧ k = 1 then 19 / 20 else 0

theorem profit_menu : profit menu 1 0 = 0 ∧ profit menu 1 1 = -1 := by
  constructor <;> norm_num [profit, menu]

theorem objective_share (k : ℕ) :
    objective menu 1 own own perk k
      = own true * (own true * profit menu 1 k + perk true k)
        + own false * (own false * profit menu 1 k + perk false k) := by
  unfold objective
  rw [Fintype.sum_bool]

theorem objective_equal (k : ℕ) :
    objective menu 1 equalVote own perk k
      = 1 / 2 * (own true * profit menu 1 k + perk true k)
        + 1 / 2 * (own false * profit menu 1 k + perk false k) := by
  unfold objective equalVote
  rw [Fintype.sum_bool]
  norm_num

/-- Share voting chooses the loss-making capacity 1, and only it. -/
theorem share_voting_chooses_one :
    Chosen menu 1 own own perk 1 ∧ ¬ Chosen menu 1 own own perk 0 := by
  have h0 : objective menu 1 own own perk 0 = 0 := by
    rw [objective_share]; norm_num [own, perk, profit, menu]
  have h1 : objective menu 1 own own perk 1 = 7 / 200 := by
    rw [objective_share]; norm_num [own, perk, profit, menu]
  refine ⟨⟨by simp [menu], ?_⟩, ?_⟩
  · intro k hk
    simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [h0, h1] <;> norm_num
  · rintro ⟨_, h⟩
    have := h 1 (by simp [menu])
    rw [h0, h1] at this
    norm_num at this

/-- Equal voting chooses shutdown, and only it. -/
theorem equal_voting_chooses_zero :
    Chosen menu 1 equalVote own perk 0 ∧ ¬ Chosen menu 1 equalVote own perk 1 := by
  have h0 : objective menu 1 equalVote own perk 0 = 0 := by
    rw [objective_equal]; norm_num [own, perk, profit, menu]
  have h1 : objective menu 1 equalVote own perk 1 = -1 / 40 := by
    rw [objective_equal]; norm_num [own, perk, profit, menu]
  refine ⟨⟨by simp [menu], ?_⟩, ?_⟩
  · intro k hk
    simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [h0, h1] <;> norm_num
  · rintro ⟨_, h⟩
    have := h 0 (by simp [menu])
    rw [h0, h1] at this
    norm_num at this

/-- The minority owner is strictly worse off under the share-voted capacity than under
the equal-voted (and profit-maximising) one. -/
theorem minority_loses :
    own false * profit menu 1 1 + perk false 1 < own false * profit menu 1 0 + perk false 0 := by
  norm_num [own, perk, profit, menu]

/-! ### The governed cycle -/

section Cycle
variable {J S : Type*} [Fintype J] [Fintype S] [Nonempty H]

/-- Ownership shares of enterprise `j` in a state. -/
def sharesOf (N : J → ℝ) (a0 : H → J → ℝ) (j : J) : H → ℝ := share (N j) (fun i => a0 i j)

/-- Per-unit distribution from the governed capacity, given the state's ownership. -/
def gnet (M : J → Menu) (price yield : J → ℝ) (N : J → ℝ) (W : (H → ℝ) → H → ℝ)
    (b : J → H → ℕ → ℝ) (a0 : H → J → ℝ) (j : J) : ℝ :=
  (gchoose (M j) (price j) (W (sharesOf N a0 j)) (sharesOf N a0 j) (b j) : ℝ)
    * yield j / N j

omit [Fintype J] [Nonempty H] in
theorem gnet_nonneg (M : J → Menu) (price yield : J → ℝ) (hy : ∀ j, 0 ≤ yield j)
    (N : J → ℝ) (hN : ∀ j, 0 < N j) (W : (H → ℝ) → H → ℝ) (b : J → H → ℕ → ℝ)
    (a0 : H → J → ℝ) (j : J) : 0 ≤ gnet M price yield N W b a0 j := by
  unfold gnet
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy j)) (hN j).le

/-- The governed path: each date's capacity is voted on with that date's ownership. -/
def gpath (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i) (M : J → Menu)
    (price yield : ℕ → J → ℝ) (hy : ∀ t j, 0 ≤ yield t j) (W : (H → ℝ) → H → ℝ)
    (b : ℕ → J → H → ℕ → ℝ) (p0 : CycleIterate.Adm (H := H) N) :
    ℕ → CycleIterate.Adm (H := H) N
  | 0 => p0
  | t + 1 =>
      let p := gpath D N hN inc hinc M price yield hy W b p0 t
      CycleIterate.advance (D t) hN (inc t)
        (gnet M (price t) (yield t) N W (b t) p.1.2) (hinc t)
        (gnet_nonneg M (price t) (yield t) (hy t) N hN W (b t) p.1.2) p

/-- The repeated cycle with production voted on by the current owners at every date. -/
theorem governed_cycle (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ)
    (hN : ∀ j, 0 < N j) (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i) (M : J → Menu)
    (price yield : ℕ → J → ℝ) (hy : ∀ t j, 0 ≤ yield t j) (W : (H → ℝ) → H → ℝ)
    (b : ℕ → J → H → ℕ → ℝ)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ, ∃ k : ℕ → J → ℕ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, (∀ j, Chosen (M j) (price t j) (W (sharesOf N (a0 t) j))
                (sharesOf N (a0 t) j) (b t j) (k t j)) ∧
          OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (fun j => (k t j : ℝ) * yield t j / N j) (a t) ∧
          (∀ j, ∑ i, a0 t i j = N j) ∧ (∀ i, 0 < e t i) := by
  let p := gpath D N hN inc hinc M price yield hy W b ⟨(e0, a00), h0⟩
  refine ⟨fun t => (p t).1.1, fun t => (p t).1.2,
    fun t => (CycleIterate.eqOf (D t) hN (p t)).1,
    fun t => (CycleIterate.eqOf (D t) hN (p t)).2.1,
    fun t => (CycleIterate.eqOf (D t) hN (p t)).2.2,
    fun t j => gchoose (M j) (price t j) (W (sharesOf N (p t).1.2 j))
      (sharesOf N (p t).1.2 j) (b t j),
    rfl, rfl, fun t => ⟨fun j => gchoose_spec _ _ _ _ _,
      CycleIterate.eqOf_spec (D t) hN (p t), rfl, rfl, (p t).2.clears, (p t).2.e_pos⟩⟩

/-- Without private benefits, governance by any rule satisfying the unanimity condition
reproduces the profit-maximising cycle of stage 407 at every date. -/
theorem governed_cycle_unanimous (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ)
    (hN : ∀ j, 0 < N j) (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i) (M : J → Menu)
    (price yield : ℕ → J → ℝ) (hy : ∀ t j, 0 ≤ yield t j) (W : (H → ℝ) → H → ℝ)
    (hW : ∀ s : H → ℝ, ∑ i, s i = 1 → 0 < ∑ i, W s i * s i)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ, ∃ k : ℕ → J → ℕ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, (∀ j, Optimal (M j) (price t j) (k t j)) ∧
          OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (fun j => (k t j : ℝ) * yield t j / N j) (a t) := by
  obtain ⟨e, a0, q, c, a, k, he0, ha0, h⟩ :=
    governed_cycle D N hN inc hinc M price yield hy W (fun _ _ _ _ => 0) e0 a00 h0
  refine ⟨e, a0, q, c, a, k, he0, ha0, fun t => ⟨fun j => ?_, (h t).2.1, (h t).2.2.1,
    (h t).2.2.2.1⟩⟩
  have hs : ∑ i, sharesOf N (a0 t) j i = 1 :=
    share_sum (hN j) _ ((h t).2.2.2.2.1 j)
  exact (unanimity _ _ _ _ (hW _ hs) _).1 ((h t).1 j)

end Cycle


/-- Non-vacuity witness for `governed_cycle_unanimous`: two households,
one enterprise of supply `2`, unit CRRA data, income `1`, initial
resources `3` and ownership `1` each, menu `{0, 1}` with capacity `1`
costing `1 / 2`, price `1`, yield `2`, and share voting weights
`W s = s`, which satisfy the unanimity condition since
`∑ i : Fin 2, s i * s i > 0` whenever shares sum to `1`
(`share_rule_pos`). With no private benefits the governed choice is
profit-optimal at every date, inside the cycle. -/
theorem witness_governed_cycle_unanimous :
    ∃ (M : Menu) (D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2)),
      (∀ k : ℕ, M.cost k = if k = 1 then (1 / 2 : ℝ) else 0) ∧
      0 ∈ M.caps ∧ 1 ∈ M.caps ∧
      ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ, ∃ k : ℕ → Unit → ℕ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, (∀ j : Unit, Optimal M 1 (k t j)) ∧
            OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
              (fun j : Unit => (k t j : ℝ) * 2 / 2) (a t) := by
  refine ⟨⟨{0, 1}, ⟨0, by simp⟩, fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩,
    fun (_ : ℕ) (_ : Fin 2) =>
      ⟨1, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
        fun _ : Fin 2 => (1 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
        by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
        fun _ => by norm_num, fun _ _ => by norm_num, by
          intro a b h
          funext j
          cases j
          have h0 := congrFun h 0
          simpa using h0⟩,
    fun _ => rfl, by simp, by simp, ?_⟩
  exact governed_cycle_unanimous _ (fun _ : Unit => (2 : ℝ))
    (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun _ _ => by norm_num)
    (fun _ : Unit => (⟨{0, 1}, ⟨0, by simp⟩,
      fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩ : Menu))
    (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (2 : ℝ))
    (fun _ _ => by norm_num) (fun s : Fin 2 → ℝ => s)
    (fun s hs => share_rule_pos hs)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `governed_cycle_unanimous`, dropping the named
hypothesis `hy : ∀ t j, 0 ≤ yield t j`. The same menu, price, share
voting and model with yield `-100`: capacity `1` is the unique optimum
at price `1`, the per-unit distribution is `-50`, date-1 resources sum
to `-98`, and date-1 consumption cannot clear against them. Control
being unanimous does not repair a negative yield. -/
theorem governed_cycle_unanimous_NEGATIVE :
    ∃ M : Menu,
      (∀ k : ℕ, M.cost k = if k = 1 then (1 / 2 : ℝ) else 0) ∧
      0 ∈ M.caps ∧ 1 ∈ M.caps ∧
      ¬ (∀ _t : ℕ, ∀ _j : Unit, 0 ≤ (-100 : ℝ)) ∧
      ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
        ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
          ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ, ∃ k : ℕ → Unit → ℕ,
            e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
            a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
            ∀ t : ℕ, (∀ j : Unit, Optimal M 1 (k t j)) ∧
              OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
                (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
              a0 (t + 1) = a t ∧
              e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
                (fun j : Unit => (k t j : ℝ) * (-100) / 2) (a t) := by
  refine ⟨⟨{0, 1}, ⟨0, by simp⟩, fun k : ℕ => if k = 1 then (1 / 2 : ℝ) else 0⟩,
    fun _ => rfl, by simp, by simp, by norm_num, ?_⟩
  rintro D ⟨e, a0, q, c, a, k, -, -, ht⟩
  have hk : k 0 () = 1 := by
    have hopt := (ht 0).1 ()
    have hmem : k 0 () = 0 ∨ k 0 () = 1 := by
      have h := hopt.1
      simpa using h
    rcases hmem with h0 | h1
    · have hle := hopt.2 1 (by simp)
      rw [h0] at hle
      norm_num [profit] at hle
    · exact h1
  have hclear : a 0 0 () + a 0 1 () = 2 := by
    have h := (ht 0).2.1.ownership_clears ()
    simpa [Fin.sum_univ_two] using h
  have he1 : ∀ i : Fin 2, e 1 i = 1 - 50 * a 0 i () := by
    intro i
    have h := congrFun (ht 0).2.2.2 i
    have h2 : e 1 i = 1 + a 0 i () * (-100 / 2) := by
      simpa [CycleIterate.next, hk] using h
    linarith
  have hcons : c 1 0 + c 1 1 = e 1 0 + e 1 1 := by
    have h := (ht 1).2.1.consumption_clears
    simpa [Fin.sum_univ_two] using h
  have hp0 := (ht 1).2.1.consumption_positive 0
  have hp1 := (ht 1).2.1.consumption_positive 1
  rw [he1 0, he1 1] at hcons
  linarith
end ControlledProduction

#print axioms ControlledProduction.chosen_exists
#print axioms ControlledProduction.unanimity
#print axioms ControlledProduction.share_rule_pos
#print axioms ControlledProduction.equal_rule_pos
#print axioms ControlledProduction.share_voting_chooses_one
#print axioms ControlledProduction.equal_voting_chooses_zero
#print axioms ControlledProduction.minority_loses
#print axioms ControlledProduction.governed_cycle
#print axioms ControlledProduction.governed_cycle_unanimous
#print axioms ControlledProduction.witness_governed_cycle_unanimous
#print axioms ControlledProduction.governed_cycle_unanimous_NEGATIVE
