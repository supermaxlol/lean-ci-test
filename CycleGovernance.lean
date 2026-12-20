import CycleIterate

/-! Stage 406: ownership and governance on the repeated cycle.

On the stage-400 path, ownership of enterprise `j` at date `t` is `a0 t i j` with
`∑ i, a0 t i j = N j`. Three control rules are compared on that ownership state.

* Share voting: weight = ownership share. Proved: shares are nonnegative and sum to 1 at
  every date of the cycle; and (counterexample) one household can hold all control.
* Capped voting: weight = min(share, c). Proved: no household's weight exceeds `c`, and
  total capped weight is at most 1.
* One household, one vote: weight = 1 / |H|, independent of ownership.

Issuance: a new issue of `M` units sold outside the existing owners dilutes every
existing owner's share weakly, and strictly when the owner held a positive amount.

Not proved: which rule is chosen, that any rule is legitimate, how control affects
production or payoffs (control here has no economic effect in the model). -/
noncomputable section
open scoped BigOperators

namespace CycleGovernance

variable {H : Type*} [Fintype H]

/-- Ownership share. -/
def share (N : ℝ) (a : H → ℝ) (i : H) : ℝ := a i / N

omit [Fintype H] in
theorem share_nonneg {N : ℝ} (hN : 0 < N) {a : H → ℝ} (ha : ∀ i, 0 ≤ a i) (i : H) :
    0 ≤ share N a i := div_nonneg (ha i) hN.le

theorem share_sum {N : ℝ} (hN : 0 < N) (a : H → ℝ) (hc : ∑ i, a i = N) :
    ∑ i, share N a i = 1 := by
  unfold share
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hc, mul_inv_cancel₀ hN.ne']

/-- Share voting allows full concentration. -/
theorem share_voting_can_concentrate :
    ∃ a : Bool → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ share 1 a true = 1 := by
  refine ⟨fun i => if i then 1 else 0, fun i => by cases i <;> norm_num, ?_, ?_⟩
  · simp
  · simp [share]

/-- Capped voting weight. -/
def capped (c N : ℝ) (a : H → ℝ) (i : H) : ℝ := min (share N a i) c

omit [Fintype H] in
theorem capped_le_cap (c N : ℝ) (a : H → ℝ) (i : H) : capped c N a i ≤ c :=
  min_le_right _ _

theorem capped_total_le_one {N : ℝ} (hN : 0 < N) (c : ℝ) (a : H → ℝ)
    (hc : ∑ i, a i = N) : ∑ i, capped c N a i ≤ 1 := by
  rw [← share_sum hN a hc]
  exact Finset.sum_le_sum fun i _ => min_le_left _ _

/-- One household, one vote. -/
def equalVote (_i : H) : ℝ := 1 / (Fintype.card H : ℝ)

theorem equalVote_sum [Nonempty H] : ∑ i : H, equalVote i = 1 := by
  unfold equalVote
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  field_simp

omit [Fintype H] in
/-- Issuance of `M` new units to outsiders dilutes existing owners weakly. -/
theorem issuance_dilutes {N M : ℝ} (hN : 0 < N) (hM : 0 ≤ M) {a : H → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : H) : share (N + M) a i ≤ share N a i := by
  unfold share
  exact div_le_div_of_nonneg_left (ha i) hN (by linarith)

omit [Fintype H] in
theorem issuance_dilutes_strict {N M : ℝ} (hN : 0 < N) (hM : 0 < M) {a : H → ℝ}
    (i : H) (hai : 0 < a i) : share (N + M) a i < share N a i := by
  unfold share
  exact div_lt_div_of_pos_left hai hN (by linarith)

/-- On the repeated cycle, ownership shares of every enterprise are a distribution at
every date. -/
theorem cycle_shares {J S : Type*} [Fintype J] [Fintype S] [Nonempty H]
    (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (net : ℕ → J → ℝ)
    (hinc : ∀ t i, 0 < inc t i) (hnet : ∀ t j, 0 ≤ net t j)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          ∀ j, (∀ i, 0 ≤ share (N j) (fun i => a0 t i j) i) ∧
            ∑ i, share (N j) (fun i => a0 t i j) i = 1 := by
  obtain ⟨e, a0, q, c, a, he0, ha0, h⟩ :=
    CycleIterate.perpetual_cycle D N hN inc net hinc hnet e0 a00 h0
  refine ⟨e, a0, q, c, a, he0, ha0, fun t => ⟨(h t).1, (h t).2.1, fun j => ⟨?_, ?_⟩⟩⟩
  · intro i
    have hnn : ∀ i, 0 ≤ a0 t i j := by
      intro i
      cases t with
      | zero => rw [ha0]; exact h0.a0_nonneg i j
      | succ t => rw [(h t).2.1]; exact (h t).1.holdings_nonneg i j
    exact share_nonneg (hN j) hnn i
  · exact share_sum (hN j) _ ((h t).2.2.2.1 j)


/-- Non-vacuity witness for `cycle_shares`: two households, one issue
of supply `2`, unit CRRA data, income `1`, net distribution `1 / 2`,
initial resources `3` and ownership `1` each, so each household starts
with share `1 / 2`. The headline gives the cycle with ownership shares
a distribution at every date. -/
theorem witness_cycle_shares :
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
            ∀ j : Unit, (∀ i : Fin 2,
                0 ≤ share 2 (fun i : Fin 2 => a0 t i j) i) ∧
              ∑ i : Fin 2, share 2 (fun i : Fin 2 => a0 t i j) i = 1 := by
  refine ⟨fun (_ : ℕ) (_ : Fin 2) =>
      ⟨1, 1, fun _ : Fin 2 => (1 : ℝ), fun _ : Fin 2 => (1 : ℝ),
        fun _ : Fin 2 => (1 : ℝ), fun (_ : Fin 2) (_ : Unit) => (1 : ℝ),
        by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
        fun _ => by norm_num, fun _ _ => by norm_num, by
          intro a b h
          funext j
          cases j
          have h0 := congrFun h 0
          simpa using h0⟩, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  exact cycle_shares _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `cycle_shares`, dropping the named hypothesis
`h0 : CycleIterate.Admissible N e0 a00`, specifically its `e_pos`
component. The same model with initial ownership `1` each (nonnegative
and clearing supply `2`, checked below) but initial resources `-3`
each: date-0 consumption is positive and clears against total
resources `-6`, which is impossible, so no path satisfies the
conclusion, for any data `D`. Shares of a negative-resource state are
not a distribution the cycle can start from. -/
theorem cycle_shares_NEGATIVE :
    ¬ CycleIterate.Admissible (fun _ : Unit => (2 : ℝ))
      (fun _ : Fin 2 => (-3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
    (∀ _i : Fin 2, ∀ _j : Unit, 0 ≤ (1 : ℝ)) ∧
    (∀ _j : Unit, ∑ _i : Fin 2, (1 : ℝ) = 2) ∧
    ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
      ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
          e 0 = (fun _ : Fin 2 => (-3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            ∀ j : Unit, (∀ i : Fin 2,
                0 ≤ share 2 (fun i : Fin 2 => a0 t i j) i) ∧
              ∑ i : Fin 2, share 2 (fun i : Fin 2 => a0 t i j) i = 1 := by
  refine ⟨fun h => by
      have hpos := h.e_pos 0
      norm_num at hpos,
    fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two], ?_⟩
  rintro D ⟨e, a0, q, c, a, he0, -, ht⟩
  have hcons : c 0 0 + c 0 1 = -(2 * 3) := by
    have h := (ht 0).1.consumption_clears
    rw [he0] at h
    simpa [Fin.sum_univ_two] using h
  have hp0 := (ht 0).1.consumption_positive 0
  have hp1 := (ht 0).1.consumption_positive 1
  linarith
end CycleGovernance

#print axioms CycleGovernance.share_sum
#print axioms CycleGovernance.share_voting_can_concentrate
#print axioms CycleGovernance.capped_le_cap
#print axioms CycleGovernance.capped_total_le_one
#print axioms CycleGovernance.equalVote_sum
#print axioms CycleGovernance.issuance_dilutes
#print axioms CycleGovernance.issuance_dilutes_strict
#print axioms CycleGovernance.cycle_shares
#print axioms CycleGovernance.witness_cycle_shares
#print axioms CycleGovernance.cycle_shares_NEGATIVE
