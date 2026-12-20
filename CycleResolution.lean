import CycleWaterfall

/-! Stage 402: resolution past the boundary, and two liability rules.

Stage 401 needs owner loss at most gross output (`ownerLoss ≤ N * out`). Past that point
something must give. Two institutional rules are compared.

* Limited liability: owners of `j` bear at most the date's gross output `N j * out j`;
  the remainder is written off and is borne by the enterprise's unpaid counterparties
  (suppliers, unpaid expenses). It is not converted into a claim on households.
* Unlimited liability: owners bear the whole owner loss (stage 401 as stated).

Proved: (i) full loss accounting under limited liability:
reserve + pool + owners + write-off = `L j`; (ii) the write-off is zero exactly when stage
401's coverage condition holds; (iii) under limited liability the repeated cycle runs at
every date for every loss sequence (only nonnegative output is required);
(iv) under unlimited liability there are admissible data with positive income and
nonnegative holdings whose next-date resources are not positive, so the cycle can stop.

Not proved: any restructuring of the enterprise itself (capacity after loss), the legal
enforceability of the write-off, or that counterparties accept it. Who bears the
write-off is stated, not modelled as an equilibrium. -/
noncomputable section
open scoped BigOperators

namespace CycleResolution
open CycleWaterfall

variable {J : Type*} [Fintype J]

/-- Owner loss under limited liability. -/
def limitedLoss (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) : ℝ :=
  min (ownerLoss L B R hR j) (N j * out j)

/-- Loss written off to the enterprise's unpaid counterparties. -/
def writeOff (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) : ℝ :=
  max (ownerLoss L B R hR j - N j * out j) 0

/-- Per-unit net distribution under limited liability. -/
def netLimited (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) : ℝ :=
  out j - limitedLoss L B out N R hR j / N j

theorem limited_split (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    limitedLoss L B out N R hR j + writeOff L B out N R hR j = ownerLoss L B R hR j := by
  unfold limitedLoss writeOff
  rcases le_total (ownerLoss L B R hR j) (N j * out j) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem full_accounting (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    reserveUse L B j + FundedProtection.payout (pool L B R hR) j
      + limitedLoss L B out N R hR j + writeOff L B out N R hR j = L j := by
  have h1 := loss_accounting L B R hR j
  have h2 := limited_split L B out N R hR j
  linarith

theorem writeOff_nonneg (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    0 ≤ writeOff L B out N R hR j := le_max_right _ _

theorem writeOff_eq_zero_iff (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    writeOff L B out N R hR j = 0 ↔ ownerLoss L B R hR j ≤ N j * out j := by
  unfold writeOff
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have : 0 < ownerLoss L B R hR j - N j * out j := by linarith
    rw [max_eq_left this.le] at h
    linarith
  · intro h
    exact max_eq_right (by linarith)

theorem netLimited_nonneg (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hN : ∀ j, 0 < N j) (j : J) : 0 ≤ netLimited L B out N R hR j := by
  unfold netLimited limitedLoss
  rw [sub_nonneg, div_le_iff₀ (hN j)]
  have := min_le_right (ownerLoss L B R hR j) (N j * out j)
  linarith

/-- Limited liability: the repeated cycle runs for every loss sequence. -/
theorem limited_liability_cycle {H S : Type*} [Fintype H] [Fintype S] [Nonempty H]
    (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i)
    (L B out : ℕ → J → ℝ) (R : ℕ → ℝ) (hR : ∀ t, 0 ≤ R t)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (netLimited (L t) (B t) (out t) N (R t) (hR t)) (a t) ∧
          (∀ j, ∑ i, a0 t i j = N j) ∧ (∀ i, 0 < e t i) :=
  CycleIterate.perpetual_cycle D N hN inc
    (fun t => netLimited (L t) (B t) (out t) N (R t) (hR t)) hinc
    (fun t j => netLimited_nonneg (L t) (B t) (out t) N (R t) (hR t) hN j) e0 a00 h0

/-- Unlimited liability can stop the cycle: positive income and nonnegative holdings,
yet non-positive next-date resources. -/
theorem unlimited_liability_can_stop :
    ∃ (inc : Unit → ℝ) (net : Unit → ℝ) (a : Unit → Unit → ℝ),
      (∀ i, 0 < inc i) ∧ (∀ i j, 0 ≤ a i j) ∧ CycleIterate.next inc net a () ≤ 0 := by
  refine ⟨fun _ => 1, fun _ => -2, fun _ _ => 1, fun _ => one_pos, fun _ _ => zero_le_one, ?_⟩
  simp [CycleIterate.next]


/-- Non-vacuity witness for `limited_liability_cycle`: two households,
one enterprise with supply `2`, unit CRRA data, income `1`, and at every
date loss `100`, reserve `1`, output `2` per unit and pool resources
`1` — a loss far past the stage-401 coverage boundary, which limited
liability absorbs by write-off. Initial resources and ownership are
`3` and `1` each. The headline is applied. -/
theorem witness_limited_liability_cycle :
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
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
              (netLimited (fun _ : Unit => (100 : ℝ)) (fun _ : Unit => (1 : ℝ))
                (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (2 : ℝ)) 1
                (by norm_num)) (a t) ∧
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
  exact limited_liability_cycle _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun _ _ => by norm_num)
    (fun (_ : ℕ) (_ : Unit) => (100 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 : ℝ))
    (fun (_ : ℕ) (_ : Unit) => (2 : ℝ)) (fun _ : ℕ => (1 : ℝ))
    (fun _ => by norm_num)
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `limited_liability_cycle`, dropping the named
hypothesis `hinc : ∀ t i, 0 < inc t i`. The same model with the milder
loss `3` (excess `2`, pool pays `1`, owner loss `1`, limited-liability
net distribution `2 - 1 / 2 = 3 / 2` per unit) but income `-100`:
date-1 resources sum to `-200 + (3 / 2) * 2 = -197` at any date-0
equilibrium, so no path satisfies the conclusion, for any data `D`.
Limited liability caps the loss; it does not replace income. -/
theorem limited_liability_cycle_NEGATIVE :
    ¬ (∀ _t : ℕ, ∀ _i : Fin 2, 0 < (-100 : ℝ)) ∧
    CycleIterate.Admissible (fun _ : Unit => (2 : ℝ)) (fun _ : Fin 2 => (3 : ℝ))
      (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
    ∀ D : ℕ → Fin 2 → OwnershipCRRA.Data Unit (Fin 2),
      ¬ ∃ e : ℕ → Fin 2 → ℝ, ∃ a0 : ℕ → Fin 2 → Unit → ℝ, ∃ q : ℕ → Unit → ℝ,
        ∃ c : ℕ → Fin 2 → ℝ, ∃ a : ℕ → Fin 2 → Unit → ℝ,
          e 0 = (fun _ : Fin 2 => (3 : ℝ)) ∧
          a0 0 = (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ)) ∧
          ∀ t : ℕ, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t)
              (fun _ : Unit => (2 : ℝ)) (q t) (c t) (a t) ∧
            a0 (t + 1) = a t ∧
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (-100 : ℝ))
              (netLimited (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ))
                (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (2 : ℝ)) 1
                (by norm_num)) (a t) ∧
            (∀ j : Unit, ∑ i : Fin 2, a0 t i j = 2) ∧ (∀ i : Fin 2, 0 < e t i) := by
  have hnet : netLimited (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (2 : ℝ)) 1 (by norm_num) () = 3 / 2 := by
    norm_num [netLimited, limitedLoss, CycleWaterfall.ownerLoss,
      CycleWaterfall.excess, CycleWaterfall.pool, FundedProtection.payout,
      FundedProtection.total]
  refine ⟨by norm_num, ⟨fun _ => by norm_num, fun _ _ => by norm_num,
    fun _ => by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  rintro D ⟨e, a0, q, c, a, -, -, ht⟩
  have hclear : a 0 0 () + a 0 1 () = 2 := by
    have h := (ht 0).1.ownership_clears ()
    simpa [Fin.sum_univ_two] using h
  have he1 : ∀ i : Fin 2, e 1 i = -100 + 3 / 2 * a 0 i () := by
    intro i
    have h := congrFun (ht 0).2.2.1 i
    have h2 : e 1 i = -100 + a 0 i () * (3 / 2) := by
      simpa [CycleIterate.next, hnet] using h
    linarith
  have h0 := (ht 1).2.2.2.2 0
  have h1 := (ht 1).2.2.2.2 1
  rw [he1 0] at h0
  rw [he1 1] at h1
  linarith
end CycleResolution

#print axioms CycleResolution.limited_split
#print axioms CycleResolution.full_accounting
#print axioms CycleResolution.writeOff_nonneg
#print axioms CycleResolution.writeOff_eq_zero_iff
#print axioms CycleResolution.netLimited_nonneg
#print axioms CycleResolution.limited_liability_cycle
#print axioms CycleResolution.unlimited_liability_can_stop
#print axioms CycleResolution.witness_limited_liability_cycle
#print axioms CycleResolution.limited_liability_cycle_NEGATIVE
