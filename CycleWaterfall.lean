import CycleIterate
import FundedProtection

/-! Stage 401: one loss waterfall inside the repeated cycle.

At a date, enterprise `j` has realised operating loss `L j`, a reserve (buffer) `B j`
held from formation, gross output per unit `out j` and supply `N j`. Order of loss:

  operating loss → reserve `B j` → mutual protection pool → owners of `j`, pro rata per unit.

The pool is the accepted `FundedProtection.Pool`: target claims are the losses left
after reserves, `max (L j - B j) 0`; pool resources `R` are supplied. Payment is in
full when resources cover all claims, otherwise proportional.

Proved: (i) exact loss accounting: reserve use + pool payment + owner loss = `L j`;
(ii) owners never bear more than the loss left after the reserve, and bear nothing when the
pool covers all claims; (iii) the owners' per-unit net distribution is nonnegative
whenever owner loss is at most gross output, and always when the pool is fully
funded; (iv) with this waterfall at every date, the repeated cycle of stage 400 runs
at every date.

Not proved: how pool contributions are priced or chosen (resources are supplied, as in
`FundedProtection`), moral hazard or verification of reported losses, resolution or
restructuring when owner loss exceeds output (stated as the boundary: then the
hypotheses of the next period fail). -/
noncomputable section
open scoped BigOperators

namespace CycleWaterfall

variable {J : Type*} [Fintype J]

/-- Loss absorbed by the reserve. -/
def reserveUse (L B : J → ℝ) (j : J) : ℝ := min (L j) (B j)

/-- Loss left after the reserve: the pool claim. -/
def excess (L B : J → ℝ) (j : J) : ℝ := max (L j - B j) 0

/-- The protection pool built from the loss left after reserves. -/
def pool (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) : FundedProtection.Pool J :=
  ⟨excess L B, fun _ => le_max_right _ _, R, hR⟩

/-- Loss borne by the owners of `j`. -/
def ownerLoss (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) : ℝ :=
  excess L B j - FundedProtection.payout (pool L B R hR) j

/-- Per-unit net distribution to owners. -/
def net (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) : ℝ :=
  out j - ownerLoss L B R hR j / N j

theorem loss_accounting (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    reserveUse L B j + FundedProtection.payout (pool L B R hR) j + ownerLoss L B R hR j = L j := by
  unfold reserveUse ownerLoss excess
  rcases le_total (L j) (B j) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem ownerLoss_nonneg (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    0 ≤ ownerLoss L B R hR j :=
  sub_nonneg.mpr (FundedProtection.payout_le_claim (pool L B R hR) j)

theorem ownerLoss_le_excess (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (j : J) :
    ownerLoss L B R hR j ≤ excess L B j := by
  unfold ownerLoss
  linarith [FundedProtection.payout_nonneg (pool L B R hR) j]

theorem ownerLoss_zero_of_funded (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hfull : (∑ j, excess L B j) ≤ R) (j : J) : ownerLoss L B R hR j = 0 := by
  unfold ownerLoss FundedProtection.payout
  have : FundedProtection.total (pool L B R hR) ≤ (pool L B R hR).resources := hfull
  rw [ite_eq_left this]
  simp [pool]

/-- Total owner loss equals the pool's unmet claims. -/
theorem owner_loss_eq_unmet (L B : J → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    (∑ j, ownerLoss L B R hR j) = FundedProtection.unmet (pool L B R hR) := by
  unfold ownerLoss FundedProtection.unmet FundedProtection.total
  rw [Finset.sum_sub_distrib]
  rfl

theorem net_nonneg (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R) (hN : ∀ j, 0 < N j)
    (hcover : ∀ j, ownerLoss L B R hR j ≤ N j * out j) (j : J) :
    0 ≤ net L B out N R hR j := by
  unfold net
  rw [sub_nonneg, div_le_iff₀ (hN j)]
  linarith [hcover j]

theorem net_nonneg_of_funded (L B out N : J → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hN : ∀ j, 0 < N j) (hout : ∀ j, 0 ≤ out j)
    (hfull : (∑ j, excess L B j) ≤ R) (j : J) : 0 ≤ net L B out N R hR j :=
  net_nonneg L B out N R hR hN
    (fun k => by rw [ownerLoss_zero_of_funded L B R hR hfull k]; exact mul_nonneg (hN k).le (hout k)) j

/-- The repeated cycle with the full waterfall at every date. -/
theorem waterfall_cycle {H S : Type*} [Fintype H] [Fintype S] [Nonempty H]
    (D : ℕ → H → OwnershipCRRA.Data J S) (N : J → ℝ) (hN : ∀ j, 0 < N j)
    (inc : ℕ → H → ℝ) (hinc : ∀ t i, 0 < inc t i)
    (L B out : ℕ → J → ℝ) (R : ℕ → ℝ) (hR : ∀ t, 0 ≤ R t)
    (hcover : ∀ t j, ownerLoss (L t) (B t) (R t) (hR t) j ≤ N j * out t j)
    (e0 : H → ℝ) (a00 : H → J → ℝ) (h0 : CycleIterate.Admissible N e0 a00) :
    ∃ e : ℕ → H → ℝ, ∃ a0 : ℕ → H → J → ℝ, ∃ q : ℕ → J → ℝ, ∃ c : ℕ → H → ℝ,
      ∃ a : ℕ → H → J → ℝ,
        e 0 = e0 ∧ a0 0 = a00 ∧
        ∀ t, OwnershipPositive.IsEquilibrium (D t) (e t) (a0 t) N (q t) (c t) (a t) ∧
          a0 (t + 1) = a t ∧
          e (t + 1) = CycleIterate.next (inc t)
            (net (L t) (B t) (out t) N (R t) (hR t)) (a t) ∧
          (∀ j, ∑ i, a0 t i j = N j) ∧ (∀ i, 0 < e t i) :=
  CycleIterate.perpetual_cycle D N hN inc (fun t => net (L t) (B t) (out t) N (R t) (hR t))
    hinc (fun t j => net_nonneg (L t) (B t) (out t) N (R t) (hR t) hN (hcover t) j) e0 a00 h0


/-- Non-vacuity witness for `waterfall_cycle`: two households, one
enterprise with supply `2`, unit CRRA data, income `1`, and at every date
loss `3`, reserve `1`, output `2` per unit and pool resources `1`. The
loss left after the reserve is `2`, so owner loss is at most `2 ≤ 2 * 2`
and the coverage hypothesis holds; initial resources and ownership are
`3` and `1` each. The headline is applied. -/
theorem witness_waterfall_cycle :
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
              (net (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ))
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
  exact waterfall_cycle _ (fun _ : Unit => (2 : ℝ)) (fun _ => by norm_num)
    (fun (_ : ℕ) (_ : Fin 2) => (1 : ℝ)) (fun _ _ => by norm_num)
    (fun (_ : ℕ) (_ : Unit) => (3 : ℝ)) (fun (_ : ℕ) (_ : Unit) => (1 : ℝ))
    (fun (_ : ℕ) (_ : Unit) => (2 : ℝ)) (fun _ : ℕ => (1 : ℝ))
    (fun _ => by norm_num)
    (fun _t j => le_trans (ownerLoss_le_excess _ _ _ _ j) (by norm_num [excess]))
    (fun _ : Fin 2 => (3 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by norm_num [Fin.sum_univ_two]⟩

/-- NEGATIVE for `waterfall_cycle`, dropping the named hypothesis
`hcover : ∀ t j, ownerLoss (L t) (B t) (R t) (hR t) j ≤ N j * out t j`.
The same model with loss `100` instead of `3`: the excess over the
reserve is `99`, the pool pays `1`, owner loss is `98 > 2 * 2`, and the
per-unit net distribution is `2 - 98 / 2 = -47`. Date-1 resources then
sum to `2 - 47 * 2 = -92` at any date-0 equilibrium, so no path
satisfies the conclusion, for any data `D`. -/
theorem waterfall_cycle_NEGATIVE :
    ¬ (∀ _t : ℕ, ∀ j : Unit,
      ownerLoss (fun _ : Unit => (100 : ℝ)) (fun _ : Unit => (1 : ℝ)) 1
        (by norm_num) j ≤ (2 : ℝ) * 2) ∧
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
            e (t + 1) = CycleIterate.next (fun _ : Fin 2 => (1 : ℝ))
              (net (fun _ : Unit => (100 : ℝ)) (fun _ : Unit => (1 : ℝ))
                (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (2 : ℝ)) 1
                (by norm_num)) (a t) ∧
            (∀ j : Unit, ∑ i : Fin 2, a0 t i j = 2) ∧ (∀ i : Fin 2, 0 < e t i) := by
  have hnet : net (fun _ : Unit => (100 : ℝ)) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (2 : ℝ)) 1 (by norm_num) () = -47 := by
    norm_num [net, ownerLoss, excess, pool, FundedProtection.payout,
      FundedProtection.total]
  refine ⟨?_, ⟨fun _ => by norm_num, fun _ _ => by norm_num,
    fun _ => by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  · intro hcover
    have h := hcover 0 ()
    norm_num [ownerLoss, excess, pool, FundedProtection.payout,
      FundedProtection.total] at h
  · rintro D ⟨e, a0, q, c, a, -, -, ht⟩
    have hclear : a 0 0 () + a 0 1 () = 2 := by
      have h := (ht 0).1.ownership_clears ()
      simpa [Fin.sum_univ_two] using h
    have he1 : ∀ i : Fin 2, e 1 i = 1 - 47 * a 0 i () := by
      intro i
      have h := congrFun (ht 0).2.2.1 i
      have h2 : e 1 i = 1 + -(a 0 i () * 47) := by
        simpa [CycleIterate.next, hnet] using h
      linarith
    have h0 := (ht 1).2.2.2.2 0
    have h1 := (ht 1).2.2.2.2 1
    rw [he1 0] at h0
    rw [he1 1] at h1
    linarith
end CycleWaterfall

#print axioms CycleWaterfall.loss_accounting
#print axioms CycleWaterfall.ownerLoss_nonneg
#print axioms CycleWaterfall.ownerLoss_le_excess
#print axioms CycleWaterfall.ownerLoss_zero_of_funded
#print axioms CycleWaterfall.owner_loss_eq_unmet
#print axioms CycleWaterfall.net_nonneg
#print axioms CycleWaterfall.net_nonneg_of_funded
#print axioms CycleWaterfall.waterfall_cycle
#print axioms CycleWaterfall.witness_waterfall_cycle
#print axioms CycleWaterfall.waterfall_cycle_NEGATIVE
