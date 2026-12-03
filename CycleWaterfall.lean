import CycleIterate
import FundedProtection

/-! Stage 401 (draft): one loss waterfall inside the repeated cycle.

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

end CycleWaterfall

#print axioms CycleWaterfall.loss_accounting
#print axioms CycleWaterfall.ownerLoss_nonneg
#print axioms CycleWaterfall.ownerLoss_le_excess
#print axioms CycleWaterfall.ownerLoss_zero_of_funded
#print axioms CycleWaterfall.owner_loss_eq_unmet
#print axioms CycleWaterfall.net_nonneg
#print axioms CycleWaterfall.net_nonneg_of_funded
#print axioms CycleWaterfall.waterfall_cycle
