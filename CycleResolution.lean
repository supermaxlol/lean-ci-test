import CycleWaterfall

/-! Stage 402 (draft): resolution past the boundary, and two liability rules.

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

end CycleResolution

#print axioms CycleResolution.limited_split
#print axioms CycleResolution.full_accounting
#print axioms CycleResolution.writeOff_nonneg
#print axioms CycleResolution.writeOff_eq_zero_iff
#print axioms CycleResolution.netLimited_nonneg
#print axioms CycleResolution.limited_liability_cycle
#print axioms CycleResolution.unlimited_liability_can_stop
