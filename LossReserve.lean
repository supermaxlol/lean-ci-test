import ConstitutionEquilibrium

/-! Stage 818 : the reserve target `T` and the claims level come from the loss law.

806 takes the expected honest claims `E` and the reserve target `T` as primitives. Here a date's honest claims are a
random variable `L ω ≥ 0` on finitely many states with weights `π ω ≥ 0`. The 806 constitution is run with a regular
claims capacity `C` (in 806's notation, `C` replaces `E`), and claims above `C` are paid from what the fund retains.

(i)   `retained`: at the steady fund `I + T`, one date's payout plus capped claims is exactly `I`, so exactly `T` is
      retained. `T` is the buffer left after the regular outflow.
(ii)  `full_iff`, `tstar_nonneg`, `short_iff`: every state's claims are paid in full (excess `max (L ω − C) 0` paid from
      the retained `T`) exactly when `T ≥ T* = max_ω max (L ω − C) 0`. If `T < T*`, some state is underpaid. So `T*` is
      the least reserve target, derived from the loss law.
(iii) `paid_mean`: when every state is paid in full, the expected amount paid to claimants is the mean loss
      `∑ π L`. This is the `E` of 806, derived.
(iv)  `chebyshev`, `cover_eps`: the probability that claims exceed the regular capacity is at most
      `var / (C − mean)²`. With `C = mean + √(var / ε)` it is at most `ε`.
(v)   `loss_constitution`: the 806 constitution with capacity `C > mean` and target `T ≥ T*` has steady fund `I + T`,
      capacity `C`, payout `I − C`, retains `T`, pays every state in full, and has tail probability at most
      `var / (C − mean)²`. The payout is below `I − mean` by exactly `C − mean`, the cost of the safety margin.

Not claimed: one date's shock to a steady fund; after an excess payment the fund returns to `I + T` by 801 (ii), and
repeated large excesses before it returns are not covered. Claims are honest (805 handles false claims). -/
noncomputable section

namespace LossReserve
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

variable {Ω : Type*} [Fintype Ω]

/-- Mean loss. -/
def mean (π L : Ω → ℝ) : ℝ := ∑ ω, π ω * L ω

/-- Variance of the loss. -/
def var (π L : Ω → ℝ) : ℝ := ∑ ω, π ω * (L ω - mean π L) ^ 2

/-- Claims above the regular capacity in state `ω`. -/
def excess (L : Ω → ℝ) (C : ℝ) (ω : Ω) : ℝ := max (L ω - C) 0

/-- The least reserve target: the largest excess. -/
def tstar [Nonempty Ω] (L : Ω → ℝ) (C : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (excess L C)

/-- Probability that claims exceed the regular capacity. -/
def tailp (π L : Ω → ℝ) (C : ℝ) : ℝ := ∑ ω ∈ Finset.univ.filter (fun ω => C < L ω), π ω

/-- (i) After one date's payout and capped claims, the steady fund retains exactly `T`. -/
theorem retained {I C T : ℝ} (hT : 0 < T) (hCI : C < I) (hC : 0 < C) :
    fund (kh C T) I (rh I C T) - pay (kh C T) I (rh I C T) - capc I (rh I C T) (kh C T) = T := by
  have hk := kh_mem hT hC
  have hr := rh_mem (I := I) hT hCI hC
  have h := pay_add_cap (I := I) hk.1 hk.2 hr.1.le
  rw [fund_hat hT hCI hC]
  linarith

theorem tstar_nonneg [Nonempty Ω] (L : Ω → ℝ) (C : ℝ) : 0 ≤ tstar L C := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact (le_max_right _ _).trans (Finset.le_sup' (excess L C) (Finset.mem_univ ω))

/-- (ii) Every state is paid in full exactly when `T ≥ T*`. -/
theorem full_iff [Nonempty Ω] {L : Ω → ℝ} {C T : ℝ} : (∀ ω, excess L C ω ≤ T) ↔ tstar L C ≤ T := by
  unfold tstar
  rw [Finset.sup'_le_iff]
  exact ⟨fun h b _ => h b, fun h b => h b (Finset.mem_univ b)⟩

/-- (ii) Below `T*` some state is underpaid. -/
theorem short_iff [Nonempty Ω] {L : Ω → ℝ} {C T : ℝ} : (∃ ω, T < excess L C ω) ↔ T < tstar L C := by
  rw [← not_le, ← full_iff]
  constructor
  · rintro ⟨ω, h⟩ hall
    exact absurd (hall ω) (not_le.2 h)
  · intro h
    by_contra hn
    exact h (fun ω => not_lt.1 (fun hl => hn ⟨ω, hl⟩))

/-- (iii) Paid in full, claimants receive the mean loss in expectation. -/
theorem paid_mean (π L : Ω → ℝ) (C : ℝ) : ∑ ω, π ω * (min (L ω) C + excess L C ω) = mean π L := by
  unfold mean excess
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rcases le_total (L ω) C with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- (iv) Chebyshev: the tail probability beyond capacity `C > mean`. -/
theorem chebyshev {π L : Ω → ℝ} (hπ : ∀ ω, 0 ≤ π ω) {C : ℝ} (hC : mean π L < C) :
    tailp π L C ≤ var π L / (C - mean π L) ^ 2 := by
  have hk : 0 < (C - mean π L) ^ 2 := pow_pos (sub_pos.2 hC) 2
  rw [le_div_iff₀ hk]
  unfold tailp var
  rw [Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => C < L ω), π ω * (C - mean π L) ^ 2
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => C < L ω), π ω * (L ω - mean π L) ^ 2 := by
        apply Finset.sum_le_sum
        intro ω hω
        rw [Finset.mem_filter] at hω
        apply mul_le_mul_of_nonneg_left _ (hπ ω)
        have h1 : 0 ≤ C - mean π L := (sub_pos.2 hC).le
        have h2 : C - mean π L ≤ L ω - mean π L := by linarith [hω.2]
        nlinarith
    _ ≤ ∑ ω, π ω * (L ω - mean π L) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro ω _ _
        exact mul_nonneg (hπ ω) (sq_nonneg _)

/-- (iv) The capacity `mean + √(var / ε)` is exceeded with probability at most `ε`. -/
theorem cover_eps {π L : Ω → ℝ} (hπ : ∀ ω, 0 ≤ π ω) {ε : ℝ} (hε : 0 < ε) (hv : 0 < var π L) :
    tailp π L (mean π L + Real.sqrt (var π L / ε)) ≤ ε := by
  have hs : 0 < Real.sqrt (var π L / ε) := Real.sqrt_pos.2 (div_pos hv hε)
  have h := chebyshev hπ (C := mean π L + Real.sqrt (var π L / ε)) (by linarith)
  rw [add_sub_cancel_left, Real.sq_sqrt (div_pos hv hε).le, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hv.ne'] at h
  exact h

/-- (v) The 806 constitution run on the loss law. -/
theorem loss_constitution [Nonempty Ω] {π L : Ω → ℝ} (hπ : ∀ ω, 0 ≤ π ω) {I C T : ℝ} (hT : 0 < T)
    (hCI : C < I) (hmC : mean π L < C) (hC : 0 < C) (hTs : tstar L C ≤ T) :
    fund (kh C T) I (rh I C T) = I + T ∧ capc I (rh I C T) (kh C T) = C ∧
    pay (kh C T) I (rh I C T) = I - C ∧
    fund (kh C T) I (rh I C T) - pay (kh C T) I (rh I C T) - capc I (rh I C T) (kh C T) = T ∧
    (∀ ω, 0 ≤ T - excess L C ω) ∧ tailp π L C ≤ var π L / (C - mean π L) ^ 2 ∧
    pay (kh C T) I (rh I C T) = (I - mean π L) - (C - mean π L) := by
  have hk := kh_mem hT hC
  have hr := rh_mem (I := I) hT hCI hC
  have hc := capc_hat (I := I) hT hCI hC
  have hp : pay (kh C T) I (rh I C T) = I - C := by
    have := pay_add_cap (I := I) hk.1 hk.2 hr.1.le
    linarith
  refine ⟨fund_hat hT hCI hC, hc, hp, retained hT hCI hC, fun ω => sub_nonneg.2 (full_iff.2 hTs ω),
    chebyshev hπ hmC, by rw [hp]; ring⟩

#print axioms LossReserve.retained
#print axioms LossReserve.tstar_nonneg
#print axioms LossReserve.full_iff
#print axioms LossReserve.short_iff
#print axioms LossReserve.paid_mean
#print axioms LossReserve.chebyshev
#print axioms LossReserve.cover_eps
#print axioms LossReserve.loss_constitution

end LossReserve
