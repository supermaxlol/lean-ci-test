import OverlapHeteroExistence

/-! Stage 495 (draft): managers' effort and their pay inside the ownership equilibrium.

Project `j` is run by one manager per unit of capacity. Effort `e ≥ 0` scales the unit's payoff to
`e · r s j`, costs the manager `κ_j e²/2`, and is not contractible. The manager is risk neutral with
expected unit payoff `m_j > 0` at unit effort, and is paid the share `σ_j ∈ [0,1]` of the unit's
payoff (so never owes money). Owners receive the rest.

(i) `effort_optimal`: the manager's unique best effort is `σ_j m_j / κ_j`; with zero share it is zero.
(ii) `manager_gets`: the manager's gain is `(σ_j m_j)² / (2 κ_j) ≥ 0`, so participation is voluntary.
(iii) `owner_payoff_le`, `owners_unanimous`: the owner payoff is at most its value at `σ = 1/2`, in
      every state. Hence every owner, whatever its beliefs, portfolio or utility increasing in wealth,
      ranks `σ = 1/2` first: no vote among owners is contested.
(iv) `first_best_gap`: effort at `σ = 1/2` is half the effort that maximises expected unit surplus.
(v) `effort_equilibrium`: with that contract the stage-490 equilibrium exists, with each manager
    choosing effort optimally; households' state wealth, every capacity and the prices of financed
    projects are unique.

Limits: effort multiplies every state's payoff, so it does not change risk; the manager is risk
neutral and outside the household sector, and its pay is outside the household accounts; one
manager per unit, no team production or monitoring. -/
noncomputable section
open scoped BigOperators

namespace EffortContract
open OverlapUniqueness OverlapHeteroExistence

/-- The manager's expected gain from effort `e`. -/
def gain (κ m σ e : ℝ) : ℝ := σ * (e * m) - κ * e ^ 2 / 2

/-- The manager's chosen effort. -/
def effort (κ m σ : ℝ) : ℝ := σ * m / κ

/-- Shortfall from the best effort is a square. -/
theorem gain_eq {κ : ℝ} (hκ : 0 < κ) (m σ e : ℝ) :
    gain κ m σ e = gain κ m σ (effort κ m σ) - κ / 2 * (e - effort κ m σ) ^ 2 := by
  unfold gain effort; field_simp; ring

/-- (i) Best effort, uniquely. -/
theorem effort_optimal {κ : ℝ} (hκ : 0 < κ) (m σ e : ℝ) :
    gain κ m σ e ≤ gain κ m σ (effort κ m σ) ∧
      (gain κ m σ e = gain κ m σ (effort κ m σ) → e = effort κ m σ) := by
  have h := gain_eq hκ m σ e
  have hs := mul_nonneg (half_pos hκ).le (sq_nonneg (e - effort κ m σ))
  refine ⟨by linarith, fun he => ?_⟩
  have h0 : κ / 2 * (e - effort κ m σ) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h0).resolve_left (half_pos hκ).ne')
  linarith

/-- (ii) The manager's gain. -/
theorem manager_gets {κ : ℝ} (hκ : 0 < κ) (m σ : ℝ) :
    gain κ m σ (effort κ m σ) = (σ * m) ^ 2 / (2 * κ) ∧ 0 ≤ gain κ m σ (effort κ m σ) := by
  have e : gain κ m σ (effort κ m σ) = (σ * m) ^ 2 / (2 * κ) := by
    unfold gain effort; field_simp; ring
  exact ⟨e, e ▸ div_nonneg (sq_nonneg _) (by linarith)⟩

/-- Payoff per unit to owners under the share `σ`. -/
def ownerPay (κ m σ r : ℝ) : ℝ := (1 - σ) * (effort κ m σ * r)

/-- (iii) Owners' payoff is largest at one half, in every state. -/
theorem owner_payoff_le {κ m r : ℝ} (hκ : 0 < κ) (hm : 0 ≤ m) (hr : 0 ≤ r) (σ : ℝ) :
    ownerPay κ m σ r ≤ ownerPay κ m (1 / 2) r := by
  have e : ownerPay κ m (1 / 2) r - ownerPay κ m σ r = (σ - 1 / 2) ^ 2 * (m * r / κ) := by
    unfold ownerPay effort; field_simp; ring
  have := mul_nonneg (sq_nonneg (σ - 1 / 2)) (div_nonneg (mul_nonneg hm hr) hκ.le)
  linarith

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Owners' payoff matrix under the contract `σ`. -/
def pay (κ m : J → ℝ) (r : Sx → J → ℝ) (σ : J → ℝ) (s : Sx) (j : J) : ℝ :=
  ownerPay (κ j) (m j) (σ j) (r s j)

omit [Fintype Sx] in
/-- (iii) Every owner prefers one half in every project, whatever its holdings. -/
theorem owners_unanimous {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    {r : Sx → J → ℝ} (hr : ∀ s j, 0 ≤ r s j) (σ : J → ℝ) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) (s : Sx) :
    W (pay κ m r σ) u s ≤ W (pay κ m r fun _ => 1 / 2) u s :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (owner_payoff_le (hκ j) (hm j).le (hr s j) (σ j)) (hu j)

/-- (iv) Half the surplus-maximising effort. -/
theorem first_best_gap {κ : ℝ} (hκ : 0 < κ) (m : ℝ) :
    (∀ e, e * m - κ * e ^ 2 / 2 ≤ (m / κ) * m - κ * (m / κ) ^ 2 / 2) ∧
      effort κ m (1 / 2) = (m / κ) / 2 := by
  refine ⟨fun e => ?_, by unfold effort; ring⟩
  have h : (m / κ) * m - κ * (m / κ) ^ 2 / 2 - (e * m - κ * e ^ 2 / 2)
      = κ / 2 * (e - m / κ) ^ 2 := by field_simp; ring
  linarith [mul_nonneg (half_pos hκ).le (sq_nonneg (e - m / κ))]

omit [Fintype Sx] [Fintype J] in
theorem pay_half {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (r : Sx → J → ℝ) (s : Sx) (j : J) :
    pay κ m r (fun _ => 1 / 2) s j = m j / (4 * κ j) * r s j := by
  have := (hκ j).ne'
  unfold pay ownerPay effort; field_simp; ring

/-- (v) The equilibrium with effort. -/
theorem effort_equilibrium [Nonempty Hh] {θ K c κ m : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hc : ∀ j, 0 ≤ c j) (hK : ∀ j, 0 < K j) (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    {r : Sx → J → ℝ} (hr : ∀ s j, 0 ≤ r s j) (hcov : ∀ s, ∃ j, 0 < r s j)
    (hpay : ∀ j, ∃ s, 0 < r s j) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) :
    ∃ (q : J → ℝ) (u : Hh → J → ℝ), SelEq θ K c π (pay κ m r fun _ => 1 / 2) S q u ∧
      ∀ (q' : J → ℝ) (u' : Hh → J → ℝ),
        SelEq θ K c π (pay κ m r fun _ => 1 / 2) S q' u' →
        (∀ h s, W (pay κ m r fun _ => 1 / 2) (u h) s
            = W (pay κ m r fun _ => 1 / 2) (u' h) s) ∧
          (∀ j, ∑ h, u h j = ∑ h, u' h j) ∧ ∀ j, 0 < ∑ h, u h j → q j = q' j := by
  have hk : ∀ j, 0 < m j / (4 * κ j) := fun j =>
    div_pos (hm j) (by have := hκ j; linarith)
  have hR : ∀ s j, 0 ≤ pay κ m r (fun _ => 1 / 2) s j := fun s j => by
    rw [pay_half hκ]; exact mul_nonneg (hk j).le (hr s j)
  have hcov' : ∀ s, ∃ j, 0 < pay κ m r (fun _ => 1 / 2) s j := fun s => by
    obtain ⟨j, hj⟩ := hcov s
    exact ⟨j, by rw [pay_half hκ]; exact mul_pos (hk j) hj⟩
  have hpay' : ∀ j, ∃ s, 0 < pay κ m r (fun _ => 1 / 2) s j := fun j => by
    obtain ⟨s, hs⟩ := hpay j
    exact ⟨s, by rw [pay_half hκ]; exact mul_pos (hk j) hs⟩
  obtain ⟨q, u, e⟩ := sel_exists hθ hc hK hS hπ hπ1 hR hcov' hpay'
  exact ⟨q, u, e, fun q' u' e' => sel_unique hθ hS hπ hπ1 e e'⟩

end EffortContract

end

#print axioms EffortContract.effort_optimal
#print axioms EffortContract.manager_gets
#print axioms EffortContract.owner_payoff_le
#print axioms EffortContract.owners_unanimous
#print axioms EffortContract.first_best_gap
#print axioms EffortContract.effort_equilibrium
