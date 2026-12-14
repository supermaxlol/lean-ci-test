import ShockIncidence

/-! Stage 809 : a shock passes down a debt chain; ownership claims carry no default downstream.

Enterprises `0, 1, 2, …` form a supply chain. Enterprise `k` has its own revenue `Y k ≥ 0` and receives `p k` from
enterprise `k − 1` (`p 0 = 0`).

* Debt: `k` owes `k + 1` the face `P k ≥ 0` and pays `min (P k) (Y k + p k)`; it defaults when `Y k + p k < P k`.
* Ownership: `k + 1` holds a share `a k ∈ [0, 1]` of `k`'s total receipts and receives `a k (Y k + p k)`.

(i)   `contagion_iff`: for one link, the downstream enterprise, owing `D2` with own revenue `Y2`, defaults exactly when
      the upstream shortfall `max (P − R1) 0` exceeds its slack `Y2 + P − D2`, however healthy its own output.
(ii)  `debt_mono`: a shock that lowers any enterprise's own revenue lowers (weakly) every payment further down the
      chain.
(iii) `default_passes`: if `k` defaults, `k + 1` receives strictly less than its face, `p (k+1) < P k`.
(iv)  `own_never_defaults`: under ownership every obligation is at most the payer's receipts, in every enterprise
      and for every revenue profile: no default anywhere in the chain.
(v)   `own_mono`: ownership payments also fall after the shock: the loss still travels, as smaller receipts, not as
      default events.

Sharp: one chain, no cycles of claims (cyclic clearing is Eisenberg–Noe, not proved here), and default carries no
extra deadweight cost in the model; with such costs debt cascades would be worse still. -/
noncomputable section

namespace DebtCascade

theorem contagion_iff (P R1 Y2 D2 : ℝ) :
    Y2 + min P R1 < D2 ↔ Y2 + P - D2 < max (P - R1) 0 := by
  have h : min P R1 = P - max (P - R1) 0 := by
    rcases le_total P R1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [h]; constructor <;> intro h' <;> linarith

/-- Debt payments along the chain: `pD Y P 0 = 0`, `pD Y P (k+1) = min (P k) (Y k + pD Y P k)`. -/
def pD (Y P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => min (P k) (Y k + pD Y P k)

/-- Ownership payments along the chain. -/
def pO (Y a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a k * (Y k + pO Y a k)

theorem debt_mono {Y Y' P : ℕ → ℝ} (h : ∀ k, Y' k ≤ Y k) : ∀ k, pD Y' P k ≤ pD Y P k
  | 0 => le_rfl
  | k + 1 => by
    simp only [pD]
    exact min_le_min le_rfl (add_le_add (h k) (debt_mono h k))

theorem default_passes {Y P : ℕ → ℝ} {k : ℕ} (hk : Y k + pD Y P k < P k) : pD Y P (k + 1) < P k := by
  simp only [pD]; rw [min_eq_right hk.le]; exact hk

theorem own_nonneg {Y a : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 ≤ a k) : ∀ k, 0 ≤ pO Y a k
  | 0 => le_rfl
  | k + 1 => by
    simp only [pO]
    exact mul_nonneg (ha k) (add_nonneg (hY k) (own_nonneg hY ha k))

theorem own_never_defaults {Y a : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1)
    (k : ℕ) : pO Y a (k + 1) ≤ Y k + pO Y a k := by
  simp only [pO]
  exact ShockIncidence.own_le (ha1 k) (add_nonneg (hY k) (own_nonneg hY ha k))

theorem own_mono {Y Y' a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (h : ∀ k, Y' k ≤ Y k) :
    ∀ k, pO Y' a k ≤ pO Y a k
  | 0 => le_rfl
  | k + 1 => by
    simp only [pO]
    exact mul_le_mul_of_nonneg_left (add_le_add (h k) (own_mono ha h k)) (ha k)

#print axioms DebtCascade.contagion_iff
#print axioms DebtCascade.debt_mono
#print axioms DebtCascade.default_passes
#print axioms DebtCascade.own_nonneg
#print axioms DebtCascade.own_never_defaults
#print axioms DebtCascade.own_mono

end DebtCascade
