import TrancheFromProduction

/-! Stage 825 : the fund's valuation from its members, without a representative patience.

820 values the dividend stream for the fund at one patience `δ_f`. Here members have their own per-date patience
`δ_h ∈ [0, 1)` and fund shares `s_h ≥ 0` (fair shares, `Σ s_h = 1`). Buying the tranche at price `P` costs member `h`
the share `s_h P` and gives it the share `s_h D` of each date's dividend, worth `s_h D / (1 − δ_h)` to it.

(i)   `member_gain`: member `h` gains from the purchase exactly when `P ≤ D / (1 − δ_h)` (if `s_h > 0`).
(ii)  `unanimous_iff`: every member weakly gains exactly when `P ≤ D / (1 − δ_min)`, `δ_min` the patience of the least
      patient member. So the fund's valuation is that of its least patient member: derived, not supplied.
(iii) `unanimous_trade`: with the seller less patient than every member, the Nash price of 820 computed with
      `v_f = D / (1 − δ_min)` is accepted by the seller and by every member.

Not claimed: a majority-vote rule (that would value at the median member and leave a minority worse off). -/
noncomputable section
open scoped BigOperators
open Finset

namespace UnanimousTranche
open TrancheFromProduction

variable {H : Type*} [Fintype H] [Nonempty H]

/-- The least patience among members. -/
def dmin (δ : H → ℝ) : ℝ := univ.inf' univ_nonempty δ

theorem dmin_le (δ : H → ℝ) (h : H) : dmin δ ≤ δ h := inf'_le δ (mem_univ h)

theorem dmin_mem (δ : H → ℝ) : ∃ h, dmin δ = δ h := by
  obtain ⟨h, _, hh⟩ := exists_mem_eq_inf' univ_nonempty δ
  exact ⟨h, hh⟩

/-- (i) A member gains exactly when the price is at most its own valuation. -/
theorem member_gain {s δ D P : ℝ} (hs : 0 < s) (_hδ : δ < 1) : 0 ≤ s * TrancheFromProduction.val δ D - s * P ↔ P ≤ TrancheFromProduction.val δ D := by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Valuations rise with patience. -/
theorem val_mono {δ δ' D : ℝ} (hD : 0 ≤ D) (h : δ ≤ δ') (h1 : δ' < 1) : TrancheFromProduction.val δ D ≤ TrancheFromProduction.val δ' D := by
  unfold TrancheFromProduction.val
  exact div_le_div_of_nonneg_left hD (by linarith) (by linarith)

/-- (ii) Every member gains exactly when the price is at most the least patient member's valuation. -/
theorem unanimous_iff {δ : H → ℝ} (h1 : ∀ h, δ h < 1) {D P : ℝ} (hD : 0 ≤ D) :
    (∀ h, P ≤ TrancheFromProduction.val (δ h) D) ↔ P ≤ TrancheFromProduction.val (dmin δ) D := by
  constructor
  · intro hall
    obtain ⟨h, hh⟩ := dmin_mem δ
    rw [hh]; exact hall h
  · intro hP h
    exact hP.trans (val_mono hD (dmin_le δ h) (h1 h))

/-- (iii) The Nash price at the derived fund valuation is accepted by the seller and every member. -/
theorem unanimous_trade {δ : H → ℝ} (h1 : ∀ h, δ h < 1) {s : H → ℝ} (hs : ∀ h, 0 ≤ s h) {g A c δs cap : ℝ}
    (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < dmin δ) (hcap : TrancheFromProduction.val δs (D g A c) ≤ cap) :
    let P := pstar (TrancheFromProduction.val δs (D g A c)) (TrancheFromProduction.val (dmin δ) (D g A c)) cap
    TrancheFromProduction.val δs (D g A c) ≤ P ∧ P ≤ cap ∧ ∀ h, 0 ≤ s h * TrancheFromProduction.val (δ h) (D g A c) - s h * P := by
  intro P
  obtain ⟨h0, hh0⟩ := dmin_mem δ
  have hf1 : dmin δ < 1 := by rw [hh0]; exact h1 h0
  have tr := tranche_from_production hg hAc hs0 hsf hf1 hcap
  have hPf : P ≤ TrancheFromProduction.val (dmin δ) (D g A c) := tr.2.2.2.2.2.1.trans (min_le_left _ _)
  have hall := (unanimous_iff h1 tr.1.le).2 hPf
  refine ⟨tr.2.2.2.2.1, tr.2.2.2.2.2.1.trans (min_le_right _ _), fun h => ?_⟩
  have := mul_le_mul_of_nonneg_left (hall h) (hs h)
  linarith

#print axioms UnanimousTranche.dmin_le
#print axioms UnanimousTranche.dmin_mem
#print axioms UnanimousTranche.member_gain
#print axioms UnanimousTranche.val_mono
#print axioms UnanimousTranche.unanimous_iff
#print axioms UnanimousTranche.unanimous_trade

end UnanimousTranche
