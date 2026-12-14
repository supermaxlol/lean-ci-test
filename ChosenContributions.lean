import FairShares

/-! Stage 819 : members choose their own contributions.

802 takes the contributions `τ_h` as given. Here household `h` has endowment `w_h > 0` and patience `δ_h > 0`, and
lives two dates (or, in the steady state, one date's saving decision). It consumes `w_h − τ_h` now and `R τ_h` later,
where `R` is the gross return of the fund, with utility `log (w_h − τ_h) + δ_h log (R τ_h)`. There is no
interest-bearing asset: the only alternative to the fund is storage at return `1`. Each member takes `R` as given
(many members; price-taking, the usual equilibrium notion).

(i)   `optimal`, `optimal_unique`: the best contribution is `τ*_h = δ_h w_h / (1 + δ_h)`, strictly better than every
      other `τ ∈ (0, w_h)`. It does not depend on `R`, so total contributions `S* = Σ δ_h w_h / (1 + δ_h)` are
      determined by endowments and patience alone.
(ii)  `patient_save_more`: more patient members contribute more.
(iii) `fair_return`: under the 802 fair shares at the steady fund with inflow `S* + D`, each member receives exactly
      `R* τ*_h` with `R* = 1 + D / S*`. So the return members expect is the return the fund delivers.
(iv)  `join_beats_storage`: with `D ≥ 0`, every member does at least as well in the fund as with the best storage
      plan, and strictly better if `D > 0`.
(v)   `chosen_equilibrium`: all of this at once. Contributions, the fund inflow `I = S* + D`, the return `R*` and the
      participation of every member are derived from endowments, patience and the dividend `D`.

Not claimed: no second-date income besides the fund (with one, `τ*` would depend on `R` and a fixed point would be
needed); log utility; price-taking. `D` is still an input here; Part 3 derives it from production. -/
noncomputable section
open scoped BigOperators
open Finset Real

namespace ChosenContributions
open SustainablePayout FairShares

/-- Lifetime utility of contributing `τ` at fund return `R`. -/
def U (δ w R τ : ℝ) : ℝ := log (w - τ) + δ * log (R * τ)

/-- The chosen contribution. -/
def tstar (δ w : ℝ) : ℝ := δ * w / (1 + δ)

theorem tstar_mem {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) : 0 < tstar δ w ∧ tstar δ w < w := by
  unfold tstar
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

private theorem rest {δ w : ℝ} (hδ : 0 < δ) : w - tstar δ w = w / (1 + δ) := by
  unfold tstar; field_simp; ring

private theorem key {δ w τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) :
    ((w - τ) / (w - tstar δ w) - 1) + δ * (τ / tstar δ w - 1) = 0 := by
  rw [rest hδ]; unfold tstar
  field_simp
  ring

private theorem diff {δ w R τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hR : 0 < R) (hτ0 : 0 < τ) (hτw : τ < w) :
    U δ w R τ - U δ w R (tstar δ w)
      = log ((w - τ) / (w - tstar δ w)) + δ * log (τ / tstar δ w) := by
  obtain ⟨hs0, hsw⟩ := tstar_mem hδ hw
  unfold U
  rw [log_div (by linarith) (by linarith), log_div hτ0.ne' hs0.ne', log_mul hR.ne' hτ0.ne',
    log_mul hR.ne' hs0.ne']
  ring

/-- (i) `τ*` is optimal at every fund return. -/
theorem optimal {δ w R τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hR : 0 < R) (hτ0 : 0 < τ) (hτw : τ < w) :
    U δ w R τ ≤ U δ w R (tstar δ w) := by
  obtain ⟨hs0, hsw⟩ := tstar_mem hδ hw
  have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - τ) (by linarith : 0 < w - tstar δ w))
  have h2 := log_le_sub_one_of_pos (div_pos hτ0 hs0)
  have h3 := key (τ := τ) hδ hw
  have := diff hδ hw hR hτ0 hτw
  nlinarith

/-- (i) and it is the only optimum. -/
theorem optimal_unique {δ w R τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hR : 0 < R) (hτ0 : 0 < τ) (hτw : τ < w)
    (hne : τ ≠ tstar δ w) : U δ w R τ < U δ w R (tstar δ w) := by
  obtain ⟨hs0, hsw⟩ := tstar_mem hδ hw
  have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < w - τ) (by linarith : 0 < w - tstar δ w))
  have hr : τ / tstar δ w ≠ 1 := fun h => hne ((div_eq_one_iff_eq hs0.ne').1 h)
  have h2 := log_lt_sub_one_of_pos (div_pos hτ0 hs0) hr
  have h3 := key (τ := τ) hδ hw
  have := diff hδ hw hR hτ0 hτw
  nlinarith

/-- (ii) More patient members contribute more. -/
theorem patient_save_more {δ δ' w : ℝ} (hδ : 0 < δ) (hδδ : δ < δ') (hw : 0 < w) : tstar δ w < tstar δ' w := by
  unfold tstar
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {H : Type*} [Fintype H]

/-- Total chosen contributions. -/
def S (δ w : H → ℝ) : ℝ := ∑ h, tstar (δ h) (w h)

theorem S_pos [Nonempty H] {δ w : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < w h) : 0 < S δ w := by
  unfold S
  exact sum_pos (fun h _ => (tstar_mem (hδ h) (hw h)).1) univ_nonempty

/-- (iii) Under fair shares each member receives the fund return on its contribution. -/
theorem fair_return [Nonempty H] {δ w : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < w h) {D κ ρ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (h : H) :
    recv (fun k => tstar (δ k) (w k) / S δ w) (fun k => tstar (δ k) (w k) / S δ w) κ ρ
      (fund κ (S δ w + D) ρ) h = (1 + D / S δ w) * tstar (δ h) (w h) := by
  have := fair_recv (τ := fun k => tstar (δ k) (w k)) (D := D) (S_pos hδ hw) hκ0 hκ1 hρ h
  unfold S at *
  rw [this]
  ring

/-- (iv) The fund beats every storage plan. -/
theorem join_beats_storage {δ w D Sv τ : ℝ} (hδ : 0 < δ) (hw : 0 < w) (hS : 0 < Sv) (hD : 0 ≤ D) (hτ0 : 0 < τ)
    (hτw : τ < w) :
    U δ w 1 τ ≤ U δ w (1 + D / Sv) (tstar δ w) ∧
    (0 < D → U δ w 1 τ < U δ w (1 + D / Sv) (tstar δ w)) := by
  obtain ⟨hs0, _⟩ := tstar_mem hδ hw
  have hR : 1 ≤ 1 + D / Sv := by have := div_nonneg hD hS.le; linarith
  have hgap : U δ w (1 + D / Sv) (tstar δ w) = U δ w 1 (tstar δ w) + δ * log (1 + D / Sv) := by
    unfold U
    rw [log_mul (by linarith) hs0.ne', one_mul]
    ring
  have hst := optimal (R := 1) hδ hw one_pos hτ0 hτw
  refine ⟨?_, fun hD' => ?_⟩
  · have := mul_nonneg hδ.le (log_nonneg hR)
    linarith
  · have hR' : 1 < 1 + D / Sv := by have := div_pos hD' hS; linarith
    have := mul_pos hδ (log_pos hR')
    linarith

/-- (v) Chosen contributions, inflow, return and participation together. -/
theorem chosen_equilibrium [Nonempty H] {δ w : H → ℝ} (hδ : ∀ h, 0 < δ h) (hw : ∀ h, 0 < w h) {D κ ρ : ℝ}
    (hD : 0 ≤ D) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) :
    0 < S δ w ∧
    (∀ h, ∀ τ, 0 < τ → τ < w h → U (δ h) (w h) (1 + D / S δ w) τ ≤ U (δ h) (w h) (1 + D / S δ w) (tstar (δ h) (w h))) ∧
    (∀ h, recv (fun k => tstar (δ k) (w k) / S δ w) (fun k => tstar (δ k) (w k) / S δ w) κ ρ
      (fund κ (S δ w + D) ρ) h = (1 + D / S δ w) * tstar (δ h) (w h)) ∧
    (∀ h, ∀ τ, 0 < τ → τ < w h → U (δ h) (w h) 1 τ ≤ U (δ h) (w h) (1 + D / S δ w) (tstar (δ h) (w h))) := by
  have hS := S_pos hδ hw
  have hR : 0 < 1 + D / S δ w := by have := div_nonneg hD hS.le; linarith
  exact ⟨hS, fun h τ h0 h1 => optimal (hδ h) (hw h) hR h0 h1, fair_return hδ hw hκ0 hκ1 hρ,
    fun h τ h0 h1 => (join_beats_storage (hδ h) (hw h) hS hD h0 h1).1⟩

#print axioms ChosenContributions.tstar_mem
#print axioms ChosenContributions.optimal
#print axioms ChosenContributions.optimal_unique
#print axioms ChosenContributions.patient_save_more
#print axioms ChosenContributions.S_pos
#print axioms ChosenContributions.fair_return
#print axioms ChosenContributions.join_beats_storage
#print axioms ChosenContributions.chosen_equilibrium

end ChosenContributions
