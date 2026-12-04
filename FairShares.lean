import SustainablePayout

/-! Stage 802 (draft): joining the fund voluntarily, in the steady state.

801 chooses the payout share `ρ`; the inflow `I` was given. Here `I = S + D`, with `S = Σ τ_h` the members'
contributions per date and `D ≥ 0` the dividend from the production tranche (788). Member `h` holds the fund share
`ω_h` (payout) and the claim share `θ_h` (its part of the claims paid), with `Σ ω = Σ θ = 1`. `κ` is the realised
claims share of the post-payout fund (at most the cap of 787). At the steady fund `B* = I / q` of 801:

(i)   `total_recv`, `pass_through`: the members together receive payout plus claims `q B* = I = S + D` per date.
      The fund creates nothing and destroys nothing: it passes the contributions back with the dividend.
(ii)  `fair_recv`: under FAIR shares, `ω_h = θ_h = τ_h / S`, member `h` receives `τ_h + τ_h D / S`.
(iii) `fair_voluntary`: so with `D ≥ 0` every member receives at least its contribution (joining is voluntary),
      and with `D > 0` every contributing member gains strictly.
(iv)  `unfair_loses`: sharp. With no dividend (`D = 0`), payout shares fair (`ω_h = τ_h / S`) but claim shares
      `θ` different from `ω`, and claims actually paid (`κ (1 − ρ) B* > 0`), some member receives strictly LESS
      than it contributes. Without a dividend, fair claim shares are needed for everyone to join.

Sharp: steady state only (the transition is 801 (ii)); `θ` is an expected claim share, taken as given here (how
claims are judged is 790, 793); the dividend `D` is given, not yet derived from the tranche (later stages). -/
noncomputable section
open scoped BigOperators
open Finset

namespace FairShares
open SustainablePayout

variable {H : Type*} [Fintype H]

/-- Member `h`'s receipts per date at fund balance `B`. -/
def recv (ω θ : H → ℝ) (κ ρ B : ℝ) (h : H) : ℝ := ω h * (ρ * B) + θ h * (κ * (1 - ρ) * B)

theorem total_recv {ω θ : H → ℝ} (hω : ∑ h, ω h = 1) (hθ : ∑ h, θ h = 1) (κ ρ B : ℝ) :
    ∑ h, recv ω θ κ ρ B h = (κ + ρ * (1 - κ)) * B := by
  unfold recv
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hω, hθ]
  ring

/-- (i) The fund passes through its inflow. -/
theorem pass_through {ω θ : H → ℝ} (hω : ∑ h, ω h = 1) (hθ : ∑ h, θ h = 1) {κ ρ I : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) (hρ : 0 ≤ ρ) : ∑ h, recv ω θ κ ρ (fund κ I ρ) h = I := by
  rw [total_recv hω hθ]
  exact den_mul_fund hκ0 hκ1 hρ

/-- (ii) Receipts under fair shares. -/
theorem fair_recv {τ : H → ℝ} {D κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ)
    (h : H) :
    recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h
      = τ h + τ h * D / ∑ j, τ j := by
  have hq := den_mul_fund (I := ∑ j, τ j + D) hκ0 hκ1 hρ
  unfold recv
  have e : τ h / ∑ j, τ j * (ρ * fund κ (∑ j, τ j + D) ρ)
      + τ h / ∑ j, τ j * (κ * (1 - ρ) * fund κ (∑ j, τ j + D) ρ)
      = τ h / ∑ j, τ j * ((κ + ρ * (1 - κ)) * fund κ (∑ j, τ j + D) ρ) := by ring
  rw [e, hq]
  field_simp

/-- (iii) Joining is voluntary under fair shares; strictly so with a dividend. -/
theorem fair_voluntary {τ : H → ℝ} {D κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (h : H) (hτ : 0 ≤ τ h) :
    τ h ≤ recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h ∧
    (0 < D → 0 < τ h →
      τ h < recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h) := by
  rw [fair_recv hS hκ0 hκ1 hρ]
  refine ⟨by have := div_nonneg (mul_nonneg hτ hD) hS.le; linarith, fun hD' hτ' => ?_⟩
  have := div_pos (mul_pos hτ' hD') hS
  linarith

/-- (iv) Without a dividend, unfair claim shares make some member lose. -/
theorem unfair_loses {τ θ : H → ℝ} {κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hθ : ∑ h, θ h = 1) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (hpaid : 0 < κ * (1 - ρ) * fund κ (∑ j, τ j + 0) ρ)
    (hne : ∃ h, θ h ≠ τ h / ∑ j, τ j) :
    ∃ h, recv (fun k => τ k / ∑ j, τ j) θ κ ρ (fund κ (∑ j, τ j + 0) ρ) h < τ h := by
  set S := ∑ j, τ j with hSdef
  set F := fund κ (S + 0) ρ
  set ω : H → ℝ := fun k => τ k / S
  have hq : (κ + ρ * (1 - κ)) * F = S := by
    have := den_mul_fund (I := S + 0) hκ0 hκ1 hρ; rw [add_zero] at this; exact this
  -- receipts minus contribution
  have hgap : ∀ h, recv ω θ κ ρ F h - τ h = (θ h - ω h) * (κ * (1 - ρ) * F) := by
    intro h
    have hτ : τ h = ω h * S := by simp only [ω]; field_simp
    unfold recv; rw [hτ, ← hq]; ring
  have hω1 : ∑ h, ω h = 1 := by
    simp only [ω]; rw [← sum_div]; exact div_self hS.ne'
  have hsum : ∑ h, (θ h - ω h) = 0 := by rw [sum_sub_distrib, hθ, hω1, sub_self]
  by_contra hall
  push Not at hall
  have hnn : ∀ h ∈ (univ : Finset H), 0 ≤ θ h - ω h := by
    intro h _
    have h1 := hgap h
    have h2 := hall h
    by_contra hlt
    push Not at hlt
    have : (θ h - ω h) * (κ * (1 - ρ) * F) < 0 := mul_neg_of_neg_of_pos hlt hpaid
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  obtain ⟨h, hh⟩ := hne
  exact hh (by have := hz h (mem_univ _); simp only [ω] at this; linarith)

end FairShares
