import TrancheContract
import ClaimsIncentive

/-! Stage 806 (draft): a fund constitution chosen by its members that meets every requirement at once.

801–805 each make one rule endogenous. Here they are put together. A constitution is a payout share `ρ` and a
claims cap `κ` (with fair shares, 802; the verification rule, 805 (i); a tranche bought by contract, 803). The
primitives are the inflow `I = S + D > 0` (contributions plus dividend), the expected honest claims `E ∈ (0, I)`
and the reserve target `T > 0`.

(i)   `pay_add_cap`: at the steady fund, payout plus claims paid at cap equal the inflow: `P + C = I` (802's
      pass-through, split between its two uses).
(ii)  `payout_bound`: so any constitution whose cap covers the honest claims (`C ≥ E`) pays out at most `I − E`.
(iii) `constitution_exists`: the constitution `ρ̂ = (I − E) / (I + T)`, `κ̂ = E / (T + E)` has `0 < ρ̂, κ̂ < 1`,
      steady fund exactly `I + T` (the target with margin `I`), claims capacity exactly `E` (honest claims paid in
      full), and payout `I − E`: the largest any covering constitution can pay. Under fair shares every member
      receives at least its contribution, strictly more when `D > 0` and it contributes.
(iv)  `constitution_ic`: adding verification with `v ≥ b / (b + k)` makes false claims unprofitable (805), so the
      claims `E` are the honest ones the cap was set for.
(v)   `enterprise_joins`: when the dividend `D` is the tranche's (803), the enterprise sells the tranche at a price
      it accepts and that never takes the fund below `T` exactly when its value `v_s ≤ B₀ − T`: the constitution's
      steady fund `I + T` meets 803's reserve condition automatically.

Sharp: the constitution is NOT unique. Any steady fund `B̂ > I`, `B̂ ≥ T` gives one (`ρ = (I − E)/B̂`,
`κ = E/(B̂ − I + E)`) with the same payout; `B̂ = I + T` is one closed-form choice. All statements are about the
steady state; the transition is 801 (ii) and 803 (i). `E` (expected honest claims) and `T` are primitives; `D` is the
steady dividend, which 804 bounds from production and evidence. Not claimed: welfare optimality, or a
constitution chosen by bargaining between members with different shares (all members rank payouts alike by 801
(vi)). -/
noncomputable section

namespace ConstitutionEquilibrium
open SustainablePayout ClaimsIncentive

/-- (i) Payout plus claims at cap equal the inflow. -/
theorem pay_add_cap {κ I ρ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) : pay κ I ρ + capc I ρ κ = I := by
  unfold pay capc
  rw [show ρ * fund κ I ρ + (1 - ρ) * κ * fund κ I ρ = (κ + ρ * (1 - κ)) * fund κ I ρ by ring]
  exact den_mul_fund hκ0 hκ1 hρ

/-- (ii) A covering constitution pays out at most `I − E`. -/
theorem payout_bound {κ I ρ E : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (hE : E ≤ capc I ρ κ) :
    pay κ I ρ ≤ I - E := by
  have := pay_add_cap (I := I) hκ0 hκ1 hρ
  linarith

/-- The closed-form payout share. -/
def rh (I E T : ℝ) : ℝ := (I - E) / (I + T)

/-- The closed-form claims cap. -/
def kh (E T : ℝ) : ℝ := E / (T + E)

theorem rh_mem {I E T : ℝ} (hT : 0 < T) (hEI : E < I) (hE : 0 < E) : 0 < rh I E T ∧ rh I E T < 1 := by
  have hIT : 0 < I + T := by linarith
  exact ⟨div_pos (by linarith) hIT, (div_lt_one hIT).2 (by linarith)⟩

theorem kh_mem {E T : ℝ} (hT : 0 < T) (hE : 0 < E) : 0 < kh E T ∧ kh E T < 1 := by
  have hTE : 0 < T + E := by linarith
  exact ⟨div_pos hE hTE, (div_lt_one hTE).2 (by linarith)⟩

theorem fund_hat {I E T : ℝ} (hT : 0 < T) (hEI : E < I) (hE : 0 < E) :
    fund (kh E T) I (rh I E T) = I + T := by
  have hIT : 0 < I + T := by linarith
  have hTE : 0 < T + E := by linarith
  have hq : kh E T + rh I E T * (1 - kh E T) = I / (I + T) := by
    unfold kh rh
    field_simp
    ring
  unfold fund
  rw [hq, div_div_eq_mul_div, mul_div_cancel_left₀ (I + T) (by linarith : I ≠ 0)]

theorem capc_hat {I E T : ℝ} (hT : 0 < T) (hEI : E < I) (hE : 0 < E) : capc I (rh I E T) (kh E T) = E := by
  have hIT : 0 < I + T := by linarith
  have hTE : 0 < T + E := by linarith
  unfold capc
  rw [fund_hat hT hEI hE]
  unfold rh kh
  field_simp
  ring

/-- (iii) The constitution exists, covers honest claims, meets the target, and pays the most. -/
theorem constitution_exists {H : Type*} [Fintype H] {τ : H → ℝ} {D E T : ℝ} (hS : 0 < ∑ k, τ k)
    (hD : 0 ≤ D) (hT : 0 < T) (hE : 0 < E) (hEI : E < ∑ k, τ k + D) :
    let I := ∑ k, τ k + D
    (0 < rh I E T ∧ rh I E T < 1) ∧ (0 < kh E T ∧ kh E T < 1) ∧
    fund (kh E T) I (rh I E T) = I + T ∧ T ≤ fund (kh E T) I (rh I E T) ∧
    capc I (rh I E T) (kh E T) = E ∧ pay (kh E T) I (rh I E T) = I - E ∧
    (∀ κ ρ, 0 < κ → κ < 1 → 0 ≤ ρ → E ≤ capc I ρ κ → pay κ I ρ ≤ pay (kh E T) I (rh I E T)) ∧
    (∀ h, 0 ≤ τ h → τ h ≤ FairShares.recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j)
      (kh E T) (rh I E T) (fund (kh E T) I (rh I E T)) h) := by
  intro I
  have hk := kh_mem hT hE
  have hr := rh_mem (I := I) hT hEI hE
  have hf := fund_hat (I := I) hT hEI hE
  have hc := capc_hat (I := I) hT hEI hE
  have hp : pay (kh E T) I (rh I E T) = I - E := by
    have := pay_add_cap (I := I) hk.1 hk.2 hr.1.le
    linarith
  refine ⟨hr, hk, hf, by rw [hf]; linarith [hS, hD], hc, hp, fun κ ρ h0 h1 hρ hcov => ?_, fun h hτ => ?_⟩
  · rw [hp]; exact payout_bound h0 h1 hρ hcov
  · exact (FairShares.fair_voluntary hS hk.1 hk.2 hr.1.le hD h hτ).1

/-- (iv) With verification at least `b / (b + k)`, false claims do not pay. -/
theorem constitution_ic {v b k : ℝ} (hbk : 0 < b + k) (hv : b / (b + k) ≤ v) : gain v b k ≤ 0 :=
  (ic_iff hbk).2 hv

/-- (v) The enterprise side: at the constitution, a tranche sale acceptable to the seller and safe for the reserve
exists exactly when `v ≤ B₀ − T`. -/
theorem enterprise_joins {S D E T B₀ v : ℝ} (hT : 0 < T) (hE : 0 < E) (hEI : E < S + D) :
    (∃ P, v ≤ P ∧ ∀ n, T ≤ path (kh E T) (S + D) (rh (S + D) E T) (B₀ - P) n) ↔ v ≤ B₀ - T := by
  have hk := kh_mem hT hE
  have hr := rh_mem (I := S + D) hT hEI hE
  have hf := fund_hat (I := S + D) hT hEI hE
  exact TrancheContract.trade_exists (I := S) (d := D) hk.1 hk.2 hr.1.le hr.2.le (by rw [hf]; linarith)

#print axioms ConstitutionEquilibrium.pay_add_cap
#print axioms ConstitutionEquilibrium.payout_bound
#print axioms ConstitutionEquilibrium.constitution_exists
#print axioms ConstitutionEquilibrium.constitution_ic
#print axioms ConstitutionEquilibrium.enterprise_joins

end ConstitutionEquilibrium
