import EnergyFundFeasible
import ReserveChoice

/-! Stage 831 (draft): the energy-to-compute fund inside the fund constitution, date by date.

828 states the energy fund alone; 823 and 830 state the constitution with a constant dividend. Here the constitution's
productive inflow is the energy project's home dividend, and both evolve on one state.

The state at date `t` is the project's capacity `K t` and the claims buffer shortfall (826). Capacity follows 812 with
the retention `r* = δ̄ / y`: `K (t + 1) = (1 − δ t + r* y) K t` for any depreciation path `δ t ≤ δ̄`. The project pays
out `(1 − r*) y K t`; the foreign investor takes the share `β ∈ [0, 1]` (813–814), so the home dividend is
`D t = (1 − β) (1 − r*) y K t`. Members contribute `S` (819, or 827 at its return). The constitution is set once, at
the guaranteed inflow `I₀ = S + D_f` with `D_f = (1 − β) (y − δ̄) K₀`, capacity `C = Lmax` (829) and any reserve
`T > 0`; dividend above `D_f` is passed through to members at the date it arrives.

`energy_constitution`: on every depreciation path below `δ̄` and every claims path in `[0, Lmax]`, at every date,
(i)   capacity never falls below `K₀`, and the home dividend never falls below `D_f`;
(ii)  the constitution has fund `I₀ + T` and capacity `Lmax`, and every claims path is paid in full at every date;
(iii) members receive `S + D t − Lmax`, never less than `I₀ − Lmax`;
(iv)  the investor's claim `β R` never exceeds revenue `R`, so the project never defaults.

Not claimed: the cash yield `y` is a primitive here (815–816 choose how energy is used, but the yield of that use is not
derived from it in this theorem); the investor share `β` is taken as given in `[0, 1]` (813 derives the least share
for a required foreign receipt); prices and exchange rates are exogenous; no market clearing across funds. -/
noncomputable section

namespace EnergyConstitution
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

theorem energy_constitution {y δb K0 β S Lmax T : ℝ} {δ : ℕ → ℝ}
    (hy : 0 < y) (hyδ : δb ≤ y) (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hL : 0 < Lmax) (hT : 0 < T) :
    let r := δb / y
    let K := ObsolescenceReserve.Kown y r δ K0
    let Dt : ℕ → ℝ := fun t => (1 - β) * ((1 - r) * y * K t)
    let Df := (1 - β) * ((y - δb) * K0)
    let I0 := S + Df
    Lmax < I0 →
    (∀ t, K0 ≤ K t) ∧ (∀ t, Df ≤ Dt t) ∧
    fund (kh Lmax T) I0 (rh I0 Lmax T) = I0 + T ∧ capc I0 (rh I0 Lmax T) (kh Lmax T) = Lmax ∧
    ReserveChoice.covers Lmax Lmax T ∧
    (∀ t, pay (kh Lmax T) I0 (rh I0 Lmax T) + (Dt t - Df) = S + Dt t - Lmax ∧
      I0 - Lmax ≤ pay (kh Lmax T) I0 (rh I0 Lmax T) + (Dt t - Df)) ∧
    (∀ R : ℝ, 0 ≤ R → ShockIncidence.shortfall (β * R) R = 0) := by
  intro r K Dt Df I0 hLI
  have hr : δb ≤ r * y := ObsolescenceReserve.rstar_protects hy
  have hK : ∀ t, K0 ≤ K t := ObsolescenceReserve.own_floor hK0 hδ hr
  have hD : ∀ t, Df ≤ Dt t := by
    intro t
    show (1 - β) * ((y - δb) * K0) ≤ (1 - β) * ((1 - δb / y) * y * K t)
    rw [ObsolescenceReserve.payout_at_rstar hy]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK t) (sub_nonneg.2 hyδ)) (by linarith)
  have hk := kh_mem hT hL
  have hrr := rh_mem (I := I0) hT hLI hL
  have hpc := pay_add_cap (I := I0) hk.1 hk.2 hrr.1.le
  have hc := capc_hat (I := I0) hT hLI hL
  refine ⟨hK, hD, fund_hat hT hLI hL, hc, ReserveChoice.covers_any_T hT.le le_rfl,
    fun t => ⟨by linarith, by linarith [hD t]⟩, fun R hR => ?_⟩
  unfold ShockIncidence.shortfall
  exact max_eq_right (by nlinarith)

#print axioms EnergyConstitution.energy_constitution

end EnergyConstitution
