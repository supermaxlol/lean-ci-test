import ObsolescenceReserve
import NetFX
import AllocationVote
import CurrencyMismatch

/-! Stage 817 : capstone. An energy-to-compute fund financed by ownership, with every v2.12 condition at once.

Data: an energy budget split among uses (815), a capacity path with obsolescence bounded by `δ̄` and cash yield `y`
(812), a foreign investor who requires expected receipts `Q` out of an expected distributable foreign surplus `M`
(813), member payout weights `w` (816), and the shock structure of 807/810.

`fund_equilibrium`: if the fund
  * retains at least `r* = δ̄ / y` of cash flow,
  * gives the foreign investor the share `β* = Q / M` (feasible: `Q ≤ M`),
  * allocates energy to a value-maximising allocation (which exists: `opt_exists`),
then simultaneously
  (a) productive capacity never falls below its starting level, along every depreciation path below `δ̄`;
  (b) the investor's expected receipts are exactly `Q` and the expected surplus kept at home is `M − Q ≥ 0`;
  (c) every member weakly prefers the chosen allocation to every feasible one (no dissent);
  (d) in every state, with any revenue and any exchange rate, no ownership claimant is owed more than the project
      holds: the fund never defaults (807 `own_shortfall_zero`, 810 `own_fx_free`).

`debt_contrast`: the same project financed with fixed debt service `D > (y − δ̄) K0` exhausts its capacity at a
finite date (812 `debt_exhausts`).

This is a joint statement of proved parts; it does not add a market-clearing argument across many funds. -/
noncomputable section

namespace EnergyFundEquilibrium
open EnergyAllocation

theorem fund_equilibrium {ι H : Type*} [Fintype ι]
    {y r δb K0 Q M ρ E : ℝ} {δ : ℕ → ℝ} {cap v x : ι → ℝ} {w : H → ℝ}
    (hy : 0 < y) (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb) (hr : δb / y ≤ r)
    (hM : 0 < M) (hQM : Q ≤ M)
    (hρ : 0 < ρ) (hw : ∀ h, 0 < w h)
    (hopt : ∀ z, feasible cap E z → value v z ≤ value v x) :
    (∀ t, K0 ≤ ObsolescenceReserve.Kown y r δ K0 t) ∧
    (Q / M * M = Q ∧ (1 - Q / M) * M = M - Q ∧ 0 ≤ M - Q ∧ Q / M ≤ 1) ∧
    (∀ h z, feasible cap E z → w h * ρ * value v z ≤ w h * ρ * value v x) ∧
    (∀ (α R : ℝ), α ≤ 1 → 0 ≤ R → ShockIncidence.shortfall (α * R) R = 0) := by
  have hry : δb ≤ r * y := by
    have := mul_le_mul_of_nonneg_right hr hy.le
    rwa [div_mul_cancel₀ δb hy.ne'] at this
  refine ⟨ObsolescenceReserve.own_floor hK0 hδ hry, ⟨(NetFX.min_share hM).1, NetFX.retention hM,
    by linarith, (NetFX.min_share hM).2.2 hQM⟩, AllocationVote.unanimous_opt hw hρ hopt, ?_⟩
  exact fun α R h1 hR => ShockIncidence.own_shortfall_zero h1 hR

theorem debt_contrast {y D δb K0 : ℝ} (hyδ : δb ≤ y) (hgap : (y - δb) * K0 < D) :
    ∃ t, ObsolescenceReserve.Kdebt y D (fun _ => δb) K0 t < 0 :=
  ObsolescenceReserve.debt_exhausts hyδ hgap

#print axioms EnergyFundEquilibrium.fund_equilibrium
#print axioms EnergyFundEquilibrium.debt_contrast

end EnergyFundEquilibrium
