/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL corollary bundle. Issue terms, firm value, shares and fee are supplied. Behavioural holding and governance choice are OPEN here.

-/
import NoArbitrageIssue
import HardwareObsolescenceShocks
import ComputeProjectFinanceability
import ComputeIndustryGE

/-!
# Who owns the compute firm, and what reaches them (Stage 1144)

A compute firm worth `V₀ > 0` issues new units to fund hardware, pays dividends from free cash,
may charge a platform fee, and bears losses. This stage collects what reaches each owner.

* `fair_issue`: when every new unit is sold (`λ = 1`), the no-arbitrage price is `V₀`
  (Stage 887). An owner who buys nothing holds a smaller share, `s / (1 + γ)`, worth exactly what
  it was worth before. An owner who buys its pro-rata part keeps its share `s`.
* `grant_dilutes` (NEGATIVE): with a grant (`λ < 1`, `γ > 0`), new units sell below `V₀`, and
  existing owners lose `V₀ - p*`, which is exactly the value of the grant (Stage 887).
* `dividends_by_share`: a dividend `d` paid out of free cash (Stage 1140) is split by shares,
  adds up to `d`, and gives each owner a nonnegative amount.
* `fee_wedge` (NEGATIVE): a platform fee `φ ∈ (0, 1]` on the owners' return leaves them
  `(1 - φ) ρ < ρ`. The gross rate must rise to `ρ / (1 - φ)` (for `φ < 1`) to keep them
  holding.
* `composition_rho_from_households`: Stage 1137 sets the owners' rate from households,
  `ρ = 1 / β - 1`, inside the holding cost. At that same rate a platform fee leaves
  owners below their patience, with the gross-up stated exactly.
* `losses_by_share`: an obsolescence loss is borne by owners in proportion to their shares, and
  by nobody else (Stage 1138).

**Built on.** Stage 887 (`NoArbitrageIssue.pstar_one`, `pstar_lt`,
`dilution_equals_grant` and `unitValue_pstar`, applied in `fair_issue` and
`grant_dilutes`), Stage 1140 (`ComputeProjectFinanceability.free_cash_safe`, applied in
`dividends_by_share`), Stage 1138 (`HardwareObsolescenceShocks.loss_shared`, applied in
`losses_by_share`), Stage 1137 (`ComputeIndustryGE.rho_from_households`, applied in
`composition_rho_from_households`), and the ownership allocation identity of
`EnergyComputeOwnership`. No evidence theorem is applied here. The earlier
`AdversarialComputeEvidence` import was unused and has been removed.

**Status: PARTIAL. Corollary bundle. One issue at a time, known firm value, given shares and fee. Behavioural holding claims are not proved.

**Not claimed.** Who chooses `λ`, `γ` and the fee: that is Stage 1145 (governance). Uncertain firm
value.
-/

namespace ComputeOwnershipDistribution

open scoped BigOperators
open Finset

/-- **Full sale: no loss from issuance, only a smaller share.** The
post-sale unit value at the no-arbitrage price is also `V0`, by Stage
887's `unitValue_pstar`. -/
theorem fair_issue {V0 γ s : ℝ} (hγ : 0 ≤ γ) :
    NoArbitrageIssue.pstar V0 γ 1 = V0 ∧
      s / (1 + γ) * (V0 + V0 * 1 * γ) = s * V0 ∧ (s + s * γ) / (1 + γ) = s ∧
      NoArbitrageIssue.unitValue V0 γ 1 (NoArbitrageIssue.pstar V0 γ 1) = V0 := by
  have h : (1 + γ) ≠ 0 := by linarith
  refine ⟨NoArbitrageIssue.pstar_one V0 γ, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [NoArbitrageIssue.unitValue_pstar V0 γ 1 hγ le_rfl,
      NoArbitrageIssue.pstar_one]

/-- **NEGATIVE: a grant dilutes existing owners by its value.** -/
theorem grant_dilutes {V0 γ lam : ℝ} (hV : 0 < V0) (hγ : 0 < γ) (hl : lam < 1) :
    NoArbitrageIssue.pstar V0 γ lam < V0 ∧
      V0 - NoArbitrageIssue.pstar V0 γ lam = (1 - lam) * γ * NoArbitrageIssue.pstar V0 γ lam :=
  ⟨NoArbitrageIssue.pstar_lt V0 γ lam hV hγ hl,
    NoArbitrageIssue.dilution_equals_grant V0 γ lam hγ.le hl.le⟩

/-- **Dividends from free cash, split by shares.** -/
theorem dividends_by_share {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {b d : ℝ} (xs : List ℝ)
    (hd0 : 0 ≤ d) (hd : d ≤ b - FormationLedgerCore.bufferNeeded xs) :
    FormationLedgerCore.CashSafe (b - d) xs ∧ (∑ i, α i * d) = d ∧ ∀ i, 0 ≤ α i * d :=
  ⟨ComputeProjectFinanceability.free_cash_safe xs hd,
    EnergyComputeOwnership.ownership_allocation_conservation d α hsum,
    fun i => mul_nonneg (hα i) hd0⟩

/-- **NEGATIVE: a fee is a wedge on the owners' return.** -/
theorem fee_wedge {φ ρ : ℝ} (hφ0 : 0 < φ) (hρ : 0 < ρ) :
    (1 - φ) * ρ < ρ ∧ (φ < 1 → (1 - φ) * (ρ / (1 - φ)) = ρ ∧ ρ < ρ / (1 - φ)) := by
  refine ⟨by nlinarith, fun hφ1 => ⟨by field_simp, ?_⟩⟩
  rw [lt_div_iff₀ (by linarith)]; nlinarith

/-- **Losses fall on owners by share.** -/
theorem losses_by_share {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {q u δh ρ c' : ℝ} (hr : 0 < δh + ρ) (hc : c' ≤ u + q * (δh + ρ)) :
    (∑ i, α i * (q - HardwareObsolescenceShocks.V u δh ρ c')) =
        q - HardwareObsolescenceShocks.V u δh ρ c' ∧
      ∀ i, 0 ≤ α i * (q - HardwareObsolescenceShocks.V u δh ρ c') :=
  HardwareObsolescenceShocks.loss_shared α hα hsum hr hc

/-- **Composition with Stage 1137's household rate.** Stage 1137 shows
the rate inside the holding cost `qh (δh + ρ)` is the households' own
patience `ρ = 1 / β - 1` at the stationary state. At that same rate, a
platform fee `φ > 0` leaves owners `(1 - φ) ρ < ρ`, below their
patience. For `φ < 1` the gross rate must rise to `ρ / (1 - φ)`. -/
theorem composition_rho_from_households {A α β φ qh δh : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hφ0 : 0 < φ) (t : ℕ) :
    qh * (δh + (WorkerCapital.R α
        (JointHouseholdSaving.Yp A α β (EndogenousStationaryGE.Ks A α β))
        (JointHouseholdSaving.Kp A α β (EndogenousStationaryGE.Ks A α β)) t - 1)) =
      qh * (δh + (1 / β - 1)) ∧
      (1 - φ) * (1 / β - 1) < 1 / β - 1 ∧
      (φ < 1 → (1 - φ) * ((1 / β - 1) / (1 - φ)) = 1 / β - 1 ∧
        1 / β - 1 < (1 / β - 1) / (1 - φ)) := by
  have hρ : 0 < 1 / β - 1 := by
    have h1 : (1 : ℝ) < 1 / β := by
      rw [lt_div_iff₀ hβ]
      simpa using hβ1
    linarith
  exact ⟨ComputeIndustryGE.rho_from_households hA hα hα1 hβ t qh δh,
    fee_wedge hφ0 hρ⟩


end ComputeOwnershipDistribution

#print axioms ComputeOwnershipDistribution.fair_issue
#print axioms ComputeOwnershipDistribution.grant_dilutes
#print axioms ComputeOwnershipDistribution.dividends_by_share
#print axioms ComputeOwnershipDistribution.fee_wedge
#print axioms ComputeOwnershipDistribution.losses_by_share
#print axioms ComputeOwnershipDistribution.composition_rho_from_households
