/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AdversarialComputeEvidence
import NoArbitrageIssue
import HardwareObsolescenceShocks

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
  `(1 - φ) ρ < ρ`. At the competitive price of Stage 1137, where `ρ` equals the households' rate,
  owners then earn below their patience; the price must rise to `c` with gross rate `ρ / (1 - φ)`
  (for `φ < 1`) to keep them holding.
* `losses_by_share`: an obsolescence loss is borne by owners in proportion to their shares, and
  by nobody else (Stage 1138).

**Built on.** Stage 887 (`pstar_one`, `pstar_lt`, `dilution_equals_grant`, `unitValue`), Stage 1140
(`free_cash_safe`), Stage 1138 (`loss_shared`), Stage 1137 (`rho_from_households`), the ownership
allocation identity of `EnergyComputeOwnership`.

**Status: PROVED** for the stated model: one issue at a time, known firm value.

**Not claimed.** Who chooses `λ`, `γ` and the fee: that is Stage 1145 (governance). Uncertain firm
value.
-/

namespace ComputeOwnershipDistribution

open scoped BigOperators
open Finset

/-- **Full sale: no loss from issuance, only a smaller share.** -/
theorem fair_issue {V0 γ s : ℝ} (hγ : 0 ≤ γ) :
    NoArbitrageIssue.pstar V0 γ 1 = V0 ∧
      s / (1 + γ) * (V0 + V0 * 1 * γ) = s * V0 ∧ (s + s * γ) / (1 + γ) = s := by
  have h : (1 + γ) ≠ 0 := by linarith
  refine ⟨NoArbitrageIssue.pstar_one V0 γ, ?_, ?_⟩ <;> field_simp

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

end ComputeOwnershipDistribution

#print axioms ComputeOwnershipDistribution.fair_issue
#print axioms ComputeOwnershipDistribution.grant_dilutes
#print axioms ComputeOwnershipDistribution.dividends_by_share
#print axioms ComputeOwnershipDistribution.fee_wedge
#print axioms ComputeOwnershipDistribution.losses_by_share
