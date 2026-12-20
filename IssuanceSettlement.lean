/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InstitutionalFinance

/-!
# Settlement equals the investment it funds (Stage 1121)

Stage 1105 linked the settled amount to the Stage 1024 economy only under the assumption that
the settled amount at a date equals that date's investment. This stage derives that match.

Setting: an equilibrium of a valid Stage 1024 economy. At date `t` each household `j` bids for
the issued units. Its bid is an obligation to the enterprise, and settlement pays it.

* `settled_is_invest`: when every unit is sold (`λ = 1`), the bids are investment times each
  household's saving-weighted share. They sum to investment. They clear the unit market at the
  price `p_t` (Stage 1026), and the priced issue gives next period's shares `x (t + 1)`.
* `settlement_derived`: so the amount settled on the bids buys exactly `γ_t` units at `p_t`,
  equals the saving share of output and is positive. This is Stage 1105's link with its
  matching assumption removed.
* `book_matches`: if the obligations in an ESC book are the bids, measured in a unit `u > 0`,
  then the paid amount of that book, in that unit, is investment.
* `grant_shortfall` (NEGATIVE): with `0 < λ < 1` the bids that clear the market sum to `λ` times
  investment. The remaining `(1 - λ)` share is granted, not settled. So settlement equals
  investment exactly when `λ = 1`.
* `settlement_derived_witness`: the joint hypotheses are inhabited. Stage 1105's concrete
  two-type witness economy is valid with `λ = 1`, its constructed path is an equilibrium, and
  the headline conclusion holds at date `0`. The witness does not derive an equilibrium or an
  independent settlement amount.

**Built on.** Stage 1105 (`settlement_finances_issuance`), Stage 1026 (`no_transfer_one`,
`grant_transfer`, `financed`), Stage 1028 (`issuanceFinances`), Stage 909
(`saveStep_simplex`), Stage 967 (`mass_pos`), Stage 1013 (`price`).

**Status: PARTIAL. Settlement is defined from investment shares. Equilibrium is assumed. Independent settlement equal to investment is not derived.
owners only at the stationary state (Stage 1106). That each bid is entered as one obligation in
the ESC book is a modelling step, stated as a hypothesis in `book_matches`.

**Not claimed.** That bids are whole numbers of a unit, that a real platform books them this
way, or any number from simulation or data.
-/

namespace IssuanceSettlement

open scoped BigOperators
open Finset VotedOwnership ConstrainedShares ProductiveOwnershipEconomy

variable {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}
variable {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}

/-- Household `j`'s bid at date `t` when every unit is sold. -/
noncomputable def bid (e : ProductiveOwnershipEconomy I) (K : ℕ → ℝ) (x : ℕ → I → ℝ) (t : ℕ)
    (j : I) : ℝ :=
  EnterpriseInvest.invest e.δ (K t) (K (t + 1)) * saveStep e.κ (x t) j

/-- The amount settled when every bid is paid. -/
noncomputable def settled (e : ProductiveOwnershipEconomy I) (K : ℕ → ℝ) (x : ℕ → I → ℝ)
    (t : ℕ) : ℝ :=
  ∑ j, bid e K x t j

theorem saveStep_simplex' (V : e.Valid) (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    Simplex (saveStep e.κ (x t)) := by
  have := V.nonempty
  exact saveStep_simplex e.κ (x t) (fun i => (V.hκ i).le) (E.simplex t).1
    (ManySaverReduce.mass_pos e.κ (x t) V.hκ (E.simplex t))

/-- **With every unit sold, the settled bids are investment, and they clear the unit market.** -/
theorem settled_is_invest (V : e.Valid) (hl : e.lam = 1) (E : e.Equilibrium K L w r γ ℓ x)
    (t : ℕ) :
    settled e K x t = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
      PricedVote.clearPrice (γ t) 1 (bid e K x t) = IntegratedIssuance.price e.δ (K t) ∧
      PricedVote.pricedIssue (γ t) 1 (saveStep e.κ (x t)) (bid e K x t) = x (t + 1) := by
  obtain ⟨h1, -, h3⟩ := DecentralWelfare.no_transfer_one V hl E t
  refine ⟨?_, h1, h3⟩
  unfold settled bid
  rw [← mul_sum, (saveStep_simplex' V E t).2, mul_one]

/-- **Stage 1105's link, with its matching assumption derived.** -/
theorem settlement_derived (V : e.Valid) (hl : e.lam = 1) (E : e.Equilibrium K L w r γ ℓ x)
    (t : ℕ) :
    settled e K x t = IntegratedIssuance.price e.δ (K t) * γ t ∧
      settled e K x t = e.s * FactorPrices.output e.A e.α (K t) (L t) ∧
      0 < settled e K x t :=
  InstitutionalFinance.settlement_finances_issuance V E t (settled_is_invest V hl E t).1

/-- **An ESC book whose obligations are the bids pays investment.** -/
theorem book_matches (V : e.Valid) (hl : e.lam = 1) (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ)
    {u : ℝ} (F : ℕ) (hF : u * F = settled e K x t) :
    u * F = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
      u * F = IntegratedIssuance.price e.δ (K t) * γ t ∧
      u * F = e.s * FactorPrices.output e.A e.α (K t) (L t) := by
  rw [hF]
  exact ⟨(settled_is_invest V hl E t).1, (settlement_derived V hl E t).1,
    (settlement_derived V hl E t).2.1⟩

/-- **NEGATIVE.** With grants (`0 < λ < 1`), the bids that clear the market settle only `λ`
times investment. -/
theorem grant_shortfall (V : e.Valid) (hl0 : 0 < e.lam) (hl : e.lam < 1)
    (E : e.Equilibrium K L w r γ ℓ x) (t : ℕ) :
    let V0 := IntegratedIssuance.price e.δ (K t)
    let Inv := EnterpriseInvest.invest e.δ (K t) (K (t + 1))
    x (t + 1) = PricedVote.pricedIssue (γ t) e.lam (saveStep e.κ (x t))
        (fun j => e.lam * γ t * V0 * saveStep e.κ (x t) j) ∧
      ∑ j, e.lam * γ t * V0 * saveStep e.κ (x t) j = e.lam * Inv ∧
      ∑ j, e.lam * γ t * V0 * saveStep e.κ (x t) j < Inv := by
  intro V0 Inv
  have := V.nonempty
  have hfin : (1 - e.δ) * K t * γ t = Inv := DecentralWelfare.financed V E t
  have hsum : ∑ j, e.lam * γ t * V0 * saveStep e.κ (x t) j = e.lam * Inv := by
    rw [← mul_sum, (saveStep_simplex' V E t).2, mul_one, ← hfin]
    simp only [V0, IntegratedIssuance.price]; ring
  have hpos : 0 < Inv := by
    rw [← hfin]
    exact mul_pos (IntegratedIssuance.price_pos e.δ (K t) V.hδ1 (E.K_pos t))
      (MainExistence.issue_pos V E t)
  refine ⟨(DecentralWelfare.grant_transfer V hl0 hl E t (Classical.arbitrary I)).1, hsum, ?_⟩
  · rw [hsum]; nlinarith

/-- **Non-vacuity witness for `settlement_derived`.** The joint hypotheses
are inhabited: Stage 1105's concrete two-type witness economy is valid with
every unit sold (`lam = 1`), its constructed path is an equilibrium
(Stage 1024 `Valid.equilibrium`), and the headline conclusion holds at
date `0`. This does not derive an equilibrium or an independent settlement
amount. -/
theorem settlement_derived_witness :
    ∃ (e : ProductiveOwnershipEconomy (Fin 2)) (K L w r γ : ℕ → ℝ)
      (ℓ x : ℕ → Fin 2 → ℝ),
      e.Valid ∧ e.lam = 1 ∧ e.Equilibrium K L w r γ ℓ x ∧
        settled e K x 0 = IntegratedIssuance.price e.δ (K 0) * γ 0 ∧
        settled e K x 0 = e.s * FactorPrices.output e.A e.α (K 0) (L 0) ∧
        0 < settled e K x 0 :=
  ⟨InstitutionalFinance.witnessEconomy, InstitutionalFinance.witnessEconomy.capital,
    InstitutionalFinance.witnessEconomy.labour,
    InstitutionalFinance.witnessEconomy.wagePath,
    InstitutionalFinance.witnessEconomy.rentPath,
    InstitutionalFinance.witnessEconomy.issuePath,
    InstitutionalFinance.witnessEconomy.hoursPath,
    InstitutionalFinance.witnessEconomy.sharesPath,
    InstitutionalFinance.witnessEconomy_valid, rfl,
    InstitutionalFinance.witnessEconomy_valid.equilibrium,
    settlement_derived InstitutionalFinance.witnessEconomy_valid rfl
      InstitutionalFinance.witnessEconomy_valid.equilibrium 0⟩
end IssuanceSettlement

#print axioms IssuanceSettlement.settled_is_invest
#print axioms IssuanceSettlement.settlement_derived
#print axioms IssuanceSettlement.book_matches
#print axioms IssuanceSettlement.grant_shortfall
#print axioms IssuanceSettlement.settlement_derived_witness
