/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnerWeights
import ShareWeightedVoting

/-!
# Governance sets the issuance rule inside the economy (Stage 1127)

In the Stage 1024 economy the issuance rule `λ` is a parameter. Stage 882 lets owners vote on it
with their shares, and Stage 891 shows the vote never changes when only issuance moves shares.
This stage puts the vote inside the economy, where saving also moves shares.

* `equal_weights_keep`: with equal saving weights, saving leaves shares unchanged, so the share
  step is issuance alone.
* `governed_vote_constant`: in an equilibrium of a Stage 1024 economy with equal saving weights
  (equal patience, Stage 1122) whose rule is the date-0 share-weighted vote, the vote at every
  date equals the rule in force. Governance and the economy agree at every date.
* `governed_settlement`: in that economy, if the vote is pro rata (`λ = 1`), the amount settled
  each date is that date's investment (Stage 1121). If the vote is a mixed rule `0 < λ < 1`, the
  bids settle `λ` times investment and the rest is granted.
* `saving_flips_vote` (NEGATIVE): with unequal saving weights the vote can change. Three owners
  with shares `(3/10, 3/10, 2/5)` vote for the mixed rule. If the third saves three times as
  much per unit held, one date of saving gives shares `(1/6, 1/6, 2/3)`, and the vote becomes pro
  rata. Stage 891's frozen vote does not survive unequal patience.
* `governed_settlement_witness`: the joint hypotheses are inhabited. Stage 1105's concrete
  two-type witness economy has equal saving weights and equal initial shares, so with
  `lo = 1 / 2` the date-0 share-weighted vote is pro rata (`λ = 1`), its constructed path is an
  equilibrium, and the headline conclusion holds at date `0`, with the settled amount equal to
  that date's investment. The witness does not cover unequal patience or a vote retaken each
  date.

**Built on.** Stage 891 (`step_frozen`), Stage 882 (`votedRule`, `issue`, `below`, `above`),
Stage 1122 (`OwnerWeights`: weights are patience), Stage 1121 (`settlement_derived`,
`grant_shortfall`), Stage 1026 (`DecentralWelfare`), Stage 1024 (`Equilibrium`).

**Status: PARTIAL.** The rule is chosen once by the date-0 vote, and it stays consistent only with
equal patience. A vote that is retaken each date when patience differs, and its equilibrium, are
OPEN.

**Not claimed.** Any number from simulation or data.
-/

namespace GovernedEconomy

open scoped BigOperators
open Finset VotedOwnership ConstrainedShares ShareWeightedVoting ProductiveOwnershipEconomy

variable {I : Type*} [Fintype I]

/-- **Equal saving weights leave shares unchanged.** -/
theorem equal_weights_keep {c : ℝ} (hc : c ≠ 0) {x : I → ℝ} (hx : Simplex x) :
    saveStep (fun _ => c) x = x := by
  funext i
  unfold saveStep
  rw [← mul_sum, hx.2, mul_one]
  field_simp

/-- **The vote at every date equals the rule in force.** -/
theorem governed_vote_constant [Nonempty I] {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    {c lo : ℝ} (hc : 0 < c) (hκ : e.κ = fun _ => c) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1)
    {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} (E : e.Equilibrium K L w r γ ℓ x)
    (hlam : e.lam = votedRule lo (x 0) (x 0)) :
    ∀ t, votedRule lo (x t) (x t) = e.lam := by
  intro t
  induction t with
  | zero => exact hlam.symm
  | succ t ih =>
    have hstep : x (t + 1) = issue (γ t) (votedRule lo (x t) (x t)) (x t) := by
      rw [E.shares t, stepK, hκ, equal_weights_keep hc.ne' (E.simplex t), ih]
    rw [hstep, step_frozen (γ t) lo (x t) (MainExistence.issue_pos V E t).le hlo0 hlo1, ih]

/-- **What the governed economy settles.** -/
theorem governed_settlement [Nonempty I] {e : ProductiveOwnershipEconomy I} (V : e.Valid)
    {c lo : ℝ} (hc : 0 < c) (hκ : e.κ = fun _ => c) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1)
    {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ} (E : e.Equilibrium K L w r γ ℓ x)
    (hlam : e.lam = votedRule lo (x 0) (x 0)) (t : ℕ) :
    votedRule lo (x t) (x t) = e.lam ∧
      (e.lam = 1 → IssuanceSettlement.settled e K x t =
        EnterpriseInvest.invest e.δ (K t) (K (t + 1))) ∧
      (0 < e.lam → e.lam < 1 →
        ∑ j, e.lam * γ t * IntegratedIssuance.price e.δ (K t) * saveStep e.κ (x t) j =
          e.lam * EnterpriseInvest.invest e.δ (K t) (K (t + 1))) :=
  ⟨governed_vote_constant V hc hκ hlo0 hlo1 E hlam t,
    fun h1 => (IssuanceSettlement.settled_is_invest V h1 E t).1,
    fun h0 h1 => (IssuanceSettlement.grant_shortfall V h0 h1 E t).2.1⟩

/-- **NEGATIVE.** Unequal saving weights can flip the share-weighted vote. -/
theorem saving_flips_vote {lo : ℝ} (hlo : lo ≠ 1) :
    let x : Fin 3 → ℝ := ![3 / 10, 3 / 10, 2 / 5]
    let κ : Fin 3 → ℝ := ![1, 1, 3]
    votedRule lo x x = lo ∧ saveStep κ x = ![1 / 6, 1 / 6, 2 / 3] ∧
      votedRule lo (saveStep κ x) (saveStep κ x) = 1 ∧
      votedRule lo (saveStep κ x) (saveStep κ x) ≠ votedRule lo x x := by
  intro x κ
  have hs : saveStep κ x = ![1 / 6, 1 / 6, 2 / 3] := by
    funext i
    fin_cases i <;> simp [saveStep, x, κ, Fin.sum_univ_three] <;> norm_num
  have h1 : votedRule lo x x = lo := by
    simp [votedRule, above, below, x, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  have h2 : votedRule lo (saveStep κ x) (saveStep κ x) = 1 := by
    rw [hs]
    simp [votedRule, above, below, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  exact ⟨h1, hs, h2, by rw [h1, h2]; exact fun h => hlo h.symm⟩

/-- **Non-vacuity witness for `governed_settlement`.** The joint hypotheses
are inhabited: Stage 1105's concrete two-type witness economy is valid with
equal saving weights (`κ` constantly `1`) and equal initial shares, so with
`lo = 1 / 2` the date-0 share-weighted vote is pro rata and equals the rule
in force (`lam = 1`); its constructed path is an equilibrium (Stage 1024
`Valid.equilibrium`), the headline conclusion holds at date `0`, and the
settled amount there equals that date's investment. This does not cover
unequal patience or a vote retaken each date. -/
theorem governed_settlement_witness :
    ∃ (e : ProductiveOwnershipEconomy (Fin 2)) (c lo : ℝ) (K L w r γ : ℕ → ℝ)
      (ℓ x : ℕ → Fin 2 → ℝ),
      e.Valid ∧ 0 < c ∧ e.κ = (fun _ => c) ∧ 0 ≤ lo ∧ lo ≤ 1 ∧
        e.Equilibrium K L w r γ ℓ x ∧ e.lam = votedRule lo (x 0) (x 0) ∧
        e.lam = 1 ∧
        (votedRule lo (x 0) (x 0) = e.lam ∧
          (e.lam = 1 → IssuanceSettlement.settled e K x 0 =
            EnterpriseInvest.invest e.δ (K 0) (K (0 + 1))) ∧
          (0 < e.lam → e.lam < 1 →
            ∑ j, e.lam * γ 0 * IntegratedIssuance.price e.δ (K 0) *
                saveStep e.κ (x 0) j =
              e.lam * EnterpriseInvest.invest e.δ (K 0) (K (0 + 1)))) ∧
        IssuanceSettlement.settled e K x 0 =
          EnterpriseInvest.invest e.δ (K 0) (K (0 + 1)) := by
  have hlam : InstitutionalFinance.witnessEconomy.lam =
      votedRule (1 / 2) (InstitutionalFinance.witnessEconomy.sharesPath 0)
        (InstitutionalFinance.witnessEconomy.sharesPath 0) := by
    show (1 : ℝ) = votedRule (1 / 2) (fun _ : Fin 2 => 1 / 2) (fun _ : Fin 2 => 1 / 2)
    norm_num [votedRule, above, below, Finset.sum_filter, Fin.sum_univ_two]
  have hgov := governed_settlement InstitutionalFinance.witnessEconomy_valid
    (c := 1) (lo := 1 / 2) (by norm_num) rfl (by norm_num) (by norm_num)
    InstitutionalFinance.witnessEconomy_valid.equilibrium hlam 0
  exact ⟨InstitutionalFinance.witnessEconomy, 1, 1 / 2,
    InstitutionalFinance.witnessEconomy.capital,
    InstitutionalFinance.witnessEconomy.labour,
    InstitutionalFinance.witnessEconomy.wagePath,
    InstitutionalFinance.witnessEconomy.rentPath,
    InstitutionalFinance.witnessEconomy.issuePath,
    InstitutionalFinance.witnessEconomy.hoursPath,
    InstitutionalFinance.witnessEconomy.sharesPath,
    InstitutionalFinance.witnessEconomy_valid, by norm_num, rfl, by norm_num,
    by norm_num, InstitutionalFinance.witnessEconomy_valid.equilibrium, hlam,
    rfl, hgov, hgov.2.1 rfl⟩

end GovernedEconomy

#print axioms GovernedEconomy.equal_weights_keep
#print axioms GovernedEconomy.governed_vote_constant
#print axioms GovernedEconomy.governed_settlement
#print axioms GovernedEconomy.saving_flips_vote
#print axioms GovernedEconomy.governed_settlement_witness
