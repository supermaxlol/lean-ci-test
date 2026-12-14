/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CostlyVerification
import CreditClosesGap

/-!
# Interest-free credit from a funding provider, against ownership finance (Stage 1032)

Stage 301 (`CostlyVerification`) showed that interest-free debt breaks even only if output covers
the principal on the support. Stage 900 (`CreditClosesGap`) gave bidders an interest-free credit
line and left open who supplies it and at what risk. This stage puts a funding provider behind the
credit, repays it from output, and compares it with ownership finance of the same project.

**Setting.** Finite states `s` with weights `π s ≥ 0`, `Σ π = 1`. A project needs principal
`I ≥ 0` and yields output `y s ≥ 0`. Under a zero-interest loan (qard) the provider receives
`min (y s) I` (Stage 301's `dpay`) and the owner keeps the residual `y s - min (y s) I`
(`ownerQard`). Under ownership finance the provider holds a share `θ ∈ [0, 1]` of output and
receives `θ y s`; the owner keeps `(1 - θ) y s`. `expect π f = Σ π f`.

**Feasibility of the loan.**

* `repaid_iff`: the loan is repaid in full in state `s` exactly when `I ≤ y s`.
* `shortfall_identity`: the provider's expected loss `I - E[min (y, I)]` equals the expected
  shortfall `E[max (I - y, 0)]`.
* `qard_funds_iff`: the provider breaks even (after Stage 301's verification cost) exactly when
  output covers the principal in every state of positive weight. This applies Stage 301's
  `interest_free_bound` and `riskless_qard`.
* `provider_loss_pos`: if output falls short of `I` in one state of positive weight, the
  provider's expected receipts are strictly below `I`.

**Ownership finance.**

* `share_funds_iff`: some share `θ ∈ [0, 1]` returns `I` in expectation exactly when `I ≤ E y`.
* `fair_share`: the share `θ* = I / E y` returns exactly `I` and lies in `[0, 1]`.

**Comparison.**

* `neutral_under_cover`: when output covers the principal on the support, both contracts give
  the provider `I` and the owner `E y - I` in expectation. For risk-neutral parties they are
  equivalent.
* `lender_riskless`, `owner_bears_qard`: under cover the provider's receipt is the same in every
  state of positive weight, and the owner carries the whole spread of output.
* `share_spread`: under ownership finance the provider carries the share `θ` of the spread and
  the owner `1 - θ`. With `θ > 0` and output that varies, the provider's receipt varies.
* `funding_gap`: if some state of positive weight has `y s < I` but `I ≤ E y`, ownership finance
  funds the project and no interest-free contract does (any limited-liability repayment capped
  at `I`, any verification set). `example_gap`: two equal states with output `0` and `4` and
  `I = 1`. The loan returns `1/2` in expectation, the fair share `θ* = 1/2` returns `1`.

**Bridge to Stage 900.** `bidder_credit_funded`: Stage 900's least credit `B*` sets the issue
price at `p*`. A provider who lends `B*` interest-free and is repaid from the bidders' output breaks
even exactly when that output covers `B*` in every state of positive weight.

So the boundary is precise. The interest-free loan is neutral with ownership finance on the set
`min_s y s ≥ I`. On `min_s y s < I ≤ E y` only ownership finance funds the project.

Status: **PROVED** for the claims above.

**Not claimed here.** Risk-neutral provider and owner, one period, output paid out once. The share
contract is valued here without verification cost; Stage 303 (`ProfitSharingCost`) shows that
profit sharing must audit low states when output is private, and that cost is not added here.
Collateral (Stage 301's `collateral_qard`), repeated lending, and the provider's own funding are
not covered.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace FundingProvider

open CostlyVerification

variable {S : Type*} [Fintype S]

/-- Expectation under weights `π`. -/
def expect (π f : S → ℝ) : ℝ := ∑ s, π s * f s

/-- The owner's residual under an interest-free loan of `I`. -/
def ownerQard (y : S → ℝ) (I : ℝ) (s : S) : ℝ := y s - dpay y I s

/-- The provider's receipt under ownership finance with share `θ`. -/
def shareProvider (θ : ℝ) (y : S → ℝ) (s : S) : ℝ := θ * y s

/-- The owner's receipt under ownership finance with provider share `θ`. -/
def shareOwner (θ : ℝ) (y : S → ℝ) (s : S) : ℝ := (1 - θ) * y s

/-- Shortfall of output below the principal. -/
def shortfall (y : S → ℝ) (I : ℝ) (s : S) : ℝ := max (I - y s) 0

/-- The fair provider share. -/
def fairShare (π y : S → ℝ) (I : ℝ) : ℝ := I / expect π y

omit [Fintype S] in
/-- Repayment and residual add up to output. -/
theorem repay_split (y : S → ℝ) (I : ℝ) (s : S) : dpay y I s + ownerQard y I s = y s := by
  unfold ownerQard; ring

omit [Fintype S] in
/-- **Full repayment in a state.** -/
theorem repaid_iff (y : S → ℝ) (I : ℝ) (s : S) : dpay y I s = I ↔ I ≤ y s := by
  unfold dpay
  exact min_eq_right_iff

omit [Fintype S] in
theorem gap_pointwise (y : S → ℝ) (I : ℝ) (s : S) : I - dpay y I s = shortfall y I s := by
  unfold dpay shortfall
  rcases le_total (y s) I with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- **The provider's expected loss is the expected shortfall.** -/
theorem shortfall_identity (π y : S → ℝ) (hπ1 : ∑ s, π s = 1) (I : ℝ) :
    I - expect π (dpay y I) = expect π (shortfall y I) := by
  unfold expect
  have h : ∑ s, π s * shortfall y I s = ∑ s, π s * (I - dpay y I s) :=
    Finset.sum_congr rfl fun s _ => by rw [gap_pointwise]
  rw [h]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]

/-- **The loan breaks even exactly when output covers the principal on the support.** -/
theorem qard_funds_iff (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ)
    (hc : 0 ≤ c) (y : S → ℝ) (I : ℝ) (hy : ∀ s, 0 ≤ y s) (hI : 0 ≤ I) :
    I ≤ lnet π c (dpay y I) (dver y I) ↔ ∀ s, 0 < π s → I ≤ y s := by
  constructor
  · intro hge s hs
    exact (((interest_free_bound π hπ hπ1 c hc I y (dpay y I) (dver y I) (debt_ll y I hy hI)
      (fun s => min_le_right _ _)).2 hge).1 s hs).2
  · intro hcov
    rw [riskless_qard π hπ hπ1 c y I hcov]

/-- **One short state makes the provider lose in expectation.** -/
theorem provider_loss_pos (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (y : S → ℝ)
    (I : ℝ) (hrisk : ∃ s, 0 < π s ∧ y s < I) : expect π (dpay y I) < I := by
  obtain ⟨s0, hs0, hys0⟩ := hrisk
  have hid := shortfall_identity π y hπ1 I
  have hnn : ∀ s ∈ univ, 0 ≤ π s * shortfall y I s := fun s _ =>
    mul_nonneg (hπ s) (le_max_right _ _)
  have hpos : 0 < π s0 * shortfall y I s0 :=
    mul_pos hs0 (lt_of_lt_of_le (by linarith) (le_max_left (I - y s0) 0))
  have : 0 < expect π (shortfall y I) := by
    unfold expect
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn (mem_univ s0))
  linarith

theorem expect_share (π y : S → ℝ) (θ : ℝ) : expect π (shareProvider θ y) = θ * expect π y := by
  unfold expect shareProvider
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem expect_nonneg (π y : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hy : ∀ s, 0 ≤ y s) :
    0 ≤ expect π y :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hπ s) (hy s)

/-- **Ownership finance funds the project exactly when expected output covers it.** -/
theorem share_funds_iff (π y : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hy : ∀ s, 0 ≤ y s) (I : ℝ) :
    (∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ I ≤ expect π (shareProvider θ y)) ↔ I ≤ expect π y := by
  have hE := expect_nonneg π y hπ hy
  constructor
  · rintro ⟨θ, -, hθ1, hI⟩
    rw [expect_share] at hI
    nlinarith
  · intro hI
    exact ⟨1, zero_le_one, le_rfl, by rw [expect_share, one_mul]; exact hI⟩

/-- **The fair share returns exactly the principal.** -/
theorem fair_share (π y : S → ℝ) (I : ℝ) (hE : 0 < expect π y) (hI : 0 ≤ I)
    (hIE : I ≤ expect π y) :
    0 ≤ fairShare π y I ∧ fairShare π y I ≤ 1 ∧
      expect π (shareProvider (fairShare π y I) y) = I := by
  unfold fairShare
  refine ⟨div_nonneg hI hE.le, (div_le_one hE).2 hIE, ?_⟩
  rw [expect_share]
  field_simp

/-- Under cover the loan returns the principal in expectation. -/
theorem expect_dpay_cover (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (y : S → ℝ)
    (I : ℝ) (hcov : ∀ s, 0 < π s → I ≤ y s) : expect π (dpay y I) = I := by
  have h := shortfall_identity π y hπ1 I
  have hz : expect π (shortfall y I) = 0 := by
    unfold expect
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases (hπ s).lt_or_eq with hs | hs
    · have : shortfall y I s = 0 := by
        unfold shortfall; exact max_eq_right (by linarith [hcov s hs])
      rw [this, mul_zero]
    · rw [← hs, zero_mul]
  linarith

theorem expect_sub (π f g : S → ℝ) : expect π (fun s => f s - g s) = expect π f - expect π g := by
  unfold expect
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- **Neutrality under cover.** Both contracts give the provider `I` and the owner `E y - I`. -/
theorem neutral_under_cover (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (y : S → ℝ)
    (I : ℝ) (hcov : ∀ s, 0 < π s → I ≤ y s) (hE : 0 < expect π y) :
    expect π (dpay y I) = I ∧ expect π (shareProvider (fairShare π y I) y) = I ∧
      expect π (ownerQard y I) = expect π y - I ∧
      expect π (shareOwner (fairShare π y I) y) = expect π y - I := by
  have h1 := expect_dpay_cover π hπ hπ1 y I hcov
  have h2 : expect π (shareProvider (fairShare π y I) y) = I := by
    rw [expect_share]; unfold fairShare; field_simp
  refine ⟨h1, h2, ?_, ?_⟩
  · have := expect_sub π y (dpay y I)
    unfold ownerQard
    rw [this, h1]
  · have hsplit : shareOwner (fairShare π y I) y =
        fun s => y s - shareProvider (fairShare π y I) y s := by
      funext s; unfold shareOwner shareProvider; ring
    rw [hsplit, expect_sub, h2]

omit [Fintype S] in
/-- **Under cover the provider bears no risk.** -/
theorem lender_riskless (π y : S → ℝ) (I : ℝ) (hcov : ∀ s, 0 < π s → I ≤ y s) (s s' : S)
    (hs : 0 < π s) (hs' : 0 < π s') : dpay y I s = dpay y I s' := by
  rw [(repaid_iff y I s).2 (hcov s hs), (repaid_iff y I s').2 (hcov s' hs')]

omit [Fintype S] in
/-- **Under cover the owner bears the whole spread.** -/
theorem owner_bears_qard (π y : S → ℝ) (I : ℝ) (hcov : ∀ s, 0 < π s → I ≤ y s) (s s' : S)
    (hs : 0 < π s) (hs' : 0 < π s') : ownerQard y I s - ownerQard y I s' = y s - y s' := by
  unfold ownerQard
  rw [lender_riskless π y I hcov s s' hs hs']
  ring

omit [Fintype S] in
/-- **Ownership finance splits the spread by shares.** -/
theorem share_spread (θ : ℝ) (y : S → ℝ) (s s' : S) :
    shareProvider θ y s - shareProvider θ y s' = θ * (y s - y s') ∧
      shareOwner θ y s - shareOwner θ y s' = (1 - θ) * (y s - y s') := by
  unfold shareProvider shareOwner
  constructor <;> ring

omit [Fintype S] in
/-- With a positive share the provider's receipt varies with output. -/
theorem share_provider_varies (θ : ℝ) (hθ : 0 < θ) (y : S → ℝ) (s s' : S) (hy : y s ≠ y s') :
    shareProvider θ y s ≠ shareProvider θ y s' := by
  intro h
  have := (share_spread θ y s s').1
  rw [h, sub_self] at this
  rcases mul_eq_zero.1 this.symm with h0 | h0
  · exact hθ.ne' h0
  · exact hy (sub_eq_zero.1 h0)

/-- **The funding gap.** Expected output covers the principal, output in one state does not:
ownership finance funds the project, no interest-free contract does. -/
theorem funding_gap (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ) (hc : 0 ≤ c)
    (y : S → ℝ) (hy : ∀ s, 0 ≤ y s) (I : ℝ) (hrisk : ∃ s, 0 < π s ∧ y s < I)
    (hIE : I ≤ expect π y) :
    (∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ I ≤ expect π (shareProvider θ y)) ∧
      ∀ (r : S → ℝ) (V : Finset S), LL y r → (∀ s, r s ≤ I) → lnet π c r V < I := by
  refine ⟨(share_funds_iff π y hπ hy I).2 hIE, fun r V hLL hcap => ?_⟩
  by_contra hn
  obtain ⟨s, hs, hys⟩ := hrisk
  have := (((interest_free_bound π hπ hπ1 c hc I y r V hLL hcap).2 (not_lt.1 hn)).1 s hs).2
  linarith

/-! ### The two-state example -/

/-- Equal weights. -/
def exπ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Output `0` or `4`. -/
def exy : Fin 2 → ℝ := ![0, 4]

/-- **Example.** With principal `1` the loan returns `1/2`, the fair share `1/2` returns `1`. -/
theorem example_gap :
    expect exπ (dpay exy 1) = 1 / 2 ∧ fairShare exπ exy 1 = 1 / 2 ∧
      expect exπ (shareProvider (fairShare exπ exy 1) exy) = 1 := by
  have hE : expect exπ exy = 2 := by
    simp [expect, exπ, exy, Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [expect, dpay, exπ, exy, Fin.sum_univ_two]
  · rw [fairShare, hE]
  · rw [expect_share, fairShare, hE]; norm_num

/-! ### Bridge to Stage 900 -/

open NoArbitrageIssue CashLimitedIssue in
/-- **Who supplies Stage 900's credit.** The least credit `B*` sets the price at `p*` with no
transfer, and a provider repaid from output breaks even exactly when output covers `B*`. -/
theorem bidder_credit_funded (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) (c : ℝ) (hc : 0 ≤ c) (y : S → ℝ)
    (hy : ∀ s, 0 ≤ y s) :
    let B := max 0 (lam * γ * pstar V0 γ lam - C)
    (cashPrice V0 γ lam (C + B) = pstar V0 γ lam ∧
      buyerGain V0 γ lam (cashPrice V0 γ lam (C + B)) = 0) ∧
      (B ≤ lnet π c (dpay y B) (dver y B) ↔ ∀ s, 0 < π s → B ≤ y s) := by
  intro B
  exact ⟨CreditClosesGap.credit_closes V0 γ lam C B hγ hl hl1
      (CreditClosesGap.min_credit_suffices V0 γ lam C),
    qard_funds_iff π hπ hπ1 c hc y B hy (CreditClosesGap.min_credit_nonneg V0 γ lam C)⟩

end FundingProvider

end

#print axioms FundingProvider.repay_split
#print axioms FundingProvider.repaid_iff
#print axioms FundingProvider.gap_pointwise
#print axioms FundingProvider.shortfall_identity
#print axioms FundingProvider.qard_funds_iff
#print axioms FundingProvider.provider_loss_pos
#print axioms FundingProvider.expect_share
#print axioms FundingProvider.share_funds_iff
#print axioms FundingProvider.fair_share
#print axioms FundingProvider.expect_dpay_cover
#print axioms FundingProvider.neutral_under_cover
#print axioms FundingProvider.lender_riskless
#print axioms FundingProvider.owner_bears_qard
#print axioms FundingProvider.share_spread
#print axioms FundingProvider.share_provider_varies
#print axioms FundingProvider.funding_gap
#print axioms FundingProvider.example_gap
#print axioms FundingProvider.bidder_credit_funded
