/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstrainedShares
import VotedOwnership
import OwnerWeights
import ComputeOwnershipDistribution
import HouseholdBestResponseCorrespondence
import CRRAComputeHouseholds
import EndogenousIncomeExpenditureSaving
import FundingPortfolioAndGoodsClosure
import GovernanceFeedbackAndAmendment
import EndogenousDateConsistency
import DynamicComputeEquilibriumState
import ManySaverInvariant
import UnequalPatienceComputeGE
import UnequalPatienceComputeVoting
import GovernedEconomy
import EndogenousComputeSubscriptions

/-!
# Ownership share map (Stage 1257)

Milestone 2, who owns what, opens by stating the one share
successor the joined Wave A economy runs. Three successor
equations coexisted: Stage 1237 `StepWith` at supplied weights
`par.κ` and an uncapped vote, Stage 1253 `lamUsed` at capped
weights with bare `issue` and no saving step, and Stage 1254
domain preservation proved for `StepWith` only. The issuance rate
`γi` was derived nowhere in Stages 1248–1255, and `par.κ` was
disconnected from derived saving: Stage 1249
`saving_weights_not_identified` left `par.κ = par.βi` as a
modelling choice. This stage defines no new dynamics. The
successor is Stage 909 `ConstrainedShares.stepK` at named
arguments — saving weights derived from household choice, the
Stage 1253 capped voted rule, and an issuance rate defined from
Stage 1251 funding — and the regressions to the three earlier
successors are theorems under named conditions.

**Weights, derived with the identification named.** Log case
`weightsOf par i = par.βi i`: at `σ = 1` the Stage 1240 saving
best response is the singleton `{par.βi i}`, optimal saving
carries the fraction `par.βi i` of wealth (Stage 882
`saving_is_patience`, `share_step`; Stage 1122
`owner_saving_shares`), and one step of wealth shares is
`saveStep (weightsOf par)`. Identification with `StepWith`'s
`par.κ` holds only under the named hypothesis
`par.κ = weightsOf par`, adopted explicitly here as Stage 1249's
modelling choice and recorded wherever used. CRRA case
`weightsCRRA par i = (par.βi i) ^ (1 / par.σ)`: at common
curvature and return the Stage 1178 saving share factors as a
common return factor times `weightsCRRA`, the factor cancels in
`saveStep` (Stage 1122 `saveStep_smul`), ordering by patience is
preserved and ratios are changed. Stage 1249
`marginalSavingRate` is not used as weights: it is zero in the
binding no-borrowing region, violating the positive-weights
hypotheses of the simplex and domain results. Saving amounts
(income-proportional, Stage 1249) and share weights
(share-proportional) remain distinct objects; where labour
income breaks pure multiplicativity is a NEGATIVE below, not
papered over.

**Issuance rate, defined.** `gammaIOf ph funds alloc Kc` is the
Stage 1251 residual compute investment `invCOf ph funds alloc`
per unit of compute stock. Non-negativity is derived from the
Stage 1251 funding bounds; `gammaIOf = 0` exactly when the goods
allocation exhausts funds. A positive lower bound is not
claimed: investment can be zero, and stages needing
`γi ≥ γmin > 0` must carry it as a named domain condition.

**Results.**

* `weights_derived_log`: at `σ = 1`, saving best response,
  optimal carry, wealth-share step and successor identity, with
  the Stage 1144 fair-issue price leg for the financing of
  pro-rata purchase.
* `weights_derived_crra`: common-return factorisation of the
  Stage 1178 saving share, cancellation in `saveStep`, successor
  identity, patience ordering preserved.
* `gammaI_defined`: issuance rate non-negative from funding,
  zero exactly at exhausted funds; `gammaI_ctxOf` reads the
  numerator off the Stage 1255 derived context.
* `successor_simplex_floor`: simplex preserved (Stage 985
  `step_simplex`), equal-part floor (Stage 882
  `equal_part_floor`), floor positive exactly when issuance is
  positive and the rule is not full pro rata, positivity then
  created at every type.
* `regression_stepWith`: under `par.κ = weightsOf par`, matching
  issuance rate and vote agreement, the successor is the
  Stage 1237 `StepWith` successor, so Stage 1254 preservation
  applies; `lamUsed_agreement` gives vote agreement when the
  constitution's low rule is the parameter's and the cap does
  not bind. `vote_cap_changes_rule` (NEGATIVE exhibit): at
  shares `(3/5, 1/5, 1/5)` a binding cap flips the voted rule
  from `1` to `1/2`, so without vote agreement the successors
  genuinely differ.
* `regression_bare_issue`: Stage 1253's bare-`issue` successor
  equals the share successor exactly when the saving step is
  the identity, characterised pointwise; equal weights are
  sufficient; in general they differ, exhibited.
* `labour_income_breaks_multiplicativity` (NEGATIVE): Stage 1249
  income is affine in shares — wage and dividend income plus
  `x i * (D / par.μ i)` — and no positive weights make
  amount-shares equal `saveStep w x` at all positive simplex
  shares when wage income is positive and heterogeneous,
  exhibited on `Fin 2`. The share map is exact for the
  ownership-claims leg; the income leg enters through the
  distribution and expenditure margins of Stages 1249/1251,
  not through weights.
* `pro_rata_unfinanceable` (NEGATIVE): pro-rata issuance
  purchase at the fair price can exceed a type's saving, so
  the `issue` allocation is a rule, not a budget-derived
  choice, in that region; subscription clearing (Stage 1207)
  is the financed alternative, cited in exact form.
* `share_map_regressions`: Stage 1181 `share_dynamics` step at
  `weightsOf`, Stage 1228 `patience_path` step with the rule
  identified as `lamUsed` under a non-binding cap, Stage 1122
  `kappa_pinned` uniqueness of weights up to scale, Stage 1249
  rescaling invariance.
* `share_map_witness`: non-vacuity. `Fin 2` types with
  patience `(1/2, 5/6)`, masses `(1/2, 1/2)`, equal shares,
  constitution low rule `1/2` and vote cap `1`, issuance rate
  `1/4` from explicit funding: parameter validity, simplex,
  computed rule `lamUsed = 1`, successor `(3/8, 5/8)` — the
  saving step visibly moves shares — the `par.κ` identification
  and vote agreement both holding, and a `σ = 2` companion
  where CRRA weights order as patience and differ from log
  weights. Every hypothesis of `weights_derived_log` and of
  the `regression_stepWith` conditions holds at this instance.

**Built on.** Stage 882 `VotedOwnership` (`issue`, `share_step`,
`saving_is_patience`, `equal_part_floor`, `equal_part_positive`,
`votedRule`), Stage 909 `ConstrainedShares` (`saveStep`,
`stepK`), Stage 985 `ManySaverInvariant` (`step_simplex`),
Stage 1122 `OwnerWeights` (`owner_saving_shares`,
`saveStep_smul`, `kappa_pinned`), Stage 1127 `GovernedEconomy`
(`equal_weights_keep`), Stage 1144
`ComputeOwnershipDistribution` (`fair_issue`), Stage 1178
`CRRAComputeHouseholds` (`savingShare`), Stage 1181
`UnequalPatienceComputeGE` (`sharePath`, `share_dynamics`),
Stage 1207 `EndogenousComputeSubscriptions`
(`subscription_clearing_exists`), Stage 1228
`UnequalPatienceComputeVoting` (`patience_path`), Stage 1237
`DynamicComputeEquilibriumState` (`StepWith`, parameters),
Stage 1240 `HouseholdBestResponseCorrespondence` (`savingBR`),
Stage 1249 `EndogenousIncomeExpenditureSaving` (`incomeOf`,
`saving_weights_not_identified`), Stage 1251
`FundingPortfolioAndGoodsClosure` (`fundsOf`, `invCOf`,
`funding_by_construction`), Stage 1253
`GovernanceFeedbackAndAmendment` (`lamUsed`), Stage 1255
`EndogenousDateConsistency` (`ctxOf`, `savingsAt`).

**Status: PARTIAL.** Identification and assembly stage: the map
is Stage 909's, the limits are Stages 885/992/1181/1228
content, and the new content is the derivation of weights and
issuance rate, the CRRA weights, the three-successor
reconciliation and the two NEGATIVEs. Supplied throughout:
constitution and menu, agenda and payoff channels (Stage 1253),
identity assignment behind the vote cap (Stage 1231), prices
and returns at each date, successor adequacy (Stage 1254), and
the `par.κ = par.βi` identification where used. Draft, not yet
compiled; CI is the first compiler. Manifest, lakefile and
axiom-log entries follow CI confirmation.

**Not claimed.** A fourth share dynamics; that saving amounts
are share-proportional under labour income (refuted below);
that pro-rata purchase is always financeable from saving
(refuted below); a positive lower bound on the issuance rate;
equal-patience or unequal-patience limits (Stages 1258/1259);
governance inside the loop (Milestone 3); any number about a
real economy.
-/

noncomputable section

namespace OwnershipShareMap

open Finset
open scoped Classical
open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]

/-- Log saving weights: patience by type. Derived in
`weights_derived_log`; identified with `StepWith`'s `par.κ`
only under the named hypothesis `par.κ = weightsOf par`. -/
def weightsOf (par : ComputeEquilibriumParams I κ J) : I → ℝ :=
  fun i => par.βi i

#print axioms OwnershipShareMap.weightsOf

/-- CRRA saving weights at common curvature `par.σ`: patience
to the power `1 / par.σ`. The common return factor of the
Stage 1178 saving share cancels in `saveStep`, proved in
`weights_derived_crra`. -/
def weightsCRRA (par : ComputeEquilibriumParams I κ J) : I → ℝ :=
  fun i => (par.βi i) ^ (1 / par.σ)

#print axioms OwnershipShareMap.weightsCRRA

/-- Issuance rate defined from funding: Stage 1251 residual
compute investment per unit of compute stock. Numerator fields
are the Stage 1255 context's funds and goods allocation, read
off in `gammaI_ctxOf`. -/
def gammaIOf (ph funds alloc Kc : ℝ) : ℝ :=
  FundingPortfolioAndGoodsClosure.invCOf ph funds alloc / Kc

#print axioms OwnershipShareMap.gammaIOf

/-- The one share successor of the joined economy: Stage 909
`stepK` at the derived log weights and the Stage 1253 capped
voted rule. No new dynamics is defined; regressions to the
earlier successors are theorems below. -/
def shareSuccessor (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ) : I → ℝ :=
  ConstrainedShares.stepK γi
    (GovernanceFeedbackAndAmendment.lamUsed c x) (weightsOf par) x

#print axioms OwnershipShareMap.shareSuccessor

/-- The CRRA share successor: `stepK` at `weightsCRRA` and the
same capped voted rule. -/
def shareSuccessorCRRA (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ) : I → ℝ :=
  ConstrainedShares.stepK γi
    (GovernanceFeedbackAndAmendment.lamUsed c x)
    (weightsCRRA par) x

#print axioms OwnershipShareMap.shareSuccessorCRRA

omit [DecidableEq I] [Nonempty I] in
/-- The used rule lies in `[0, 1]` under governance ranges: it
is the constitution's low rule or full pro rata. -/
theorem lamUsed_mem_Icc
    (c : ComputeConstitutionalAmendments.Constitution)
    (x : I → ℝ) (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1) :
    0 ≤ GovernanceFeedbackAndAmendment.lamUsed c x ∧
      GovernanceFeedbackAndAmendment.lamUsed c x ≤ 1 := by
  unfold GovernanceFeedbackAndAmendment.lamUsed
    VotedOwnership.votedRule
  split_ifs with h
  · exact ⟨hlo0, hlo1⟩
  · exact ⟨zero_le_one, le_refl 1⟩

#print axioms OwnershipShareMap.lamUsed_mem_Icc

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Log weights derived.** At `σ = 1` the Stage 1240 saving
best response at patience `par.βi i` and any positive return is
the singleton `{par.βi i}`; optimal saving carries that
fraction of wealth; wealth shares after one step at a common
return are `saveStep (weightsOf par)` of current shares
(Stage 882 `share_step`, Stage 1122 `owner_saving_shares`);
issuance at the used rule then gives `shareSuccessor`. The
financing price leg is Stage 1144 `fair_issue`: at full sale
the no-arbitrage price is firm value and pro-rata purchase
preserves the share — where purchase cost exceeds saving is
the NEGATIVE `pro_rata_unfinanceable`, not assumed away.
Supplied: return, constitution, issuance rate, wealth split. -/
theorem weights_derived_log (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par) (hσ : par.σ = 1) (R : ℝ) (hR : 0 < R)
    (W : I → ℝ) (hW : ∀ i, 0 < W i)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (hγi : 0 ≤ γi) :
    (∀ i, HouseholdBestResponseCorrespondence.savingBR par.σ
        (par.βi i) R = {par.βi i}) ∧
    (∀ (i : I) (w : ℝ), w - (1 - par.βi i) * w = par.βi i * w) ∧
    (∀ i, VotedOwnership.shareOf
        (fun k => R * (par.βi k * W k)) i
      = ConstrainedShares.saveStep (weightsOf par)
          (VotedOwnership.shareOf W) i) ∧
    (∀ (i : I) (w : ℝ), w ≠ 0 →
      par.βi i * (VotedOwnership.shareOf W i * w)
          / ∑ j, par.βi j * (VotedOwnership.shareOf W j * w)
        = ConstrainedShares.saveStep (weightsOf par)
            (VotedOwnership.shareOf W) i) ∧
    VotedOwnership.issue γi
        (GovernanceFeedbackAndAmendment.lamUsed c
          (VotedOwnership.shareOf W))
        (fun k => VotedOwnership.shareOf
          (fun j => R * (par.βi j * W j)) k)
      = shareSuccessor par c γi (VotedOwnership.shareOf W) ∧
    (∀ (V0 s : ℝ),
      NoArbitrageIssue.pstar V0 γi 1 = V0 ∧
        s / (1 + γi) * (V0 + V0 * 1 * γi) = s * V0 ∧
        (s + s * γi) / (1 + γi) = s) := by
  have hshare : ∀ i, VotedOwnership.shareOf
        (fun k => R * (par.βi k * W k)) i
      = ConstrainedShares.saveStep (weightsOf par)
          (VotedOwnership.shareOf W) i := by
    intro i
    rw [VotedOwnership.share_step par.βi R W hR V.hβi hW i]
    rfl
  refine ⟨fun i => ?_, fun i w =>
    VotedOwnership.saving_is_patience (par.βi i) w, hshare,
    fun i w hw =>
      OwnerWeights.owner_saving_shares par.βi
        (VotedOwnership.shareOf W) hw i, ?_, fun V0 s =>
      ComputeOwnershipDistribution.fair_issue hγi⟩
  · unfold HouseholdBestResponseCorrespondence.savingBR
      CRRAComputeHouseholds.savingShare
    rw [hσ]
    simp
  · unfold shareSuccessor ConstrainedShares.stepK
    congr 1
    funext k
    exact hshare k

#print axioms OwnershipShareMap.weights_derived_log

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- **CRRA weights derived.** At common curvature and return,
the Stage 1178 saving share factors as the common return factor
`R ^ ((1 - par.σ) / par.σ)` times `weightsCRRA`; the factor
cancels in `saveStep` (Stage 1122 `saveStep_smul`), so saving
at best-response shares and issuance at the used rule give
`shareSuccessorCRRA`. Patience ordering is preserved; ratios
differ from the log case whenever curvature differs from one,
exhibited in the witness. New content: nothing in the base
links `savingShare` to `saveStep`. -/
theorem weights_derived_crra (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par) (R : ℝ) (hR : 0 < R)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ) :
    (∀ i, CRRAComputeHouseholds.savingShare par.σ (par.βi i) R
      = R ^ ((1 - par.σ) / par.σ) * weightsCRRA par i) ∧
    ConstrainedShares.saveStep
        (fun i => CRRAComputeHouseholds.savingShare par.σ
          (par.βi i) R) x
      = ConstrainedShares.saveStep (weightsCRRA par) x ∧
    VotedOwnership.issue γi
        (GovernanceFeedbackAndAmendment.lamUsed c x)
        (ConstrainedShares.saveStep
          (fun i => CRRAComputeHouseholds.savingShare par.σ
            (par.βi i) R) x)
      = shareSuccessorCRRA par c γi x ∧
    (∀ i, 0 < weightsCRRA par i) ∧
    (∀ i j, par.βi i < par.βi j →
      weightsCRRA par i < weightsCRRA par j) := by
  have hfactor : ∀ i,
      CRRAComputeHouseholds.savingShare par.σ (par.βi i) R
        = R ^ ((1 - par.σ) / par.σ) * weightsCRRA par i := by
    intro i
    unfold CRRAComputeHouseholds.savingShare weightsCRRA
    rw [Real.mul_rpow (V.hβi i).le (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le,
      show (1 - par.σ) * (1 / par.σ) = (1 - par.σ) / par.σ by
        ring, mul_comm]
  have hstep : ConstrainedShares.saveStep
        (fun i => CRRAComputeHouseholds.savingShare par.σ
          (par.βi i) R) x
      = ConstrainedShares.saveStep (weightsCRRA par) x := by
    have hfun : (fun i => CRRAComputeHouseholds.savingShare
          par.σ (par.βi i) R)
        = fun i => R ^ ((1 - par.σ) / par.σ)
            * weightsCRRA par i :=
      funext hfactor
    rw [hfun]
    exact OwnerWeights.saveStep_smul (weightsCRRA par) x
      (Real.rpow_pos_of_pos hR _).ne'
  refine ⟨hfactor, hstep, ?_,
    fun i => Real.rpow_pos_of_pos (V.hβi i) _,
    fun i j hij => Real.rpow_lt_rpow (V.hβi i).le hij
      (div_pos one_pos V.hσ)⟩
  unfold shareSuccessorCRRA ConstrainedShares.stepK
  rw [hstep]

#print axioms OwnershipShareMap.weights_derived_crra

/-- **Issuance rate defined from funding.** Under the Stage 1251
funding bounds the defined rate is non-negative, and it is zero
exactly when the goods allocation exhausts funds. No positive
lower bound is claimed. -/
theorem gammaI_defined (ph savings retained alloc Kc : ℝ)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained) (hph : 0 < ph)
    (halloc : alloc ∈
      HouseholdBestResponseCorrespondence.portfolioBR 0 0
        (FundingPortfolioAndGoodsClosure.fundsOf savings
          retained))
    (hKc : 0 < Kc) :
    0 ≤ gammaIOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings
          retained) alloc Kc ∧
    (gammaIOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings
          retained) alloc Kc = 0
      ↔ alloc = FundingPortfolioAndGoodsClosure.fundsOf savings
          retained) := by
  obtain ⟨-, -, -, -, -, -, hinv, -⟩ :=
    FundingPortfolioAndGoodsClosure.funding_by_construction
      savings retained alloc 0 0 ph hsav hret hph halloc
  refine ⟨div_nonneg hinv hKc.le, ?_⟩
  have hzero : gammaIOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings
          retained) alloc Kc = 0
      ↔ FundingPortfolioAndGoodsClosure.fundsOf savings retained
          - alloc = 0 := by
    unfold gammaIOf FundingPortfolioAndGoodsClosure.invCOf
    rw [div_eq_zero_iff, div_eq_zero_iff]
    simp [hKc.ne', hph.ne']
  rw [hzero]
  constructor
  · intro h
    exact (sub_eq_zero.1 h).symm
  · intro h
    rw [h, sub_self]

#print axioms OwnershipShareMap.gammaI_defined

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- The issuance-rate numerator read off the Stage 1255 derived
context: funds are saving plus retained at the derived
selection, so the defined rate at context fields is the rate at
Stage 1251 funding fields. -/
theorem gammaI_ctxOf [Nonempty J] (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : EndogenousDateConsistency.DerivedSelection J) :
    gammaIOf par.ph
        (EndogenousDateConsistency.ctxOf par s sel).funds
        sel.alloc s.Kc
      = gammaIOf par.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (EndogenousDateConsistency.savingsAt par s sel)
            sel.retained) sel.alloc s.Kc :=
  rfl

#print axioms OwnershipShareMap.gammaI_ctxOf

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Simplex and floor.** The successor stays on the simplex
(Stage 985 `step_simplex` at the derived weights), every share
is at least the equal-part floor (Stage 882
`equal_part_floor`), the floor is positive exactly when
issuance is positive and the used rule is not full pro rata,
and in that region positivity is created at every type
(Stage 882 `equal_part_positive`). Citation assembly, labelled
as such. -/
theorem successor_simplex_floor
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex (shareSuccessor par c γi x) ∧
    (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * γi
          / (Fintype.card I : ℝ) / (1 + γi)
        ≤ shareSuccessor par c γi x i) ∧
    ((0 < (1 - GovernanceFeedbackAndAmendment.lamUsed c x) * γi
          / (Fintype.card I : ℝ) / (1 + γi))
      ↔ 0 < γi
        ∧ GovernanceFeedbackAndAmendment.lamUsed c x < 1) ∧
    (0 < γi → GovernanceFeedbackAndAmendment.lamUsed c x < 1 →
      ∀ i, 0 < shareSuccessor par c γi x i) := by
  have hlam := lamUsed_mem_Icc c x hlo0 hlo1
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have h1γ : (0 : ℝ) < 1 + γi := by linarith
  have hsave_nn : ∀ i, 0 ≤ ConstrainedShares.saveStep
      (weightsOf par) x i :=
    ConstrainedShares.saveStep_nonneg (weightsOf par) x
      (fun i => (V.hβi i).le) hx.1
  refine ⟨ManySaverInvariant.step_simplex γi
      (GovernanceFeedbackAndAmendment.lamUsed c x)
      (weightsOf par) x hγi hlam.1 hlam.2 V.hβi hx,
    fun i => VotedOwnership.equal_part_floor γi
      (GovernanceFeedbackAndAmendment.lamUsed c x)
      (ConstrainedShares.saveStep (weightsOf par) x) hγi hlam.1
      hsave_nn i, ?_,
    fun hγi_pos hlam_lt i =>
      VotedOwnership.equal_part_positive γi
        (GovernanceFeedbackAndAmendment.lamUsed c x)
        (ConstrainedShares.saveStep (weightsOf par) x) hγi_pos
        hlam.1 hlam_lt hsave_nn i⟩
  rw [div_pos_iff_of_pos_right h1γ,
    div_pos_iff_of_pos_right hcard]
  constructor
  · intro h
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, by linarith⟩
    · exact absurd h2 (not_lt.2 hγi)
  · rintro ⟨h1, h2⟩
    exact mul_pos (by linarith) h1

#print axioms OwnershipShareMap.successor_simplex_floor

omit [DecidableEq I] [Nonempty I] in
/-- **Vote agreement under a non-binding cap.** When the
constitution's low rule is the parameter's and the vote cap is
at least one, capped weights at simplex shares are the shares,
so the Stage 1253 used rule is the Stage 1237 uncapped retaken
vote. -/
theorem lamUsed_eq_votedRule
    (c : ComputeConstitutionalAmendments.Constitution)
    (hcap : 1 ≤ c.voteCap)
    (x : I → ℝ) (hx : VotedOwnership.Simplex x) :
    GovernanceFeedbackAndAmendment.lamUsed c x
      = VotedOwnership.votedRule c.lo x x := by
  have hcapped :
      DynamicOwnershipVoteCaps.cappedWeights c.voteCap x = x := by
    funext i
    unfold DynamicOwnershipVoteCaps.cappedWeights
      UnilateralControl.capped
    apply min_eq_left
    have hxi : x i ≤ 1 := by
      have hle := Finset.single_le_sum (f := x)
        (fun j _ => hx.1 j) (Finset.mem_univ i)
      rwa [hx.2] at hle
    linarith
  unfold GovernanceFeedbackAndAmendment.lamUsed
  rw [hcapped]

#print axioms OwnershipShareMap.lamUsed_eq_votedRule

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Vote agreement with the parameter's low rule, when the
constitution's low rule is the parameter's. -/
theorem lamUsed_agreement (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo : c.lo = par.lo) (hcap : 1 ≤ c.voteCap)
    (x : I → ℝ) (hx : VotedOwnership.Simplex x) :
    GovernanceFeedbackAndAmendment.lamUsed c x
      = VotedOwnership.votedRule par.lo x x := by
  rw [lamUsed_eq_votedRule c hcap x hx, hlo]

#print axioms OwnershipShareMap.lamUsed_agreement

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- **Regression to `StepWith`.** Under the named identification
`par.κ = weightsOf par` (Stage 1249's modelling choice, adopted
explicitly), matching issuance rate and vote agreement, the
share successor is the Stage 1237 `StepWith` successor; Stage
1254 domain preservation, proved for `StepWith`, then applies
to the joined successor. Without vote agreement the successors
differ: `vote_cap_changes_rule`. -/
theorem regression_stepWith (par : ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ)
    (sel : DynamicComputeEquilibriumState.Selection)
    (s s' : DynamicComputeEquilibriumState.DynamicState I P)
    (hκ : par.κ = weightsOf par) (hγi : sel.γi = γi)
    (hlam : sel.lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed c x)
    (hx : s.x = x)
    (hstep : DynamicComputeEquilibriumState.StepWith par sel s s') :
    s'.x = shareSuccessor par c γi x := by
  rw [hstep.2.2.2.1, hγi, hlam, hκ, hx]
  rfl

#print axioms OwnershipShareMap.regression_stepWith

/-- **NEGATIVE exhibit: a binding cap changes the rule.** At
shares `(3/5, 1/5, 1/5)` the uncapped share-weighted vote
picks full pro rata (Stage 882 `share_weighted_freezes`), but
a vote cap of `1/4` cuts the large holder's weight below the
combined weight below the mean, and the Stage 1253 used rule
is the low rule `1/2`. The issued successors differ, so vote
agreement in `regression_stepWith` cannot be dropped. -/
theorem vote_cap_changes_rule :
    ∃ c : ComputeConstitutionalAmendments.Constitution,
      c.lo = 1 / 2 ∧
      GovernanceFeedbackAndAmendment.lamUsed c
          VotedOwnership.ex = 1 / 2 ∧
      VotedOwnership.votedRule (1 / 2) VotedOwnership.ex
          VotedOwnership.ex = 1 ∧
      VotedOwnership.issue 1
          (GovernanceFeedbackAndAmendment.lamUsed c
            VotedOwnership.ex) VotedOwnership.ex
        ≠ VotedOwnership.issue 1 1 VotedOwnership.ex := by
  have hcapped : DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
        VotedOwnership.ex = ![1 / 4, 1 / 5, 1 / 5] := by
    funext i
    fin_cases i <;>
      norm_num [DynamicOwnershipVoteCaps.cappedWeights,
        UnilateralControl.capped, VotedOwnership.ex]
  have hab : VotedOwnership.above ![1 / 4, 1 / 5, 1 / 5]
        VotedOwnership.ex
      < VotedOwnership.below ![1 / 4, 1 / 5, 1 / 5]
          VotedOwnership.ex := by
    unfold VotedOwnership.above VotedOwnership.below
      VotedOwnership.ex
    simp only [Finset.sum_filter, Fin.sum_univ_three,
      Fintype.card_fin]
    norm_num
  have hlam : GovernanceFeedbackAndAmendment.lamUsed
        (⟨1 / 2, 1 / 2, 2 / 3, 1 / 4, 0, 0, 0, 0⟩ :
          ComputeConstitutionalAmendments.Constitution)
        VotedOwnership.ex = 1 / 2 := by
    show (if VotedOwnership.above
          (DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
            VotedOwnership.ex) VotedOwnership.ex
        < VotedOwnership.below
          (DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
            VotedOwnership.ex) VotedOwnership.ex
      then (1 / 2 : ℝ) else 1) = 1 / 2
    rw [hcapped, ite_eq_left hab]
  refine ⟨⟨1 / 2, 1 / 2, 2 / 3, 1 / 4, 0, 0, 0, 0⟩, rfl, hlam,
    ?_, ?_⟩
  · unfold VotedOwnership.votedRule
    rw [ite_eq_right (not_lt.2 VotedOwnership.share_weighted_freezes.le)]
  · rw [hlam]
    intro h
    have h0 := congrFun h 0
    norm_num [VotedOwnership.issue, VotedOwnership.ex] at h0

#print axioms OwnershipShareMap.vote_cap_changes_rule

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Regression to bare issuance.** Stage 1253's successor
`issue γi (lamUsed c x) x` equals the share successor exactly
when the saving step is the identity, characterised pointwise
as `weightsOf par i * x i = x i * ∑ j, weightsOf par j * x j`.
Equal weights are sufficient (Stage 1127
`equal_weights_keep`); equal shares alone are not, and in
general the successors differ, exhibited at patience
`(1/2, 5/6)` and equal shares. -/
theorem regression_bare_issue
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    (VotedOwnership.issue γi
        (GovernanceFeedbackAndAmendment.lamUsed c x) x
      = shareSuccessor par c γi x
      ↔ ∀ i, weightsOf par i * x i
          = x i * ∑ j, weightsOf par j * x j) ∧
    ((∃ a : ℝ, a ≠ 0 ∧ weightsOf par = fun _ => a) →
      VotedOwnership.issue γi
          (GovernanceFeedbackAndAmendment.lamUsed c x) x
        = shareSuccessor par c γi x) ∧
    ConstrainedShares.stepK (1 / 4) (1 / 2) ![1 / 2, 5 / 6]
        ![1 / 2, 1 / 2]
      ≠ VotedOwnership.issue (1 / 4) (1 / 2) ![1 / 2, 1 / 2] := by
  have hlam := lamUsed_mem_Icc c x hlo0 hlo1
  have hcoeff : (0 : ℝ) < 1
      + GovernanceFeedbackAndAmendment.lamUsed c x * γi := by
    have h := mul_nonneg hlam.1 hγi
    linarith
  have hmass : (0 : ℝ) < ∑ j, weightsOf par j * x j :=
    ManySaverReduce.mass_pos (weightsOf par) x V.hβi hx
  have hsave_iff : ConstrainedShares.saveStep (weightsOf par) x
        = x
      ↔ ∀ i, weightsOf par i * x i
          = x i * ∑ j, weightsOf par j * x j := by
    constructor
    · intro h i
      have hi := congrFun h i
      unfold ConstrainedShares.saveStep at hi
      rw [div_eq_iff hmass.ne'] at hi
      exact hi
    · intro h
      funext i
      unfold ConstrainedShares.saveStep
      rw [h i]
      field_simp [hmass.ne']
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨a, ha, hw⟩ => ?_,
    ?_⟩
  · apply hsave_iff.1
    funext i
    have hi := congrFun h i
    have h1γ : (0 : ℝ) < 1 + γi := by linarith
    have key : (1 + GovernanceFeedbackAndAmendment.lamUsed c x
          * γi)
        * ConstrainedShares.saveStep (weightsOf par) x i
      = (1 + GovernanceFeedbackAndAmendment.lamUsed c x * γi)
          * x i := by
      have hi' := congrArg (fun y : ℝ => y * (1 + γi)) hi
      unfold shareSuccessor ConstrainedShares.stepK
        VotedOwnership.issue at hi'
      simp only [div_mul_cancel₀ _ h1γ.ne'] at hi'
      linarith [hi']
    exact mul_left_cancel₀ hcoeff.ne' key
  · unfold shareSuccessor ConstrainedShares.stepK
    rw [hsave_iff.2 h]
  · unfold shareSuccessor ConstrainedShares.stepK
    rw [hw, GovernedEconomy.equal_weights_keep ha hx]
  · intro h
    have h0 := congrFun h 0
    norm_num [ConstrainedShares.stepK, VotedOwnership.issue,
      ConstrainedShares.saveStep, Fin.sum_univ_two] at h0

#print axioms OwnershipShareMap.regression_bare_issue

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: labour income breaks multiplicativity.**
Stage 1249 income is affine in shares: wage income at chosen
hours plus dividend income, neither proportional to the share,
plus `x i * (D / par.μ i)`. No positive weights make
amount-shares equal `saveStep w x` at all positive simplex
shares when the non-share income part is positive and
heterogeneous: exhibited with non-share income `(1, 0)` and
share part coefficient one on `Fin 2`, where equal shares force
weight ratio `3` and shares `(3/4, 1/4)` force ratio `7 / 3`.
Hence the share map is exact for the ownership-claims leg and
the income leg enters through distribution and expenditure,
not through weights. Saving amounts and share weights are
distinct objects. -/
theorem labour_income_breaks_multiplicativity
    (par : ComputeEquilibriumParams I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (L C D : ℝ) :
    (∀ i, EndogenousIncomeExpenditureSaving.incomeOf par s L C D i
      = (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
            L C * EndogenousLabourAndHours.hoursOf par s L C i
          + EndogenousLabourAndHours.dividendIncome par s L C i)
        + s.x i * (D / par.μ i)) ∧
    (∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) →
      ¬ ∀ x : Fin 2 → ℝ, VotedOwnership.Simplex x →
        (∀ i, 0 < x i) → ∀ i,
          ConstrainedShares.saveStep w x i
            = (![1, 0] i + x i)
              / ∑ j, (![1, 0] j + x j)) := by
  refine ⟨fun i => by
    unfold EndogenousIncomeExpenditureSaving.incomeOf
      EndogenousIncomeExpenditureSaving.distShare
    ring, fun w hwpos hw => ?_⟩
  have ha : 0 < w 0 := hwpos 0
  have hb : 0 < w 1 := hwpos 1
  have hsimplex1 : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hsimplex2 : VotedOwnership.Simplex
      (![3 / 4, 1 / 4] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have h1 := hw ![1 / 2, 1 / 2] hsimplex1
    (fun i => by fin_cases i <;> norm_num) 0
  have h2 := hw ![3 / 4, 1 / 4] hsimplex2
    (fun i => by fin_cases i <;> norm_num) 0
  have hden1 : ∑ j, w j * (![1 / 2, 1 / 2] : Fin 2 → ℝ) j
      = (w 0 + w 1) / 2 := by
    norm_num [Fin.sum_univ_two]
    ring
  have hden2 : ∑ j, w j * (![3 / 4, 1 / 4] : Fin 2 → ℝ) j
      = (3 * w 0 + w 1) / 4 := by
    norm_num [Fin.sum_univ_two]
    ring
  have hrhs1 : ∑ j, ((![1, 0] : Fin 2 → ℝ) j
        + (![1 / 2, 1 / 2] : Fin 2 → ℝ) j) = 2 := by
    norm_num [Fin.sum_univ_two]
  have hrhs2 : ∑ j, ((![1, 0] : Fin 2 → ℝ) j
        + (![3 / 4, 1 / 4] : Fin 2 → ℝ) j) = 2 := by
    norm_num [Fin.sum_univ_two]
  unfold ConstrainedShares.saveStep at h1 h2
  rw [hden1, hrhs1] at h1
  rw [hden2, hrhs2] at h2
  have hd1 : (w 0 + w 1) / 2 ≠ 0 := ne_of_gt (by linarith)
  have hd2 : (3 * w 0 + w 1) / 4 ≠ 0 := ne_of_gt (by linarith)
  simp only [Matrix.cons_val_zero] at h1 h2
  field_simp at h1 h2
  linarith

#print axioms OwnershipShareMap.labour_income_breaks_multiplicativity

omit [DecidableEq I] [Nonempty I] in
/-- **NEGATIVE: pro-rata purchase can exceed saving.** At the
Stage 1144 fair price, keeping a share `s` through issuance
`γi` costs `s * γi * V0`; exhibited patience, income, share,
issuance and value where optimal saving `β * income` is below
that cost. The `issue` allocation is then a rule, not a
budget-derived choice. The financed alternative is Stage 1207
subscription clearing, cited in exact form: a clearing rate
exists exactly when the amount sought lies between retained
cash and retained plus aggregate saving. -/
theorem pro_rata_unfinanceable :
    (∃ β income s γi V0 : ℝ, 0 < β ∧ β < 1 ∧ 0 < income ∧
      0 < s ∧ 0 < γi ∧ 0 < V0 ∧ β * income < s * γi * V0 ∧
      NoArbitrageIssue.pstar V0 γi 1 = V0 ∧
      (s + s * γi) / (1 + γi) = s) ∧
    (∀ m : EndogenousComputeSubscriptions.SubscriptionMarket I,
      0 < ∑ i, m.saving i →
      ((∃ b, 0 ≤ b ∧ b ≤ 1 ∧
          EndogenousComputeSubscriptions.Clears
            ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
        ↔ m.retained ≤ m.sought
          ∧ m.sought ≤ m.retained + ∑ i, m.saving i)) := by
  refine ⟨⟨1 / 2, 1 / 8, 1 / 2, 1 / 4, 1, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    (ComputeOwnershipDistribution.fair_issue
      (γ := (1 / 4 : ℝ)) (s := (1 / 2 : ℝ)) (V0 := (1 : ℝ))
      (by norm_num)).1,
    (ComputeOwnershipDistribution.fair_issue
      (γ := (1 / 4 : ℝ)) (s := (1 / 2 : ℝ)) (V0 := (1 : ℝ))
      (by norm_num)).2.2⟩,
    fun m hm =>
      (EndogenousComputeSubscriptions.subscription_clearing_exists m hm).1⟩

#print axioms OwnershipShareMap.pro_rata_unfinanceable

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Regressions.** Stage 1181 `share_dynamics` step form at
the derived weights; Stage 1228 `patience_path` step with the
retaken-vote rule identified as `lamUsed` under a non-binding
cap; Stage 1122 `kappa_pinned` uniqueness of weights up to
scale at positive shares; Stage 1249 rescaling invariance.
The joined successor adds no dynamics to any of these. -/
theorem share_map_regressions
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1) (hcap : 1 ≤ c.voteCap)
    (γi : ℝ) (hγi : 0 ≤ γi) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0)
    (hx0pos : ∀ i, 0 < x0 i)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hs : VotedOwnership.Simplex s.x) :
    (∀ t i, UnequalPatienceComputeGE.sharePath γi
          (GovernanceFeedbackAndAmendment.lamUsed c x0)
          (weightsOf par) x0 (t + 1) i
        = VotedOwnership.issue γi
            (GovernanceFeedbackAndAmendment.lamUsed c x0)
            (ConstrainedShares.saveStep (weightsOf par)
              (UnequalPatienceComputeGE.sharePath γi
                (GovernanceFeedbackAndAmendment.lamUsed c x0)
                (weightsOf par) x0 t)) i) ∧
    (∀ t, RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated
            ⟨γi, c.lo, weightsOf par, x0⟩) (t + 1)
        = VotedOwnership.issue γi
            (GovernanceFeedbackAndAmendment.lamUsed c
              (RepeatedComputeIssuanceVoting.votePath
                (UnequalPatienceComputeVoting.toRepeated
                  ⟨γi, c.lo, weightsOf par, x0⟩) t))
            (ConstrainedShares.saveStep (weightsOf par)
              (RepeatedComputeIssuanceVoting.votePath
                (UnequalPatienceComputeVoting.toRepeated
                  ⟨γi, c.lo, weightsOf par, x0⟩) t))) ∧
    (∀ w : I → ℝ, (∀ i, 0 < w i) →
      (∀ i, ConstrainedShares.saveStep w x0 i
        = ConstrainedShares.saveStep (weightsOf par) x0 i) →
      ∃ a : ℝ, 0 < a ∧ ∀ i, w i = a * weightsOf par i) ∧
    (∀ (a : ℝ) (w : I → ℝ), a ≠ 0 →
      ConstrainedShares.saveStep (fun i => a * w i) s.x
        = ConstrainedShares.saveStep w s.x) := by
  have hlam := lamUsed_mem_Icc c x0 hlo0 hlo1
  have hpath := UnequalPatienceComputeVoting.patience_path
    ⟨γi, c.lo, weightsOf par, x0⟩ hγi hlo0 hlo1 V.hβi hx0
  refine ⟨fun t i =>
      (UnequalPatienceComputeGE.share_dynamics
        (β := weightsOf par) hγi hlam.1 hlam.2 V.hβi hx0).2.2
        t i,
    fun t => ?_,
    fun w hw hstep =>
      OwnerWeights.kappa_pinned hw V.hβi hx0pos hstep,
    (EndogenousIncomeExpenditureSaving.saving_weights_not_identified par s V hs).1⟩
  have hstep := hpath.2.2.2.2.1 t
  have hlamAt := hpath.2.2.1 t
  have hagree := lamUsed_eq_votedRule c hcap
    (RepeatedComputeIssuanceVoting.votePath
      (UnequalPatienceComputeVoting.toRepeated
        ⟨γi, c.lo, weightsOf par, x0⟩) t) (hpath.1 t)
  rw [hstep, hlamAt, ← hagree]

#print axioms OwnershipShareMap.share_map_regressions

/-- Witness parameters at curvature `σ`: two household types,
one input, one operator type. Masses `(1/2, 1/2)`, patience and
saving weights both `(1/2, 5/6)` so the named identification
holds, low rule `1/2`. -/
def witnessParamsOf (σ : ℝ) :
    ComputeEquilibriumParams (Fin 2) (Fin 1) (Fin 1) :=
  ⟨⟨![1 / 2, 1 / 2], fun _ => 2, fun _ => 0, ![1 / 2, 5 / 6], 0,
      8, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 0, 1, ![1 / 2, 1 / 2]⟩,
    1 / 4, 1 / 2, 0, 0, 1 / 4, σ, 1, 1, ![1 / 2, 5 / 6],
    fun _ => 1, fun _ => 1, 1 / 2⟩

#print axioms OwnershipShareMap.witnessParamsOf

/-- Witness constitution: low rule `1/2`, vote cap `1`, so the
cap does not bind at simplex shares. -/
def witnessConstitution :
    ComputeConstitutionalAmendments.Constitution :=
  ⟨1 / 2, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩

#print axioms OwnershipShareMap.witnessConstitution

/-- Witness parameter validity at any positive curvature,
field by field. -/
theorem witness_valid (σ : ℝ) (hσ : 0 < σ) :
    ParamsValid (witnessParamsOf σ) :=
  ⟨⟨fun i => by fin_cases i <;> norm_num [witnessParamsOf],
      fun i => by fin_cases i <;> norm_num [witnessParamsOf],
      fun _ => by norm_num [witnessParamsOf],
      fun i => by fin_cases i <;> norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
      ⟨fun i => by fin_cases i <;> norm_num [witnessParamsOf],
        by norm_num [witnessParamsOf, Fin.sum_univ_two]⟩⟩,
    by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
    by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
    by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
    by unfold outflowRate; norm_num [witnessParamsOf],
    by unfold outflowRate; norm_num [witnessParamsOf],
    by norm_num [witnessParamsOf], by norm_num [witnessParamsOf],
    hσ, by norm_num [witnessParamsOf],
    by norm_num [witnessParamsOf],
    fun i => by fin_cases i <;> norm_num [witnessParamsOf],
    fun i => by fin_cases i <;> norm_num [witnessParamsOf],
    fun _ => by norm_num [witnessParamsOf],
    fun _ => by norm_num [witnessParamsOf],
    by norm_num [witnessParamsOf], by norm_num [witnessParamsOf]⟩

#print axioms OwnershipShareMap.witness_valid

/-- **Non-vacuity witness.** Every hypothesis of
`weights_derived_log` and of the `regression_stepWith`
conditions holds at the explicit instance: validity at
curvature one, equal shares on the simplex, computed rule
`lamUsed = 1` with vote agreement, the identification
`par.κ = weightsOf par`, issuance rate `1/4` from explicit
funding fields, and successor `(3/8, 5/8)` — unequal, so the
saving step visibly moves shares. The `σ = 2` companion is
valid, its CRRA weights order as patience, and its first CRRA
weight exceeds the log weight. Stage 1244's vacuity audited in
Stage 1247 is not repeated. -/
theorem share_map_witness :
    ParamsValid (witnessParamsOf 1) ∧
    ParamsValid (witnessParamsOf 2) ∧
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
    GovernanceFeedbackAndAmendment.lamUsed witnessConstitution
        ![1 / 2, 1 / 2] = 1 ∧
    GovernanceFeedbackAndAmendment.lamUsed witnessConstitution
        ![1 / 2, 1 / 2]
      = VotedOwnership.votedRule (witnessParamsOf 1).lo
          ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ∧
    (witnessParamsOf 1).κ = weightsOf (witnessParamsOf 1) ∧
    gammaIOf 1
        (FundingPortfolioAndGoodsClosure.fundsOf 1 0) (3 / 4) 1
      = 1 / 4 ∧
    shareSuccessor (witnessParamsOf 1) witnessConstitution
        (1 / 4) ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    (∀ i, HouseholdBestResponseCorrespondence.savingBR
        (witnessParamsOf 1).σ ((witnessParamsOf 1).βi i) 2
      = {(witnessParamsOf 1).βi i}) ∧
    weightsCRRA (witnessParamsOf 2) 0
      < weightsCRRA (witnessParamsOf 2) 1 ∧
    weightsOf (witnessParamsOf 2) 0
      < weightsCRRA (witnessParamsOf 2) 0 := by
  have hV1 : ParamsValid (witnessParamsOf 1) :=
    witness_valid 1 one_pos
  have hV2 : ParamsValid (witnessParamsOf 2) :=
    witness_valid 2 (by norm_num)
  have hsimplex : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have habove : VotedOwnership.above ![1 / 2, 1 / 2]
        ![1 / 2, 1 / 2] = 0 := by
    unfold VotedOwnership.above
    simp only [Finset.sum_filter, Fin.sum_univ_two,
      Fintype.card_fin]
    norm_num
  have hbelow : VotedOwnership.below ![1 / 2, 1 / 2]
        ![1 / 2, 1 / 2] = 0 := by
    unfold VotedOwnership.below
    simp only [Finset.sum_filter, Fin.sum_univ_two,
      Fintype.card_fin]
    norm_num
  have hcapped : DynamicOwnershipVoteCaps.cappedWeights
        witnessConstitution.voteCap ![1 / 2, 1 / 2]
      = ![1 / 2, 1 / 2] := by
    funext i
    fin_cases i <;>
      norm_num [DynamicOwnershipVoteCaps.cappedWeights,
        UnilateralControl.capped, witnessConstitution]
  have hlam : GovernanceFeedbackAndAmendment.lamUsed
        witnessConstitution ![1 / 2, 1 / 2] = 1 := by
    unfold GovernanceFeedbackAndAmendment.lamUsed
      VotedOwnership.votedRule
    rw [hcapped, habove, hbelow]
    norm_num
  have hsucc : shareSuccessor (witnessParamsOf 1)
        witnessConstitution (1 / 4) ![1 / 2, 1 / 2]
      = ![3 / 8, 5 / 8] := by
    unfold shareSuccessor ConstrainedShares.stepK
    rw [hlam, VotedOwnership.issue_one (1 / 4) _
      (by norm_num)]
    funext i
    fin_cases i <;>
      norm_num [ConstrainedShares.saveStep, weightsOf,
        witnessParamsOf, Fin.sum_univ_two]
  refine ⟨hV1, hV2, hsimplex, hlam, ?_, rfl, ?_, hsucc,
    (weights_derived_log (witnessParamsOf 1) hV1 rfl 2
      (by norm_num) ![1, 1]
      (fun i => by fin_cases i <;> norm_num)
      witnessConstitution (1 / 4) (by norm_num)).1,
    (weights_derived_crra (witnessParamsOf 2) hV2 2
      (by norm_num) witnessConstitution (1 / 4)
      ![1 / 2, 1 / 2]).2.2.2.2 0 1 (by
        norm_num [witnessParamsOf]), ?_⟩
  · rw [hlam]
    unfold VotedOwnership.votedRule
    rw [habove, hbelow]
    norm_num
  · norm_num [gammaIOf, FundingPortfolioAndGoodsClosure.fundsOf,
      FundingPortfolioAndGoodsClosure.invCOf]
  · have h : ((1 / 2 : ℝ)) ^ (1 : ℝ)
        < ((1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num)
        (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h
    exact h

#print axioms OwnershipShareMap.share_map_witness

end OwnershipShareMap

end
