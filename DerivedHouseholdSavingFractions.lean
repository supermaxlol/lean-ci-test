/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import OwnershipShareMap
import EndogenousIncomeExpenditureSaving

/-!
# Derived household saving fractions (Stage 1630)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1630: `DerivedHouseholdSavingFractions`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: derive `κ_i,t` from optimisation,
wealth, patience and constraints, or prove the exact
non-identification boundary. This file does the second half as well
as the first, and the label stays PARTIAL for that reason.

The boundary being closed is the supplied `e.κ` of the Stage 1024
economy, carried into Stage 1028 `productive_ownership` and never
pinned by Stage 1106 (stationary Euler pinning of `s` only, split
explicitly unpinned) or Stage 1117 (aggregate owners, no `κ_i`).
What the base already proves, at separate tuples, is: Stage 1257
`OwnershipShareMap.weights_derived_log` / `weights_derived_crra`
(saving weights derived from patience, log and CRRA), Stage 1318
`HouseholdOptimalityBinding.kappa_pinned` (the equilibrium
successor shares and the saving best response at patience weights,
under the named identification `par.κ = weightsOf par`), Stage 1318
`kappa_not_identified_on_path` and Stage 1249
`EndogenousIncomeExpenditureSaving.saving_weights_not_identified`
(the successor identifies the weights only up to positive scale).
No stage joins derivation and non-identification at one equilibrium
tuple; that join is the headline here. Nothing is redefined: the
derived fraction of type `i` is `par.βi i` itself, read through
Stage 1257 `weightsOf`, and the successor is Stage 1257
`shareSuccessor`.

**Headline.** `derived_household_saving_fractions_PARTIAL` composes,
inside its proof, Stage 1318 `kappa_pinned`, Stage 1257
`weights_derived_log` and Stage 1318
`kappa_not_identified_on_path`, all at the same Stage 1256
equilibrium tuple and date `t < T`: under the named identification
and vote agreement, `par.κ = par.βi`, each type's Stage 1240 saving
best response at log curvature and the derived goods return is the
singleton `{par.βi i}`, the successor shares are `shareSuccessor`
at those fractions, wealth shares after optimal saving at a common
positive return are `saveStep par.κ` of current wealth shares --
and, in the same statement, positive weights different from
patience and every rescaling of patience give the same saving step
at the tuple's shares. Derivation and its exact boundary are one
theorem, so no later stage can cite the derivation without the
scale qualification. `crra_saving_fractions_up_to_common_factor`
is the CRRA companion: Stage 1257 `weights_derived_crra` composed
with Stage 1249 `saving_weights_not_identified`, so the CRRA
saving share factors as a common return factor times
`weightsCRRA`, the common factor cancels in the saving step and
the issuance successor, and rescaling the CRRA weights again
changes nothing.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (patience `par.βi`, curvature `par.σ`, technology, prices fields), validity `V` | Supplied |
| Governance menu, domain bounds `b` with `0 < b.Kmin`, horizon `T`, equilibrium tuple `eq`, date `t < T` | Supplied (existence is Stage 1256, not reproved) |
| Identification `par.κ = OwnershipShareMap.weightsOf par` | Supplied hypothesis, named; this is the modelling choice Stage 1318 flags, not a theorem of this stage |
| Vote agreement `hlam`, log curvature `hσ : par.σ = 1`, issuance rate sign `hγi` | Supplied hypotheses |
| Common return `R > 0` and wealth split `W` in the wealth-share leg | Supplied |
| Constitution, issuance rate, shares `x`, dynamic state `s` with simplex shares in the CRRA companion | Supplied |
| Derived fractions `par.κ = par.βi`; saving best response singleton `{par.βi i}` at the derived goods return | Derived (Stage 1318 `kappa_pinned` in the headline proof) |
| Successor shares `= shareSuccessor par …` at the derived fractions | Derived (Stage 1318 `kappa_pinned`) |
| Wealth shares after optimal saving `= saveStep par.κ` of wealth shares | Derived (Stage 1257 `weights_derived_log`, identification rewritten in) |
| CRRA share factorisation, cancellation in `saveStep`, CRRA issuance successor, positivity of `weightsCRRA` | Derived (Stage 1257 `weights_derived_crra`) |
| Identification of `κ` from successor shares alone, beyond positive scale | Not derived; NEGATIVE below |
| `κ_i,t` varying with date, wealth or constraints beyond patience/curvature; derivation in the Stage 1024 economy without the identification hypothesis; household closure | Not claimed; Stages 1632, 1635, 1636 |

**NEGATIVE.** `kappa_scale_not_identified_NEGATIVE` is Stage 1318
`kappa_not_identified_on_path` read at the tuple: some positive
weights different from patience, and every rescaling of patience,
produce the identical saving step at the equilibrium shares. The
successor path therefore cannot select the level of `κ_i`; only
the optimisation leg (best-response singleton at patience) plus
the named identification does. Any capstone quoting derived
`κ_i` without that identification overclaims by exactly this
scale freedom.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness`: at `witnessParamsOf 1` validity holds, the
identification `par.κ = weightsOf par` holds with patience
`(1/2, 5/6)`, the successor at equal shares is `(3/8, 5/8)` --
unequal, so the derived fractions visibly move shares -- and the
saving best response at return `2` is each type's patience
singleton. The equilibrium-tuple hypotheses of the headline are
supplied data and are not witnessed here.

**Status: PARTIAL (COMPOSE).** The join is proved as stated from
the named base theorems. `κ_i` is derived from optimisation only
under the named identification `par.κ = weightsOf par` at log
curvature (CRRA: up to the common return factor), and only up to
positive scale as far as the successor shares can see. Removing
the identification, dating the fractions, and closing the
household block are Stages 1632--1636; Gate B inherits this
residual exactly as tabled.
-/

namespace DerivedHouseholdSavingFractions

/-- **Headline (COMPOSE, PARTIAL).** At one Stage 1256 equilibrium
tuple and date, under the named identification
`par.κ = weightsOf par`, vote agreement and log curvature, the
household saving fractions are derived from optimisation --
`par.κ = par.βi`, saving best response the patience singleton at
the derived goods return, successor shares by `shareSuccessor`,
wealth shares by `saveStep par.κ` -- and simultaneously not
identified beyond scale by the successor: different positive
weights and every rescaling of patience give the same saving
step. -/
theorem derived_household_saving_fractions_PARTIAL
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (t : ℕ) (ht : t < T)
    (hσ : par.σ = 1)
    (hκ : par.κ = OwnershipShareMap.weightsOf par)
    (hlam : (eq.sel t).lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed
          (eq.state t).constitution (eq.state t).x)
    (hγi : 0 ≤ (eq.sel t).γi)
    (R : ℝ) (hR : 0 < R) (W : I → ℝ) (hW : ∀ i, 0 < W i) :
    par.κ = par.βi ∧
    (∀ i : I,
      HouseholdBestResponseCorrespondence.savingBR par.σ
          (par.βi i)
          (EndogenousDateConsistency.goodsReturn par (eq.state t)
            (eq.sel t).L)
        = {par.βi i}) ∧
    (eq.state (t + 1)).x
      = OwnershipShareMap.shareSuccessor par
          (eq.state t).constitution (eq.sel t).γi
          (eq.state t).x ∧
    (∀ i : I, VotedOwnership.shareOf
        (fun k => R * (par.βi k * W k)) i
      = ConstrainedShares.saveStep par.κ
          (VotedOwnership.shareOf W) i) ∧
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x := by
  obtain ⟨-, hsavingBR, hsuccessor, hκβ⟩ :=
    HouseholdOptimalityBinding.kappa_pinned par V menu b T eq hbK
      t ht hσ hκ hlam
  have hshare := (OwnershipShareMap.weights_derived_log par V hσ R
    hR W hW (eq.state t).constitution (eq.sel t).γi hγi).2.2.1
  rw [← hκ] at hshare
  obtain ⟨hdifferent, hscale⟩ :=
    HouseholdOptimalityBinding.kappa_not_identified_on_path par V
      menu b T eq t ht
  exact ⟨hκβ, hsavingBR, hsuccessor, hshare, hdifferent, hscale⟩

/-- **CRRA companion (COMPOSE).** At common curvature the derived
saving share of each type is the common return factor
`R ^ ((1 - par.σ) / par.σ)` times `weightsCRRA par i`; the factor
cancels in the saving step, issuance at the used rule gives the
CRRA successor, the CRRA weights are positive, and rescaling them
leaves the saving step at simplex shares unchanged (Stage 1249).
The fractions are therefore derived up to exactly the common
factor and scale freedom stated. -/
theorem crra_saving_fractions_up_to_common_factor
    {I κ J P : Type*} [Fintype I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (R : ℝ) (hR : 0 < R)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γi : ℝ) (x : I → ℝ)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hx : VotedOwnership.Simplex s.x) :
    (∀ i, CRRAComputeHouseholds.savingShare par.σ (par.βi i) R
      = R ^ ((1 - par.σ) / par.σ)
        * OwnershipShareMap.weightsCRRA par i) ∧
    ConstrainedShares.saveStep
        (fun i => CRRAComputeHouseholds.savingShare par.σ
          (par.βi i) R) x
      = ConstrainedShares.saveStep
          (OwnershipShareMap.weightsCRRA par) x ∧
    VotedOwnership.issue γi
        (GovernanceFeedbackAndAmendment.lamUsed con x)
        (ConstrainedShares.saveStep
          (fun i => CRRAComputeHouseholds.savingShare par.σ
            (par.βi i) R) x)
      = OwnershipShareMap.shareSuccessorCRRA par con γi x ∧
    (∀ i, 0 < OwnershipShareMap.weightsCRRA par i) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep
          (fun i => c * OwnershipShareMap.weightsCRRA par i) s.x
        = ConstrainedShares.saveStep
            (OwnershipShareMap.weightsCRRA par) s.x := by
  obtain ⟨hfactor, hstep, hissue, hpos, -⟩ :=
    OwnershipShareMap.weights_derived_crra par V R hR con γi x
  have hscale :=
    (EndogenousIncomeExpenditureSaving.saving_weights_not_identified
      par s V hx).1
  exact ⟨hfactor, hstep, hissue, hpos,
    fun c hc => hscale c (OwnershipShareMap.weightsCRRA par) hc⟩

/-- **NEGATIVE: the successor does not identify `κ` beyond
scale.** On the equilibrium tuple, positive weights different
from patience and every rescaling of patience give the same
saving step at the tuple's shares (Stage 1318). The level of the
saving fractions is selected by the optimisation leg under the
named identification, never by the share path alone. -/
theorem kappa_scale_not_identified_NEGATIVE
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T) :
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x :=
  HouseholdOptimalityBinding.kappa_not_identified_on_path par V
    menu b T eq t ht

/-- **Non-vacuity witness.** Stage 1257 `share_map_witness` at
curvature one: validity and the identification hold, the
successor at equal shares is `(3/8, 5/8)`, and the saving best
response at return `2` is each type's patience singleton. -/
theorem witness_concrete :
    DynamicComputeEquilibriumState.ParamsValid
        (OwnershipShareMap.witnessParamsOf 1) ∧
    (OwnershipShareMap.witnessParamsOf 1).κ
      = OwnershipShareMap.weightsOf
          (OwnershipShareMap.witnessParamsOf 1) ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution
        (1 / 4) ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    ∀ i, HouseholdBestResponseCorrespondence.savingBR
        (OwnershipShareMap.witnessParamsOf 1).σ
        ((OwnershipShareMap.witnessParamsOf 1).βi i) 2
      = {(OwnershipShareMap.witnessParamsOf 1).βi i} := by
  obtain ⟨hV, -, -, -, -, hκ, -, hsuccessor, hsavingBR, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  exact ⟨hV, hκ, hsuccessor, hsavingBR⟩

end DerivedHouseholdSavingFractions

#print axioms
  DerivedHouseholdSavingFractions.derived_household_saving_fractions_PARTIAL
#print axioms
  DerivedHouseholdSavingFractions.crra_saving_fractions_up_to_common_factor
#print axioms
  DerivedHouseholdSavingFractions.kappa_scale_not_identified_NEGATIVE
#print axioms DerivedHouseholdSavingFractions.witness_concrete
