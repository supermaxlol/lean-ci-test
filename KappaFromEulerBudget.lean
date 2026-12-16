/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import OwnershipShareMap
import EndogenousIncomeExpenditureSaving

/-!
# Kappa from Euler and budget (Stage 1668)

Roadmap Closure 1667--1716, Milestone 46, Stage 1668:
`KappaFromEulerBudget`. Separate draft; not integrated and not
published. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.κ` a supplied field, derived as patience only
under the named identification `par.σ = 1`,
`par.κ = weightsOf par`, and identified by successor shares only up
to scale. Stage 1630 joined derivation and non-identification at
one equilibrium tuple. This stage defines the derived object once,
`derivedKappa par := OwnershipShareMap.weightsOf par` (patience
weights, Stage 1257), and states its Euler-plus-budget
characterisation for the derived object itself, without routing
through the supplied field: at log curvature each type's saving
best response at any positive return is the singleton
`{derivedKappa par i}` (Euler leg, Stage 1257
`weights_derived_log`), wealth shares after optimal saving are
`saveStep (derivedKappa par)` of current wealth shares (budget
leg, same theorem), the equilibrium successor is `shareSuccessor`
at the derived fractions and the supplied field equals the derived
object under the named identification (Stage 1318 `kappa_pinned`),
and the CRRA form factors as a common return factor times
`weightsCRRA` which cancels in the saving step (Stage 1257
`weights_derived_crra`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (patience, curvature, technology), validity `V` | Supplied |
| Identification `par.κ = weightsOf par`, log curvature `par.σ = 1`, vote agreement | Supplied hypotheses, named; not discharged |
| Menu, bounds, horizon, equilibrium tuple, date; return `R > 0`, wealth split `W` | Supplied |
| `derivedKappa par = par.βi`; saving best response singleton; wealth-share budget step | Derived (Stage 1257 in the proof) |
| Successor shares at derived fractions; `par.κ = derivedKappa par` under identification | Derived (Stage 1318 `kappa_pinned`) |
| CRRA factorisation and cancellation; positivity of `weightsCRRA` | Derived (Stage 1257 `weights_derived_crra`) |
| Level of `κ` from successor shares alone | Not derived; NEGATIVE below, M47 |
| Date/wealth-varying fractions; supergradients beyond interior CRRA | Not claimed; M47 |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: positive
weights different from patience and every rescaling of patience
give the identical saving step at the equilibrium shares (Stage
1318 `kappa_not_identified_on_path`, Stage 1249
`saving_weights_not_identified`). The Euler/budget legs select the
level; the share path alone never does.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness`: validity and the identification hold at
patience `(1/2, 5/6)`, successor at equal shares is `(3/8, 5/8)`,
saving best response at return `2` is the patience singleton.

**Status: PARTIAL (COMPOSE).** `κ` is derived from Euler and
budget as patience weights at log curvature (CRRA: up to the common
return factor), under the named identification. Removing the
identification and pinning the level from observables is M47;
quoting derived `κ` without the scale qualification overclaims by
exactly that freedom.
-/

namespace KappaFromEulerBudget

/-- The derived household saving fractions: Stage 1257 patience
weights. Defined once here so later closure stages substitute this
object, not the supplied `par.κ` field. -/
def derivedKappa {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) : I → ℝ :=
  OwnershipShareMap.weightsOf par

/-- **Headline (COMPOSE, PARTIAL).** Euler plus budget at the
derived fractions: best response is the derived singleton at the
derived goods return, wealth shares follow `saveStep` at the
derived fractions, successor shares are `shareSuccessor`, and
under the named identification the supplied field equals the
derived object. Simultaneously the successor does not identify
the level beyond scale. -/
theorem kappa_from_euler_budget_PARTIAL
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
    derivedKappa par = par.βi ∧
    par.κ = derivedKappa par ∧
    (∀ i : I,
      HouseholdBestResponseCorrespondence.savingBR par.σ
          (par.βi i)
          (EndogenousDateConsistency.goodsReturn par (eq.state t)
            (eq.sel t).L)
        = {derivedKappa par i}) ∧
    (∀ i : I, VotedOwnership.shareOf
        (fun k => R * (derivedKappa par k * W k)) i
      = ConstrainedShares.saveStep (derivedKappa par)
          (VotedOwnership.shareOf W) i) ∧
    (eq.state (t + 1)).x
      = OwnershipShareMap.shareSuccessor par
          (eq.state t).constitution (eq.sel t).γi
          (eq.state t).x ∧
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ derivedKappa par ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep (derivedKappa par)
            (eq.state t).x) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * derivedKappa par i)
          (eq.state t).x
        = ConstrainedShares.saveStep (derivedKappa par)
            (eq.state t).x := by
  obtain ⟨-, hsavingBR, hsuccessor, hκβ⟩ :=
    HouseholdOptimalityBinding.kappa_pinned par V menu b T eq hbK
      t ht hσ hκ hlam
  have hshare := (OwnershipShareMap.weights_derived_log par V hσ R
    hR W hW (eq.state t).constitution (eq.sel t).γi hγi).2.2.1
  obtain ⟨hdifferent, hscale⟩ :=
    HouseholdOptimalityBinding.kappa_not_identified_on_path par V
      menu b T eq t ht
  exact ⟨rfl, hκβ, hsavingBR, hshare, hsuccessor, hdifferent,
    hscale⟩

/-- **CRRA companion (COMPOSE).** The derived saving share factors
as the common return factor times `weightsCRRA par`; the factor
cancels in the saving step and the issuance successor, the CRRA
weights are positive, and rescaling them leaves the step unchanged
(Stages 1257/1249). -/
theorem kappa_crra_up_to_common_factor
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

/-- **NEGATIVE: the level of `κ` is not identified by the share
path.** Different positive weights and every rescaling of the
derived fractions give the same saving step at the equilibrium
shares (Stage 1318). -/
theorem kappa_level_not_identified_NEGATIVE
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
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ derivedKappa par ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep (derivedKappa par)
            (eq.state t).x) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * derivedKappa par i)
          (eq.state t).x
        = ConstrainedShares.saveStep (derivedKappa par)
            (eq.state t).x :=
  HouseholdOptimalityBinding.kappa_not_identified_on_path par V
    menu b T eq t ht

/-- **Non-vacuity witness.** Stage 1257 `share_map_witness`:
validity, identification, successor `(3/8, 5/8)` at equal shares,
best response the patience singleton at return `2`. -/
theorem witness_concrete :
    DynamicComputeEquilibriumState.ParamsValid
        (OwnershipShareMap.witnessParamsOf 1) ∧
    (OwnershipShareMap.witnessParamsOf 1).κ
      = derivedKappa (OwnershipShareMap.witnessParamsOf 1) ∧
    OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution
        (1 / 4) ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8] ∧
    ∀ i, HouseholdBestResponseCorrespondence.savingBR
        (OwnershipShareMap.witnessParamsOf 1).σ
        ((OwnershipShareMap.witnessParamsOf 1).βi i) 2
      = {derivedKappa (OwnershipShareMap.witnessParamsOf 1) i} := by
  obtain ⟨hV, -, -, -, -, hκ, -, hsuccessor, hsavingBR, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  exact ⟨hV, hκ, hsuccessor, hsavingBR⟩

end KappaFromEulerBudget

#print axioms KappaFromEulerBudget.derivedKappa
#print axioms KappaFromEulerBudget.kappa_from_euler_budget_PARTIAL
#print axioms KappaFromEulerBudget.kappa_crra_up_to_common_factor
#print axioms KappaFromEulerBudget.kappa_level_not_identified_NEGATIVE
#print axioms KappaFromEulerBudget.witness_concrete
