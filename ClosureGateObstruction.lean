/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndToEnd
import HouseholdOptimalityBinding
import UnequalPatienceComputeGE
import IssuanceSettlement
import WholeDomainSuccessorClosure

/-!
# Closure gate obstruction (Stage 1676, Gate M46)

Roadmap Closure 1667--1716, Milestone 46, Stage 1676:
`ClosureGateObstruction`. Separate draft; not integrated and not
published. Classified BRIDGE (NEGATIVE gate) by the overlap audit.

Milestone 46 derived `κ` from Euler and budget (1668), `m` from
dividends and ownership (1669), aggregate `s` from the
distribution (1670), transition labour (1671), generated returns
(1672), issuance fed by derived saving (1673), the ownership
successor at derived `κ` (1674) and clearing with derived
incomes (1675). This gate assembles, as one proved theorem, the
exact obstructions that survive M46 — the list M47--M50 must
close, each leg proved from named base theorems, none merely
asserted:

1. The supplied map `(s, κ, m)` is not pinned by Stage 1028: a
   second valid economy differing in all three coordinates has
   the same ten components (`EndToEnd.productive_ownership`).
2. The level of `κ` is not identified by successor shares:
   different positive weights and every rescaling give the same
   saving step (Stage 1318 `kappa_not_identified_on_path`).
3. Aggregate patience, hence derived `s`, is distribution
   dependent: vertex values differ under unequal patience
   (Stage 1181 `aggregate_saving_heterogeneous`).
4. Grant-regime issuance settles strictly below investment
   (`IssuanceSettlement.grant_shortfall`).
5. The capstone cannot start from an arbitrary feasible state:
   the zero-hours state is feasible, outside the viability
   kernel, and whole-domain closure fails (Stage 1324
   `feasible_not_viable_kernel`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e`, validity, `lam < 1`, second type; parameters/menu/bounds/tuple/date; patience; grant economy/path | Supplied hypotheses |
| Each obstruction leg | Derived (named base theorem in the proof) |
| Kernel membership inhabited | Derived (Stage 1324 `kernel_nonempty_witness`, witness) |
| Closure of any obstruction | Not claimed; M47 (1--3), M48/M49 (4), M49/M50 (5) |
| Unconditional joint fixed point | Not claimed; M50 |

**NEGATIVE.** `closure_gate_obstruction_NEGATIVE` is the gate
theorem itself: all five obstructions hold simultaneously at
their stated data. Any M47--M50 capstone quoting M46 derivations
without closing or qualifying these legs overclaims by exactly
them.

**Non-vacuity.** `witness_concrete` reuses Stage 1324
`kernel_nonempty_witness`: kernel selection is inhabited at
explicit parameters with unit stocks, so obstruction 5 is a
proper-subset statement, not vacuity.

**Status: NEGATIVE, proved as stated (BRIDGE, Gate M46).** M46
closes the derivation of `s/κ/m` transition legs under named
identifications; the gate records precisely what remains.
-/

namespace ClosureGateObstruction

/-- Stage 1028's ten components as one audit object, as in
Stage 1667. -/
def TenComponents {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) : Prop :=
  EndToEnd.OutputDerived e ∧ EndToEnd.UniqueEquilibrium e ∧
    EndToEnd.IssuanceFinances e ∧ EndToEnd.StationaryUnique e ∧
    EndToEnd.GlobalConvergence e ∧ EndToEnd.ShareFloor e ∧
    EndToEnd.PatientRamsey e ∧ EndToEnd.BalancedGrowth e ∧
    EndToEnd.StationaryPlanner e ∧
    EndToEnd.RepresentativePlanner e

/-- **Gate theorem (NEGATIVE).** The five surviving obstructions
of Milestone 46, each proved from its named base theorem. -/
theorem closure_gate_obstruction_NEGATIVE
    {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) {j : I} (hj : j ≠ e.i0)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (Vpar : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T)
    {βi : I → ℝ} {i₁ i₂ : I} (hβ : βi i₁ ≠ βi i₂)
    (eg : ProductiveOwnershipEconomy I) (Vg : eg.Valid)
    (hl0 : 0 < eg.lam) (hlg : eg.lam < 1)
    {K L w r γpath : ℕ → ℝ} {ell xsh : ℕ → I → ℝ}
    (E : eg.Equilibrium K L w r γpath ell xsh) :
    (TenComponents e ∧
      ∃ e' : ProductiveOwnershipEconomy I,
        e'.Valid ∧ e'.lam < 1 ∧ e.s < e'.s ∧ e'.κ ≠ e.κ ∧
          e'.m ≠ e.m ∧ e'.lam = e.lam ∧ e'.g = e.g ∧
          TenComponents e') ∧
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    (∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    UnequalPatienceComputeGE.aggPatience βi
        (fun k => if k = i₁ then (1 : ℝ) else 0)
      ≠ UnequalPatienceComputeGE.aggPatience βi
          (fun k => if k = i₂ then (1 : ℝ) else 0) ∧
    (∑ j, eg.lam * γpath t * IntegratedIssuance.price eg.δ (K t)
        * ConstrainedShares.saveStep eg.κ (xsh t) j)
      < EnterpriseInvest.invest eg.δ (K t) (K (t + 1)) ∧
    WholeDomainSuccessorClosure.zeroHoursState ∈
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
    WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
    ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  have V' : ({ { { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) } with
      m := (fun i => if i = e.i0 then e.m i else e.m i + 1) } :
      ProductiveOwnershipEconomy I).Valid :=
    { V with
      hs := by
        show (0 : ℝ) < (e.s + 1) / 2
        linarith [V.hs, V.hs1]
      hs1 := by
        show (e.s + 1) / 2 < 1
        linarith [V.hs1]
      hκ := fun i => by
        show (0 : ℝ) < 2 * e.κ i
        linarith [V.hκ i]
      hm := fun i => by
        show (0 : ℝ) ≤ (if i = e.i0 then e.m i else e.m i + 1)
        split
        · exact V.hm i
        · linarith [V.hm i]
      hm0 := by
        show (if e.i0 = e.i0 then e.m e.i0 else e.m e.i0 + 1) = 0
        simp [V.hm0] }
  have hfibre : TenComponents e ∧
      ∃ e' : ProductiveOwnershipEconomy I,
        e'.Valid ∧ e'.lam < 1 ∧ e.s < e'.s ∧ e'.κ ≠ e.κ ∧
          e'.m ≠ e.m ∧ e'.lam = e.lam ∧ e'.g = e.g ∧
          TenComponents e' := by
    refine ⟨EndToEnd.productive_ownership V hl,
      { { { e with s := (e.s + 1) / 2 } with
      «κ» := (fun i => 2 * e.κ i) } with
      m := (fun i => if i = e.i0 then e.m i else e.m i + 1) },
      V', hl, by
        show e.s < (e.s + 1) / 2
        linarith [V.hs1], ?_, ?_, rfl, rfl,
      EndToEnd.productive_ownership V' hl⟩
    · intro h
      have hi : 2 * e.κ e.i0 = e.κ e.i0 := congrFun h e.i0
      linarith [V.hκ e.i0]
    · intro h
      have hj' : (if j = e.i0 then e.m j else e.m j + 1) = e.m j :=
        congrFun h j
      simp only [hj, ↓reduceIte] at hj'
      linarith
  obtain ⟨hdifferent, hscale⟩ :=
    HouseholdOptimalityBinding.kappa_not_identified_on_path par Vpar
      menu b T eq t ht
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  have hgrant :=
    (IssuanceSettlement.grant_shortfall Vg hl0 hlg E t).2.2
  obtain ⟨hdom, -, hnot, -, -, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  refine ⟨hfibre, hdifferent, hscale, ?_, hgrant, hdom, hnot,
    hclauses⟩
  simpa [UnequalPatienceComputeGE.aggPatience] using
    hagg.2.2.2.1 i₁ i₂ hβ

/-- **Non-vacuity witness.** Stage 1324 `kernel_nonempty_witness`:
kernel selection is inhabited at explicit parameters, unit
stocks. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          par menu b ∧
      s0 ∈ InvariantDomainAndTruncation.InvariantStates (P := Unit)
          par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 :=
  WholeDomainSuccessorClosure.kernel_nonempty_witness

end ClosureGateObstruction

#print axioms ClosureGateObstruction.TenComponents
#print axioms ClosureGateObstruction.closure_gate_obstruction_NEGATIVE
#print axioms ClosureGateObstruction.witness_concrete
