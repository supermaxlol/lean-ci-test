/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DebtRegimeEquilibrium
import ShockIncidence
import ComputeLossIncidence
import RiskAdjustedComputeEquityValuation
import OwnershipShareMap

/-!
# Regime comparison frame (Stage 1293)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0) and allowed (R1). Stage 1291 added the contract
type and Stage 1292 the regime overlay: one `DebtTerms` toggle
present in both arms over the Stage 1256 endogenous equilibrium
and the Stage 1270 governed equilibrium. This stage makes "the
same economy, two regimes" a checkable predicate and proves the
restriction theorem the comparison stands on: with debt banned,
the overlay collapses to the landed economy exactly, so every
landed statement about R0 is a statement about the banned arm,
not about a neighbouring model.

**Results.** `SameEconomy` fixes every control — parameters,
menu, domain bounds and horizon are shared arguments, and the two
arms' terms differ only in `allowed`, with the quoted rate, cap
and collateral share equal, so the banned arm's shadow price is
the allowed arm's rate (`same_economy_shadow_rate`).
`restriction_recovers_r0` is the load-bearing theorem: in a
banned-arm debt equilibrium the debt stock and net borrowing
vanish at every date, funds are Stage 1251 `fundsOf` saving and
retained, the overlay funding identity is the landed identity
`alloc + invComputeCash = savings + retained`, and issuance at
the arm's funds is the landed Stage 1257 rate; the base is a
Stage 1256 `EndogenousEquilibrium` verbatim. The governed form
is `restriction_governed_recovers_r0`, and the converse lift
`r0_lifts_to_banned` sends any Stage 1256 equilibrium to a
banned-arm debt equilibrium with the zero debt path, so the
banned arm and the landed economy are the same object in both
directions. The replacement map replaces a debt claim of face
`D` on receipts `R` by the equity share `replacementShare`
matching its expected payment (Stage 807 `equal_value`):
`replacement_preserves_value` proves the share lies in `[0, 1]`
and that expected payment and Stage 1210 state-price equity
value are preserved exactly. `replacement_changes_incidence`
proves the payoff profiles nevertheless differ in shape: the
fixed claimant's loss is exactly the Stage 807 shortfall,
positive exactly on the default states (Stage 1201
`fixed_claim_incidence_concentrated`), equity pays weakly less
than the fixed claim at receipts at or below the flip point
`D / α` and weakly more above it. `equityReplacement` maps an
R1 equilibrium to a banned-arm equilibrium on the same base path
with compute investment cash the funding residual, and
`replacement_funding_gap` computes the change in that residual
exactly: net borrowing minus cash interest, date by date.

**NEGATIVE.** `replacement_not_equilibrium_map`: the equal-value
equity replacement is not an equilibrium map. At the Stage 1292
witness the replacement changes date-0 compute investment cash
by exactly the `1 / 4` borrowed, so quantities the regime pins
through funds and issuance move; and on the governance side a
binding vote cap flips the used issuance rule from `1` to
`1 / 2` with different issued successors (Stage 1257
`vote_cap_changes_rule`), so a replacement that moves shares
need not preserve the governance successor either. Equal initial
value does not imply equal equilibrium. This blocks the lazy
reading of Stage 1294: investment equivalence, where it holds,
must be proved through the funding identity, not read off the
replacement map.

**Built on.** Stage 1292 `DebtRegimeEquilibrium` (toggle, overlay
equilibria, banned unfolding, witness), Stage 1291
`DebtContractPrimitive` (face, payoff), Stage 1270
`GovernedEconomyFinite`, Stage 1256
`EndogenousFiniteHorizonExistence`, Stage 807 `ShockIncidence`
(`equal_value`, shortfall, default states), Stage 1201
`ComputeLossIncidence` (`fixed_claim_incidence_concentrated`),
Stage 1210 `RiskAdjustedComputeEquityValuation` (`equityValue`),
Stage 1257 `OwnershipShareMap` (`gammaIOf`,
`vote_cap_changes_rule`), Stage 1251 funds form.

**Status: PARTIAL.** The restriction theorem, the converse lift,
value preservation and the incidence comparison are proved as
stated. The replacement map is defined at the level of the base
path and funding residual; that the replaced path clears with
the moved issuance and vote weights is exactly what the NEGATIVE
shows need not hold, and no such claim is made. The witness is
the Stage 1292 witness economy with receipt states `1` and `2`
at equal weights, where the replacement share is `5 / 6`.

**Not claimed.** That R0 and R1 investment coincide in general
(Stage 1294, with its rate condition), that either regime is
welfare-better (Stage 1299), or that the quoted rate clears
(named open in Stage 1292). Debt permission is not a
constitution field the vote can flip; menu, rule, discount,
horizon and payoff channels are identical across arms by the
`SameEconomy` predicate.
-/

namespace RegimeComparisonFrame

open DynamicComputeEquilibriumState
open EndogenousDateConsistency

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The two regimes of the comparison: interest-bearing debt
banned (R0) or allowed (R1). The regime is the `allowed` field
of Stage 1292 `DebtTerms`; everything else is a control. -/
inductive Regime where
  | banned : Regime
  | allowed : Regime
deriving DecidableEq

/-- The toggle value of a regime. -/
def Regime.flag : Regime → Bool
  | .banned => false
  | .allowed => true

/-- **Same economy, two regimes.** Parameters, menu, domain
bounds and horizon are shared arguments, identical by
construction; the two arms' debt terms differ only in `allowed`,
with quoted rate, cap and collateral share equal. "Same economy"
is thereby a checkable predicate with a field per control, not
prose. Each field carries its own type on its own line. -/
structure SameEconomy (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms0 terms1 : DebtRegimeEquilibrium.DebtTerms) : Prop where
  banned_arm : terms0.allowed = Regime.flag Regime.banned
  allowed_arm : terms1.allowed = Regime.flag Regime.allowed
  rate_eq : terms0.grossRate = terms1.grossRate
  cap_eq : terms0.cap = terms1.cap
  collateral_eq :
    terms0.collateralShare = terms1.collateralShare

omit [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- The banned arm's shadow price is the allowed arm's quoted
rate: cash interest on any stock is the same number in both
arms, so banning debt does not redefine its price. -/
theorem same_economy_shadow_rate
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    {terms0 terms1 : DebtRegimeEquilibrium.DebtTerms}
    (h : SameEconomy par menu b T terms0 terms1) (debt : ℝ) :
    DebtRegimeEquilibrium.interestOn terms0 debt
      = DebtRegimeEquilibrium.interestOn terms1 debt := by
  unfold DebtRegimeEquilibrium.interestOn
  rw [h.rate_eq]

omit [DecidableEq J] in
omit [Nonempty I] in
/-- **Restriction theorem: zero debt recovers R0.** In a
banned-arm debt equilibrium the debt stock vanishes at every
date up to the horizon and net borrowing at every earlier date;
funds at every date are Stage 1251 `fundsOf` saving and
retained; the overlay funding identity is the landed identity
`alloc + invComputeCash = savings + retained`; and issuance at
the arm's funds is the landed Stage 1257 `gammaIOf` rate. The
base path is a Stage 1256 endogenous equilibrium verbatim, so
landed R0 statements apply to the banned arm without
translation. -/
theorem restriction_recovers_r0
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms)
    (hbanned : terms.allowed = false) :
    (∀ t ≤ T, eq.debt t = 0) ∧
    (∀ t < T, eq.netBorrowing t = 0) ∧
    (∀ t < T,
      DebtRegimeEquilibrium.fundsWithDebt terms
          (savingsAt par (eq.base.state t) (eq.base.sel t))
          (eq.base.sel t).retained (eq.debt t)
          (eq.netBorrowing t)
        = FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par (eq.base.state t) (eq.base.sel t))
            (eq.base.sel t).retained) ∧
    (∀ t < T, (eq.base.sel t).alloc + eq.invComputeCash t
      = savingsAt par (eq.base.state t) (eq.base.sel t)
        + (eq.base.sel t).retained) ∧
    (∀ t < T, ∀ Kc : ℝ,
      OwnershipShareMap.gammaIOf par.ph
          (DebtRegimeEquilibrium.fundsWithDebt terms
            (savingsAt par (eq.base.state t) (eq.base.sel t))
            (eq.base.sel t).retained (eq.debt t)
            (eq.netBorrowing t))
          (eq.base.sel t).alloc Kc
        = OwnershipShareMap.gammaIOf par.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt par (eq.base.state t) (eq.base.sel t))
              (eq.base.sel t).retained)
            (eq.base.sel t).alloc Kc) := by
  obtain ⟨hdebt, hnb⟩ := eq.path_valid.banned_zero hbanned
  have hfunds : ∀ t < T,
      DebtRegimeEquilibrium.fundsWithDebt terms
          (savingsAt par (eq.base.state t) (eq.base.sel t))
          (eq.base.sel t).retained (eq.debt t)
          (eq.netBorrowing t)
        = FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par (eq.base.state t) (eq.base.sel t))
            (eq.base.sel t).retained := by
    intro t ht
    exact (DebtRegimeEquilibrium.banned_unfolding terms T
      eq.path_valid hbanned
      (savingsAt par (eq.base.state t) (eq.base.sel t))
      (eq.base.sel t).retained t ht).2.2.2
  refine ⟨hdebt, hnb, hfunds, fun t ht => ?_, fun t ht Kc => ?_⟩
  · have hid := (eq.funding t ht).identity
    rw [hfunds t ht] at hid
    unfold FundingPortfolioAndGoodsClosure.fundsOf at hid
    exact hid
  · rw [hfunds t ht]

omit [DecidableEq J] in
omit [Nonempty I] in
/-- **Restriction, governed form.** In a banned-arm governed
debt equilibrium the debt stock and net borrowing vanish and
funds are the landed funds at every date before the horizon;
the governed base is a Stage 1270 governed equilibrium
verbatim, governance succession untouched by the toggle. -/
theorem restriction_governed_recovers_r0
    (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (eq : DebtRegimeEquilibrium.GovernedDebtEquilibrium (P := P) par b game
      terms)
    (hbanned : terms.allowed = false) :
    (∀ t ≤ game.horizon, eq.debt t = 0) ∧
    (∀ t < game.horizon, eq.netBorrowing t = 0) ∧
    (∀ t < game.horizon,
      DebtRegimeEquilibrium.fundsWithDebt terms
          (savingsAt par (eq.governed.eq.state t)
            (eq.governed.eq.sel t))
          (eq.governed.eq.sel t).retained (eq.debt t)
          (eq.netBorrowing t)
        = FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par (eq.governed.eq.state t)
              (eq.governed.eq.sel t))
            (eq.governed.eq.sel t).retained) := by
  obtain ⟨hdebt, hnb⟩ := eq.path_valid.banned_zero hbanned
  refine ⟨hdebt, hnb, fun t ht => ?_⟩
  exact (DebtRegimeEquilibrium.banned_unfolding terms game.horizon
    eq.path_valid hbanned
    (savingsAt par (eq.governed.eq.state t) (eq.governed.eq.sel t))
    (eq.governed.eq.sel t).retained t ht).2.2.2

omit [DecidableEq J] [Nonempty I] in
/-- **Converse lift.** Any Stage 1256 endogenous equilibrium is
a banned-arm debt equilibrium with the zero debt path, zero
holdings and zero net borrowing, at any quoted rate and any
non-negative cap. With `restriction_recovers_r0`, the banned
arm and the landed economy coincide in both directions. -/
theorem r0_lifts_to_banned
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtRegimeEquilibrium.DebtTerms)
    (_hbanned : terms.allowed = false) (hcap : 0 ≤ terms.cap)
    (base : EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P)
      par menu b T) :
    ∃ eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms,
      eq.base = base ∧ (∀ t, eq.debt t = 0) ∧
        ∀ t, eq.netBorrowing t = 0 := by
  have hpath : DebtRegimeEquilibrium.DebtPathValid (I := I) terms T
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) :=
    ⟨fun t _ => le_rfl, fun t _ => hcap, fun t _ => by ring,
      fun t _ => by simp, fun i t _ => le_rfl,
      fun _ => ⟨fun t _ => rfl, fun t _ => rfl⟩, le_rfl⟩
  obtain ⟨eq, hbase, hdebt, hnb⟩ :=
    DebtRegimeEquilibrium.debt_equilibrium_exists par menu b T
      terms base hpath
  have hd : ∀ t, eq.debt t = 0 := fun t => by rw [hdebt]
  have hn : ∀ t, eq.netBorrowing t = 0 := fun t => by rw [hnb]
  exact ⟨eq, hbase, hd, hn⟩

/-- The equal-value equity share replacing a debt claim of face
`D` on receipts `R` under state weights `π`: expected debt
payment over expected receipts, Stage 807 `equal_value` in
closed form. -/
noncomputable def replacementShare {S : Type*} [Fintype S] (π R : S → ℝ)
    (D : ℝ) : ℝ :=
  ShockIncidence.E π (fun s => min D (R s)) / ShockIncidence.E π R

/-- **Replacement preserves value.** The replacement share lies
in `[0, 1]`, its expected payment equals the debt claim's
expected payment, and its Stage 1210 state-price equity value
equals the debt claim's: initial value is preserved exactly, by
construction. What is not preserved is the state-by-state
profile (`replacement_changes_incidence`). -/
theorem replacement_preserves_value {S : Type*} [Fintype S]
    {π R : S → ℝ} {D : ℝ} (hπ : ∀ s, 0 ≤ π s)
    (hR : ∀ s, 0 ≤ R s) (hD : 0 ≤ D)
    (hE : 0 < ShockIncidence.E π R) :
    0 ≤ replacementShare π R D ∧ replacementShare π R D ≤ 1 ∧
    replacementShare π R D * ShockIncidence.E π R
      = ShockIncidence.E π (fun s => min D (R s)) ∧
    RiskAdjustedComputeEquityValuation.equityValue π
        (fun s => replacementShare π R D * R s)
      = RiskAdjustedComputeEquityValuation.equityValue π
          (fun s => min D (R s)) := by
  have hmin_nonneg : 0 ≤ ShockIncidence.E π (fun s => min D (R s)) := by
    unfold ShockIncidence.E
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hπ s) (le_min hD (hR s))
  have hmin_le : ShockIncidence.E π (fun s => min D (R s))
      ≤ ShockIncidence.E π R := by
    unfold ShockIncidence.E
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (min_le_right D (R s)) (hπ s)
  have hα : replacementShare π R D * ShockIncidence.E π R
      = ShockIncidence.E π (fun s => min D (R s)) := by
    unfold replacementShare
    exact div_mul_cancel₀ _ (ne_of_gt hE)
  have hshare_nonneg : 0 ≤ replacementShare π R D := by
    unfold replacementShare
    exact div_nonneg hmin_nonneg hE.le
  have hshare_le : replacementShare π R D ≤ 1 := by
    unfold replacementShare
    exact (div_le_one hE).2 hmin_le
  have hvalue :
      RiskAdjustedComputeEquityValuation.equityValue π
          (fun s => replacementShare π R D * R s)
        = RiskAdjustedComputeEquityValuation.equityValue π
            (fun s => min D (R s)) := by
    unfold RiskAdjustedComputeEquityValuation.equityValue
      StateContingentComputeClaims.priceOf
    unfold ShockIncidence.E at hα
    rw [← hα, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  exact ⟨hshare_nonneg, hshare_le, hα, hvalue⟩

/-- **Replacement changes incidence.** Equal value is not equal
incidence: the fixed claimant's loss against capital is exactly
the Stage 807 shortfall, positive exactly on the default
states, while the equal-value equity share pays weakly less
than the fixed claim at receipts at or below the flip point
`D / α` and weakly more above it (Stage 1201). The replacement
moves loss from the default states to every state in
proportion, and moves upside the other way. -/
theorem replacement_changes_incidence {S : Type*} [Fintype S]
    (D E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    (∀ s, ComputeLossIncidence.cappedIncidence E
        (fun s => max ((D + E) - R s) 0) 1 s
      = ShockIncidence.shortfall D (R s)) ∧
    (∀ s, 0 < ComputeLossIncidence.cappedIncidence E
        (fun s => max ((D + E) - R s) 0) 1 s
      ↔ s ∈ ShockIncidence.defaults D R) ∧
    (∀ α r : ℝ, 0 < α → α ≤ 1 → 0 ≤ r → r ≤ D / α →
      α * r ≤ min D r) ∧
    (∀ α r : ℝ, 0 < α → D / α ≤ r → min D r ≤ α * r) := by
  have h := ComputeLossIncidence.fixed_claim_incidence_concentrated
    D E hE R
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- The banned-arm terms of an allowed arm: same quoted rate,
cap and collateral share, `allowed` set to `false`. -/
def bannedTerms (terms : DebtRegimeEquilibrium.DebtTerms) :
    DebtRegimeEquilibrium.DebtTerms :=
  { terms with allowed := false }

/-- **Replacement map.** An R1 equilibrium mapped to the banned
arm on the same base path: debt, holdings and net borrowing
replaced by zero, compute investment cash the landed funding
residual `fundsOf savings retained - alloc`. The base state,
selection and price paths are unchanged; what moves is the
funding residual, by `replacement_funding_gap`, and with it
issuance and vote weights — which is why this map need not
land on an equilibrium of the replaced economy in the
quantities the regime pins (`replacement_not_equilibrium_map`). -/
noncomputable def equityReplacement
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtRegimeEquilibrium.DebtTerms) (hcap : 0 ≤ terms.cap)
    (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms) :
    DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T
      (bannedTerms terms) where
  base := eq.base
  debt := fun _ => 0
  holdings := fun _ _ => 0
  netBorrowing := fun _ => 0
  invComputeCash := fun t =>
    FundingPortfolioAndGoodsClosure.fundsOf
        (savingsAt par (eq.base.state t) (eq.base.sel t))
        (eq.base.sel t).retained
      - (eq.base.sel t).alloc
  path_valid :=
    ⟨fun t _ => le_rfl, fun t _ => hcap, fun t _ => by ring,
      fun t _ => by simp, fun i t _ => le_rfl,
      fun _ => ⟨fun t _ => rfl, fun t _ => rfl⟩, le_rfl⟩
  funding := fun t _ => ⟨by
    show (eq.base.sel t).alloc
        + (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par (eq.base.state t) (eq.base.sel t))
            (eq.base.sel t).retained
          - (eq.base.sel t).alloc)
      = DebtRegimeEquilibrium.fundsWithDebt (bannedTerms terms)
          (savingsAt par (eq.base.state t) (eq.base.sel t))
          (eq.base.sel t).retained 0 0
    unfold DebtRegimeEquilibrium.fundsWithDebt
      DebtRegimeEquilibrium.retainedAfterInterest
      DebtRegimeEquilibrium.interestOn
      FundingPortfolioAndGoodsClosure.fundsOf
    ring⟩

omit [DecidableEq J] [Nonempty I] in
/-- **Replacement funding gap, exact.** Date by date, the R1
compute investment cash exceeds the replacement's by exactly
net borrowing minus cash interest on the opening stock. The
replacement preserves the base path and initial claim value; it
does not preserve the funding residual, hence not the compute
investment the regime determines from funds. -/
theorem replacement_funding_gap
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (terms : DebtRegimeEquilibrium.DebtTerms) (hcap : 0 ≤ terms.cap)
    (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms)
    (t : ℕ) (ht : t < T) :
    eq.invComputeCash t
        - (equityReplacement par menu b T terms hcap eq).invComputeCash t
      = eq.netBorrowing t
        - DebtRegimeEquilibrium.interestOn terms (eq.debt t) := by
  have hid := (eq.funding t ht).identity
  unfold DebtRegimeEquilibrium.fundsWithDebt
    DebtRegimeEquilibrium.retainedAfterInterest at hid
  show eq.invComputeCash t
      - (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par (eq.base.state t) (eq.base.sel t))
          (eq.base.sel t).retained
        - (eq.base.sel t).alloc)
    = eq.netBorrowing t
      - DebtRegimeEquilibrium.interestOn terms (eq.debt t)
  unfold FundingPortfolioAndGoodsClosure.fundsOf
  linarith [hid]

/-- **NEGATIVE: replacement is not an equilibrium map.** At the
Stage 1292 witness, the equal-value replacement changes date-0
compute investment cash — the gap is the `1 / 4` borrowed, with
zero opening interest — so a quantity the regime pins through
funds moves under replacement. On the governance side, a
binding vote cap flips the used issuance rule from `1` to
`1 / 2` and the issued successors differ (Stage 1257), so a
replacement that moves shares need not preserve the governance
successor. Equal initial value implies neither equal quantities
nor equal governance; Stage 1294's equivalence must be proved
through the funding identity, not read off this map. -/
theorem replacement_not_equilibrium_map :
    (∃ (P : Type)
      (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds),
      ∃ eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu
          b 2 DebtRegimeEquilibrium.witnessTerms,
        eq.debt = DebtRegimeEquilibrium.witnessDebt ∧
        ∃ hcap : (0 : ℝ)
            ≤ DebtRegimeEquilibrium.witnessTerms.cap,
          (equityReplacement par menu b 2
              DebtRegimeEquilibrium.witnessTerms hcap
              eq).invComputeCash 0
            ≠ eq.invComputeCash 0) ∧
    (∃ c : ComputeConstitutionalAmendments.Constitution,
      c.lo = 1 / 2 ∧
      GovernanceFeedbackAndAmendment.lamUsed c
          VotedOwnership.ex = 1 / 2 ∧
      VotedOwnership.votedRule (1 / 2) VotedOwnership.ex
          VotedOwnership.ex = 1 ∧
      VotedOwnership.issue 1
          (GovernanceFeedbackAndAmendment.lamUsed c
            VotedOwnership.ex) VotedOwnership.ex
        ≠ VotedOwnership.issue 1 1 VotedOwnership.ex) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hEq⟩ :=
    DebtRegimeEquilibrium.debt_regime_witness
  obtain ⟨par, menu, b, eq, hdebt, -, -⟩ := hEq
  have hcap : (0 : ℝ)
      ≤ DebtRegimeEquilibrium.witnessTerms.cap := by
    norm_num [DebtRegimeEquilibrium.witnessTerms]
  have hgap := replacement_funding_gap par menu b 2
    DebtRegimeEquilibrium.witnessTerms hcap eq 0 (by norm_num)
  have hsucc := eq.path_valid.successor 0 (by norm_num)
  rw [hdebt] at hsucc
  norm_num [DebtRegimeEquilibrium.witnessDebt] at hsucc
  have hdebt0 : eq.debt 0 = 0 := by
    rw [hdebt]
    norm_num [DebtRegimeEquilibrium.witnessDebt]
  rw [hdebt0] at hgap
  unfold DebtRegimeEquilibrium.interestOn at hgap
  norm_num at hgap
  have hne : (equityReplacement par menu b 2
        DebtRegimeEquilibrium.witnessTerms hcap
        eq).invComputeCash 0
      ≠ eq.invComputeCash 0 := by
    intro hEqCash
    rw [hEqCash] at hgap
    linarith [hsucc]
  exact ⟨⟨Unit, par, menu, b, eq, hdebt, hcap, hne⟩,
    OwnershipShareMap.vote_cap_changes_rule⟩

/-- **Non-vacuity witness.** The Stage 1292 witness economy in
both arms: the banned and allowed terms form a `SameEconomy`
pair at horizon `2`, differing only in `allowed`, with the same
shadow rate. The replacement share for face `3 / 2` on receipts
`1` and `2` at equal weights is `5 / 6`, computed from expected
payments `5 / 4` and `3 / 2`; value is preserved while the
state payoffs differ in both states (`5 / 6` against `1` in the
default state, `5 / 3` against `3 / 2` above it). The
replacement of the witness equilibrium has zero debt, the same
base path, and date-0 compute investment cash lower by exactly
the `1 / 4` borrowed. -/
theorem regime_comparison_witness :
    (∃ (P : Type)
      (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds),
      SameEconomy par menu b 2
          (bannedTerms DebtRegimeEquilibrium.witnessTerms)
          DebtRegimeEquilibrium.witnessTerms ∧
      ∃ eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu
          b 2 DebtRegimeEquilibrium.witnessTerms,
        eq.debt = DebtRegimeEquilibrium.witnessDebt ∧
        ∃ hcap : (0 : ℝ)
            ≤ DebtRegimeEquilibrium.witnessTerms.cap,
          (∀ t, (equityReplacement par menu b 2
              DebtRegimeEquilibrium.witnessTerms hcap
              eq).debt t = 0) ∧
          (equityReplacement par menu b 2
              DebtRegimeEquilibrium.witnessTerms hcap
              eq).base = eq.base ∧
          eq.invComputeCash 0
            - (equityReplacement par menu b 2
                DebtRegimeEquilibrium.witnessTerms hcap
                eq).invComputeCash 0 = 1 / 4) ∧
    replacementShare ![1 / 2, 1 / 2] ![1, 2] (3 / 2) = 5 / 6 ∧
    (5 / 6 : ℝ) * 1 ≠ min (3 / 2) 1 ∧
    (5 / 6 : ℝ) * 2 ≠ min (3 / 2) 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hEq⟩ :=
    DebtRegimeEquilibrium.debt_regime_witness
  obtain ⟨par, menu, b, eq, hdebt, -, -⟩ := hEq
  have hcap : (0 : ℝ)
      ≤ DebtRegimeEquilibrium.witnessTerms.cap := by
    norm_num [DebtRegimeEquilibrium.witnessTerms]
  have hgap := replacement_funding_gap par menu b 2
    DebtRegimeEquilibrium.witnessTerms hcap eq 0 (by norm_num)
  have hsucc := eq.path_valid.successor 0 (by norm_num)
  rw [hdebt] at hsucc
  norm_num [DebtRegimeEquilibrium.witnessDebt] at hsucc
  have hdebt0 : eq.debt 0 = 0 := by
    rw [hdebt]
    norm_num [DebtRegimeEquilibrium.witnessDebt]
  rw [hdebt0] at hgap
  unfold DebtRegimeEquilibrium.interestOn at hgap
  norm_num at hgap
  have hsame : SameEconomy par menu b 2
      (bannedTerms DebtRegimeEquilibrium.witnessTerms)
      DebtRegimeEquilibrium.witnessTerms :=
    ⟨by simp [bannedTerms, Regime.flag,
        DebtRegimeEquilibrium.witnessTerms],
      by simp [Regime.flag, DebtRegimeEquilibrium.witnessTerms],
      rfl, rfl, rfl⟩
  have hdebt0' : ∀ t, (equityReplacement par menu b 2
        DebtRegimeEquilibrium.witnessTerms hcap eq).debt t = 0 :=
    fun t => rfl
  have hbase' : (equityReplacement par menu b 2
        DebtRegimeEquilibrium.witnessTerms hcap eq).base
      = eq.base := rfl
  have hgap' : eq.invComputeCash 0
        - (equityReplacement par menu b 2
            DebtRegimeEquilibrium.witnessTerms hcap
            eq).invComputeCash 0 = 1 / 4 := by
    linarith [hgap, hsucc]
  have hshare : replacementShare ![1 / 2, 1 / 2] ![1, 2] (3 / 2)
      = 5 / 6 := by
    norm_num [replacementShare, ShockIncidence.E, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact ⟨⟨Unit, par, menu, b, hsame, eq, hdebt, hcap, hdebt0',
    hbase', hgap'⟩, hshare, by norm_num, by norm_num⟩

#print axioms RegimeComparisonFrame.same_economy_shadow_rate
#print axioms RegimeComparisonFrame.restriction_recovers_r0
#print axioms RegimeComparisonFrame.restriction_governed_recovers_r0
#print axioms RegimeComparisonFrame.r0_lifts_to_banned
#print axioms RegimeComparisonFrame.replacement_preserves_value
#print axioms RegimeComparisonFrame.replacement_changes_incidence
#print axioms RegimeComparisonFrame.replacement_funding_gap
#print axioms RegimeComparisonFrame.replacement_not_equilibrium_map
#print axioms RegimeComparisonFrame.regime_comparison_witness
#print axioms RegimeComparisonFrame.Regime
#print axioms RegimeComparisonFrame.SameEconomy
#print axioms RegimeComparisonFrame.replacementShare
#print axioms RegimeComparisonFrame.bannedTerms
#print axioms RegimeComparisonFrame.equityReplacement

end RegimeComparisonFrame
#print axioms RegimeComparisonFrame.Regime.flag
