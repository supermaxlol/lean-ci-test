/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeFirmBudgetPath
import ComputeProjectViabilityPath
import RepeatedShocks
import ComputeReplacementPolicy
import StochasticEconomy
import MarkovStationary
import ShockIncidence
import EscReplacementAndDistribution

/-!
# Stochastic compute solvency (Stage 1192)

Wave 5 puts the Stage 1186 reproducing economy under finite-state Markov
shocks. Stages 1187–1190 made demand, technology, the joint shock law and
the replacement policy state-contingent. This stage is the solvency leg,
and its whole point is quantifier discipline. "The project is solvent"
has three different meanings under shocks, and they are not equivalent:

* *pathwise*: cash is non-negative on every history at every date;
* *stationary-law*: cash is non-negative on the support of a law `μ`
  (Stage 1110 `MarkovStationary.Law`), equivalently the insolvent mass
  `insolventMass μ cashS` is zero;
* *in expectation*: expected cash `∑ s, μ s * cashS s` is non-negative.

**Supplied:** state-contingent budget flows and net cash flows, the law
`μ`, horizons, the fixed claim `D` where used. **Derived:** the
implication chain between the quantifiers, the least reserve for each
reserve concept, the failure form, the default-set mass equivalence,
and the counterexamples separating the quantifiers. Nothing about the
shock law is derived here; stationary laws come from Stage 1110.

* `implication_chain` (headline): pathwise solvency implies law
  solvency for every law, which implies expected solvency and zero
  insolvent mass. Stationarity of the law is not needed for the
  implications; it is what makes the law the relevant one.
* `reserve_sizing_worst_run`: pathwise solvency to horizon `T` holds
  exactly when opening cash covers the largest cumulative prefix
  deficit over all histories (Stage 1149 `solvent_iff_cumulative`
  history by history). The buffer-refill reserve of Stage 826
  (`RepeatedShocks.least_dynamic_reserve`) is the least reserve that
  pays every date while refilling to target, and it implies plain
  solvency. The two reserves are different objects: see
  `refill_reserve_strict`.
* `refill_reserve_strict` (NEGATIVE): a path can be solvent at every
  date while its refill reserve requirement is strictly larger than
  opening cash, because early surpluses are not banked above target.
  Sizing a reserve from the mean, or from the wrong reserve concept,
  understates the requirement.
* `failure_date_stochastic`: on every history where net upkeep stays
  above a positive floor (Stage 1156 `netUpkeep`), viability fails at
  some finite horizon with the Stage 1156 bound, and Stage 1156
  `failure_date` names the first failing date and constraint on that
  history. No almost-sure ruin claim is made: there is no measure on
  histories in this wave, and constructing one is named open.
* `negative_expectation_positive_mass`: negative expected cash forces
  strictly positive insolvent mass. The converse fails
  (`expected_solvent_not_pathwise`): positive expected cash is
  compatible with positive insolvent mass.
* `distributions_state_contingent`: distributions are bounded state by
  state (Stage 1149 `distributions_bounded`), and a constant
  distribution rule calibrated to expected free cash overdraws, by a
  signed amount, in every state whose free cash is below the mean.
  `distributions_reserve_first_statewise` is the Stage B3 reserve-first
  bound read state by state.
* `ownership_no_default_stochastic`: an ownership-financed project has
  no default state at any shock realisation (Stage 808
  `own_shortfall_zero`, `own_no_default` statewise); fixed-claim
  financing defaults exactly on `{s | R s < D}`, and expected shortfall
  and insolvent mass are each positive exactly when that set has
  positive mass (Stage 808 `public_cost_pos_iff` form).
* `viability_quantifiers`: Stage 1156 `Viable` on every history is the
  pathwise form — `viable_iff_cumulative` history by history, plus the
  `viable_financeable` subscription form — and it implies law and
  expected solvency of closing cash. Expected viability is strictly
  weaker, by the NEGATIVE below.
* `expected_solvent_not_pathwise` (NEGATIVE): two states, expected cash
  `1 > 0`, bad-state cash `-1`, insolvent mass `1 / 2`. Expected
  solvency certifies nothing about survival.
* `law_solvent_not_pathwise` (NEGATIVE): solvency on the support of one
  law does not cover zero-mass states reachable on some history.
* `persistent_shortfall_any_quantifier` (retained NEGATIVE): Stage 1150
  `reserve_cannot_fund_persistent_shortfall` on every history — no
  finite reserve funds a permanently negative net cash flow, in any
  quantifier.
* `degenerate_recovers`: constant cash collapses all three quantifiers
  to `0 ≤ c`, so the stochastic layer contains the deterministic
  solvency statement rather than merely resembling it.

**Built on.** Stage 1149 (`Budget`, `Solvent`, `solvent_iff_cumulative`,
`distributions_bounded`), Stage 1156 (`Viable`, `viable_iff_cumulative`,
`viable_financeable`, `failure_date`, `finite_reserve_negative_upkeep`,
`netUpkeep`), Stage 826 (`RepeatedShocks.d`, `window_le`,
`least_dynamic_reserve`), Stage 1150
(`reserve_cannot_fund_persistent_shortfall`), Stage 1040 (`expect`),
Stage 1110 (`MarkovStationary.Law`), Stage 808 (`own_shortfall_zero`,
`own_no_default`, `public_cost_pos_iff`), Stage B3
(`distributions_only_free`).

**Status: PARTIAL.** The quantifier separation, reserve sizing and
default-mass equivalence are proved for finite shock states and
supplied flows. Almost-sure ruin is explicitly open (it needs a measure
on histories, which Wave 5 does not construct); the law `μ` and the
state-contingent flows are supplied, not derived from the Stage 1186
economy — that assembly is Stages 1193–1196.

**Not claimed.** Dividends or reserves as insurance. That expected
solvency, or solvency under one stationary law, implies survival on any
particular history. Any number about a real project or a real economy.
-/

namespace StochasticComputeSolvency

open scoped BigOperators
open Finset ComputeFirmBudgetPath

variable {S : Type*} [Fintype S]

/-- *Pathwise* solvency: cash non-negative on every history at every
date. The strongest quantifier. -/
def PathwiseSolvent (cash : (ℕ → S) → ℕ → ℝ) : Prop :=
  ∀ h t, 0 ≤ cash h t

/-- *In expectation* solvency: expected cash under the law `μ` is
non-negative. The weakest quantifier. -/
def ExpectedSolvent (μ : S → ℝ) (cashS : S → ℝ) : Prop :=
  0 ≤ ∑ s, μ s * cashS s

/-- *Stationary-law* solvency: cash non-negative on the support of the
law `μ`. Zero-mass states are not covered. -/
def LawSolvent (μ : S → ℝ) (cashS : S → ℝ) : Prop :=
  ∀ s, μ s ≠ 0 → 0 ≤ cashS s

/-- The mass the law `μ` puts on insolvent states. -/
noncomputable def insolventMass (μ cashS : S → ℝ) : ℝ :=
  ∑ s, if cashS s < 0 then μ s else 0

/-- A budget whose only line is a given net cash flow path: receipts
carry the (signed) net flow, every other line is zero, opening cash is
the reserve `R0`. This puts an arbitrary state-contingent net flow
inside Stage 1149's budget interface without changing its cash path. -/
def budgetOf (f : ℕ → ℝ) (R0 : ℝ) : Budget where
  receipts := f
  resaleProceeds := fun _ => 0
  financeIn := fun _ => 0
  inputCost := fun _ => 0
  wages := fun _ => 0
  maintenance := fun _ => 0
  capex := fun _ => 0
  distributions := fun _ => 0
  reserveIn := fun _ => 0
  reserveDraw := fun _ => 0
  cash0 := R0
  reserve0 := 0

/-- **The implication chain (headline).** Pathwise solvency implies law
solvency for every law, and law solvency implies expected solvency and
zero insolvent mass. The converses are the NEGATIVEs below; the three
quantifiers are proved different, not merely distinguished in prose.
`hlink` says each state's cash is realised on some history at some
date, which is what lets the pathwise statement speak about states. -/
theorem implication_chain (cash : (ℕ → S) → ℕ → ℝ) (cashS : S → ℝ)
    (hlink : ∀ s, ∃ h t, cashS s = cash h t)
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ) :
    (PathwiseSolvent cash → LawSolvent μ cashS) ∧
    (LawSolvent μ cashS → ExpectedSolvent μ cashS) ∧
    (LawSolvent μ cashS → insolventMass μ cashS = 0) := by
  refine ⟨fun hpath s _ => ?_, fun hlaw => ?_, fun hlaw => ?_⟩
  · obtain ⟨h, t, ht⟩ := hlink s
    rw [ht]
    exact hpath h t
  · unfold ExpectedSolvent
    apply Finset.sum_nonneg
    intro s _
    by_cases hs : μ s = 0
    · rw [hs, zero_mul]
    · exact mul_nonneg (hμ.1 s) (hlaw s hs)
  · unfold insolventMass
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : cashS s < 0
    · rw [ite_eq_left hs]
      by_contra hne
      exact absurd (hlaw s hne) (not_le_of_gt hs)
    · rw [ite_eq_right hs]

/-- Expected solvency under a one-step kernel row is Stage 1040's
one-step expectation being non-negative. -/
theorem expected_solvent_one_step (P : S → S → ℝ) (cashS : S → ℝ)
    (s₀ : S) :
    ExpectedSolvent (P s₀) cashS ↔
      0 ≤ StochasticEconomy.expect P cashS s₀ :=
  Iff.rfl

omit [Fintype S] in
/-- **Reserve sizing from the worst run, not the mean.** Pathwise
solvency to horizon `T` holds exactly when opening cash `R0` covers
every cumulative prefix deficit on every history (Stage 1149
`solvent_iff_cumulative` history by history): the required reserve is
derived from the shock set, not supplied. The Stage 826 refill reserve
is characterised separately — least reserve paying every date while
refilling to target is the largest window deficit `d` — and refill
solvency implies plain solvency. `refill_reserve_strict` shows the
converse fails. -/
theorem reserve_sizing_worst_run (f : (ℕ → S) → ℕ → ℝ) (R0 : ℝ)
    (hR0 : 0 ≤ R0) (T N : ℕ) :
    ((∀ h, (budgetOf (f h) R0).Solvent T) ↔
      ∀ h t, t ≤ T → -(∑ s ∈ Finset.range t, f h s) ≤ R0) ∧
    ((∀ h t, t < N →
        max (- f h t) 0 ≤
          R0 - RepeatedShocks.d (fun s => - f h s) t) ↔
      ∀ h t, t ≤ N → RepeatedShocks.d (fun s => - f h s) t ≤ R0) ∧
    ((∀ h t, t ≤ N → RepeatedShocks.d (fun s => - f h s) t ≤ R0) →
      ∀ h, (budgetOf (f h) R0).Solvent N) := by
  have hnet : ∀ h s, (budgetOf (f h) R0).net s = f h s := by
    intro h s
    simp [budgetOf, Budget.net]
  refine ⟨⟨fun hsolv h t ht => ?_, fun hdef h => ?_⟩,
    ⟨fun hpay h t ht => ?_, fun hd h t ht => ?_⟩, fun hd h => ?_⟩
  · have hh := (solvent_iff_cumulative (b := budgetOf (f h) R0) T).mp
      (hsolv h) t ht
    change 0 ≤ R0 + ∑ s ∈ Finset.range t, (budgetOf (f h) R0).net s at hh
    rw [Finset.sum_congr rfl (fun s _ => hnet h s)] at hh
    linarith
  · rw [solvent_iff_cumulative (b := budgetOf (f h) R0) T]
    intro t ht
    change 0 ≤ R0 + ∑ s ∈ Finset.range t, (budgetOf (f h) R0).net s
    rw [Finset.sum_congr rfl (fun s _ => hnet h s)]
    have := hdef h t ht
    linarith
  · exact (RepeatedShocks.least_dynamic_reserve (fun s => - f h s) N
      hR0).mp (fun t ht => hpay h t ht) t ht
  · exact (RepeatedShocks.least_dynamic_reserve (fun s => - f h s) N
      hR0).mpr (fun t ht => hd h t ht) t ht
  · rw [solvent_iff_cumulative (b := budgetOf (f h) R0) N]
    intro t ht
    change 0 ≤ R0 + ∑ s ∈ Finset.range t, (budgetOf (f h) R0).net s
    rw [Finset.sum_congr rfl (fun s _ => hnet h s)]
    have hwin := RepeatedShocks.window_le (fun s => - f h s) t 0
      (Nat.zero_le t)
    rw [← Finset.range_eq_Ico, Finset.sum_neg_distrib] at hwin
    have hd' := hd h t ht
    linarith

/-- **NEGATIVE: the refill reserve is strictly stronger than solvency.**
Net flow `+5` then `-6` with opening cash `1`: cash is `1, 6, 0`, solvent
at every date, but the Stage 826 window deficit reaches `6 > 1` because
the early surplus is not banked above the refill target. Sizing from
the wrong reserve concept — or from the mean — understates the
requirement; the two reserves must not be conflated. -/
theorem refill_reserve_strict :
    ∃ (f : (ℕ → Fin 1) → ℕ → ℝ) (R0 : ℝ),
      (∀ h, (budgetOf (f h) R0).Solvent 2) ∧
      ¬ (∀ h t, t ≤ 2 → RepeatedShocks.d (fun s => - f h s) t ≤ R0) := by
  refine ⟨fun _ t => if t = 0 then 5 else if t = 1 then -6 else 0, 1,
    fun h t ht => ?_, fun hd => ?_⟩
  · interval_cases t <;>
      norm_num [budgetOf, Budget.cash, Budget.net,
        Finset.sum_range_succ]
  · have hwin := RepeatedShocks.window_le
      (fun s => - (if s = 0 then (5 : ℝ) else if s = 1 then -6 else 0))
      2 1 (by norm_num)
    rw [Finset.sum_Ico_eq_sum_range] at hwin
    norm_num [Finset.sum_range_succ] at hwin
    have hd' := hd (fun _ => 0) 2 (le_refl 2)
    dsimp only at hd'
    linarith

omit [Fintype S] in
/-- **Failure on histories with permanently positive net upkeep.** If
net upkeep (Stage 1156 `netUpkeep`) stays above a floor `s > 0` on a
history, viability on that history fails at some finite horizon with
the Stage 1156 bound `cash0 + q * (Kc 0 - B) < T * s`, and Stage 1156
`failure_date` names the first failing date and which constraint binds
there. This is a pathwise statement quantified over histories; no
almost-sure ruin claim is made, since Wave 5 has no measure on
histories. -/
theorem failure_date_stochastic
    {b : (ℕ → S) → Budget}
    {Kc I δw δr δo : (ℕ → S) → ℕ → ℝ}
    {Clearing : (ℕ → S) → ℕ → Prop} {q B s : ℝ} (hs : 0 < s)
    (hKc : ∀ h t, Kc h (t + 1)
      = (1 - (δw h t + δr h t + δo h t)) * Kc h t + I h t)
    (hcapex : ∀ h t, (b h).capex t = q * I h t) (hq : 0 ≤ q)
    (hfin : ∀ h t, (b h).financeIn t = 0 ∧ (b h).distributions t = 0)
    (hupkeep : ∀ h t, s ≤ ComputeProjectViabilityPath.netUpkeep (b h)
      (Kc h) (δw h) (δr h) (δo h) q t) :
    ∀ h, ∃ T t, t ≤ T ∧
      ((t < T ∧ ¬ Clearing h t) ∨ Kc h t < B ∨ (b h).cash t < 0 ∨
        (b h).cash t < (b h).reserve t) ∧
      (∀ u < t, ¬ ((u < T ∧ ¬ Clearing h u) ∨ Kc h u < B ∨
        (b h).cash u < 0 ∨ (b h).cash u < (b h).reserve u)) ∧
      (b h).cash0 + q * (Kc h 0 - B) < T * s := by
  intro h
  obtain ⟨T, hfail, hbound⟩ :=
    ComputeProjectViabilityPath.finite_reserve_negative_upkeep
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (q := q) (B := B) (s := s)
      (hKc h) (hcapex h) hq (hfin h) hs (hupkeep h)
  obtain ⟨t, htT, hbind, hfirst⟩ :=
    ComputeProjectViabilityPath.failure_date
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (B := B) (T := T) hfail
  exact ⟨T, t, htT, hbind, hfirst, hbound⟩

/-- **Negative expected cash forces positive insolvent mass.** The
finite-horizon, law-level form of ruin: if the mean is below zero, the
law must put mass on insolvent states. The converse is false
(`expected_solvent_not_pathwise`), which is exactly the gap between
the expectation quantifier and the law quantifier. -/
theorem negative_expectation_positive_mass (μ cashS : S → ℝ)
    (hμ : MarkovStationary.Law μ)
    (hneg : ∑ s, μ s * cashS s < 0) :
    0 < insolventMass μ cashS := by
  by_contra hcon
  push Not at hcon
  have hmass0 : insolventMass μ cashS = 0 := by
    apply le_antisymm hcon
    unfold insolventMass
    apply Finset.sum_nonneg
    intro s _
    by_cases hs : cashS s < 0
    · rw [ite_eq_left hs]; exact hμ.1 s
    · rw [ite_eq_right hs]
  have hlaw : LawSolvent μ cashS := by
    intro s hs
    by_contra hc
    push Not at hc
    have hterm : (if cashS s < 0 then μ s else 0) ≤
        insolventMass μ cashS :=
      Finset.single_le_sum
        (f := fun s => if cashS s < 0 then μ s else 0)
        (fun s _ => by
          by_cases h' : cashS s < 0
          · rw [ite_eq_left h']; exact hμ.1 s
          · rw [ite_eq_right h']) (Finset.mem_univ s)
    rw [ite_eq_left hc, hmass0] at hterm
    exact hs (le_antisymm hterm (hμ.1 s))
  have hexp : 0 ≤ ∑ s, μ s * cashS s := by
    apply Finset.sum_nonneg
    intro s _
    by_cases hs : μ s = 0
    · rw [hs, zero_mul]
    · exact mul_nonneg (hμ.1 s) (hlaw s hs)
  exact absurd hexp (not_le_of_gt hneg)

/-- **Distributions are state-contingent or they overdraw.** State by
state, solvency through the next date bounds distributions (Stage 1149
`distributions_bounded`). A constant distribution rule set at expected
free cash overdraws by the signed amount `c - F s₀` in every state
whose free cash `F s₀` is below that mean: calibrating payouts to the
expectation quantifier breaks the pathwise one. -/
theorem distributions_state_contingent {H : Type*} [Fintype H]
    (b : S → Budget) (α : H → ℝ) (hα : ∑ i, α i = 1) (t : ℕ)
    (hsolv : ∀ s, (b s).Solvent (t + 1))
    (μ F : S → ℝ) (s₀ : S)
    (hlt : F s₀ < ∑ s, μ s * F s) :
    (∀ s, (b s).distributions t ≤ (b s).cash t + (b s).receipts t
        + (b s).resaleProceeds t + (b s).financeIn t
        - (b s).inputCost t - (b s).wages t - (b s).maintenance t
        - (b s).capex t ∧
      (∑ i, α i * (b s).distributions t) = (b s).distributions t) ∧
    0 < (∑ s, μ s * F s) - F s₀ ∧
    ¬ ((∑ s, μ s * F s) ≤ F s₀) := by
  refine ⟨fun s => distributions_bounded (b := b s) α hα t (hsolv s),
    by linarith, not_le_of_gt hlt⟩

omit [Fintype S] in
/-- **Stage B3 reserve-first, state by state.** In each state,
distributions bounded by free cash after the reserve, less the buffer
for later net flows, are at most free cash, leave every later bill
affordable, split by shares, and pay each owner non-negatively. Owners
are paid after replacement in every state, not on average. -/
theorem distributions_reserve_first_statewise {P : Type*}
    {book : S → RecognisedReceipts.DatedBook P} {lines : S → Budget}
    {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (t : ℕ) (xs : List ℝ)
    (hd0 : ∀ s, 0 ≤ (lines s).distributions t)
    (hd : ∀ s, (lines s).distributions t
      ≤ (EscFinancedProject.escBudget (book s) (lines s)).freeCash t
        - FormationLedgerCore.bufferNeeded xs) :
    ∀ s, (lines s).distributions t
        ≤ (EscFinancedProject.escBudget (book s) (lines s)).freeCash t ∧
      FormationLedgerCore.CashSafe
        ((EscFinancedProject.escBudget (book s) (lines s)).freeCash t
          - (lines s).distributions t) xs ∧
      (∑ i, α i * (lines s).distributions t)
        = (lines s).distributions t ∧
      ∀ i, 0 ≤ α i * (lines s).distributions t :=
  fun s => EscReplacementAndDistribution.distributions_only_free
    (b := book s) (lines := lines s) α hα hsum t xs (hd0 s) (hd s)

/-- **Ownership has no default state; fixed claims do.** An
ownership-financed project owes a share `α ≤ 1` of realised revenue, so
its shortfall is zero at every shock realisation and its default set is
empty (Stage 808 `own_shortfall_zero`, `own_no_default`). Fixed-claim
financing with face `D` defaults exactly on `{s | R s < D}`, and both
expected shortfall and insolvent mass are positive exactly when that
set has positive mass (Stage 808 `public_cost_pos_iff`). Risk is moved
to the owner, not removed; what ownership removes is the default
state. -/
theorem ownership_no_default_stochastic {α D : ℝ} {R μ : S → ℝ}
    (hα1 : α ≤ 1) (hR : ∀ s, 0 ≤ R s) (hμ : MarkovStationary.Law μ) :
    (∀ s, ShockIncidence.shortfall (α * R s) (R s) = 0) ∧
    Finset.univ.filter (fun s => R s < α * R s) = ∅ ∧
    (0 < ShockIncidence.E μ (fun s => ShockIncidence.shortfall D (R s))
      ↔ ∃ s, 0 < μ s ∧ R s < D) ∧
    (0 < insolventMass μ (fun s => R s - D)
      ↔ ∃ s, 0 < μ s ∧ R s < D) := by
  refine ⟨fun s => ShockIncidence.own_shortfall_zero (α := α) (r := R s)
      hα1 (hR s),
    ShockIncidence.own_no_default (α := α) (R := R) hα1 hR,
    ShockIncidence.public_cost_pos_iff (π := μ) (R := R) (D := D) hμ.1,
    ⟨fun hmass => ?_, fun hex => ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have h0 : insolventMass μ (fun s => R s - D) = 0 := by
      unfold insolventMass
      apply Finset.sum_eq_zero
      intro s _
      by_cases hs : R s - D < 0
      · rw [ite_eq_left hs]
        by_contra hne
        have hpos : 0 < μ s := lt_of_le_of_ne (hμ.1 s) (Ne.symm hne)
        exact absurd (hcon s hpos) (not_le_of_gt (by linarith))
      · rw [ite_eq_right hs]
    rw [h0] at hmass
    exact lt_irrefl 0 hmass
  · obtain ⟨s, hμs, hsD⟩ := hex
    have hterm : (if R s - D < 0 then μ s else 0) ≤
        insolventMass μ (fun s => R s - D) :=
      Finset.single_le_sum
        (f := fun s => if R s - D < 0 then μ s else 0)
        (fun s _ => by
          by_cases h' : R s - D < 0
          · rw [ite_eq_left h']; exact hμ.1 s
          · rw [ite_eq_right h']) (Finset.mem_univ s)
    rw [ite_eq_left (by linarith : R s - D < 0)] at hterm
    linarith

/-- **Viability in the three quantifiers.** Stage 1156 `Viable` on
every history is the pathwise form: `viable_iff_cumulative` history by
history, and the `viable_financeable` subscription-price form. It
implies law and expected solvency of closing cash under any law.
Expected viability is strictly weaker: `expected_solvent_not_pathwise`
has positive expected cash with positive insolvent mass, so no
expectation statement recovers the pathwise one. -/
theorem viability_quantifiers
    {b : (ℕ → S) → Budget}
    {Kc I δw δr δo : (ℕ → S) → ℕ → ℝ}
    {Clearing : (ℕ → S) → ℕ → Prop} {B S₀ K R : ℝ} (T : ℕ)
    (hKc : ∀ h t, Kc h (t + 1)
      = (1 - (δw h t + δr h t + δo h t)) * Kc h t + I h t)
    (hcash : ∀ h, (b h).cash0 = S₀ - (K + R))
    (μ : S → ℝ) (hμ : MarkovStationary.Law μ) :
    ((∀ h, ComputeProjectViabilityPath.Viable (b h) (Kc h) (I h)
        (δw h) (δr h) (δo h) (Clearing h) B T) ↔
      ∀ h, (∀ t < T, Clearing h t) ∧
        (∀ t ≤ T, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall (Kc h) (I h) (δw h)
              (δr h) (δo h) s ≤ Kc h 0 - B) ∧
        (∀ t ≤ T, 0 ≤ (b h).cash0 + ∑ s ∈ Finset.range t, (b h).net s) ∧
        ∀ t ≤ T, (b h).reserve t ≤ (b h).cash t) ∧
    ((∀ h, ComputeProjectViabilityPath.Viable (b h) (Kc h) (I h)
        (δw h) (δr h) (δo h) (Clearing h) B T) ↔
      ∀ h, (∀ t < T, Clearing h t) ∧ (∀ t ≤ T, B ≤ Kc h t) ∧
        (∀ t ≤ T, (b h).reserve t ≤ (b h).cash t) ∧
        K + R + FormationLedgerCore.bufferNeeded
          ((List.range T).map (b h).net) ≤ S₀) ∧
    ((∀ h, ComputeProjectViabilityPath.Viable (b h) (Kc h) (I h)
        (δw h) (δr h) (δo h) (Clearing h) B T) →
      LawSolvent μ (fun s => (b (fun _ => s)).cash T) ∧
      ExpectedSolvent μ (fun s => (b (fun _ => s)).cash T) ∧
      insolventMass μ (fun s => (b (fun _ => s)).cash T) = 0) := by
  refine ⟨⟨fun hv h => ?_, fun hc h => ?_⟩,
    ⟨fun hv h => ?_, fun hc h => ?_⟩, fun hv => ?_⟩
  · exact (ComputeProjectViabilityPath.viable_iff_cumulative
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (B := B) (hKc h) T).mp
      (hv h)
  · exact (ComputeProjectViabilityPath.viable_iff_cumulative
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (B := B) (hKc h) T).mpr
      (hc h)
  · exact (ComputeProjectViabilityPath.viable_financeable
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (B := B) S₀ K R T
      (hcash h)).mp (hv h)
  · exact (ComputeProjectViabilityPath.viable_financeable
      (b := b h) (Kc := Kc h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (Clearing := Clearing h) (B := B) S₀ K R T
      (hcash h)).mpr (hc h)
  · have hlaw : LawSolvent μ (fun s => (b (fun _ => s)).cash T) := by
      intro s _
      exact (hv (fun _ => s)).2.2.1 T (le_refl T)
    exact ⟨hlaw,
      (implication_chain (fun h _ => (b h).cash T)
        (fun s => (b (fun _ => s)).cash T)
        (fun s => ⟨fun _ => s, 0, rfl⟩) μ hμ).2.1 hlaw,
      (implication_chain (fun h _ => (b h).cash T)
        (fun s => (b (fun _ => s)).cash T)
        (fun s => ⟨fun _ => s, 0, rfl⟩) μ hμ).2.2 hlaw⟩

/-- **NEGATIVE: expected solvency is not solvency.** Two equally likely
states, cash `3` and `-1`: expected cash is `1 > 0`, yet the bad state
is insolvent and carries insolvent mass `1 / 2`. An expectation
certificate says nothing about survival on the realised history. -/
theorem expected_solvent_not_pathwise :
    ExpectedSolvent (fun _ : Fin 2 => 1 / 2)
        (fun s => if s = 0 then 3 else -1) ∧
      (0 : ℝ) < ∑ s : Fin 2, (1 / 2 : ℝ)
        * (if s = 0 then (3 : ℝ) else -1) ∧
      insolventMass (fun _ : Fin 2 => 1 / 2)
        (fun s => if s = 0 then 3 else -1) = 1 / 2 ∧
      ¬ LawSolvent (fun _ : Fin 2 => 1 / 2)
        (fun s => if s = 0 then 3 else -1) ∧
      ¬ PathwiseSolvent
        (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [ExpectedSolvent, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [insolventMass, Fin.sum_univ_two]
  · intro hlaw
    have h := hlaw 1 (by norm_num)
    norm_num at h
  · intro hpath
    have h := hpath (fun _ => 1) 0
    norm_num at h

/-- **NEGATIVE: law solvency is not pathwise solvency.** A law putting
all mass on the good state certifies law solvency, expected solvency
and zero insolvent mass, while the zero-mass bad state — reachable on
the constant bad history — is insolvent. Solvency on the support of one
stationary law does not cover states that law never visits. -/
theorem law_solvent_not_pathwise :
    LawSolvent (fun s : Fin 2 => if s = 0 then 1 else 0)
        (fun s => if s = 0 then 3 else -1) ∧
      ExpectedSolvent (fun s : Fin 2 => if s = 0 then 1 else 0)
        (fun s => if s = 0 then 3 else -1) ∧
      insolventMass (fun s : Fin 2 => if s = 0 then 1 else 0)
        (fun s => if s = 0 then 3 else -1) = 0 ∧
      ¬ PathwiseSolvent
        (fun (h : ℕ → Fin 2) _ => if h 0 = 0 then (3 : ℝ) else -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    fin_cases s
    · norm_num
    · norm_num at hs
  · norm_num [ExpectedSolvent, Fin.sum_univ_two]
  · norm_num [insolventMass, Fin.sum_univ_two]
  · intro hpath
    have h := hpath (fun _ => 1) 0
    norm_num at h

omit [Fintype S] in
/-- **Retained NEGATIVE: no finite reserve funds a persistent
shortfall, in any quantifier.** Stage 1150
`reserve_cannot_fund_persistent_shortfall` read history by history: if
preserving the target costs more than net inflow by a floor `s > 0` at
every date on every history, the reserve goes negative in finite time
on every history, so pathwise solvency fails outright — and with it
every weaker quantifier that pathwise solvency would have implied. A
reserve delays the date; it does not change the sign. -/
theorem persistent_shortfall_any_quantifier
    {F g I δw δr δo : (ℕ → S) → ℕ → ℝ} {q B s : ℝ} (hs : 0 < s)
    (h₀ : ℕ → S)
    (hF : ∀ h t, F h (t + 1) = F h t + g h t - q * I h t)
    (hpreserve : ∀ h t, I h t = (δw h t + δr h t + δo h t) * B)
    (hgap : ∀ h t, s ≤ q * (δw h t + δr h t + δo h t) * B - g h t) :
    (∀ h, ∃ T : ℕ, F h T < 0) ∧
      ¬ PathwiseSolvent (fun h t => F h t) := by
  have hfail : ∀ h, ∃ T : ℕ, F h T < 0 := fun h =>
    ComputeReplacementPolicy.reserve_cannot_fund_persistent_shortfall
      (F := F h) (g := g h) (I := I h) (δw := δw h) (δr := δr h)
      (δo := δo h) (q := q) (B := B) (s := s)
      (hF h) (hpreserve h) hs (hgap h)
  refine ⟨hfail, fun hpath => ?_⟩
  obtain ⟨T, hT⟩ := hfail h₀
  exact absurd (hpath h₀ T) (not_le_of_gt hT)

/-- **Degenerate regression.** Constant cash `c` in every state
collapses all three quantifiers to the deterministic statement
`0 ≤ c`, with insolvent mass `1` exactly when `c < 0`: the stochastic
layer contains deterministic solvency, it does not merely resemble
it. -/
theorem degenerate_recovers (μ : S → ℝ) (hμ : MarkovStationary.Law μ)
    (c : ℝ) (s₀ : S) :
    (ExpectedSolvent μ (fun _ => c) ↔ 0 ≤ c) ∧
    (LawSolvent μ (fun _ => c) ↔ 0 ≤ c) ∧
    (PathwiseSolvent (S := S) (fun _ _ => c) ↔ 0 ≤ c) ∧
    insolventMass μ (fun _ => c) = if c < 0 then 1 else 0 := by
  have hex : ∃ s, μ s ≠ 0 := by
    by_contra hc
    push Not at hc
    have hsum := hμ.2
    simp [hc] at hsum
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h s _ => h⟩,
    ⟨fun h => h (fun _ => s₀) 0, fun h _ _ => h⟩, ?_⟩
  · have hsum : ∑ s, μ s * c = c := by
      rw [← Finset.sum_mul, hμ.2, one_mul]
    unfold ExpectedSolvent at h
    rw [hsum] at h
    exact h
  · have hsum : ∑ s, μ s * c = c := by
      rw [← Finset.sum_mul, hμ.2, one_mul]
    unfold ExpectedSolvent
    rw [hsum]
    exact h
  · obtain ⟨s, hs⟩ := hex
    exact h s hs
  · by_cases hc : c < 0
    · rw [ite_eq_left hc]
      have hmass : insolventMass μ (fun _ => c) = ∑ s, μ s := by
        unfold insolventMass
        apply Finset.sum_congr rfl
        intro s _
        simp [hc]
      rw [hmass]
      exact hμ.2
    · rw [ite_eq_right hc]
      unfold insolventMass
      apply Finset.sum_eq_zero
      intro s _
      simp [hc]

#print axioms StochasticComputeSolvency.implication_chain
#print axioms StochasticComputeSolvency.expected_solvent_one_step
#print axioms StochasticComputeSolvency.reserve_sizing_worst_run
#print axioms StochasticComputeSolvency.refill_reserve_strict
#print axioms StochasticComputeSolvency.failure_date_stochastic
#print axioms StochasticComputeSolvency.negative_expectation_positive_mass
#print axioms StochasticComputeSolvency.distributions_state_contingent
#print axioms StochasticComputeSolvency.distributions_reserve_first_statewise
#print axioms StochasticComputeSolvency.ownership_no_default_stochastic
#print axioms StochasticComputeSolvency.viability_quantifiers
#print axioms StochasticComputeSolvency.expected_solvent_not_pathwise
#print axioms StochasticComputeSolvency.law_solvent_not_pathwise
#print axioms StochasticComputeSolvency.persistent_shortfall_any_quantifier
#print axioms StochasticComputeSolvency.degenerate_recovers

end StochasticComputeSolvency
