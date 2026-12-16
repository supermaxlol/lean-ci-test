/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeRecognitionAppeals
import ComputeEscrowReserveWaterfall
import ComputeSupplierOwnerLossPriority
import ComputeEnterpriseResolution
import ComputeGovernanceAppeals

/-!
# Dispute, appeal and resolution (Stage 1345)

A disputed amount travels one path with five gates, and the landed base prices each gate
separately: Stage 1219 (appeal rounds decay residual error geometrically, delay is priced into
the funding buffer, finality bounds what an appeal can still move, a finite optimal round count
exists when delay is priced), Stage 1234 (standing, bond and filing window gate a governance
appeal; the arbiter is an actor with a bribe bound; finality locks even a captured decision),
Stage 1223 (escrowed cash is not reserve cash before release; the release join seeds opening
cash and reserve exactly once), Stage 1214 (the supplier–replacement–owner waterfall exhausts
receipts and shortfall exactly once, junior legs paid only after senior legs are whole), and
Stage 1215 (resolution triggers distinct, limited-liability accounting splits capped loss from
write-off, resolution is not restoration, a bailout is a transfer). No landed stage states the
path at one tuple: the same disputed amount, appeal process, governance appeal, waterfall and
resolution record read together, from filing through rounds and finality to allocation and
write-off, with every loss term still present.

`DisputePackage` joins those records at one weight profile, threshold, liquid-wealth profile,
filing date, error-loss value, disputed amount, escrow held and recovery. Headline
`dispute_to_resolution_path` derives there: the appeal can be filed, residual error is antitone
in rounds and at the allowed count at most the initial error, total appeal cost splits into
residual error loss plus delay cost, the waterfall pays out exactly receipts when receipts fall
short of dues with the shortfall assigned whole and positive, no ordering pays every leg in
full, the write-off is positive and exactly closes assets to dues, and recovery is capped by
the escrow held with recovered plus unrecovered equal to the disputed amount. The path
allocates the loss; it does not remove it.

**Results.** `DisputePackage`; readings `residualAt`, `totalCostAt`, `canAppeal`, `totalDues`,
`totalPaid`, `shortfallAt`, `writeOffAt`, `recovered`, `unrecovered`; appeal legs
`appeal_decay_leg`, `optimal_rounds_leg`, `residual_bounds`, `cost_split_and_nonneg` (1219);
governance legs `standing_leg`, `canAppeal_components`, `arbiter_leg`,
`governance_finality_leg` (1234); `finality_ledger_leg` (1219); waterfall legs `waterfall_leg`,
`priority_leg` (1214); escrow leg `escrow_release_leg` (1223); resolution legs
`resolution_accounting_leg`, `triggers_distinct` (1215); `recovery_bounds`; headline
`dispute_to_resolution_path`; witness `witnessPackage` with `witness_delay_unbounded` and
`witness_values_and_hypotheses` (residual `1 / 8` after three rounds, total appeal cost `4`,
waterfall pays `7` of dues `9`, shortfall `2`, write-off `4` closing assets `5` to dues `9`,
recovery `4` of disputed `6` with `2` unrecovered, every headline hypothesis discharged).

**NEGATIVE.** `negative_uncorrecting_rounds_and_delay` (survival factor one leaves residual
error at its initial value at every round count; delay raises the required buffer past fixed
subscriptions), `negative_window_and_bond_bar` (late filing or an unpostable bond bars appeal
at every date; the exhibited appeal-theatre regime runs its rounds while the affected holder
cannot file), `negative_priority_not_elimination_at_package` (no ordering pays every leg in
full from short receipts; total shortfall unchanged),
`negative_resolution_not_restoration_at_package` (every outcome leaves a positive write-off
when dues exceed assets), `negative_escrow_not_reserve_at_package` (before release operating
cash and the seeded reserve are zero however large the locked escrow balance),
`negative_bailout_is_transfer_at_package` (making claimants whole costs exactly the shortfall
and still does not pay every leg from receipts).

**Built on.** Stage 1219 (`DynamicComputeRecognitionAppeals.AppealProcess`, `residualError`,
`totalAppealCost`, `appeal_error_decay`, `optimal_appeal_length`, `finality_bounds_correction`,
`appeals_delay_funding`), Stage 1234 (`ComputeGovernanceAppeals.GovernanceAppeal`, `Standing`,
`CanAppeal`, `standing_threshold_incidence`, `arbiter_incentives_governance`,
`finality_governance`, `appeal_theatre`), Stage 1223
(`ComputeEscrowReserveWaterfall.EscrowReserveState`, `seedBudget`, `release_join_identity`,
`escrow_not_reserve`), Stage 1214 (`ComputeSupplierOwnerLossPriority.Waterfall`, `paySupplier`,
`payReplacement`, `payOwner`, `waterfall_exhausts`, `absolute_priority_form`,
`priority_not_elimination`), Stage 1215 (`ComputeEnterpriseResolution.Resolution`,
`ResolutionOutcome`, `Insolvent`, `Illiquid`, `limited_liability_accounting`,
`resolution_not_restoration`).

**Status: PARTIAL.** Supplied: appeal technology (initial error, survival factor, rounds,
delay cost), governance appeal (appellant, arbiter, bond, window), weights, threshold, liquid
wealth, filing date, error-loss value, waterfall receipts and dues, resolution assets, dues,
owner loss and write-off fields, disputed amount, escrow held, recovery. Derived here: the
joined dispute-to-resolution path at one package, residual and cost bounds, recovery capping,
the NEGATIVE boundaries at the package, witness values. Named remainders: binding to the
canonical economic state of Stage 1317 awaits its integration, so the path is stated over the
landed subsystem records it will carry, not the canonical state itself; the escrow leg is
quantified over the Stage 1223 state rather than read off a package field, so no single
transition yet moves the disputed amount from escrow held, through the appeal, into waterfall
receipts; thresholds, bonds, windows and the priority order are supplied rules, not derived
from the constitution; collectability of bond, write-off and recovery is not addressed.

**Not claimed.** Appeal guarantees correction, at any round count, window or bond; finality
protects the correct decision rather than the settled one; priority, escrow or resolution
removes loss rather than assigning it; any number about a real dispute, arbiter or enterprise.
-/

namespace DisputeAppealAndResolution

open scoped BigOperators

variable {I : Type*}

/-- One dispute tuple for the canonical economy: the Stage 1219 appeal process, the Stage 1234
governance appeal over holders `I`, the Stage 1214 waterfall that allocates what is finally
paid, and the Stage 1215 resolution record, read at one weight profile, standing threshold,
liquid-wealth profile, filing date, error-loss value, disputed amount, escrow held against the
dispute and recovery. Every field is supplied; the stage derives the path they jointly impose. -/
structure DisputePackage (I : Type*) where
  appeal : DynamicComputeRecognitionAppeals.AppealProcess
  governance : ComputeGovernanceAppeals.GovernanceAppeal I
  waterfall : ComputeSupplierOwnerLossPriority.Waterfall
  resolution : ComputeEnterpriseResolution.Resolution
  weights : I → ℝ
  threshold : ℝ
  liquid : I → ℝ
  filed : ℕ
  errorValue : ℝ
  disputedAmount : ℝ
  escrowHeld : ℝ
  recovery : ℝ

/-- Residual error mass at the package after `r` appeal rounds: Stage 1219 `residualError`. -/
def residualAt (p : DisputePackage I) (r : ℕ) : ℝ :=
  DynamicComputeRecognitionAppeals.residualError p.appeal r

/-- Total cost of `r` appeal rounds at the package error-loss value: residual error loss plus delay
cost, Stage 1219 `totalAppealCost`. -/
def totalCostAt (p : DisputePackage I) (r : ℕ) : ℝ :=
  DynamicComputeRecognitionAppeals.totalAppealCost p.appeal p.errorValue r

/-- The package appeal can be filed: standing, bond postable from liquid wealth, and filing inside
the window, Stage 1234 `CanAppeal`. -/
def canAppeal (p : DisputePackage I) : Prop :=
  ComputeGovernanceAppeals.CanAppeal p.governance p.weights p.threshold
    p.liquid p.filed

/-- Total dues competing for the waterfall receipts. -/
def totalDues (p : DisputePackage I) : ℝ :=
  p.waterfall.supplierDue + p.waterfall.replacementDue
    + p.waterfall.ownerDue

/-- Total paid by the waterfall under supplier seniority. -/
def totalPaid (p : DisputePackage I) : ℝ :=
  ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
    + ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
    + ComputeSupplierOwnerLossPriority.payOwner p.waterfall

/-- Waterfall shortfall: dues above receipts, floored at zero. -/
def shortfallAt (p : DisputePackage I) : ℝ :=
  max (totalDues p - p.waterfall.receipts) 0

/-- Resolution write-off: dues above assets, floored at zero. -/
def writeOffAt (p : DisputePackage I) : ℝ :=
  max (p.resolution.dues - p.resolution.assets) 0

/-- Recovery actually realised against the disputed amount: recovery capped at the amount in
dispute. -/
def recovered (p : DisputePackage I) : ℝ :=
  min p.recovery p.disputedAmount

/-- The part of the disputed amount not recovered. -/
def unrecovered (p : DisputePackage I) : ℝ :=
  p.disputedAmount - recovered p

/-- **Appeal rounds decay error geometrically, and only geometrically.** At the package the
residual after `r` rounds is the `r`-fold iterate of one round's multiplication, antitone in
`r`, vanishing as rounds grow when the survival factor is below one, and exactly the initial
error at every round count when it equals one (Stage 1219). -/
theorem appeal_decay_leg (p : DisputePackage I)
    (he1 : 0 ≤ p.appeal.e₁) (he0 : 0 ≤ p.appeal.e₂)
    (he2 : p.appeal.e₂ ≤ 1) :
    (∀ r : ℕ, residualAt p r
        = (fun x : ℝ => x * p.appeal.e₂)^[r] p.appeal.e₁)
      ∧ Antitone (residualAt p)
      ∧ (p.appeal.e₂ < 1
          → Filter.Tendsto (residualAt p) Filter.atTop (nhds 0))
      ∧ (p.appeal.e₂ = 1 → ∀ r : ℕ, residualAt p r = p.appeal.e₁) :=
  DynamicComputeRecognitionAppeals.appeal_error_decay p.appeal he1 he0 he2

/-- **A finite optimal appeal length exists when delay is priced.** At the package error-loss
value, with survival factor below one and delay cost growing without bound, total cost attains
a minimum at some finite round count; at zero delay cost more rounds are weakly better, and at
zero error value with monotone delay cost zero rounds are optimal (Stage 1219). No uniqueness
is claimed, and the residual error at the optimum is not claimed to be zero. -/
theorem optimal_rounds_leg (p : DisputePackage I)
    (hv : 0 ≤ p.errorValue) (he1 : 0 ≤ p.appeal.e₁)
    (he0 : 0 ≤ p.appeal.e₂) (he2 : p.appeal.e₂ < 1)
    (hdelay : Filter.Tendsto p.appeal.delayCost Filter.atTop
      Filter.atTop) :
    (∃ r : ℕ, ∀ s : ℕ, totalCostAt p r ≤ totalCostAt p s)
      ∧ (p.appeal.delayCost = (fun _ : ℕ => (0 : ℝ))
          → ∀ r : ℕ, ∀ s : ℕ, r ≤ s → totalCostAt p s ≤ totalCostAt p r)
      ∧ (p.errorValue = 0 → Monotone p.appeal.delayCost
          → ∀ s : ℕ, totalCostAt p 0 ≤ totalCostAt p s) :=
  DynamicComputeRecognitionAppeals.optimal_appeal_length p.appeal
    p.errorValue hv he1 he0 he2 hdelay

/-- **Residual error bounds.** Zero rounds recover the initial error; at every round count the
residual is non-negative and at most the initial error; and it is antitone in rounds. Appeal
can only shrink the error mass it was given. -/
theorem residual_bounds (p : DisputePackage I)
    (he1 : 0 ≤ p.appeal.e₁) (he0 : 0 ≤ p.appeal.e₂)
    (he2 : p.appeal.e₂ ≤ 1) :
    residualAt p 0 = p.appeal.e₁
      ∧ (∀ r : ℕ, 0 ≤ residualAt p r)
      ∧ (∀ r : ℕ, residualAt p r ≤ p.appeal.e₁)
      ∧ Antitone (residualAt p) := by
  refine ⟨by simp [residualAt,
      DynamicComputeRecognitionAppeals.residualError], fun r => ?_,
    fun r => ?_, (appeal_decay_leg p he1 he0 he2).2.1⟩
  · unfold residualAt DynamicComputeRecognitionAppeals.residualError
    exact mul_nonneg he1 (pow_nonneg he0 r)
  · unfold residualAt DynamicComputeRecognitionAppeals.residualError
    calc p.appeal.e₁ * p.appeal.e₂ ^ r
        ≤ p.appeal.e₁ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ he0 he2) he1
      _ = p.appeal.e₁ := mul_one p.appeal.e₁

/-- **Appeal cost splits, and neither part is waived.** Total cost at every round count is residual
error loss plus delay cost, and is non-negative when the error value and delay costs are. Due
process is booked, not free. -/
theorem cost_split_and_nonneg (p : DisputePackage I)
    (hv : 0 ≤ p.errorValue) (he1 : 0 ≤ p.appeal.e₁)
    (he0 : 0 ≤ p.appeal.e₂)
    (hdelay : ∀ r : ℕ, 0 ≤ p.appeal.delayCost r) :
    (∀ r : ℕ, totalCostAt p r
        = p.errorValue * residualAt p r + p.appeal.delayCost r)
      ∧ (∀ r : ℕ, 0 ≤ totalCostAt p r) := by
  refine ⟨fun r => rfl, fun r => ?_⟩
  rw [show totalCostAt p r
      = p.errorValue * residualAt p r + p.appeal.delayCost r from rfl]
  have hres : 0 ≤ residualAt p r := by
    unfold residualAt DynamicComputeRecognitionAppeals.residualError
    exact mul_nonneg he1 (pow_nonneg he0 r)
  exact add_nonneg (mul_nonneg hv hres) (hdelay r)

/-- **Standing and bond incidence at the package.** The threshold excludes exactly the holders
below it, and under harm antitone in weight every excluded holder's harm is at least every
included holder's: the gate binds hardest where the incidence is largest. A bond above liquid
wealth bars appeal at every filing date, as does filing after the window. At weights `![3 / 5,
2 / 5]` every threshold in `(2 / 5, 3 / 5]` gives the large holder standing and denies the
small holder (Stage 1234). -/
theorem standing_leg (p : DisputePackage I) (harm : I → ℝ)
    (hanti : ∀ i : I, ∀ j : I, p.weights i ≤ p.weights j
      → harm j ≤ harm i) :
    (∀ i : I, p.weights i < p.threshold
        → ¬ ComputeGovernanceAppeals.Standing p.weights p.threshold i)
      ∧ (∀ i : I, ∀ j : I,
          ComputeGovernanceAppeals.Standing p.weights p.threshold j
            → p.weights i < p.threshold → harm j ≤ harm i)
      ∧ (p.liquid p.governance.appellant < p.governance.bond
          → ∀ filed : ℕ, ¬ ComputeGovernanceAppeals.CanAppeal
              p.governance p.weights p.threshold p.liquid filed)
      ∧ (∀ filed : ℕ, p.governance.window < filed
          → ¬ ComputeGovernanceAppeals.CanAppeal p.governance p.weights
              p.threshold p.liquid filed)
      ∧ ComputeGovernanceAppeals.Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ)
          (1 / 2) 0
      ∧ ¬ ComputeGovernanceAppeals.Standing
          (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1
      ∧ (∀ threshold' : ℝ, 2 / 5 < threshold' → threshold' ≤ 3 / 5
          → ComputeGovernanceAppeals.Standing
              (![3 / 5, 2 / 5] : Fin 2 → ℝ) threshold' 0
            ∧ ¬ ComputeGovernanceAppeals.Standing
                (![3 / 5, 2 / 5] : Fin 2 → ℝ) threshold' 1) := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8⟩ :=
    ComputeGovernanceAppeals.standing_threshold_incidence.{_, 0} p.weights harm
      p.liquid p.threshold hanti p.governance
  exact ⟨h1, h2, h3, h4, h6, h7, h8⟩

/-- **The three filing gates, named.** The package appeal can be filed exactly when the appellant
has standing, can post the bond from liquid wealth, and files inside the window; failure of any
one gate bars the appeal. None of the three is assumed away. -/
theorem canAppeal_components (p : DisputePackage I) :
    (canAppeal p
        ↔ ComputeGovernanceAppeals.Standing p.weights p.threshold
            p.governance.appellant
          ∧ p.governance.bond ≤ p.liquid p.governance.appellant
          ∧ p.filed ≤ p.governance.window)
      ∧ (¬ ComputeGovernanceAppeals.Standing p.weights p.threshold
            p.governance.appellant → ¬ canAppeal p)
      ∧ (p.liquid p.governance.appellant < p.governance.bond
          → ¬ canAppeal p)
      ∧ (p.governance.window < p.filed → ¬ canAppeal p) := by
  refine ⟨⟨fun h => h, fun h => h⟩, fun hstand hcan => ?_,
    fun hb hcan => ?_, fun hw hcan => ?_⟩
  · obtain ⟨h1, -, -⟩ := hcan
    exact hstand h1
  · obtain ⟨-, h2, -⟩ := hcan
    exact not_lt.2 h2 hb
  · obtain ⟨-, -, h3⟩ := hcan
    exact not_lt.2 h3 hw

/-- **The arbiter is an actor.** At the package arbiter, honesty is weakly optimal exactly when the
bribe is at most audit probability times stake; a flat fee with no effective penalty is
corruptible at any positive bribe; the least deterring audit probability falls as the stake
rises. Without recusal the appeal ruling is the decider's own ruling; with recusal the arbiter
differs from every original decider (Stage 1234). -/
theorem arbiter_leg (p : DisputePackage I) (f : ℝ) (b : ℝ) (q : ℝ)
    (S : ℝ) (B : ℝ) :
    (ArbiterIncentives.wrong f b q S ≤ ArbiterIncentives.honest f
        ↔ b ≤ q * S)
      ∧ (q * S = 0 → 0 < b
          → ArbiterIncentives.honest f
            < ArbiterIncentives.wrong f b q S)
      ∧ (∀ S₁ : ℝ, ∀ S₂ : ℝ, 0 ≤ B → 0 < S₁ → S₁ ≤ S₂
          → ArbiterIncentives.minAudit B S₂
            ≤ ArbiterIncentives.minAudit B S₁)
      ∧ (∀ (ruling : I → Bool) (d : I), p.governance.arbiter = d
          → ruling p.governance.arbiter = ruling d)
      ∧ (∀ deciders : Finset I, p.governance.arbiter ∉ deciders
          → ∀ d ∈ deciders, p.governance.arbiter ≠ d) :=
  by
  obtain ⟨h1, h2, -, -, -, h6, h7, h8⟩ :=
    ComputeGovernanceAppeals.arbiter_incentives_governance p.governance
      f b q S B
  exact ⟨h1, h2, h6, h7, h8⟩

/-- **Finality of the act under appeal.** Paid is final and reversal needs the decision still open;
filing after the window cannot appeal at any weight profile; and reversal does not undo interim
dilution: a share diluted by interim issuance falls by an exact amount that restoring the rule
does not restore (Stage 1234). -/
theorem governance_finality_leg (p : DisputePackage I) :
    (∀ (adm : ℕ → Prop) (upholds : ℕ → Prop) (closed : ℕ → Prop)
        (s : DisputeFinality.St),
        DisputeFinality.Reach adm upholds closed s
          → ∀ i ∈ s.paid, adm i ∧ i ∈ s.fin ∧ i ∉ s.rev)
      ∧ (∀ (adm : ℕ → Prop) (upholds : ℕ → Prop) (closed : ℕ → Prop)
          (s : DisputeFinality.St) (t : DisputeFinality.St) (i : ℕ),
          DisputeFinality.Step adm upholds closed s t
            → i ∈ t.rev → i ∉ s.rev → i ∉ s.fin)
      ∧ (∀ filed : ℕ, p.governance.window < filed
          → ¬ ComputeGovernanceAppeals.CanAppeal p.governance p.weights
              p.threshold p.liquid filed)
      ∧ (∀ wgt : ℝ, ∀ g : ℝ, 0 < wgt → 0 < g
          → wgt / (1 + g) < wgt
            ∧ wgt - wgt / (1 + g) = wgt * g / (1 + g)) := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ :=
    ComputeGovernanceAppeals.finality_governance.{_, 0, 0} p.governance p.weights
      p.liquid p.threshold
  exact ⟨h1, h2, h6, h7⟩

/-- **Finality bounds what the appeal can correct, on the ledger.** At a reachable dispute record
every paid event is admitted, final and never reversed, a reversal step requires the event not
yet final, the settled stock never exceeds the final stock, the final stock never exceeds the
recognised stock, and receivables are exactly the recognised-unsettled gap: that gap, and
nothing already settled, is the maximal amount an appeal can still move (Stage 1219). -/
theorem finality_ledger_leg :
    ∀ (adm : ℕ → Prop) (upholds : ℕ → Prop) (closed : ℕ → Prop)
      (P : Type*) (K : Type*) [DecidableEq K]
      (L : ComputeEventRevenueLedger.RevenueLedger P K) (t : ℕ),
      DisputeFinality.Reach adm upholds closed (L.state t)
        → (∀ i ∈ (L.state t).paid,
            adm i ∧ i ∈ (L.state t).fin ∧ i ∉ (L.state t).rev)
          ∧ (∀ (s : DisputeFinality.St) (t' : DisputeFinality.St)
              (i : ℕ),
              DisputeFinality.Step adm upholds closed s t'
                → i ∈ t'.rev → i ∉ s.rev → i ∉ s.fin)
          ∧ ComputeEventRevenueLedger.settledAt L t
              ≤ EventEconomy.payable L.contracts (L.hist t)
                  (L.state t).fin
          ∧ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
              ≤ ComputeEventRevenueLedger.owedAt L t
          ∧ ComputeEventRevenueLedger.ledgerReceivables L t
              = ((ComputeEventRevenueLedger.owedAt L t
                  - ComputeEventRevenueLedger.settledAt L t : ℕ) : ℝ)
          ∧ 0 ≤ ComputeEventRevenueLedger.ledgerReceivables L t := by
  intro adm upholds closed P K inst L t ht
  exact DynamicComputeRecognitionAppeals.finality_bounds_correction
    (adm := adm) (upholds := upholds) (closed := closed) (P := P)
    (K := K) L t ht

/-- **Waterfall exhaustion at the package.** Payments under the supplier–replacement–owner order
sum to the smaller of receipts and total dues, and the three shortfalls sum to the shortfall.
The order assigns the loss; it does not change its total (Stage 1214). -/
theorem waterfall_leg (p : DisputePackage I)
    (hr : 0 ≤ p.waterfall.receipts) (hs : 0 ≤ p.waterfall.supplierDue)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue) :
    totalPaid p = min p.waterfall.receipts (totalDues p)
      ∧ (p.waterfall.supplierDue
            - ComputeSupplierOwnerLossPriority.paySupplier p.waterfall)
          + (p.waterfall.replacementDue
            - ComputeSupplierOwnerLossPriority.payReplacement
                p.waterfall)
          + (p.waterfall.ownerDue
            - ComputeSupplierOwnerLossPriority.payOwner p.waterfall)
        = shortfallAt p := by
  obtain ⟨h1, h2, -⟩ :=
    ComputeSupplierOwnerLossPriority.waterfall_exhausts.{0} p.waterfall
      hr hs hp ho
  exact ⟨h1, h2⟩

/-- **Absolute priority form at the package.** If the replacement leg receives anything, suppliers
were paid in full; if owners receive anything, suppliers and replacement were both paid in
full. Below supplier dues, replacement and owners receive nothing: the owner residual is the
first-loss piece (Stage 1214). -/
theorem priority_leg (p : DisputePackage I)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue) :
    (0 < ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
        → ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
          = p.waterfall.supplierDue)
      ∧ (0 < ComputeSupplierOwnerLossPriority.payOwner p.waterfall
          → ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
              = p.waterfall.supplierDue
            ∧ ComputeSupplierOwnerLossPriority.payReplacement
                p.waterfall
              = p.waterfall.replacementDue)
      ∧ (p.waterfall.receipts ≤ p.waterfall.supplierDue
          → ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
              = 0
            ∧ ComputeSupplierOwnerLossPriority.payOwner p.waterfall
              = 0) :=
  ComputeSupplierOwnerLossPriority.absolute_priority_form p.waterfall
    hp ho

/-- **The escrow release join.** At release the builder is paid construction, escrow is empty,
operating cash is price times cap less construction and covers the reserve requirement, and the
join equations seed opening budget cash and opening reserve from operating cash exactly once,
so free cash at date zero is zero: released money is booked in one container only (Stage 1223).
Quantified over the Stage 1223 state; reading it off the canonical state awaits Stage 1317
integration. -/
theorem escrow_release_leg :
    ∀ (A : Type*) [Fintype A] [DecidableEq A]
      (X : ComputeEscrowReserveWaterfall.EscrowReserveState A),
      X.escrow.phase = .released → ∀ _seed : A,
        X.escrow.funds.builderPaid = X.terms.construction
          ∧ X.terms.reserve ≤ X.escrow.funds.operating
          ∧ X.escrow.funds.escrow = 0
          ∧ X.escrow.funds.operating
              = X.terms.price * (X.terms.cap : ℝ) - X.terms.construction
          ∧ X.budget.cash0 = X.escrow.funds.operating
          ∧ X.budget.reserve0 = X.escrow.funds.operating
          ∧ X.terms.reserve ≤ X.budget.reserve0
          ∧ X.budget.freeCash 0 = 0 := by
  intro A instF instD X hp _seed
  obtain ⟨h1, h2, h3, -, -, -, h7, h8, h9, h10, h11, -, -, -, -, -⟩ :=
    ComputeEscrowReserveWaterfall.release_join_identity (A := A) X hp _seed
  exact ⟨h1, h2, h3, h7, h8, h9, h10, h11⟩

/-- **Limited-liability accounting at the package.** Assets plus the write-off equal dues plus the
residual, the waterfall assigns the shortfall across the three legs without changing its total,
and dues never exceed assets plus the write-off: the cap shifts exactly the excess, it does not
delete it (Stage 1215). -/
theorem resolution_accounting_leg (p : DisputePackage I)
    (L : Unit → ℝ) (B : Unit → ℝ) (out : Unit → ℝ) (N : Unit → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hr : 0 ≤ p.waterfall.receipts) (hs : 0 ≤ p.waterfall.supplierDue)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue) :
    p.resolution.assets
        + max (p.resolution.dues - p.resolution.assets) 0
      = p.resolution.dues
        + max (p.resolution.assets - p.resolution.dues) 0
      ∧ (p.waterfall.supplierDue
            - ComputeSupplierOwnerLossPriority.paySupplier p.waterfall)
          + (p.waterfall.replacementDue
            - ComputeSupplierOwnerLossPriority.payReplacement
                p.waterfall)
          + (p.waterfall.ownerDue
            - ComputeSupplierOwnerLossPriority.payOwner p.waterfall)
        = shortfallAt p
      ∧ p.resolution.dues ≤ p.resolution.assets + writeOffAt p := by
  obtain ⟨-, -, -, h4, h5⟩ :=
    ComputeEnterpriseResolution.limited_liability_accounting
      p.resolution.assets p.resolution.dues L B out N R hR p.waterfall
      hr hs hp ho
  refine ⟨h4, h5, ?_⟩
  unfold writeOffAt
  have hle : p.resolution.dues - p.resolution.assets
      ≤ max (p.resolution.dues - p.resolution.assets) 0 :=
    le_max_left _ _
  linarith

/-- **The resolution triggers are distinct.** Insolvency without illiquidity, illiquidity without
insolvency, and neither, are each exhibited at the Stage 1215 definitions: a dispute about
solvency is not settled by evidence about cash, or the reverse. -/
theorem triggers_distinct :
    (∃ dues : ℝ, ∃ value : ℝ, ∃ cash : ℝ, ∃ need : ℝ,
      ComputeEnterpriseResolution.Insolvent dues value
        ∧ ¬ ComputeEnterpriseResolution.Illiquid cash need)
      ∧ (∃ dues : ℝ, ∃ value : ℝ, ∃ cash : ℝ, ∃ need : ℝ,
          ComputeEnterpriseResolution.Illiquid cash need
            ∧ ¬ ComputeEnterpriseResolution.Insolvent dues value)
      ∧ (∃ dues : ℝ, ∃ value : ℝ, ∃ cash : ℝ, ∃ need : ℝ,
          ¬ ComputeEnterpriseResolution.Insolvent dues value
            ∧ ¬ ComputeEnterpriseResolution.Illiquid cash need) :=
  ⟨⟨10, 8, 5, 3, by norm_num [ComputeEnterpriseResolution.Insolvent],
      by norm_num [ComputeEnterpriseResolution.Illiquid]⟩,
    ⟨5, 10, 1, 4, by norm_num [ComputeEnterpriseResolution.Illiquid],
      by norm_num [ComputeEnterpriseResolution.Insolvent]⟩,
    ⟨5, 10, 5, 3, by norm_num [ComputeEnterpriseResolution.Insolvent],
      by norm_num [ComputeEnterpriseResolution.Illiquid]⟩⟩

/-- **Recovery is capped by the dispute.** Realised recovery is non-negative, at most the disputed
amount and at most the recovery claimed; recovered plus unrecovered is the disputed amount
exactly; below the disputed amount recovery is realised in full, above it the excess is not
recovered against this dispute. -/
theorem recovery_bounds (p : DisputePackage I)
    (hdisputed : 0 ≤ p.disputedAmount) (hrecovery : 0 ≤ p.recovery) :
    0 ≤ recovered p
      ∧ recovered p ≤ p.disputedAmount
      ∧ recovered p ≤ p.recovery
      ∧ recovered p + unrecovered p = p.disputedAmount
      ∧ 0 ≤ unrecovered p
      ∧ (p.recovery ≤ p.disputedAmount → recovered p = p.recovery)
      ∧ (p.disputedAmount ≤ p.recovery
          → recovered p = p.disputedAmount ∧ unrecovered p = 0) := by
  have hle1 : recovered p ≤ p.disputedAmount := min_le_right _ _
  have hle2 : recovered p ≤ p.recovery := min_le_left _ _
  refine ⟨le_min hrecovery hdisputed, hle1, hle2,
    by unfold unrecovered; ring, by
      unfold unrecovered; linarith, fun h => min_eq_left h,
    fun h => ⟨min_eq_right h, by
      unfold unrecovered recovered
      rw [min_eq_right h, sub_self]⟩⟩

/-- **Headline: one dispute-to-resolution path.** At one package, with the appeal filed inside its
gates, error technology in range, waterfall legs non-negative, receipts short of dues,
resolution dues above assets, and escrow held equal to the disputed amount: the appeal can be
filed; residual error is antitone in rounds, non-negative and at the allowed round count at
most the initial error; total appeal cost splits into residual error loss plus delay cost; the
waterfall pays out exactly receipts, the shortfall is assigned whole and is positive, and no
ordering pays every leg in full; the write-off is positive and exactly closes assets to dues;
and recovery is capped by the escrow held, with recovered plus unrecovered equal to the
disputed amount. Every gate is passed and every loss term is still standing at the end of the
path. -/
theorem dispute_to_resolution_path (p : DisputePackage I)
    (hstand : ComputeGovernanceAppeals.Standing p.weights p.threshold
      p.governance.appellant)
    (hbond : p.governance.bond ≤ p.liquid p.governance.appellant)
    (hwindow : p.filed ≤ p.governance.window)
    (he1 : 0 ≤ p.appeal.e₁) (he0 : 0 ≤ p.appeal.e₂)
    (he2 : p.appeal.e₂ ≤ 1) (hv : 0 ≤ p.errorValue)
    (hdelay : ∀ r : ℕ, 0 ≤ p.appeal.delayCost r)
    (hr : 0 ≤ p.waterfall.receipts) (hs : 0 ≤ p.waterfall.supplierDue)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue)
    (hshort : p.waterfall.receipts < totalDues p)
    (hres : p.resolution.assets < p.resolution.dues)
    (hdisputed : 0 ≤ p.disputedAmount) (hrecovery : 0 ≤ p.recovery)
    (hheld : p.escrowHeld = p.disputedAmount) :
    canAppeal p
      ∧ Antitone (residualAt p)
      ∧ residualAt p p.appeal.rounds ≤ p.appeal.e₁
      ∧ 0 ≤ residualAt p p.appeal.rounds
      ∧ totalCostAt p p.appeal.rounds
          = p.errorValue * residualAt p p.appeal.rounds
            + p.appeal.delayCost p.appeal.rounds
      ∧ totalPaid p = p.waterfall.receipts
      ∧ (p.waterfall.supplierDue
            - ComputeSupplierOwnerLossPriority.paySupplier p.waterfall)
          + (p.waterfall.replacementDue
            - ComputeSupplierOwnerLossPriority.payReplacement
                p.waterfall)
          + (p.waterfall.ownerDue
            - ComputeSupplierOwnerLossPriority.payOwner p.waterfall)
        = totalDues p - p.waterfall.receipts
      ∧ 0 < totalDues p - p.waterfall.receipts
      ∧ ¬ (ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
            = p.waterfall.supplierDue
          ∧ ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
            = p.waterfall.replacementDue
          ∧ ComputeSupplierOwnerLossPriority.payOwner p.waterfall
            = p.waterfall.ownerDue)
      ∧ 0 < writeOffAt p
      ∧ p.resolution.assets + writeOffAt p = p.resolution.dues
      ∧ recovered p ≤ p.escrowHeld
      ∧ recovered p + unrecovered p = p.disputedAmount
      ∧ 0 ≤ unrecovered p := by
  obtain ⟨-, hanti, -, -⟩ := appeal_decay_leg p he1 he0 he2
  obtain ⟨-, hresnn, hresle, -⟩ := residual_bounds p he1 he0 he2
  obtain ⟨hcost, -⟩ := cost_split_and_nonneg p hv he1 he0 hdelay
  obtain ⟨hpaid, hshortfall⟩ := waterfall_leg p hr hs hp ho
  obtain ⟨hnotall, -, -⟩ :=
    ComputeSupplierOwnerLossPriority.priority_not_elimination.{0}
      p.waterfall hr hs hp ho hshort
  obtain ⟨-, hrecle, -, hrecsum, hunrec, -, -⟩ :=
    recovery_bounds p hdisputed hrecovery
  refine ⟨((canAppeal_components p).1).2 ⟨hstand, hbond, hwindow⟩, hanti, hresle p.appeal.rounds,
    hresnn p.appeal.rounds, hcost p.appeal.rounds, ?_, ?_,
    by linarith, hnotall, ?_, ?_, by rw [hheld]; exact hrecle,
    hrecsum, hunrec⟩
  · rw [hpaid, min_eq_left hshort.le]
  · rw [hshortfall]
    unfold shortfallAt
    rw [max_eq_left (by linarith)]
  · unfold writeOffAt
    exact lt_max_of_lt_left (by linarith)
  · unfold writeOffAt
    rw [max_eq_left (by linarith)]
    ring

/-- **NEGATIVE: uncorrecting rounds and priced delay.** A survival factor of one leaves residual
error at its positive initial value at every round count: allowing more rounds of a rule that
never corrects corrects nothing. And delay itself is priced: a net path losing `1` then gaining
`2` needs a buffer of exactly `1`, subscriptions of `1` finance it with immediate settlement,
delaying the second receipt by `1` raises the required buffer to exactly `2`, and the same
subscriptions no longer finance the project (Stage 1219). Appeal guarantees neither correction
nor free time. -/
theorem negative_uncorrecting_rounds_and_delay (p : DisputePackage I)
    (he1 : 0 < p.appeal.e₁) (hone : p.appeal.e₂ = 1) :
    (∀ r : ℕ, residualAt p r = p.appeal.e₁)
      ∧ (∀ r : ℕ, 0 < residualAt p r)
      ∧ (∀ r : ℕ, ¬ residualAt p r < p.appeal.e₁)
      ∧ FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) = 1
      ∧ FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) = 2
      ∧ 0 + 0 + FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) ≤ 1
      ∧ ¬ 0 + 0 + FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ)
          ≤ 1 := by
  have hconst : ∀ r : ℕ, residualAt p r = p.appeal.e₁ :=
    (appeal_decay_leg p he1.le (by rw [hone]; norm_num)
      (le_of_eq hone)).2.2.2 hone
  obtain ⟨h1, h2, h3, h4⟩ :=
    DynamicComputeRecognitionAppeals.appeals_delay_funding
  exact ⟨hconst, fun r => by rw [hconst r]; exact he1,
    fun r hlt => by rw [hconst r] at hlt; exact lt_irrefl _ hlt,
    h1, h2, h3, h4⟩

/-- **NEGATIVE: the window and the bond bar the appeal.** Filing after the window bars appeal at
the package however strong the standing and however postable the bond, and a bond above liquid
wealth bars it at every filing date. Exhibited: weights `![3 / 5, 2 / 5]`, threshold `1 / 2`,
the small holder appellant with bond `1` against liquid wealth `1 / 2`, window `5`, error
decaying from `1` to `1 / 8` over three rounds — every part of the procedure operates as stated
and the affected holder cannot appeal at any filing date, while the arbiter takes any positive
bribe at zero audit (Stage 1234). Appeal rights on paper, reversal impossible for the affected
class. -/
theorem negative_window_and_bond_bar (p : DisputePackage I) :
    (∀ filed : ℕ, p.governance.window < filed
        → ¬ ComputeGovernanceAppeals.CanAppeal p.governance p.weights
            p.threshold p.liquid filed)
      ∧ (p.liquid p.governance.appellant < p.governance.bond
          → ∀ filed : ℕ, ¬ ComputeGovernanceAppeals.CanAppeal
              p.governance p.weights p.threshold p.liquid filed)
      ∧ ¬ ComputeGovernanceAppeals.Standing
          (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1
      ∧ ComputeGovernanceAppeals.Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ)
          (1 / 2) 0
      ∧ (∀ filed : ℕ,
          ¬ ComputeGovernanceAppeals.CanAppeal
            (⟨1, 0, 1, 5, 3⟩ :
              ComputeGovernanceAppeals.GovernanceAppeal (Fin 2))
            (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2)
            (![10, 1 / 2] : Fin 2 → ℝ) filed)
      ∧ DynamicComputeRecognitionAppeals.residualError
          ⟨1, 1 / 2, 3, fun _ : ℕ => (0 : ℝ)⟩ 3 = 1 / 8
      ∧ (∀ b : ℝ, 0 < b
          → ArbiterIncentives.honest 0
            < ArbiterIncentives.wrong 0 b 0 10) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ :=
    ComputeGovernanceAppeals.appeal_theatre
  refine ⟨fun filed hfiled hcan => ?_, fun hb filed hcan => ?_,
    h1, h2, h3, h4, h5⟩
  · obtain ⟨-, -, h3'⟩ := hcan
    exact not_lt.2 h3' hfiled
  · obtain ⟨-, h2', -⟩ := hcan
    exact not_lt.2 h2' hb

/-- **NEGATIVE: priority does not eliminate loss.** At the package, when receipts fall below total
dues, no ordering pays every leg in full, the three shortfalls sum to exactly dues less
receipts, and that shortfall is positive (Stage 1214). Seniority decides who bears the loss,
never whether there is one. -/
theorem negative_priority_not_elimination_at_package
    (p : DisputePackage I)
    (hr : 0 ≤ p.waterfall.receipts) (hs : 0 ≤ p.waterfall.supplierDue)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue)
    (hshort : p.waterfall.receipts < totalDues p) :
    ¬ (ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
          = p.waterfall.supplierDue
        ∧ ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
          = p.waterfall.replacementDue
        ∧ ComputeSupplierOwnerLossPriority.payOwner p.waterfall
          = p.waterfall.ownerDue)
      ∧ (p.waterfall.supplierDue
            - ComputeSupplierOwnerLossPriority.paySupplier p.waterfall)
          + (p.waterfall.replacementDue
            - ComputeSupplierOwnerLossPriority.payReplacement
                p.waterfall)
          + (p.waterfall.ownerDue
            - ComputeSupplierOwnerLossPriority.payOwner p.waterfall)
        = totalDues p - p.waterfall.receipts
      ∧ 0 < totalDues p - p.waterfall.receipts := by
  obtain ⟨h1, h2, -⟩ :=
    ComputeSupplierOwnerLossPriority.priority_not_elimination.{0}
      p.waterfall hr hs hp ho hshort
  exact ⟨h1, h2, by linarith⟩

/-- **NEGATIVE: resolution is not restoration.** When dues exceed assets, every outcome — continue,
liquidate or transfer — leaves a positive write-off, dues cannot be paid from assets alone, and
the write-off is exactly dues less assets (Stage 1215). The procedure chooses the bearer; it
does not recreate the missing value. -/
theorem negative_resolution_not_restoration_at_package
    (p : DisputePackage I)
    (hres : p.resolution.assets < p.resolution.dues) :
    (∀ _ : ComputeEnterpriseResolution.ResolutionOutcome,
      0 < writeOffAt p)
      ∧ (∀ pay : ℝ, pay ≤ p.resolution.assets
          → pay < p.resolution.dues)
      ∧ writeOffAt p = p.resolution.dues - p.resolution.assets
      ∧ min p.resolution.dues p.resolution.assets
          = p.resolution.assets := by
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    ComputeEnterpriseResolution.resolution_not_restoration
      (assets := p.resolution.assets) (dues := p.resolution.dues)
      (loss := p.resolution.dues) (equity := p.resolution.assets)
      hres hres
  exact ⟨h1, h2, h3, h4⟩

/-- **NEGATIVE: escrow is not reserve.** Before release the escrow balance is exactly the
subscribers' refund entitlement, operating cash and builder-paid are zero, and the reserve
seeded from operating cash is zero however large the locked balance: the cash that
collateralises refunds cannot simultaneously fund replacement (Stage 1223). A disputed amount
held in escrow is security for the dispute, not spendable reserve. -/
theorem negative_escrow_not_reserve_at_package :
    ∀ (A : Type*) [Fintype A] (T : PrimaryEscrow.Terms A)
      (cash : A → ℝ) (s : PrimaryEscrow.State A),
      PrimaryEscrow.Valid T cash s
        → (s.phase = .collecting ∨ s.phase = .funded)
        → 0 < PrimaryEscrow.totalUnits s.funds
        → ∀ (a : A), 0 < s.funds.units a
          → ∀ lines : ComputeFirmBudgetPath.Budget,
            s.funds.operating = 0
              ∧ s.funds.builderPaid = 0
              ∧ 0 < s.funds.escrow
              ∧ s.funds.escrow
                  = T.price * (PrimaryEscrow.totalUnits s.funds : ℝ)
              ∧ (ComputeEscrowReserveWaterfall.seedBudget
                    s.funds.operating lines).reserve0 = 0 := by
  intro A instF T cash s hv hphase hunits a ha lines
  obtain ⟨h1, h2, h3, h4, -, -, h7, -⟩ :=
    ComputeEscrowReserveWaterfall.escrow_not_reserve (A := A) T cash s
      hv hphase hunits a ha lines
  exact ⟨h1, h2, h3, h4, h7⟩

/-- **NEGATIVE: a bailout is a transfer.** Rescue funds making claimants whole at the package cost
exactly dues less assets and are positive, while the waterfall still pays out only receipts,
short of dues, and no ordering pays every leg in full from those receipts (Stages 1214, 1215).
Wholeness is bought from somewhere; it is not recovered from the enterprise. -/
theorem negative_bailout_is_transfer_at_package (p : DisputePackage I)
    (rescue : ℝ)
    (hwhole : p.resolution.assets + rescue = p.resolution.dues)
    (hres : p.resolution.assets < p.resolution.dues)
    (hr : 0 ≤ p.waterfall.receipts) (hs : 0 ≤ p.waterfall.supplierDue)
    (hp : 0 ≤ p.waterfall.replacementDue)
    (ho : 0 ≤ p.waterfall.ownerDue)
    (hshort : p.waterfall.receipts < totalDues p) :
    rescue = p.resolution.dues - p.resolution.assets
      ∧ 0 < rescue
      ∧ totalPaid p = p.waterfall.receipts
      ∧ totalPaid p < totalDues p
      ∧ ¬ (ComputeSupplierOwnerLossPriority.paySupplier p.waterfall
            = p.waterfall.supplierDue
          ∧ ComputeSupplierOwnerLossPriority.payReplacement p.waterfall
            = p.waterfall.replacementDue
          ∧ ComputeSupplierOwnerLossPriority.payOwner p.waterfall
            = p.waterfall.ownerDue) := by
  obtain ⟨hnotall, -, -⟩ :=
    negative_priority_not_elimination_at_package p hr hs hp ho hshort
  obtain ⟨hpaid, -⟩ := waterfall_leg p hr hs hp ho
  refine ⟨by linarith, by linarith, ?_, ?_, hnotall⟩
  · rw [hpaid, min_eq_left hshort.le]
  · rw [hpaid, min_eq_left hshort.le]
    exact hshort

/-- Non-vacuity witness: two holders, the large holder appellant with standing at threshold `1 /
2`, bond `1` postable from liquid wealth `10`, filed at date `2` inside window `5`; appeal
error halving each round from `1` over three allowed rounds with delay cost equal to the round
count; waterfall receipts `7` against dues `3`, `2`, `4`; resolution assets `5` against dues
`9`; disputed amount `6` held in escrow with recovery `4`. -/
noncomputable def witnessPackage : DisputePackage (Fin 2) where
  appeal :=
    { e₁ := 1
      e₂ := 1 / 2
      rounds := 3
      delayCost := fun r : ℕ => (r : ℝ) }
  governance :=
    { appellant := 0
      arbiter := 1
      bond := 1
      window := 5
      rounds := 3 }
  waterfall :=
    { receipts := 7
      supplierDue := 3
      replacementDue := 2
      ownerDue := 4 }
  resolution :=
    { assets := 5
      dues := 9
      ownerLoss := 4
      writeOff := 4 }
  weights := ![3 / 5, 2 / 5]
  threshold := 1 / 2
  liquid := ![10, 10]
  filed := 2
  errorValue := 8
  disputedAmount := 6
  escrowHeld := 6
  recovery := 4

/-- The witness delay cost grows without bound, discharging the delay hypothesis of
`optimal_rounds_leg` at the witness. -/
theorem witness_delay_unbounded :
    Filter.Tendsto witnessPackage.appeal.delayCost Filter.atTop
      Filter.atTop := by
  show Filter.Tendsto (fun r : ℕ => (r : ℝ)) Filter.atTop Filter.atTop
  exact tendsto_natCast_atTop_atTop

/-- **Witness values and hypotheses.** The headline is applied to `witnessPackage`, so every
headline hypothesis is discharged with numbers: residual error `1 / 8` after three rounds,
total appeal cost `4`, the appeal can be filed, the waterfall pays `7` of dues `9` with
shortfall `2` and no ordering pays every leg in full, write-off `4` closes assets `5` to dues
`9`, recovery `4` of the disputed `6` with `2` unrecovered, and a finite optimal round count
exists. -/
theorem witness_values_and_hypotheses :
    witnessPackage.appeal.e₁ = 1
      ∧ witnessPackage.appeal.e₂ = 1 / 2
      ∧ witnessPackage.appeal.rounds = 3
      ∧ residualAt witnessPackage 3 = 1 / 8
      ∧ totalCostAt witnessPackage 3 = 4
      ∧ canAppeal witnessPackage
      ∧ totalPaid witnessPackage = 7
      ∧ totalDues witnessPackage = 9
      ∧ shortfallAt witnessPackage = 2
      ∧ ¬ (ComputeSupplierOwnerLossPriority.paySupplier
            witnessPackage.waterfall
          = witnessPackage.waterfall.supplierDue
        ∧ ComputeSupplierOwnerLossPriority.payReplacement
            witnessPackage.waterfall
          = witnessPackage.waterfall.replacementDue
        ∧ ComputeSupplierOwnerLossPriority.payOwner
            witnessPackage.waterfall
          = witnessPackage.waterfall.ownerDue)
      ∧ writeOffAt witnessPackage = 4
      ∧ witnessPackage.resolution.assets + writeOffAt witnessPackage
          = witnessPackage.resolution.dues
      ∧ recovered witnessPackage = 4
      ∧ unrecovered witnessPackage = 2
      ∧ recovered witnessPackage + unrecovered witnessPackage
          = witnessPackage.disputedAmount
      ∧ ∃ r : ℕ, ∀ s : ℕ,
          totalCostAt witnessPackage r ≤ totalCostAt witnessPackage s := by
  have hpath := dispute_to_resolution_path witnessPackage
    (by norm_num [witnessPackage, ComputeGovernanceAppeals.Standing])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (fun r : ℕ => Nat.cast_nonneg r)
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage, totalDues])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
    (by norm_num [witnessPackage])
  have hopt := (optimal_rounds_leg witnessPackage
    (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
    (by norm_num [witnessPackage]) (by norm_num [witnessPackage])
    witness_delay_unbounded).1
  obtain ⟨hcan, -, -, -, -, -, -, -, hnotall, -, hclose, -, hrecsum,
    -⟩ := hpath
  refine ⟨rfl, rfl, rfl,
    by norm_num [residualAt, witnessPackage,
      DynamicComputeRecognitionAppeals.residualError],
    by norm_num [totalCostAt, residualAt, witnessPackage,
      DynamicComputeRecognitionAppeals.totalAppealCost,
      DynamicComputeRecognitionAppeals.residualError],
    hcan,
    by norm_num [totalPaid, witnessPackage,
      ComputeSupplierOwnerLossPriority.paySupplier,
      ComputeSupplierOwnerLossPriority.payReplacement,
      ComputeSupplierOwnerLossPriority.payOwner],
    by norm_num [totalDues, witnessPackage],
    by norm_num [shortfallAt, totalDues, witnessPackage],
    hnotall,
    by norm_num [writeOffAt, witnessPackage],
    hclose,
    by norm_num [recovered, witnessPackage],
    by norm_num [unrecovered, recovered, witnessPackage],
    hrecsum,
    hopt⟩

end DisputeAppealAndResolution

#print axioms DisputeAppealAndResolution.DisputePackage
#print axioms DisputeAppealAndResolution.residualAt
#print axioms DisputeAppealAndResolution.totalCostAt
#print axioms DisputeAppealAndResolution.canAppeal
#print axioms DisputeAppealAndResolution.totalDues
#print axioms DisputeAppealAndResolution.totalPaid
#print axioms DisputeAppealAndResolution.shortfallAt
#print axioms DisputeAppealAndResolution.writeOffAt
#print axioms DisputeAppealAndResolution.recovered
#print axioms DisputeAppealAndResolution.unrecovered
#print axioms DisputeAppealAndResolution.appeal_decay_leg
#print axioms DisputeAppealAndResolution.optimal_rounds_leg
#print axioms DisputeAppealAndResolution.residual_bounds
#print axioms DisputeAppealAndResolution.cost_split_and_nonneg
#print axioms DisputeAppealAndResolution.standing_leg
#print axioms DisputeAppealAndResolution.canAppeal_components
#print axioms DisputeAppealAndResolution.arbiter_leg
#print axioms DisputeAppealAndResolution.governance_finality_leg
#print axioms DisputeAppealAndResolution.finality_ledger_leg
#print axioms DisputeAppealAndResolution.waterfall_leg
#print axioms DisputeAppealAndResolution.priority_leg
#print axioms DisputeAppealAndResolution.escrow_release_leg
#print axioms DisputeAppealAndResolution.resolution_accounting_leg
#print axioms DisputeAppealAndResolution.triggers_distinct
#print axioms DisputeAppealAndResolution.recovery_bounds
#print axioms DisputeAppealAndResolution.dispute_to_resolution_path
#print axioms DisputeAppealAndResolution.negative_uncorrecting_rounds_and_delay
#print axioms DisputeAppealAndResolution.negative_window_and_bond_bar
#print axioms DisputeAppealAndResolution.negative_priority_not_elimination_at_package
#print axioms DisputeAppealAndResolution.negative_resolution_not_restoration_at_package
#print axioms DisputeAppealAndResolution.negative_escrow_not_reserve_at_package
#print axioms DisputeAppealAndResolution.negative_bailout_is_transfer_at_package
#print axioms DisputeAppealAndResolution.witnessPackage
#print axioms DisputeAppealAndResolution.witness_delay_unbounded
#print axioms DisputeAppealAndResolution.witness_values_and_hypotheses
