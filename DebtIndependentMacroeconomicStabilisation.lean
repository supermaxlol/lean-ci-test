/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ReserveCover
import InterestFreeImplementation
import SolvencyByConstruction

/-!
# Debt-independent macroeconomic stabilisation (Stage 1395)

Roadmap 1367--1416, Milestone 16 (1392--1396), Stage 1395: stabilisation
mechanisms that do not depend on interest-bearing debt as the default
instrument. The landed base already has the pieces separately: a reserve
payout received in every state keeps household wealth positive even when
every project pays zero (`ReserveCover.wealth_pos`, Stage 713); with
spanning interest-free contracts, adding a fixed debt claim does not
enlarge any budget set (`InterestFreeImpl.debt_adds_nothing`, Stage 320);
share claims pay a positive amount in every state while a fixed claim
leaves its issuer short exactly below a threshold
(`SolvencyByConstruction.share_solvent`, `default_iff`, Stage 272). No
landed stage joins these into the stabilisation question: given an output
gap after a shock, a pre-funded reserve, a levy on a base, an ownership
injection, transfers and a mutual pool, exactly when do those instruments
close the gap with no interest-bearing obligation created, what does each
instrument contribute at which threshold, and where does the debt-free
toolkit run out? This stage builds that join.

The restricted layer is one shocked economy with one target. The output
gap is the target above shocked output, floored at zero. Stabilisation
capacity is reserve draw plus levy proceeds plus ownership injection;
support used is capacity capped by the gap; stabilised output is shocked
output plus support used. Alongside sit a consumption floor with a
transfer, a debt contract for comparison (face and rate, service and
interest burden), an ownership payment (share of receipts), a mutual pool
against a claim, a spending multiplier and a replenishment flow for the
reserve.

**Results.**

* `gap_arithmetic`: the output gap is non-negative, positive exactly when
  shocked output is below target, zero exactly when it is not, zero at
  target, and antitone in shocked output.
* `capacity_covers_iff`: the residual gap after capacity is zero exactly
  when capacity covers the gap, positive exactly when it does not, and
  equal to gap minus capacity when capacity falls short; residual is
  antitone in capacity and monotone in the gap.
* `instrument_capacity_addition`: capacity is exactly reserve draw plus
  levy proceeds plus ownership injection, each instrument is at most
  capacity at non-negative values of the others, and raising any one
  instrument weakly lowers the residual gap.
* `levy_financed_stabilisation`: levy proceeds are non-negative and
  monotone in rate and in base at non-negative values; at a positive base
  the levy alone covers the gap exactly when the rate is at least the gap
  over the base, so the required rate is derived, not supplied.
* `reserve_draw_and_replenishment`: draw plus reserve after equals the
  stock, the reserve after is non-negative exactly when the draw is
  within the stock, replenishment restores the stock exactly when it is
  at least the draw, and two equal draws are feasible exactly when twice
  the draw is within the stock.
* `ownership_vs_debt_service`: debt service is face plus interest burden,
  the burden is positive and service exceeds face at positive face and
  rate, and receipts fall short of service exactly when they are below
  it; the ownership payment lies between zero and receipts at a share in
  the unit interval, is zero at zero receipts for every share, and is
  positive at positive share and receipts. Only the debt contract creates
  an obligation that survives a zero-receipts state.
* `automatic_stabiliser`: disposable income is income less the levy plus
  the transfer; an income fall passes to disposable income scaled by one
  minus the levy rate, strictly damped at a rate in the open unit
  interval; a transfer reaches the consumption floor exactly when it is
  at least the floor above consumption.
* `mutual_pool_stabilisation`: the pool payout is the claim capped by the
  pool, equals the claim exactly when the claim is within the pool, and
  the uncovered part is the residual of claim against pool; two equal
  claims are covered exactly when twice the claim is within the pool.
* `stabilisation_without_debt`: when capacity covers the gap the residual
  is zero, support used is the whole gap and stabilised output is the
  target; support used never exceeds gap or capacity; at zero debt face
  service and interest burden are zero while capacity is unchanged,
  because no debt term enters it. The gap is closed with no
  interest-bearing obligation created.
* `multiplier_response`: support scaled by a multiplier is monotone in
  both, at least the support at a multiplier of at least one, at most the
  support at a multiplier in the unit interval, and covers the gap
  exactly when support is at least the gap over a positive multiplier.
* `targeted_transfer_distribution`: a transfer to the lower income closes
  the income gap by exactly the transfer, reaches the higher income
  exactly when the transfer is at least the gap, and an equal transfer to
  both leaves the gap unchanged. Targeting, not size alone, is what
  compresses the distribution.
* `prefunding_vs_borrowing_cost`: borrowing the gap at a positive rate
  repays strictly more than the gap, by exactly the interest burden;
  drawing the gap from a pre-funded reserve consumes exactly the gap of
  stock and leaves the rest, with no repayment term. The two routes
  differ by exactly the burden, every time.
* `debt_independent_macroeconomic_stabilisation` (headline): capacity
  covering the gap closes it and restores target output with zero debt
  service at zero face, the required levy rate is gap over base, the
  automatic stabiliser damps income falls, the ownership payment stays
  inside receipts while debt service exceeds face, and borrowing costs
  exactly the interest burden more than drawing the reserve.
* `insufficient_capacity_NEGATIVE` (NEGATIVE): all three instruments
  positive at `15`, `10` and `15` still leave a residual of `60` against
  a gap of `100`. Debt-independent is not unlimited: the toolkit closes
  exactly the gaps its pre-funded capacity covers, no larger.
* `procyclical_levy_base_NEGATIVE` (NEGATIVE): a levy rate of `1 / 10`
  on a baseline base of `400` raises `40` and covers the gap, but on the
  shocked base of `100` raises only `10` and leaves `30` uncovered. A
  levy sized on the unshocked base is not sized for the shock, because
  the base falls with the economy it is meant to stabilise.
* `reserve_depletion_NEGATIVE` (NEGATIVE): a stock of `60` funds a draw
  of `40` once and leaves `20`, so the second identical draw is short by
  `20`. A reserve without replenishment is a one-crisis instrument,
  however adequate it looks for the first crisis.
* `cited_stabilisation_legs`: landed legs cited whole -- reserve payout
  keeping wealth positive in every state (Stage 713), debt adding nothing
  to a spanning interest-free budget set (Stage 320), share claims
  solvent in every state and fixed claims short exactly below threshold
  (Stage 272).
* `witness_concrete`: baseline output `200`, shocked `140`, target `180`,
  gap `40`; reserve stock `90`, draw `15`, reserve after `75`,
  replenishment `15` restoring `90`; levy rate `1 / 10` on base `100`
  raising `10`, on baseline base `400` raising `40`; ownership injection
  `15`; capacity `40`, residual `0`, support `40`, stabilised output
  `180`; consumption `68`, floor `80`, transfer `12`, consumption after
  `80`, disposable income `138`; debt face `40` at rate `1 / 4`, service
  `50`, burden `10`; ownership share `1 / 4` of receipts `80` paying
  `20`; pool `50` against claim `40` paying `40`; multiplier `3 / 2`
  turning support `40` into response `60`.

**Supplied:** baseline, shocked and target output, consumption and its
floor, reserve stock and draw, levy rate and both levy bases, ownership
injection, transfer, debt face and rate, ownership share and receipts,
mutual pool and claim, multiplier, replenishment.
**Derived:** the output gap, levy proceeds, stabilisation capacity,
residual gap, support used, stabilised output, reserve after, debt
service and interest burden, ownership payment, consumption after
transfer, pool payout, disposable income, every covering threshold, the
required levy rate, damping factor, distribution compression, the
prefunding-versus-borrowing cost difference, and all three NEGATIVEs.

**Built on.** `ReserveCover` (713), `InterestFreeImplementation` (320),
`SolvencyByConstruction` (272), cited as proved there, not re-derived.
Neighbouring Milestone 16 stages 1392--1394 and 1396 are prose-cited
only, not imported.

**Status: PARTIAL.** The stabilisation arithmetic is complete as stated
for one shocked economy, one target and the five instruments above. Not
yet joined: endogenous shock size and output response to support (the
multiplier is supplied, not derived), levy base responding to the levy
itself, ownership injection diluting existing owners and its pricing,
reserve accumulation before the shock as a chosen policy, political
economy of transfers and levy rates, monetary instruments and price-level
stabilisation, exchange-rate and open-economy stabilisation, dynamics
across repeated shocks beyond the depletion bound, join to landed GE.

**Not claimed.** Covering thresholds are accounting boundaries at
supplied capacity, not evidence that any real economy holds that
capacity; debt-independent here means no interest-bearing obligation is
created by these instruments, not that stabilisation is costless -- the
reserve was accumulated, the levy is paid, the injection dilutes; no
number about any real economy, budget or crisis.
-/

namespace DebtIndependentMacroeconomicStabilisation

noncomputable section

/-- One shocked economy with a debt-free stabilisation toolkit and a debt
contract for comparison. Each field on its own line with its own type. -/
structure StabilisationSystem where
  baselineOutput : ℝ
  shockedOutput : ℝ
  targetOutput : ℝ
  consumption : ℝ
  consumptionFloor : ℝ
  reserveStock : ℝ
  reserveDraw : ℝ
  levyRate : ℝ
  levyBase : ℝ
  baselineLevyBase : ℝ
  equityInjection : ℝ
  transferAmount : ℝ
  debtFace : ℝ
  debtRate : ℝ
  ownershipShare : ℝ
  ownershipReceipts : ℝ
  mutualPool : ℝ
  poolClaim : ℝ
  multiplier : ℝ
  replenishment : ℝ

#print axioms DebtIndependentMacroeconomicStabilisation.StabilisationSystem

/-- Output gap: target above output, floored at zero. -/
def gapOf (target : ℝ) (output : ℝ) : ℝ :=
  max (target - output) 0

#print axioms DebtIndependentMacroeconomicStabilisation.gapOf

/-- Residual gap after capacity: gap above capacity, floored at zero. -/
def residualOf (gap : ℝ) (capacity : ℝ) : ℝ :=
  max (gap - capacity) 0

#print axioms DebtIndependentMacroeconomicStabilisation.residualOf

/-- Disposable income under a levy rate and a transfer. -/
def disposableOf (rate : ℝ) (transfer : ℝ) (income : ℝ) : ℝ :=
  (1 - rate) * income + transfer

#print axioms DebtIndependentMacroeconomicStabilisation.disposableOf

/-- The system's output gap. -/
def outputGap (c : StabilisationSystem) : ℝ :=
  gapOf c.targetOutput c.shockedOutput

#print axioms DebtIndependentMacroeconomicStabilisation.outputGap

/-- Levy proceeds at the shocked base. -/
def levyProceeds (c : StabilisationSystem) : ℝ :=
  c.levyRate * c.levyBase

#print axioms DebtIndependentMacroeconomicStabilisation.levyProceeds

/-- Debt-free stabilisation capacity: reserve draw plus levy proceeds
plus ownership injection. No debt term enters. -/
def stabilisationCapacity (c : StabilisationSystem) : ℝ :=
  c.reserveDraw + levyProceeds c + c.equityInjection

#print axioms DebtIndependentMacroeconomicStabilisation.stabilisationCapacity

/-- Residual gap after debt-free capacity. -/
def residualGap (c : StabilisationSystem) : ℝ :=
  residualOf (outputGap c) (stabilisationCapacity c)

#print axioms DebtIndependentMacroeconomicStabilisation.residualGap

/-- Support used: capacity capped by the gap. -/
def supportUsed (c : StabilisationSystem) : ℝ :=
  min (stabilisationCapacity c) (outputGap c)

#print axioms DebtIndependentMacroeconomicStabilisation.supportUsed

/-- Stabilised output: shocked output plus support used. -/
def stabilisedOutput (c : StabilisationSystem) : ℝ :=
  c.shockedOutput + supportUsed c

#print axioms DebtIndependentMacroeconomicStabilisation.stabilisedOutput

/-- Reserve after the draw. -/
def reserveAfter (c : StabilisationSystem) : ℝ :=
  c.reserveStock - c.reserveDraw

#print axioms DebtIndependentMacroeconomicStabilisation.reserveAfter

/-- Debt service on the comparison contract: face scaled by one plus the
rate. -/
def debtService (c : StabilisationSystem) : ℝ :=
  c.debtFace * (1 + c.debtRate)

#print axioms DebtIndependentMacroeconomicStabilisation.debtService

/-- Interest burden on the comparison contract. -/
def interestBurden (c : StabilisationSystem) : ℝ :=
  c.debtFace * c.debtRate

#print axioms DebtIndependentMacroeconomicStabilisation.interestBurden

/-- Ownership payment: share of receipts. -/
def ownershipPayment (c : StabilisationSystem) : ℝ :=
  c.ownershipShare * c.ownershipReceipts

#print axioms DebtIndependentMacroeconomicStabilisation.ownershipPayment

/-- Consumption after the transfer. -/
def consumptionAfter (c : StabilisationSystem) : ℝ :=
  c.consumption + c.transferAmount

#print axioms DebtIndependentMacroeconomicStabilisation.consumptionAfter

/-- Mutual pool payout: claim capped by the pool. -/
def poolPayout (c : StabilisationSystem) : ℝ :=
  min c.mutualPool c.poolClaim

#print axioms DebtIndependentMacroeconomicStabilisation.poolPayout

/-- The concrete witness system. -/
def witnessSystem : StabilisationSystem where
  baselineOutput := 200
  shockedOutput := 140
  targetOutput := 180
  consumption := 68
  consumptionFloor := 80
  reserveStock := 90
  reserveDraw := 15
  levyRate := 1 / 10
  levyBase := 100
  baselineLevyBase := 400
  equityInjection := 15
  transferAmount := 12
  debtFace := 40
  debtRate := 1 / 4
  ownershipShare := 1 / 4
  ownershipReceipts := 80
  mutualPool := 50
  poolClaim := 40
  multiplier := 3 / 2
  replenishment := 15

#print axioms DebtIndependentMacroeconomicStabilisation.witnessSystem


/-- Gap arithmetic: non-negative, positive exactly below target, zero
exactly at or above target, and antitone in output. -/
theorem gap_arithmetic (target : ℝ) (output : ℝ) :
    (0 ≤ gapOf target output) ∧
    (0 < gapOf target output ↔ output < target) ∧
    (gapOf target output = 0 ↔ target ≤ output) ∧
    (gapOf target target = 0) ∧
    (∀ output₁ : ℝ, ∀ output₂ : ℝ, output₁ ≤ output₂ →
      gapOf target output₂ ≤ gapOf target output₁) := by
  refine ⟨le_max_right (target - output) 0, ?_, ?_, by unfold gapOf; simp, ?_⟩
  · constructor
    · intro h
      by_contra hcon
      have hle : target ≤ output := le_of_not_gt hcon
      unfold gapOf at h
      rw [max_eq_right (by linarith : target - output ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      unfold gapOf
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ target - output)]
      linarith
  · constructor
    · intro h
      by_contra hcon
      have hlt : output < target := lt_of_not_ge hcon
      unfold gapOf at h
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ target - output)] at h
      linarith
    · intro h
      unfold gapOf
      exact max_eq_right (by linarith : target - output ≤ 0)
  · intro output₁ output₂ hle
    unfold gapOf
    exact max_le_max (by linarith) le_rfl

#print axioms DebtIndependentMacroeconomicStabilisation.gap_arithmetic

/-- **Capacity covering threshold.** The residual is zero exactly when
capacity covers the gap, positive exactly when it does not, and gap minus
capacity when capacity falls short; residual is antitone in capacity and
monotone in the gap. -/
theorem capacity_covers_iff (gap : ℝ) (capacity : ℝ) :
    (residualOf gap capacity = 0 ↔ gap ≤ capacity) ∧
    (0 < residualOf gap capacity ↔ capacity < gap) ∧
    (capacity ≤ gap → residualOf gap capacity = gap - capacity) ∧
    (∀ capacity₁ : ℝ, ∀ capacity₂ : ℝ, capacity₁ ≤ capacity₂ →
      residualOf gap capacity₂ ≤ residualOf gap capacity₁) ∧
    (∀ gap₁ : ℝ, ∀ gap₂ : ℝ, gap₁ ≤ gap₂ →
      residualOf gap₁ capacity ≤ residualOf gap₂ capacity) := by
  have hgap : residualOf gap capacity = gapOf gap capacity := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hgap]
    exact (gap_arithmetic gap capacity).2.2.1
  · rw [hgap]
    exact (gap_arithmetic gap capacity).2.1
  · intro hle
    unfold residualOf
    exact max_eq_left (by linarith : (0 : ℝ) ≤ gap - capacity)
  · intro capacity₁ capacity₂ hle
    unfold residualOf
    exact max_le_max (by linarith) le_rfl
  · intro gap₁ gap₂ hle
    unfold residualOf
    exact max_le_max (by linarith) le_rfl

#print axioms DebtIndependentMacroeconomicStabilisation.capacity_covers_iff

/-- **Instrument capacity addition.** Capacity is reserve draw plus levy
proceeds plus ownership injection; each instrument is at most capacity at
non-negative values of the other two; raising the draw, the levy proceeds
or the injection weakly lowers the residual gap. -/
theorem instrument_capacity_addition (c : StabilisationSystem)
    (hdraw : 0 ≤ c.reserveDraw) (hlevy : 0 ≤ levyProceeds c)
    (hinj : 0 ≤ c.equityInjection) :
    (stabilisationCapacity c =
      c.reserveDraw + levyProceeds c + c.equityInjection) ∧
    (c.reserveDraw ≤ stabilisationCapacity c) ∧
    (levyProceeds c ≤ stabilisationCapacity c) ∧
    (c.equityInjection ≤ stabilisationCapacity c) ∧
    (∀ draw₁ : ℝ, ∀ draw₂ : ℝ, draw₁ ≤ draw₂ →
      residualOf (outputGap c) (draw₂ + levyProceeds c + c.equityInjection) ≤
        residualOf (outputGap c)
          (draw₁ + levyProceeds c + c.equityInjection)) ∧
    (∀ levy₁ : ℝ, ∀ levy₂ : ℝ, levy₁ ≤ levy₂ →
      residualOf (outputGap c) (c.reserveDraw + levy₂ + c.equityInjection) ≤
        residualOf (outputGap c) (c.reserveDraw + levy₁ + c.equityInjection)) ∧
    (∀ inj₁ : ℝ, ∀ inj₂ : ℝ, inj₁ ≤ inj₂ →
      residualOf (outputGap c) (c.reserveDraw + levyProceeds c + inj₂) ≤
        residualOf (outputGap c) (c.reserveDraw + levyProceeds c + inj₁)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stabilisationCapacity
    linarith
  · unfold stabilisationCapacity
    linarith
  · unfold stabilisationCapacity
    linarith
  · intro draw₁ draw₂ hle
    exact (capacity_covers_iff (outputGap c)
      (draw₁ + levyProceeds c + c.equityInjection)).2.2.2.1
      (draw₁ + levyProceeds c + c.equityInjection)
      (draw₂ + levyProceeds c + c.equityInjection) (by linarith)
  · intro levy₁ levy₂ hle
    exact (capacity_covers_iff (outputGap c)
      (c.reserveDraw + levy₁ + c.equityInjection)).2.2.2.1
      (c.reserveDraw + levy₁ + c.equityInjection)
      (c.reserveDraw + levy₂ + c.equityInjection) (by linarith)
  · intro inj₁ inj₂ hle
    exact (capacity_covers_iff (outputGap c)
      (c.reserveDraw + levyProceeds c + inj₁)).2.2.2.1
      (c.reserveDraw + levyProceeds c + inj₁)
      (c.reserveDraw + levyProceeds c + inj₂) (by linarith)

#print axioms DebtIndependentMacroeconomicStabilisation.instrument_capacity_addition

/-- **Levy-financed stabilisation.** Proceeds are non-negative at
non-negative rate and base and monotone in each; at a positive base the
levy alone covers a gap exactly when the rate is at least gap over base. -/
theorem levy_financed_stabilisation (c : StabilisationSystem) :
    (0 ≤ c.levyRate → 0 ≤ c.levyBase → 0 ≤ levyProceeds c) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, rate₁ ≤ rate₂ → 0 ≤ c.levyBase →
      rate₁ * c.levyBase ≤ rate₂ * c.levyBase) ∧
    (∀ base₁ : ℝ, ∀ base₂ : ℝ, base₁ ≤ base₂ → 0 ≤ c.levyRate →
      c.levyRate * base₁ ≤ c.levyRate * base₂) ∧
    (∀ gap : ℝ, 0 < c.levyBase →
      (gap ≤ c.levyRate * c.levyBase ↔ gap / c.levyBase ≤ c.levyRate)) ∧
    (∀ gap : ℝ, ∀ rate : ℝ, 0 < c.levyBase → gap / c.levyBase ≤ rate →
      gap ≤ rate * c.levyBase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hrate hbase
    unfold levyProceeds
    exact mul_nonneg hrate hbase
  · intro rate₁ rate₂ hle hbase
    exact mul_le_mul_of_nonneg_right hle hbase
  · intro base₁ base₂ hle hrate
    exact mul_le_mul_of_nonneg_left hle hrate
  · intro gap hbase
    rw [div_le_iff₀ hbase]
  · intro gap rate hbase hrate
    rw [div_le_iff₀ hbase] at hrate
    linarith [mul_comm rate c.levyBase]

#print axioms DebtIndependentMacroeconomicStabilisation.levy_financed_stabilisation

/-- **Reserve draw and replenishment.** Draw plus reserve after is the
stock; reserve after is non-negative exactly when the draw is within the
stock; replenishment restores at least the stock exactly when it is at
least the draw; two equal draws fit exactly when twice the draw is
within the stock. -/
theorem reserve_draw_and_replenishment (c : StabilisationSystem) :
    (c.reserveDraw + reserveAfter c = c.reserveStock) ∧
    (0 ≤ reserveAfter c ↔ c.reserveDraw ≤ c.reserveStock) ∧
    (c.reserveStock ≤ reserveAfter c + c.replenishment ↔
      c.reserveDraw ≤ c.replenishment) ∧
    (0 ≤ c.reserveStock - 2 * c.reserveDraw ↔
      2 * c.reserveDraw ≤ c.reserveStock) ∧
    (reserveAfter c + c.replenishment = c.reserveStock ↔
      c.replenishment = c.reserveDraw) := by
  unfold reserveAfter
  refine ⟨by ring, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

#print axioms DebtIndependentMacroeconomicStabilisation.reserve_draw_and_replenishment

/-- **Ownership against debt service.** Service is face plus burden;
burden positive and service above face at positive face and rate;
receipts short of service exactly below it; ownership payment inside
receipts at a unit-interval share, zero at zero receipts, positive at
positive share and receipts. -/
theorem ownership_vs_debt_service (c : StabilisationSystem) :
    (debtService c = c.debtFace + interestBurden c) ∧
    (0 < c.debtFace → 0 < c.debtRate → 0 < interestBurden c) ∧
    (0 < c.debtFace → 0 < c.debtRate → c.debtFace < debtService c) ∧
    (∀ receipts : ℝ,
      0 < gapOf (debtService c) receipts ↔ receipts < debtService c) ∧
    (0 ≤ c.ownershipShare → c.ownershipShare ≤ 1 →
      0 ≤ c.ownershipReceipts →
      0 ≤ ownershipPayment c ∧ ownershipPayment c ≤ c.ownershipReceipts) ∧
    (∀ share : ℝ, share * (0 : ℝ) = 0) ∧
    (0 < c.ownershipShare → 0 < c.ownershipReceipts →
      0 < ownershipPayment c) ∧
    (c.debtFace = 0 → debtService c = 0 ∧ interestBurden c = 0) := by
  refine ⟨by unfold debtService interestBurden; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hface hrate
    unfold interestBurden
    exact mul_pos hface hrate
  · intro hface hrate
    unfold debtService
    nlinarith [mul_pos hface hrate]
  · intro receipts
    exact (gap_arithmetic (debtService c) receipts).2.1
  · intro h0 h1 hrec
    unfold ownershipPayment
    have hnonneg : (0 : ℝ) ≤ 1 - c.ownershipShare := by linarith
    exact ⟨mul_nonneg h0 hrec,
      by nlinarith [mul_nonneg hnonneg hrec]⟩
  · intro share
    ring
  · intro hshare hrec
    unfold ownershipPayment
    exact mul_pos hshare hrec
  · intro hface
    unfold debtService interestBurden
    rw [hface]
    norm_num

#print axioms DebtIndependentMacroeconomicStabilisation.ownership_vs_debt_service


/-- **Automatic stabiliser.** Disposable income is income less levy plus
transfer; an income change passes through scaled by one minus the rate,
strictly damped at a rate in the open unit interval; a transfer reaches
the consumption floor exactly when it is at least the floor above
consumption. -/
theorem automatic_stabiliser (c : StabilisationSystem) :
    (∀ income : ℝ, disposableOf c.levyRate c.transferAmount income =
      income - c.levyRate * income + c.transferAmount) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ,
      disposableOf c.levyRate c.transferAmount income₁ -
          disposableOf c.levyRate c.transferAmount income₂ =
        (1 - c.levyRate) * (income₁ - income₂)) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, income₂ < income₁ →
      0 < c.levyRate → c.levyRate < 1 →
      disposableOf c.levyRate c.transferAmount income₁ -
          disposableOf c.levyRate c.transferAmount income₂ <
        income₁ - income₂ ∧
      0 < disposableOf c.levyRate c.transferAmount income₁ -
          disposableOf c.levyRate c.transferAmount income₂) ∧
    (c.consumptionFloor ≤ consumptionAfter c ↔
      c.consumptionFloor - c.consumption ≤ c.transferAmount) ∧
    (gapOf c.consumptionFloor (consumptionAfter c) = 0 ↔
      c.consumptionFloor - c.consumption ≤ c.transferAmount) := by
  have hdiff : ∀ income₁ : ℝ, ∀ income₂ : ℝ,
      disposableOf c.levyRate c.transferAmount income₁ -
          disposableOf c.levyRate c.transferAmount income₂ =
        (1 - c.levyRate) * (income₁ - income₂) := by
    intro income₁ income₂
    unfold disposableOf
    ring
  refine ⟨?_, hdiff, ?_, ?_, ?_⟩
  · intro income
    unfold disposableOf
    ring
  · intro income₁ income₂ hfall hrate0 hrate1
    rw [hdiff income₁ income₂]
    constructor
    · nlinarith [mul_pos hrate0 (show (0 : ℝ) < income₁ - income₂ by linarith)]
    · exact mul_pos (by linarith) (by linarith)
  · unfold consumptionAfter
    constructor <;> intro h <;> linarith
  · rw [(gap_arithmetic c.consumptionFloor (consumptionAfter c)).2.2.1]
    unfold consumptionAfter
    constructor <;> intro h <;> linarith

#print axioms DebtIndependentMacroeconomicStabilisation.automatic_stabiliser

/-- **Mutual pool stabilisation.** Payout is the claim capped by the pool,
at most pool and at most claim, equal to the claim exactly when the claim
is within the pool; the uncovered part is the residual of claim against
pool; two equal claims fit exactly when twice the claim is within the
pool. -/
theorem mutual_pool_stabilisation (c : StabilisationSystem) :
    (poolPayout c ≤ c.mutualPool) ∧
    (poolPayout c ≤ c.poolClaim) ∧
    (c.poolClaim ≤ c.mutualPool → poolPayout c = c.poolClaim) ∧
    (c.poolClaim - poolPayout c = residualOf c.poolClaim c.mutualPool) ∧
    (residualOf c.poolClaim c.mutualPool = 0 ↔
      c.poolClaim ≤ c.mutualPool) ∧
    (c.poolClaim + c.poolClaim ≤ c.mutualPool ↔
      2 * c.poolClaim ≤ c.mutualPool) := by
  refine ⟨min_le_left c.mutualPool c.poolClaim,
    min_le_right c.mutualPool c.poolClaim, ?_, ?_, ?_, ?_⟩
  · intro hle
    unfold poolPayout
    exact min_eq_right hle
  · unfold poolPayout residualOf
    rcases le_total c.poolClaim c.mutualPool with h | h
    · rw [min_eq_right h, max_eq_right (by linarith : c.poolClaim -
        c.mutualPool ≤ 0)]
      ring
    · rw [min_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ c.poolClaim -
        c.mutualPool)]
  · exact (capacity_covers_iff c.poolClaim c.mutualPool).1
  · constructor <;> intro h <;> linarith

#print axioms DebtIndependentMacroeconomicStabilisation.mutual_pool_stabilisation

/-- **Stabilisation without debt.** Capacity covering the gap leaves zero
residual, uses the whole gap as support and restores target output when
shocked output is at or below target; support never exceeds gap or
capacity and stabilised output is at least shocked output at non-negative
capacity; at zero debt face, service and burden are zero and capacity is
the same sum of the three debt-free instruments. -/
theorem stabilisation_without_debt (c : StabilisationSystem) :
    (outputGap c ≤ stabilisationCapacity c → residualGap c = 0) ∧
    (outputGap c ≤ stabilisationCapacity c →
      supportUsed c = outputGap c) ∧
    (outputGap c ≤ stabilisationCapacity c →
      c.shockedOutput ≤ c.targetOutput →
      stabilisedOutput c = c.targetOutput) ∧
    (supportUsed c ≤ outputGap c) ∧
    (supportUsed c ≤ stabilisationCapacity c) ∧
    (0 ≤ stabilisationCapacity c →
      c.shockedOutput ≤ stabilisedOutput c) ∧
    (c.debtFace = 0 → debtService c = 0 ∧ interestBurden c = 0 ∧
      stabilisationCapacity c =
        c.reserveDraw + levyProceeds c + c.equityInjection) ∧
    (stabilisationCapacity c < outputGap c → 0 < residualGap c) := by
  refine ⟨?_, ?_, ?_, min_le_right (stabilisationCapacity c) (outputGap c),
    min_le_left (stabilisationCapacity c) (outputGap c), ?_, ?_, ?_⟩
  · intro hcover
    unfold residualGap
    exact (capacity_covers_iff (outputGap c)
      (stabilisationCapacity c)).1.2 hcover
  · intro hcover
    unfold supportUsed
    exact min_eq_right hcover
  · intro hcover hbelow
    unfold outputGap gapOf at hcover
    unfold stabilisedOutput supportUsed outputGap gapOf
    rw [min_eq_right hcover, max_eq_left (by linarith :
      (0 : ℝ) ≤ c.targetOutput - c.shockedOutput)]
    ring
  · intro hcap
    unfold stabilisedOutput supportUsed outputGap
    have hgap : 0 ≤ gapOf c.targetOutput c.shockedOutput :=
      (gap_arithmetic c.targetOutput c.shockedOutput).1
    have hsupp : 0 ≤ min (stabilisationCapacity c)
        (gapOf c.targetOutput c.shockedOutput) :=
      le_min hcap hgap
    linarith
  · intro hface
    have hzero := (ownership_vs_debt_service c).2.2.2.2.2.2.2 hface
    exact ⟨hzero.1, hzero.2, rfl⟩
  · intro hshort
    unfold residualGap
    exact (capacity_covers_iff (outputGap c)
      (stabilisationCapacity c)).2.1.2 hshort

#print axioms DebtIndependentMacroeconomicStabilisation.stabilisation_without_debt

/-- **Multiplier response.** Support scaled by a multiplier is monotone in
support and in the multiplier at non-negative values, at least the support
at a multiplier of at least one, at most the support at a multiplier in
the unit interval, and covers a gap exactly when support is at least the
gap over a positive multiplier. -/
theorem multiplier_response (c : StabilisationSystem) :
    (∀ support₁ : ℝ, ∀ support₂ : ℝ, support₁ ≤ support₂ →
      0 ≤ c.multiplier →
      c.multiplier * support₁ ≤ c.multiplier * support₂) ∧
    (∀ mult₁ : ℝ, ∀ mult₂ : ℝ, mult₁ ≤ mult₂ → 0 ≤ supportUsed c →
      mult₁ * supportUsed c ≤ mult₂ * supportUsed c) ∧
    (∀ support : ℝ, 1 ≤ c.multiplier → 0 ≤ support →
      support ≤ c.multiplier * support) ∧
    (∀ support : ℝ, 0 ≤ c.multiplier → c.multiplier ≤ 1 → 0 ≤ support →
      c.multiplier * support ≤ support) ∧
    (∀ gap : ℝ, ∀ support : ℝ, 0 < c.multiplier →
      (gap ≤ c.multiplier * support ↔ gap / c.multiplier ≤ support)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro support₁ support₂ hle hmult
    exact mul_le_mul_of_nonneg_left hle hmult
  · intro mult₁ mult₂ hle hsupp
    exact mul_le_mul_of_nonneg_right hle hsupp
  · intro support hmult hsupp
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ c.multiplier - 1 by linarith) hsupp]
  · intro support hmult0 hmult1 hsupp
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - c.multiplier by linarith) hsupp]
  · intro gap support hmult
    rw [div_le_iff₀ hmult]
    constructor <;> intro h <;> linarith [mul_comm c.multiplier support]

#print axioms DebtIndependentMacroeconomicStabilisation.multiplier_response

/-- **Targeted transfer distribution.** A transfer to the lower income
closes the gap by exactly the transfer and reaches the higher income
exactly when the transfer is at least the gap; an equal transfer to both
incomes leaves the gap unchanged. -/
theorem targeted_transfer_distribution :
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, ∀ transfer : ℝ,
      income₂ - (income₁ + transfer) = (income₂ - income₁) - transfer) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, ∀ transfer : ℝ,
      income₁ + transfer ≤ income₂ ↔ transfer ≤ income₂ - income₁) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, ∀ transfer : ℝ,
      income₂ - income₁ ≤ transfer → income₂ ≤ income₁ + transfer) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, ∀ transfer : ℝ,
      (income₂ + transfer) - (income₁ + transfer) = income₂ - income₁) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, ∀ transfer : ℝ,
      0 < transfer → income₂ - (income₁ + transfer) < income₂ - income₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro income₁ income₂ transfer
    ring
  · intro income₁ income₂ transfer
    constructor <;> intro h <;> linarith
  · intro income₁ income₂ transfer hle
    linarith
  · intro income₁ income₂ transfer
    ring
  · intro income₁ income₂ transfer hpos
    linarith

#print axioms DebtIndependentMacroeconomicStabilisation.targeted_transfer_distribution

/-- **Prefunding against borrowing cost.** Borrowing an amount at a
positive rate repays the amount plus exactly the interest burden, strictly
more than the amount; drawing the same amount from a pre-funded stock
consumes exactly that amount of stock and leaves the rest, with no
repayment term; the difference between the routes is exactly the burden. -/
theorem prefunding_vs_borrowing_cost :
    (∀ amount : ℝ, ∀ rate : ℝ,
      amount * (1 + rate) = amount + amount * rate) ∧
    (∀ amount : ℝ, ∀ rate : ℝ, 0 < amount → 0 < rate →
      amount < amount * (1 + rate)) ∧
    (∀ amount : ℝ, ∀ rate : ℝ,
      amount * (1 + rate) - amount = amount * rate) ∧
    (∀ stock : ℝ, ∀ draw : ℝ, draw + (stock - draw) = stock) ∧
    (∀ stock : ℝ, ∀ draw : ℝ, draw ≤ stock → 0 ≤ stock - draw) ∧
    (∀ amount : ℝ, ∀ rate : ℝ, ∀ stock : ℝ,
      amount * (1 + rate) - (stock - (stock - amount)) = amount * rate) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro amount rate
    ring
  · intro amount rate hamount hrate
    nlinarith [mul_pos hamount hrate]
  · intro amount rate
    ring
  · intro stock draw
    ring
  · intro stock draw hle
    linarith
  · intro amount rate stock
    ring

#print axioms DebtIndependentMacroeconomicStabilisation.prefunding_vs_borrowing_cost

/-- **Headline: debt-independent macroeconomic stabilisation.** Capacity
covering the gap closes it, restores target output and does so at zero
debt service when the debt face is zero; the required levy rate is gap
over base; the automatic stabiliser damps income falls; the ownership
payment stays inside receipts while debt service exceeds face; borrowing
the gap costs exactly the interest burden more than drawing it. -/
theorem debt_independent_macroeconomic_stabilisation
    (c : StabilisationSystem) :
    (outputGap c ≤ stabilisationCapacity c → residualGap c = 0 ∧
      supportUsed c = outputGap c) ∧
    (outputGap c ≤ stabilisationCapacity c →
      c.shockedOutput ≤ c.targetOutput →
      stabilisedOutput c = c.targetOutput) ∧
    (c.debtFace = 0 → debtService c = 0 ∧ interestBurden c = 0) ∧
    (∀ gap : ℝ, 0 < c.levyBase →
      (gap ≤ c.levyRate * c.levyBase ↔ gap / c.levyBase ≤ c.levyRate)) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, income₂ < income₁ →
      0 < c.levyRate → c.levyRate < 1 →
      disposableOf c.levyRate c.transferAmount income₁ -
          disposableOf c.levyRate c.transferAmount income₂ <
        income₁ - income₂) ∧
    (0 ≤ c.ownershipShare → c.ownershipShare ≤ 1 →
      0 ≤ c.ownershipReceipts →
      ownershipPayment c ≤ c.ownershipReceipts) ∧
    (0 < c.debtFace → 0 < c.debtRate → c.debtFace < debtService c) ∧
    (∀ amount : ℝ, ∀ rate : ℝ,
      amount * (1 + rate) - amount = amount * rate) := by
  have hstab := stabilisation_without_debt c
  have hlevy := levy_financed_stabilisation c
  have hauto := automatic_stabiliser c
  have hown := ownership_vs_debt_service c
  have hcost := prefunding_vs_borrowing_cost
  refine ⟨?_, hstab.2.2.1, ?_, hlevy.2.2.2.1, ?_, ?_, hown.2.2.1,
    hcost.2.2.1⟩
  · intro hcover
    exact ⟨hstab.1 hcover, hstab.2.1 hcover⟩
  · intro hface
    exact ⟨(hstab.2.2.2.2.2.2.1 hface).1,
      (hstab.2.2.2.2.2.2.1 hface).2.1⟩
  · intro income₁ income₂ hfall hrate0 hrate1
    exact (hauto.2.2.1 income₁ income₂ hfall hrate0 hrate1).1
  · intro h0 h1 hrec
    exact (hown.2.2.2.2.1 h0 h1 hrec).2

#print axioms DebtIndependentMacroeconomicStabilisation.debt_independent_macroeconomic_stabilisation

/-- **NEGATIVE: debt-independent capacity is not unlimited.** Instruments
of `15`, `10` and `15`, all positive, total `40` against a gap of `100`
and leave a residual of `60`; in general any capacity below the gap
leaves a positive residual however the capacity is composed. -/
theorem insufficient_capacity_NEGATIVE :
    ((15 : ℝ) + 10 + 15 = 40) ∧
    (0 < (15 : ℝ) ∧ 0 < (10 : ℝ)) ∧
    (residualOf 100 (15 + 10 + 15) = 60) ∧
    (0 < residualOf 100 (15 + 10 + 15)) ∧
    (∀ gap : ℝ, ∀ capacity : ℝ, capacity < gap →
      0 < residualOf gap capacity) := by
  refine ⟨by norm_num, by norm_num, by norm_num [residualOf],
    by norm_num [residualOf], ?_⟩
  intro gap capacity hshort
  exact (capacity_covers_iff gap capacity).2.1.2 hshort

#print axioms DebtIndependentMacroeconomicStabilisation.insufficient_capacity_NEGATIVE

/-- **NEGATIVE: a levy sized on the unshocked base is not sized for the
shock.** At rate `1 / 10` the baseline base `400` raises `40` and covers
a gap of `40`; the shocked base `100` raises `10` and leaves `30`
uncovered; in general proceeds fall with the base at a positive rate. -/
theorem procyclical_levy_base_NEGATIVE :
    ((1 / 10 : ℝ) * 400 = 40) ∧
    ((40 : ℝ) ≤ (1 / 10) * 400) ∧
    ((1 / 10 : ℝ) * 100 = 10) ∧
    (residualOf 40 ((1 / 10) * 100) = 30) ∧
    (0 < residualOf 40 ((1 / 10) * 100)) ∧
    (∀ rate : ℝ, ∀ base₁ : ℝ, ∀ base₂ : ℝ,
      0 < rate → base₂ < base₁ → rate * base₂ < rate * base₁) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [residualOf],
    by norm_num [residualOf], ?_⟩
  intro rate base₁ base₂ hrate hbase
  exact mul_lt_mul_of_pos_left hbase hrate

#print axioms DebtIndependentMacroeconomicStabilisation.procyclical_levy_base_NEGATIVE

/-- **NEGATIVE: an unreplenished reserve is a one-crisis instrument.** A
stock of `60` funds a draw of `40` and leaves `20`; the second identical
draw is short by `20`; in general a draw within the stock but with twice
the draw above the stock leaves the second draw uncovered. -/
theorem reserve_depletion_NEGATIVE :
    ((60 : ℝ) - 40 = 20) ∧
    ((40 : ℝ) ≤ 60) ∧
    (¬ (2 * (40 : ℝ) ≤ 60)) ∧
    (residualOf 40 (60 - 40) = 20) ∧
    (0 < residualOf 40 (60 - 40)) ∧
    (∀ stock : ℝ, ∀ draw : ℝ, draw ≤ stock → stock < 2 * draw →
      0 < residualOf draw (stock - draw)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [residualOf],
    by norm_num [residualOf], ?_⟩
  intro stock draw hdraw htwice
  exact (capacity_covers_iff draw (stock - draw)).2.1.2 (by linarith)

#print axioms DebtIndependentMacroeconomicStabilisation.reserve_depletion_NEGATIVE

/-- **Cited landed legs.** Stage 713: a reserve payout received in every
state keeps wealth positive even when every project pays zero. Stage 320:
with spanning interest-free contracts, adding a fixed debt claim does not
enlarge the budget set. Stage 272: a positive share claim pays a positive
amount in every state, and a fixed claim leaves its issuer short exactly
below the threshold. -/
theorem cited_stabilisation_legs {Sx J S : Type} [Fintype Sx] [Fintype J]
    [Fintype S] :
    (∀ R : Sx → J → ℝ, ∀ y : ℝ, ∀ u : J → ℝ,
        (∀ s : Sx, ∀ j : J, 0 ≤ R s j) → 0 < y →
        (∀ j : J, 0 ≤ u j) → ∀ s : Sx,
        0 < ReserveCover.wealth R u y s) ∧
    (∀ q : S → ℝ, ∀ D : J → S → ℝ, ∀ ω : S → ℝ,
        InterestFreeImpl.Spans D →
        {x : S → ℝ | ∃ θ : J → ℝ, ∃ b : ℝ,
          x = ω + InterestFreeImpl.pay D θ + (fun _ : S => b) ∧
          InterestFreeImpl.pcost q D θ + b * ∑ s : S, q s ≤ 0} =
          InterestFreeImpl.Abudget q D ω) ∧
    (∀ Y : S → ℝ, ∀ w : ℝ,
      (∀ s : S, 0 < Y s) → 0 < w → ∀ s : S, 0 < w * Y s) ∧
    (∀ Y : S → ℝ, ∀ a : ℝ, ∀ b : ℝ, 0 < a → ∀ s : S,
      a * Y s - b < 0 ↔ Y s < b / a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R y u hR hy hu s
    exact ReserveCover.wealth_pos (R := R) (y := y) (u := u) hR hy hu s
  · intro q D ω hD
    exact InterestFreeImpl.debt_adds_nothing (q := q) (D := D) (ω := ω) hD
  · intro Y w hY hw s
    exact SolvencyByConstruction.share_solvent (Y := Y) (w := w) hY hw s
  · intro Y a b ha s
    exact SolvencyByConstruction.default_iff (Y := Y) (a := a) (b := b) ha s

#print axioms DebtIndependentMacroeconomicStabilisation.cited_stabilisation_legs

/-- **Concrete witness.** Baseline `200`, shocked `140`, target `180`, gap
`40`; reserve stock `90`, draw `15`, after `75`, replenishment `15`; levy
rate `1 / 10`, base `100` raising `10`, baseline base `400` raising `40`;
injection `15`; capacity `40`, residual `0`, support `40`, stabilised
`180`; consumption `68`, floor `80`, transfer `12`, after `80`,
disposable `138`; debt face `40`, rate `1 / 4`, service `50`, burden
`10`; share `1 / 4` of receipts `80` paying `20`; pool `50`, claim `40`,
payout `40`; multiplier `3 / 2` on support `40` giving `60`. -/
theorem witness_concrete :
    (outputGap witnessSystem = 40) ∧
    (levyProceeds witnessSystem = 10) ∧
    (witnessSystem.levyRate * witnessSystem.baselineLevyBase = 40) ∧
    (stabilisationCapacity witnessSystem = 40) ∧
    (residualGap witnessSystem = 0) ∧
    (supportUsed witnessSystem = 40) ∧
    (stabilisedOutput witnessSystem = 180) ∧
    (reserveAfter witnessSystem = 75) ∧
    (reserveAfter witnessSystem + witnessSystem.replenishment = 90) ∧
    (consumptionAfter witnessSystem = 80) ∧
    (disposableOf witnessSystem.levyRate witnessSystem.transferAmount
      witnessSystem.shockedOutput = 138) ∧
    (debtService witnessSystem = 50) ∧
    (interestBurden witnessSystem = 10) ∧
    (ownershipPayment witnessSystem = 20) ∧
    (poolPayout witnessSystem = 40) ∧
    (witnessSystem.multiplier * supportUsed witnessSystem = 60) ∧
    (outputGap witnessSystem / witnessSystem.levyBase = 2 / 5) ∧
    (witnessSystem.baselineOutput - witnessSystem.shockedOutput = 60) ∧
    (stabilisedOutput witnessSystem = witnessSystem.targetOutput) ∧
    (0 < outputGap witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [outputGap, gapOf, levyProceeds, stabilisationCapacity,
      residualGap, residualOf, supportUsed, stabilisedOutput, reserveAfter,
      consumptionAfter, disposableOf, debtService, interestBurden,
      ownershipPayment, poolPayout, witnessSystem]

#print axioms DebtIndependentMacroeconomicStabilisation.witness_concrete

end

end DebtIndependentMacroeconomicStabilisation
