/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeLossIncidence
import ComputeSupplierOwnerLossPriority
import ShockIncidence
import ComputeIncomeRiskSharing
import ComputeCapacityRationing
import ComputeReserveOptimization
import ComputeTechnologyMarkovShocks
import HardwareObsolescenceShocks
import StochasticComputeDispatch
import StochasticWorkerOwnerGEPartialDepreciation
import StochasticOwnerWorkerGE

/-!
# Distributional incidence and loss allocation (Stage 1356)

Covered stage in the closure map: the mathematics already exists in landed stages, so this
module is a citation port, not a rebuild. It audits coverage (each target component mapped to
the landed stage, module and theorem proving it), joins the cited legs at one package tuple,
and adds only the glue the join needs: identification lemmas and two derived shielding
NEGATIVEs. No landed proof is duplicated.

## Coverage audit

| Target component | Landed stage | Module | Theorem cited |
|---|---|---|---|
| Statewise incidence exhaustion, expectation form | 1201 | `ComputeLossIncidence` | `incidence_exhausts` |
| Proportional (pure ownership) incidence | 1201 | `ComputeLossIncidence` | `equity_incidence_proportional` |
| Obsolescence loss borne by owners | 1201 (on 1188) | `ComputeLossIncidence` | `obsolescence_incidence` |
| Fixed-claim concentration, default states | 1201 | `ComputeLossIncidence` | `fixed_claim_incidence_concentrated` |
| Wage-channel incidence, payout offset | 1201 (on 1193) | `ComputeLossIncidence` | `wage_channel_incidence` |
| Rationing incidence borne by users | 1201 (on 1191, 1159) | `ComputeLossIncidence` | `rationing_incidence` |
| Reserve incidence across generations | 1201 (on 1199, 1192) | `ComputeLossIncidence` | `reserve_incidence_intertemporal` |
| Incidence is not elimination (NEGATIVE) | 1201 (on 1194) | `ComputeLossIncidence` | `incidence_not_elimination` |
| Equal mean is not equal risk (NEGATIVE) | 1201 | `ComputeLossIncidence` | `equal_expected_incidence_not_equal_risk` |
| Waterfall exhaustion of payments/shortfalls | 1214 | `ComputeSupplierOwnerLossPriority` | `waterfall_exhausts` |
| Absolute priority form | 1214 | `ComputeSupplierOwnerLossPriority` | `absolute_priority_form` |
| Supplier seniority and continuity | 1214 | `ComputeSupplierOwnerLossPriority` | `supplier_seniority_continuity` |
| Replacement priority tradeoff | 1214 | `ComputeSupplierOwnerLossPriority` | `replacement_priority_tradeoff` |
| Fee/share spectrum for supplier pay | 1214 | `ComputeSupplierOwnerLossPriority` | `fee_form` |
| Optimal priority boundary, zero fixed claim | 1214 | `ComputeSupplierOwnerLossPriority` | `optimal_priority_boundary` |
| Senior fixed claim reintroduces default (NEGATIVE) | 1214 | `ComputeSupplierOwnerLossPriority` | `senior_fixed_claim_reintroduces_default` |
| Priority is not elimination (NEGATIVE) | 1214 | `ComputeSupplierOwnerLossPriority` | `priority_not_elimination` |
| Regime incidence, debt banned vs allowed | 1296 (draft) | `LossIncidenceRegimes` | prose citation only, not imported |

The draft Stage 1296 regime comparison is not integrated, so it is cited in prose only and never imported.
Its two arms are the two allocation forms ported here: the ownership-only arm is the
equity leg (`equityLeg`, Stage 1201 `equityIncidence`) and the fixed-claim arm is the capped leg
(`cappedLeg`, Stage 1201 `cappedIncidence` with the buffer read as the equity cushion). When
Stage 1296 is integrated, the remaining port work is an identification lemma between its regime
incidence functions and these two legs; nothing in the landed coverage above depends on it.

**Results.** The joined object is `IncidencePackage`: a statewise loss process, an incidence
assignment exhausting it, ownership shares, a buffer (reserve or equity cushion), a Stage 1214
`Waterfall` (receipts against supplier, replacement and owner dues) and a receipts process.
Ported quantities are defined directly from the landed definitions, and
`ported_quantities_identified` records each identification. `package_exhaustion`,
`package_equity_proportional`, `package_waterfall` and `package_priority_tradeoffs` restate the
cited legs at the package; `package_capped_allocation` is the one arithmetic glue (capped legs
sum to the loss; the Stage 1201 lemma is private there). The `cited_*` theorems restate the
remaining landed legs with hypotheses unchanged, so the coverage table is compiler-checked. `headline_joined`
is the headline: at one package with receipts below total dues, statewise and expected
exhaustion, equity-leg exhaustion, capped-leg exhaustion, waterfall payment and shortfall
exhaustion, leg-incidence exhaustion in Stage 1201's sense, absolute priority, the
not-everyone-paid-in-full boundary, total shortfall equal to dues minus receipts, total
incidence never below the loss, and some bearer class bearing a strictly positive loss in every
state.

**NEGATIVE.** Four landed boundaries are restated by citation:
`incidence_not_elimination_NEGATIVE` (no structure reduces total incidence below the loss;
balanced transfers do not remove aggregate risk), `priority_not_elimination_NEGATIVE` (no
priority order pays everyone in full below total dues, and leg incidence never sums below the
shortfall), `senior_fixed_claim_NEGATIVE` (a senior fixed due above receipts creates a default
state that pure shares do not have) and `equal_expected_not_equal_risk_NEGATIVE` (equal expected
incidence is ranked strictly by every strictly concave utility when one profile is flat and the
other spread). Two further boundaries are derived here as glue from exhaustion at the package:
`not_all_shielded_NEGATIVE` — with a positive loss, the bearer classes cannot all be shielded at
once; indeed some class bears a strictly positive amount in every state — and
`buffer_cannot_shield_all_NEGATIVE` — once the loss exceeds the buffer, the residual bearer
necessarily bears a positive amount, and bearer bounds summing below the loss are incompatible
with exhaustion, so shielding every class below the loss is an accounting error, exhibited at
the package.

**Supplied:** the loss process, the incidence assignment and its exhaustion, ownership shares,
the buffer, the waterfall dues and receipts, the receipts process, laws where expectations
appear, and, in the cited legs, exactly the hypotheses those landed theorems carry. **Derived:**
the identifications, the capped-leg sum, the join at one package, and the two shielding
NEGATIVEs. Everything else is cited.

**Built on.** Stage 1201 `ComputeLossIncidence` and Stage 1214
`ComputeSupplierOwnerLossPriority`, theorem by theorem as listed in the coverage audit, with
`ShockIncidence` (`shortfall`, `defaults`) for the senior-claim boundary statement. Draft
Stage 1296 is prose citation only.

**Status: PARTIAL.** Covered target, canonical port only: the incidence and priority mathematics
is landed and cited, and the join is proved at the package tuple above. What remains open is the
canonical-state join: the package is a supplied tuple, not yet the canonical economy state of
Stage 1317, so bearer classes, shares, dues and the buffer are supplied rather than derived from
an ownership register, budget lines and a reserve account in one transition; that port is
pending integration of the canonical state. The Stage 1296 regime identification is likewise
pending its integration. Equilibrium incidence response — prices feeding back into which structure
is chosen — remains open where Stage 1201 left it. Draft, not integrated; compiler
verification is pending, so every cited signature here is a claim the integration build must
check.

**Not claimed.** No new incidence or priority mathematics beyond the glue named above, no
welfare ranking of allocation structures, no claim that any priority order is optimal outside
the stated conditions of the cited boundary theorem, no derivation of the priority order,
shares, dues or buffer, and no number about a real economy.
-/

namespace DistributionalIncidenceAndLossAllocation

open scoped BigOperators

/-- The joined incidence package: one tuple carrying the statewise
loss process, an incidence assignment exhausting it in Stage 1201's sense, ownership shares, a
buffer (read as reserve or as equity cushion), the Stage 1214 waterfall of receipts against
supplier, replacement and owner dues, and a receipts process for the statewise leg incidence.
Each field on its own line with its own
type. -/
structure IncidencePackage (S κ : Type*) [Fintype S] [Fintype κ] where
  loss : S → ℝ
  inc : ComputeLossIncidence.Incidence S κ
  exhausts : ComputeLossIncidence.Exhausts loss inc
  share : κ → ℝ
  share_sum : ∑ k, share k = 1
  share_nonneg : ∀ k, 0 ≤ share k
  loss_pos : ∀ s, 0 < loss s
  buffer : ℝ
  buffer_nonneg : 0 ≤ buffer
  waterfall : ComputeSupplierOwnerLossPriority.Waterfall
  receipts : S → ℝ
  receipts_nonneg : 0 ≤ waterfall.receipts
  supplier_nonneg : 0 ≤ waterfall.supplierDue
  replacement_nonneg : 0 ≤ waterfall.replacementDue
  owner_nonneg : 0 ≤ waterfall.ownerDue

#print axioms DistributionalIncidenceAndLossAllocation.IncidencePackage

/-- Total incidence across bearer classes in state `s`. -/
def totalIncidence {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (s : S) : ℝ :=
  ∑ k, P.inc k s

#print axioms DistributionalIncidenceAndLossAllocation.totalIncidence

/-- Expected total incidence under a supplied law `π`. -/
def expectedTotalIncidence {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (π : S → ℝ) : ℝ :=
  ∑ s, π s * totalIncidence P s

#print axioms DistributionalIncidenceAndLossAllocation.expectedTotalIncidence

/-- Expected loss under a supplied law `π`. -/
def expectedLoss {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (π : S → ℝ) : ℝ :=
  ∑ s, π s * P.loss s

#print axioms DistributionalIncidenceAndLossAllocation.expectedLoss

/-- The equity (proportional ownership) allocation leg at the
package: Stage 1201 `equityIncidence` at the package shares and
loss. -/
def equityLeg {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ComputeLossIncidence.Incidence S κ :=
  ComputeLossIncidence.equityIncidence P.share P.loss

#print axioms DistributionalIncidenceAndLossAllocation.equityLeg

/-- The capped allocation leg at the package: Stage 1201
`cappedIncidence` with the package buffer as cap. Bearer `0` absorbs first, bearer `1` takes the
excess; read as reserve-then-current-bearers or owners-then-claimants according to what the
buffer is. -/
def cappedLeg {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ComputeLossIncidence.Incidence S (Fin 2) :=
  ComputeLossIncidence.cappedIncidence P.buffer P.loss

#print axioms DistributionalIncidenceAndLossAllocation.cappedLeg

/-- Loss borne by the first (buffer) bearer in state `s`. -/
def firstBearerLeg {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (s : S) : ℝ :=
  cappedLeg P 0 s

#print axioms DistributionalIncidenceAndLossAllocation.firstBearerLeg

/-- Loss borne by the residual bearer, beyond the buffer, in
state `s`. -/
def residualBearerLeg {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (s : S) : ℝ :=
  cappedLeg P 1 s

#print axioms DistributionalIncidenceAndLossAllocation.residualBearerLeg

/-- Total dues at the package waterfall: supplier plus replacement
plus owner dues. -/
def totalDues {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  P.waterfall.supplierDue + P.waterfall.replacementDue
    + P.waterfall.ownerDue

#print axioms DistributionalIncidenceAndLossAllocation.totalDues

/-- Statewise waterfall shortfall: total dues minus receipts in
state `s`, floored at zero. -/
def waterfallShortfall {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (s : S) : ℝ :=
  max (totalDues P - P.receipts s) 0

#print axioms DistributionalIncidenceAndLossAllocation.waterfallShortfall

/-- Statewise shortfall incidence of the three waterfall legs at
the package receipts process: Stage 1214 `shortfallLeg`. -/
def legIncidence {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : Fin 3 → S → ℝ :=
  ComputeSupplierOwnerLossPriority.shortfallLeg P.waterfall P.receipts

#print axioms DistributionalIncidenceAndLossAllocation.legIncidence

/-- Supplier payment at the package waterfall (supplier seniority):
Stage 1214 `paySupplier`. -/
def supplierPayment {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  ComputeSupplierOwnerLossPriority.paySupplier P.waterfall

#print axioms DistributionalIncidenceAndLossAllocation.supplierPayment

/-- Replacement payment at the package waterfall, after suppliers
and before owners: Stage 1214 `payReplacement`. -/
def replacementPayment {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  ComputeSupplierOwnerLossPriority.payReplacement P.waterfall

#print axioms DistributionalIncidenceAndLossAllocation.replacementPayment

/-- Owner payment at the package waterfall, the residual claim
capped at the owner due: Stage 1214 `payOwner`. -/
def ownerPayment {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  ComputeSupplierOwnerLossPriority.payOwner P.waterfall

#print axioms DistributionalIncidenceAndLossAllocation.ownerPayment

/-- Supplier shortfall at the package waterfall: due minus
payment. -/
def supplierShortfall {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  P.waterfall.supplierDue - supplierPayment P

#print axioms DistributionalIncidenceAndLossAllocation.supplierShortfall

/-- Replacement shortfall at the package waterfall: due minus
payment. -/
def replacementShortfall {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  P.waterfall.replacementDue - replacementPayment P

#print axioms DistributionalIncidenceAndLossAllocation.replacementShortfall

/-- Owner shortfall at the package waterfall: due minus payment,
the first-loss piece under supplier seniority. -/
def ownerShortfall {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) : ℝ :=
  P.waterfall.ownerDue - ownerPayment P

#print axioms DistributionalIncidenceAndLossAllocation.ownerShortfall

/-- **Identification of the ported quantities.** Every quantity
defined at the package is definitionally the landed quantity it ports: total incidence is the
bearer sum, the equity and capped legs are Stage 1201's `equityIncidence` and `cappedIncidence`
at the package data, leg incidence is Stage 1214's `shortfallLeg`, the three payments are Stage
1214's `paySupplier`, `payReplacement` and `payOwner`, and total dues and the waterfall
shortfall unfold to the dues sum and its floored excess over receipts. The port renames; it does
not redefine. -/
theorem ported_quantities_identified {S κ : Type*} [Fintype S]
    [Fintype κ] (P : IncidencePackage S κ) :
    (∀ s, totalIncidence P s = ∑ k, P.inc k s) ∧
    equityLeg P
      = ComputeLossIncidence.equityIncidence P.share P.loss ∧
    cappedLeg P
      = ComputeLossIncidence.cappedIncidence P.buffer P.loss ∧
    legIncidence P
      = ComputeSupplierOwnerLossPriority.shortfallLeg
          P.waterfall P.receipts ∧
    supplierPayment P
      = ComputeSupplierOwnerLossPriority.paySupplier P.waterfall ∧
    replacementPayment P
      = ComputeSupplierOwnerLossPriority.payReplacement P.waterfall ∧
    ownerPayment P
      = ComputeSupplierOwnerLossPriority.payOwner P.waterfall ∧
    totalDues P = P.waterfall.supplierDue
      + P.waterfall.replacementDue + P.waterfall.ownerDue ∧
    (∀ s, waterfallShortfall P s
      = max (P.waterfall.supplierDue + P.waterfall.replacementDue
          + P.waterfall.ownerDue - P.receipts s) 0) := by
  exact ⟨fun s => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun s => rfl⟩

#print axioms DistributionalIncidenceAndLossAllocation.ported_quantities_identified

/-- **Exhaustion at the package.** The package incidence exhausts
the loss in every state, expected total incidence equals expected loss under every supplied law,
and expected bearer incidence sums to expected loss bearer by bearer (Stage 1201
`incidence_exhausts`, cited at the package tuple). -/
theorem package_exhaustion {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (π : S → ℝ) :
    (∀ s, totalIncidence P s = P.loss s) ∧
    expectedTotalIncidence P π = expectedLoss P π ∧
    (∑ k, ∑ s, π s * P.inc k s = ∑ s, π s * P.loss s) := by
  have h := ComputeLossIncidence.incidence_exhausts (S := S) (κ := κ)
    P.loss P.inc P.exhausts π
  exact ⟨h.1, h.2.1, h.2.2⟩

#print axioms DistributionalIncidenceAndLossAllocation.package_exhaustion

/-- **Proportional allocation at the package.** The equity leg
exhausts the loss, splits it in proportion to shares nonnegatively, leaves no bearer a shortfall
against its share of the loss, is strictly positive for a positive share, and its incidence
ratio across states is the loss ratio whatever the share (Stage 1201
`equity_incidence_proportional`, cited at the package shares and loss). Proportional incidence
tracks the loss state by state, which is why ownership alone does not insure. -/
theorem package_equity_proportional {S κ : Type*} [Fintype S]
    [Fintype κ] (P : IncidencePackage S κ) :
    ComputeLossIncidence.Exhausts P.loss (equityLeg P) ∧
    (∀ k s, equityLeg P k s = P.share k * P.loss s ∧
      0 ≤ equityLeg P k s) ∧
    (∀ k s, ShockIncidence.shortfall (P.share k * P.loss s)
      (P.loss s) = 0) ∧
    (∀ k s, 0 < P.share k → 0 < equityLeg P k s) ∧
    (∀ k s s', 0 < P.share k →
      equityLeg P k s / equityLeg P k s' = P.loss s / P.loss s') := by
  exact ComputeLossIncidence.equity_incidence_proportional
    (S := S) (κ := κ) P.share P.share_sum P.share_nonneg P.loss
    P.loss_pos

#print axioms DistributionalIncidenceAndLossAllocation.package_equity_proportional

/-- **Capped allocation at the package (glue).** The first bearer
absorbs the loss up to the buffer and the residual bearer takes the excess; the two legs sum to
the loss in every state, the first leg never exceeds the buffer, and the residual leg is
positive exactly when the loss exceeds the buffer. This is the arithmetic of Stage 1201's
`cappedIncidence` at the package data; the corresponding exhaustion lemma is private in Stage
1201, so the sum is proved here as join glue and nothing else is re-derived. -/
theorem package_capped_allocation {S κ : Type*} [Fintype S]
    [Fintype κ] (P : IncidencePackage S κ) :
    ∀ s, firstBearerLeg P s + residualBearerLeg P s = P.loss s ∧
      firstBearerLeg P s = min (P.loss s) P.buffer ∧
      residualBearerLeg P s = max (P.loss s - P.buffer) 0 ∧
      firstBearerLeg P s ≤ P.buffer ∧
      (0 < residualBearerLeg P s ↔ P.buffer < P.loss s) := by
  intro s
  have hfirst : firstBearerLeg P s = min (P.loss s) P.buffer := by
    unfold firstBearerLeg cappedLeg
      ComputeLossIncidence.cappedIncidence
    rw [ite_eq_left rfl]
  have hres : residualBearerLeg P s
      = max (P.loss s - P.buffer) 0 := by
    unfold residualBearerLeg cappedLeg
      ComputeLossIncidence.cappedIncidence
    rw [ite_eq_right (by decide)]
  refine ⟨?_, hfirst, hres, by rw [hfirst]; exact min_le_right _ _,
    ?_⟩
  · rw [hfirst, hres]
    rcases le_total (P.loss s) P.buffer with h | h
    · rw [min_eq_left h,
        max_eq_right (by linarith : P.loss s - P.buffer ≤ 0)]
      ring
    · rw [min_eq_right h,
        max_eq_left (by linarith : (0 : ℝ) ≤ P.loss s - P.buffer)]
      ring
  · rw [hres]
    constructor
    · intro hpos
      by_contra hle
      rw [max_eq_right (by linarith [le_of_not_gt hle] :
        P.loss s - P.buffer ≤ 0)] at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ P.loss s - P.buffer)]
      linarith

#print axioms DistributionalIncidenceAndLossAllocation.package_capped_allocation

/-- **Waterfall allocation at the package.** Payments under the
supplier–replacement–owner order sum to the smaller of receipts and total dues, the three
shortfalls sum to the floored excess of dues over receipts, and the statewise leg incidence
exhausts the waterfall shortfall in Stage 1201's sense (Stage 1214 `waterfall_exhausts`); a
junior leg is paid only after every senior leg is paid in full, and below supplier dues
replacement and owners receive nothing (Stage 1214 `absolute_priority_form`). Both legs cited at
the package waterfall. -/
theorem package_waterfall {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) :
    (supplierPayment P + replacementPayment P + ownerPayment P
      = min P.waterfall.receipts (totalDues P) ∧
    supplierShortfall P + replacementShortfall P + ownerShortfall P
      = max (totalDues P - P.waterfall.receipts) 0 ∧
    ComputeLossIncidence.Exhausts (waterfallShortfall P)
      (legIncidence P)) ∧
    ((0 < replacementPayment P
        → supplierPayment P = P.waterfall.supplierDue) ∧
    (0 < ownerPayment P
        → supplierPayment P = P.waterfall.supplierDue
          ∧ replacementPayment P = P.waterfall.replacementDue) ∧
    (P.waterfall.receipts ≤ P.waterfall.supplierDue
        → replacementPayment P = 0 ∧ ownerPayment P = 0)) := by
  have hex := ComputeSupplierOwnerLossPriority.waterfall_exhausts
    P.waterfall P.receipts_nonneg P.supplier_nonneg
    P.replacement_nonneg P.owner_nonneg
  have habs := ComputeSupplierOwnerLossPriority.absolute_priority_form
    P.waterfall P.replacement_nonneg P.owner_nonneg
  exact ⟨⟨hex.1, hex.2.1, hex.2.2 P.receipts⟩, habs⟩

#print axioms DistributionalIncidenceAndLossAllocation.package_waterfall

/-- **Priority tradeoffs at the package waterfall.** Where
receipts cover supplier dues but not supplier dues plus the owner claim, supplier seniority pays
operating claimants in full while owner-first leaves a positive operating shortfall (Stage 1214
`supplier_seniority_continuity`); where receipts cover replacement due but not replacement plus
the owner claim, replacement seniority funds replacement in full while distributions-first
leaves a positive replacement shortfall (Stage 1214 `replacement_priority_tradeoff`). The order
protects one leg by concentrating incidence on another; it does not create receipts. -/
theorem package_priority_tradeoffs {S κ : Type*} [Fintype S]
    [Fintype κ] (P : IncidencePackage S κ)
    (hspos : 0 < P.waterfall.supplierDue)
    (hscover : P.waterfall.supplierDue ≤ P.waterfall.receipts)
    (hsshort : P.waterfall.receipts - P.waterfall.ownerDue
      < P.waterfall.supplierDue)
    (hppos : 0 < P.waterfall.replacementDue)
    (hpcover : P.waterfall.replacementDue ≤ P.waterfall.receipts)
    (hpshort : P.waterfall.receipts - P.waterfall.ownerDue
      < P.waterfall.replacementDue) :
    (supplierPayment P = P.waterfall.supplierDue ∧
      ComputeSupplierOwnerLossPriority.paySupplierOwnerFirst
          P.waterfall < P.waterfall.supplierDue ∧
      0 < P.waterfall.supplierDue
        - ComputeSupplierOwnerLossPriority.paySupplierOwnerFirst
            P.waterfall) ∧
    (ComputeSupplierOwnerLossPriority.payReplacementFirst
          P.waterfall = P.waterfall.replacementDue ∧
      ComputeSupplierOwnerLossPriority.payReplacementOwnerFirst
          P.waterfall < P.waterfall.replacementDue ∧
      0 < P.waterfall.replacementDue
        - ComputeSupplierOwnerLossPriority.payReplacementOwnerFirst
            P.waterfall) := by
  exact ⟨ComputeSupplierOwnerLossPriority.supplier_seniority_continuity
      P.waterfall hspos hscover hsshort,
    ComputeSupplierOwnerLossPriority.replacement_priority_tradeoff
      P.waterfall hppos hpcover hpshort⟩

#print axioms DistributionalIncidenceAndLossAllocation.package_priority_tradeoffs

/-- **Fixed-claim concentration (cited, Stage 1201).** Against
capital `D + E` and revenue `R s`, owners bear the loss first up to the cushion `E`, claimants
bear exactly the shortfall beyond, positive exactly in the default states; total incidence
exhausts the loss, leverage amplifies owner dispersion, and the equity-versus-fixed comparison
flips at `D / α`. Restated with landed hypotheses unchanged
(`fixed_claim_incidence_concentrated`); this is the capped leg read with the buffer as equity
cushion and a fixed claimant as residual bearer. -/
theorem cited_fixed_claim_concentration {S : Type*} [Fintype S]
    (D E : ℝ) (hE : 0 ≤ E) (R : S → ℝ) :
    ComputeLossIncidence.Exhausts (fun s => max ((D + E) - R s) 0)
        (ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0)) ∧
    (∀ s, ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 1 s
      = ShockIncidence.shortfall D (R s)) ∧
    (∀ s, 0 < ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 1 s
      ↔ s ∈ ShockIncidence.defaults D R) ∧
    (∀ s, ComputeLossIncidence.cappedIncidence E
          (fun s => max ((D + E) - R s) 0) 0 s ≤ E) ∧
    (∀ y y' b : ℝ, 0 < b → b < y' → y' < y →
      y / y' < (y - b) / (y' - b)) ∧
    (∀ α r : ℝ, 0 < α → α ≤ 1 → 0 ≤ r → r ≤ D / α →
      α * r ≤ min D r) ∧
    (∀ α r : ℝ, 0 < α → D / α ≤ r → min D r ≤ α * r) := by
  exact ComputeLossIncidence.fixed_claim_incidence_concentrated
    (S := S) D E hE R

#print axioms DistributionalIncidenceAndLossAllocation.cited_fixed_claim_concentration

/-- **Obsolescence incidence (cited, Stage 1201 on Stage 1188).**
The per-unit obsolescence capital loss is borne by owners in proportion to shares, exhausting
the loss in that state, nonnegatively, and strictly when the new unit cost is strictly below the
pre-shock price. Restated with landed hypotheses unchanged (`obsolescence_incidence`). -/
theorem cited_obsolescence_incidence {S H : Type*} [Fintype S]
    [Fintype H]
    (tech : ComputeTechnologyMarkovShocks.TechShock S) (c : S → ℝ)
    (q u δh ρ : ℝ) (hr : 0 < δh + ρ)
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (s : S)
    (hc : c s ≤ u + q * (δh + ρ)) :
    (∑ i, ComputeLossIncidence.equityIncidence α
        (fun s' => q - HardwareObsolescenceShocks.V u δh ρ (c s')) i s
      = q - HardwareObsolescenceShocks.V u δh ρ (c s)) ∧
    (∀ i, 0 ≤ ComputeLossIncidence.equityIncidence α
        (fun s' => q - HardwareObsolescenceShocks.V u δh ρ (c s')) i s) ∧
    (c s < u + q * (δh + ρ) →
      0 < q - HardwareObsolescenceShocks.V u δh ρ (c s)) := by
  exact ComputeLossIncidence.obsolescence_incidence (S := S) (H := H)
    tech c q u δh ρ hr α hα hsum s hc

#print axioms DistributionalIncidenceAndLossAllocation.cited_obsolescence_incidence

/-- **Wage-channel incidence (cited, Stage 1201 on Stage 1193).**
A worker with labour and no capital bears the wage state in consumption even at zero ownership;
a state-contingent payout removes wage-channel incidence one-for-one and completely exactly when
it equals the wage loss in that state; zero ownership share means zero equity incidence and
undiminished wage incidence. Restated with landed hypotheses unchanged
(`wage_channel_incidence`); the payout remains abstract, as in Stage 1201, pending the pool
funding conditions of Stage 1198. -/
theorem cited_wage_channel_incidence {S ι : Type*} [Fintype S]
    [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    (hα : 0 < E.α) (hα1 : E.α < 1) (hβ : 0 < E.β) (hK0 : 0 < E.K0)
    (h h' : ℕ → S) {i : ι} (hi : E.H.k0 i = 0) (hℓ : 0 < E.H.ℓ i)
    (t : ℕ) (hagree : ∀ j < t, h j = h' j)
    (hdiff : E.tech.A (h t) ≠ E.tech.A (h' t))
    {w Hh : ℝ} {cw cc : ℕ → ℝ} {s u : ℕ}
    (hbelow : E.β * w < (1 - E.β) * Hh)
    (hhtm : ∀ v, cc v = cw v) (hmove : cw s ≠ cw u)
    (W p : S → ℝ) (hp : ∀ s, p s ≤ W s) :
    ((StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h E.H i t
      ≠ StochasticOwnerWorkerGE.con E.tech.A E.α E.β E.K0 h' E.H i t) ∧
    (w - (1 - E.β) * (w + Hh) < 0 ∧
      (1 - E.β) * (w + Hh) - w = (1 - E.β) * Hh - E.β * w ∧
      0 < (1 - E.β) * Hh - E.β * w ∧
      cc s ≠ cc u)) ∧
    (∀ s, 0 ≤ W s - p s) ∧
    (∀ s, W s - p s = 0 ↔ p s = W s) ∧
    (∀ s, ComputeLossIncidence.equityIncidence
      (fun _ : ι => (0 : ℝ)) W i s = 0) := by
  exact ComputeLossIncidence.wage_channel_incidence (S := S) (ι := ι)
    E hα hα1 hβ hK0 h h' hi hℓ t hagree hdiff hbelow hhtm hmove W p hp

#print axioms DistributionalIncidenceAndLossAllocation.cited_wage_channel_incidence

/-- **Rationing incidence (cited, Stage 1201 on Stages 1191 and
1159).** Unserved demand is loss borne by users in shortfall states, expected shortfall is
positive exactly when some positive-mass state has demand above capacity, and class rationing
reallocates user incidence with the total conserved, so priority chooses who bears the loss, not
how much there is. Restated with landed hypotheses unchanged (`rationing_incidence`). -/
theorem cited_rationing_incidence {J S ι : Type*} [Fintype J]
    [Fintype S] [Fintype ι] [DecidableEq J] [Nonempty ι]
    {c cap : J → S → ℝ} {M : S → ℝ} {x : J → S → ℝ} {thr μ : S → ℝ}
    (hx : StochasticComputeDispatch.dispatchS c cap M x thr)
    (hμ : ∀ s, 0 ≤ μ s)
    {n : ℕ} {d y y' : ℕ → ℝ} {C : ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ d i)
    (hy' : ∀ i, 0 ≤ y' i ∧ y' i ≤ d i)
    (htot : ∑ i ∈ Finset.range n, y i ≤ C)
    (htot' : ∑ i ∈ Finset.range n, y' i ≤ C)
    (hwork : ∑ i ∈ Finset.range n, y i < C → ∀ i, i < n → y i = d i)
    (hwork' : ∑ i ∈ Finset.range n, y' i < C
      → ∀ i, i < n → y' i = d i) :
    (∀ s, M s - ∑ j, x j s
      = max (M s - StochasticComputeDispatch.capTot cap s) 0) ∧
    (0 < StochasticComputeDispatch.shortfallMass μ
        (StochasticComputeDispatch.capTot cap) M ↔
      ∃ s, 0 < μ s ∧ StochasticComputeDispatch.capTot cap s < M s) ∧
    (∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y i
      = max (ComputeCapacityRationing.cumDemand d n - C) 0) ∧
    (∑ i ∈ Finset.range n, ComputeCapacityRationing.shortfall d y i
      = ∑ i ∈ Finset.range n,
          ComputeCapacityRationing.shortfall d y' i) := by
  exact ComputeLossIncidence.rationing_incidence (J := J) (S := S)
    (ι := ι) (c := c) (cap := cap) (M := M) (x := x) (thr := thr)
    (μ := μ) (n := n) (d := d) (y := y) (y' := y') (C := C)
    hx hμ hd hy hy' htot htot' hwork hwork'

#print axioms DistributionalIncidenceAndLossAllocation.cited_rationing_incidence

/-- **Reserve incidence is intertemporal (cited, Stage 1201 on
Stages 1199 and 1192).** A reserve assigns today's loss first to past contributors up to the
reserve, current bearers take the excess, incidence exhausts the loss statewise and in
expectation, and on histories where net upkeep stays positive the structure fails at a finite
first date, where incidence jumps to current bearers. Restated with landed hypotheses unchanged
(`reserve_incidence_intertemporal`); this is the capped leg read with the buffer as reserve. -/
theorem cited_reserve_incidence_intertemporal {S : Type*}
    [Fintype S] (μ L : S → ℝ) (R : ℝ)
    {b : (ℕ → S) → ComputeFirmBudgetPath.Budget}
    {Kc I δw δr δo : (ℕ → S) → ℕ → ℝ}
    {Clearing : (ℕ → S) → ℕ → Prop} {q B s0 : ℝ} (hs0 : 0 < s0)
    (hKc : ∀ h t, Kc h (t + 1)
      = (1 - (δw h t + δr h t + δo h t)) * Kc h t + I h t)
    (hcapex : ∀ h t, (b h).capex t = q * I h t) (hq : 0 ≤ q)
    (hfin : ∀ h t, (b h).financeIn t = 0
      ∧ (b h).distributions t = 0)
    (hupkeep : ∀ h t, s0 ≤ ComputeProjectViabilityPath.netUpkeep (b h)
      (Kc h) (δw h) (δr h) (δo h) q t) :
    ComputeLossIncidence.Exhausts L
        (ComputeLossIncidence.cappedIncidence R L) ∧
    (∀ s, ComputeLossIncidence.cappedIncidence R L 0 s
        = min (L s) R ∧
      ComputeLossIncidence.cappedIncidence R L 1 s
        = ComputeReserveOptimization.shortfallAt L R s) ∧
    (∀ s, 0 < ComputeLossIncidence.cappedIncidence R L 1 s
      ↔ R < L s) ∧
    ((∑ s, μ s * min (L s) R)
      + (∑ s, μ s * ComputeReserveOptimization.shortfallAt L R s)
      = LossReserve.mean μ L) ∧
    (∀ h, ∃ T t, t ≤ T ∧
      ((t < T ∧ ¬ Clearing h t) ∨ Kc h t < B ∨ (b h).cash t < 0 ∨
        (b h).cash t < (b h).reserve t) ∧
      (∀ u < t, ¬ ((u < T ∧ ¬ Clearing h u) ∨ Kc h u < B ∨
        (b h).cash u < 0 ∨ (b h).cash u < (b h).reserve u)) ∧
      (b h).cash0 + q * (Kc h 0 - B) < T * s0) := by
  exact ComputeLossIncidence.reserve_incidence_intertemporal
    (S := S) (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
    (δo := δo) (Clearing := Clearing) (q := q) (B := B) (s0 := s0)
    μ L R hs0 hKc hcapex hq hfin hupkeep

#print axioms DistributionalIncidenceAndLossAllocation.cited_reserve_incidence_intertemporal

/-- **The fee/share spectrum (cited, Stage 1214).** A break-even
supplier fee exists exactly when full pass-through beats the status quo; a pure fixed fee leaves
a positive shortfall below the fee, while a pure share of receipts has zero shortfall in every
state. Restated with landed hypotheses unchanged (`fee_form`); the hybrid fee is the spectrum
between the capped and equity allocation legs. -/
theorem cited_fee_spectrum {Sx : Type*} [Fintype Sx]
    {π n : Sx → ℝ} {W0 c : ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hn : ∀ s, 0 ≤ n s) (hc : c < W0)
    (hc0 : 0 < c) (h1 : ∑ s, π s = 1) :
    ((∃ f ∈ Set.Icc (0 : ℝ) (∑ s, n s),
        SupplierFee.g π n W0 c f = Real.log W0)
      ↔ Real.log W0 ≤ ∑ s, π s * Real.log (W0 - c + n s)) ∧
    (∀ f r : ℝ, r < f → 0 < ShockIncidence.shortfall f r) ∧
    (∀ share r : ℝ, share ≤ 1 → 0 ≤ r →
      ShockIncidence.shortfall (share * r) r = 0) := by
  exact ComputeSupplierOwnerLossPriority.fee_form (Sx := Sx)
    (π := π) (n := n) (W0 := W0) (c := c) hπ hn hc hc0 h1

#print axioms DistributionalIncidenceAndLossAllocation.cited_fee_spectrum

/-- **Optimal priority boundary (cited, Stage 1214).** Under the
stated concavity, homogeneity and budget conditions, any optimal mix of share claim and fixed
claim against the pure share claim has zero fixed claim, uniquely, and no mix beats the pure
share claim. Restated with landed hypotheses unchanged (`optimal_priority_boundary`); where
participation or continuity constraints bind, seniority is bought at the price named in the
NEGATIVE boundaries below. -/
theorem cited_optimal_priority_boundary {S : Type*} [Fintype S]
    (π Y : S → ℝ) (u m h : ℝ → ℝ) (e share b : ℝ)
    (hπ : ∀ s, 0 < π s) (hY : ∀ s, 0 < Y s) (he : 0 < e)
    (hsg : ∀ c d : ℝ, 0 < c → 0 < d → c ≠ d
      → u c < u d + m d * (c - d))
    (hhom : ∀ y : ℝ, 0 < y → m (e * y) = h e * m y) (hh : 0 ≤ h e)
    (hc : ∀ s, 0 < share * Y s + b)
    (hbud : share * (∑ s, π s * m (Y s) * Y s)
        + b * (∑ s, π s * m (Y s))
      ≤ e * (∑ s, π s * m (Y s) * Y s))
    (hopt : ∑ s, π s * u (e * Y s)
      ≤ ∑ s, π s * u (share * Y s + b))
    (s₁ s₂ : S) (hne : Y s₁ ≠ Y s₂) :
    share = e ∧ b = 0 ∧
    ∑ s, π s * u (share * Y s + b) ≤ ∑ s, π s * u (e * Y s) := by
  exact ComputeSupplierOwnerLossPriority.optimal_priority_boundary
    (S := S) π Y u m h e share b hπ hY he hsg hhom hh hc hbud hopt
    s₁ s₂ hne

#print axioms DistributionalIncidenceAndLossAllocation.cited_optimal_priority_boundary

/-- **Incidence is not elimination (NEGATIVE, cited Stage 1201 at
the package).** Total incidence at the package is never below the loss in any state, bearer
bounds summing below the loss are incompatible with exhaustion, and balanced transfers
reallocate aggregate income without removing its risk: if aggregate income is lower in one
state, some household consumes strictly less there. Allocation structures differ in assignment
and side-effects, not in the total. -/
theorem incidence_not_elimination_NEGATIVE {S κ ι : Type*}
    [Fintype S] [Fintype κ] [Fintype ι] (P : IncidencePackage S κ)
    (y : ComputeIncomeRiskSharing.Income S ι)
    (τ : ComputeIncomeRiskSharing.Transfer S ι)
    (hτ : ComputeIncomeRiskSharing.Balanced τ) :
    (∀ s, ¬ totalIncidence P s < P.loss s) ∧
    (∀ (a : κ → ℝ) (s : S), (∀ k, P.inc k s ≤ a k) →
      ∑ k, a k < P.loss s → False) ∧
    (∀ s, ∑ i, (y i s + τ i s) = ∑ i, y i s) ∧
    (∀ s₁ s₂ : S, ∑ i, y i s₁ < ∑ i, y i s₂ →
      ∃ i, y i s₁ + τ i s₁ < y i s₂ + τ i s₂) := by
  exact ComputeLossIncidence.incidence_not_elimination (S := S)
    (κ := κ) (ι := ι) P.loss P.inc P.exhausts y τ hτ

#print axioms DistributionalIncidenceAndLossAllocation.incidence_not_elimination_NEGATIVE

/-- **Priority is not elimination (NEGATIVE, cited Stage 1214 at
the package).** When receipts fall below total dues, no ordering pays suppliers, replacement and
owners all in full at the package waterfall, the three shortfalls sum to dues minus receipts,
and leg incidence never sums below the statewise shortfall in any state. A claim to protect
every leg in the bad state violates exhaustion. -/
theorem priority_not_elimination_NEGATIVE {S κ : Type*}
    [Fintype S] [Fintype κ] (P : IncidencePackage S κ)
    (hshort : P.waterfall.receipts < totalDues P) :
    ¬ (supplierPayment P = P.waterfall.supplierDue
      ∧ replacementPayment P = P.waterfall.replacementDue
      ∧ ownerPayment P = P.waterfall.ownerDue) ∧
    supplierShortfall P + replacementShortfall P + ownerShortfall P
      = totalDues P - P.waterfall.receipts ∧
    (∀ s, ¬ (∑ k : Fin 3, legIncidence P k s
      < waterfallShortfall P s)) := by
  have h := ComputeSupplierOwnerLossPriority.priority_not_elimination
    P.waterfall P.receipts_nonneg P.supplier_nonneg
    P.replacement_nonneg P.owner_nonneg hshort
  exact ⟨h.1, h.2.1, fun s => h.2.2 P.receipts s⟩

#print axioms DistributionalIncidenceAndLossAllocation.priority_not_elimination_NEGATIVE

/-- **Senior fixed claims reintroduce default (NEGATIVE, cited
Stage 1214).** A senior fixed due above receipts in some state creates a default state there —
positive shortfall, membership in the default set, and some claimant unpaid under any feasible
payment — that pure share claims do not have: share shortfall is zero at every receipts level
and a positive share of positive receipts is positive. Seniority buys protection with default
risk, signed. Restated with landed hypotheses unchanged
(`senior_fixed_claim_reintroduces_default`). -/
theorem senior_fixed_claim_NEGATIVE {S ι : Type*} [Fintype S]
    [Fintype ι] (D : ℝ) (R : S → ℝ) (s : S) (hD : R s < D)
    (b : ι → ℝ) (hB : R s < ∑ i, b i) (pay : ι → ℝ)
    (hfeas : ∑ i, pay i ≤ R s) :
    0 < ShockIncidence.shortfall D (R s) ∧
    s ∈ ShockIncidence.defaults D R ∧
    (∃ i, pay i < b i) ∧
    (∀ share : ℝ, share ≤ 1 → 0 ≤ R s →
      ShockIncidence.shortfall (share * R s) (R s) = 0) ∧
    (∀ share : ℝ, 0 < share → (∀ t, 0 < R t) → 0 < share * R s) := by
  exact ComputeSupplierOwnerLossPriority.senior_fixed_claim_reintroduces_default
    (S := S) (ι := ι) D R s hD b hB pay hfeas

#print axioms DistributionalIncidenceAndLossAllocation.senior_fixed_claim_NEGATIVE

/-- **Equal expected incidence is not equal risk (NEGATIVE, cited
Stage 1201).** Flat loss `1` in both of two equally likely states and spread loss `0`/`2` have
equal expected incidence, and every strictly concave utility ranks the flat profile strictly
above the spread profile at any consumption level. Mean incidence is not incidence; the
statewise profile the package keeps is the object. Restated unchanged
(`equal_expected_incidence_not_equal_risk`). -/
theorem equal_expected_not_equal_risk_NEGATIVE (c : ℝ) :
    ((1 : ℝ) + 1) / 2 = (0 + 2) / 2 ∧
    (∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
      (u (c - 0) + u (c - 2)) / 2 < u (c - 1)) := by
  exact ComputeLossIncidence.equal_expected_incidence_not_equal_risk c

#print axioms DistributionalIncidenceAndLossAllocation.equal_expected_not_equal_risk_NEGATIVE

/-- **Not all bearer classes can be shielded at once (NEGATIVE,
derived glue).** At a package with positive loss, it is false that every bearer class bears zero
in a state, false that every class bears a nonpositive amount, and in fact some class bears a
strictly positive amount in every state. Shielding is assignment: protecting one class moves the
loss to another, and protecting all of them at once contradicts exhaustion. Derived here from
the package exhaustion field alone. -/
theorem not_all_shielded_NEGATIVE {S κ : Type*} [Fintype S]
    [Fintype κ] (P : IncidencePackage S κ) :
    ∀ s, (∃ k, 0 < P.inc k s) ∧
      ¬ (∀ k, P.inc k s = 0) ∧
      ¬ (∀ k, P.inc k s ≤ 0) := by
  intro s
  have hpos : ∃ k, 0 < P.inc k s := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ k, P.inc k s ≤ ∑ _k : κ, (0 : ℝ) :=
      Finset.sum_le_sum fun k _ => hnone k
    rw [P.exhausts s] at hle
    simp at hle
    linarith [P.loss_pos s]
  refine ⟨hpos, fun hall => ?_, fun hnonpos => ?_⟩
  · obtain ⟨k, hk⟩ := hpos
    rw [hall k] at hk
    exact lt_irrefl 0 hk
  · obtain ⟨k, hk⟩ := hpos
    linarith [hnonpos k]

#print axioms DistributionalIncidenceAndLossAllocation.not_all_shielded_NEGATIVE

/-- **A buffer cannot shield everyone beyond itself (NEGATIVE,
derived glue).** Once the loss in a state exceeds the package buffer, the residual bearer bears
a strictly positive amount, the two capped legs cannot both stay within bounds summing below the
loss, and the first bearer's absorption is capped at the buffer while the total remains the
loss. Enlarging the buffer moves incidence to past contributors or to the equity cushion; no
finite buffer at the package eliminates a loss larger than itself. -/
theorem buffer_cannot_shield_all_NEGATIVE {S κ : Type*}
    [Fintype S] [Fintype κ] (P : IncidencePackage S κ) (s : S)
    (hexceed : P.buffer < P.loss s) :
    0 < residualBearerLeg P s ∧
    residualBearerLeg P s = P.loss s - P.buffer ∧
    firstBearerLeg P s ≤ P.buffer ∧
    firstBearerLeg P s + residualBearerLeg P s = P.loss s ∧
    ¬ (firstBearerLeg P s ≤ P.buffer ∧ residualBearerLeg P s ≤ 0) := by
  have hcap := package_capped_allocation P s
  have hres : residualBearerLeg P s = P.loss s - P.buffer := by
    rw [hcap.2.2.1,
      max_eq_left (by linarith : (0 : ℝ) ≤ P.loss s - P.buffer)]
  refine ⟨hcap.2.2.2.2.2 hexceed, hres, hcap.2.2.2.1, hcap.1,
    fun hboth => ?_⟩
  linarith [hcap.2.2.2.2.2 hexceed, hboth.2]

#print axioms DistributionalIncidenceAndLossAllocation.buffer_cannot_shield_all_NEGATIVE

/-- **Headline: incidence and loss allocation joined at one
package.** At a single `IncidencePackage` with receipts below total dues: total incidence equals
the loss in every state; expected total incidence equals expected loss under every supplied law;
the equity leg exhausts the loss; the capped legs sum to the loss in every state; waterfall
payments sum to the smaller of receipts and total dues and the three shortfalls sum to dues
minus receipts; statewise leg incidence exhausts the waterfall shortfall in Stage 1201's sense;
absolute priority holds, so a junior leg paid anything means every senior leg was paid in full;
suppliers, replacement and owners are not all paid in full; total incidence is never below the
loss; and some bearer class bears a strictly positive loss in every state. Exhaustion, priority
and allocation are one accounting at one tuple: the structure assigns the loss, and nothing in
the join reduces it. -/
theorem headline_joined {S κ : Type*} [Fintype S] [Fintype κ]
    (P : IncidencePackage S κ) (π : S → ℝ)
    (hshort : P.waterfall.receipts < totalDues P) :
    (∀ s, totalIncidence P s = P.loss s) ∧
    expectedTotalIncidence P π = expectedLoss P π ∧
    ComputeLossIncidence.Exhausts P.loss (equityLeg P) ∧
    (∀ s, firstBearerLeg P s + residualBearerLeg P s = P.loss s) ∧
    supplierPayment P + replacementPayment P + ownerPayment P
      = min P.waterfall.receipts (totalDues P) ∧
    supplierShortfall P + replacementShortfall P + ownerShortfall P
      = totalDues P - P.waterfall.receipts ∧
    ComputeLossIncidence.Exhausts (waterfallShortfall P)
      (legIncidence P) ∧
    ((0 < replacementPayment P
        → supplierPayment P = P.waterfall.supplierDue) ∧
      (0 < ownerPayment P
        → supplierPayment P = P.waterfall.supplierDue
          ∧ replacementPayment P = P.waterfall.replacementDue) ∧
      (P.waterfall.receipts ≤ P.waterfall.supplierDue
        → replacementPayment P = 0 ∧ ownerPayment P = 0)) ∧
    ¬ (supplierPayment P = P.waterfall.supplierDue
      ∧ replacementPayment P = P.waterfall.replacementDue
      ∧ ownerPayment P = P.waterfall.ownerDue) ∧
    (∀ s, ¬ totalIncidence P s < P.loss s) ∧
    (∀ s, ∃ k, 0 < P.inc k s) := by
  have hex := package_exhaustion P π
  have heq := package_equity_proportional P
  have hcap := package_capped_allocation P
  have hwf := package_waterfall P
  have hneg := priority_not_elimination_NEGATIVE P hshort
  have hshield := not_all_shielded_NEGATIVE P
  exact ⟨hex.1, hex.2.1, heq.1, fun s => (hcap s).1, hwf.1.1,
    hneg.2.1, hwf.1.2.2, hwf.2, hneg.1,
    fun s hlt => by rw [hex.1 s] at hlt; exact lt_irrefl _ hlt,
    fun s => (hshield s).1⟩

#print axioms DistributionalIncidenceAndLossAllocation.headline_joined

/-- Non-vacuity witness package: two states, three bearer
classes, constant loss `6` split `1, 2, 3`; shares `1/6, 1/3, 1/2` so the equity leg reproduces
the same split; buffer `4`, so the capped legs are `4` and `2`; waterfall receipts `5` against
supplier due `4`, replacement due `3` and owner due `2` (total dues `9`, shortfall `4`),
payments `4, 1, 0` and shortfalls `0, 2, 2`; receipts process constant `5`. -/
noncomputable def witnessPackage : IncidencePackage (Fin 2) (Fin 3) where
  loss := fun _ => 6
  inc := fun k _ => if k = 0 then 1 else if k = 1 then 2 else 3
  exhausts := by intro s; rw [Fin.sum_univ_three]; norm_num
  share := fun k => if k = 0 then 1 / 6 else if k = 1 then 1 / 3 else 1 / 2
  share_sum := by rw [Fin.sum_univ_three]; norm_num
  share_nonneg := by
    intro k
    fin_cases k <;> norm_num
  loss_pos := by
    intro s
    norm_num
  buffer := 4
  buffer_nonneg := by norm_num
  waterfall :=
    { receipts := 5
      supplierDue := 4
      replacementDue := 3
      ownerDue := 2 }
  receipts := fun _ => 5
  receipts_nonneg := by norm_num
  supplier_nonneg := by norm_num
  replacement_nonneg := by norm_num
  owner_nonneg := by norm_num

#print axioms DistributionalIncidenceAndLossAllocation.witnessPackage

/-- **Non-vacuity witness.** The headline hypotheses are
discharged at `witnessPackage` with the uniform law on two states, and every headline quantity
takes its stated concrete value: total and expected incidence `6`; equity legs `1, 2, 3`; capped
legs `4` and `2`, the residual positive since the loss `6` exceeds the buffer `4`; total dues
`9`, waterfall shortfall `4`, payments `4, 1, 0`, shortfalls `0, 2, 2`, leg incidence `0, 2, 2`;
not all legs paid in full; and some bearer class bears a positive loss. The joined statement is
inhabited, with the loss assigned three ways and conserved in each. -/
theorem witness_1356 :
    (∀ s, totalIncidence witnessPackage s = 6) ∧
    expectedTotalIncidence witnessPackage (fun _ => 1 / 2) = 6 ∧
    expectedLoss witnessPackage (fun _ => 1 / 2) = 6 ∧
    equityLeg witnessPackage 0 0 = 1 ∧
    equityLeg witnessPackage 1 0 = 2 ∧
    equityLeg witnessPackage 2 0 = 3 ∧
    firstBearerLeg witnessPackage 0 = 4 ∧
    residualBearerLeg witnessPackage 0 = 2 ∧
    totalDues witnessPackage = 9 ∧
    waterfallShortfall witnessPackage 0 = 4 ∧
    supplierPayment witnessPackage = 4 ∧
    replacementPayment witnessPackage = 1 ∧
    ownerPayment witnessPackage = 0 ∧
    supplierShortfall witnessPackage = 0 ∧
    replacementShortfall witnessPackage = 2 ∧
    ownerShortfall witnessPackage = 2 ∧
    legIncidence witnessPackage 0 0 = 0 ∧
    legIncidence witnessPackage 1 0 = 2 ∧
    legIncidence witnessPackage 2 0 = 2 ∧
    ¬ (supplierPayment witnessPackage
        = witnessPackage.waterfall.supplierDue ∧
      replacementPayment witnessPackage
        = witnessPackage.waterfall.replacementDue ∧
      ownerPayment witnessPackage
        = witnessPackage.waterfall.ownerDue) ∧
    (∃ k, 0 < witnessPackage.inc k 0) ∧
    0 < residualBearerLeg witnessPackage 0 := by
  have hhead := headline_joined witnessPackage (fun _ => 1 / 2)
    (by norm_num [witnessPackage, totalDues])
  have hbuffer := buffer_cannot_shield_all_NEGATIVE witnessPackage 0
    (by norm_num [witnessPackage])
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hhead.2.2.2.2.2.2.2.2.1,
    hhead.2.2.2.2.2.2.2.2.2.2 0, hbuffer.1⟩
  · rw [hhead.1 s]
    rfl
  · rw [hhead.2.1]
    norm_num [expectedLoss, witnessPackage, Fin.sum_univ_two]
  · norm_num [expectedLoss, witnessPackage, Fin.sum_univ_two]
  · norm_num [equityLeg, ComputeLossIncidence.equityIncidence, witnessPackage]
  · norm_num [equityLeg, ComputeLossIncidence.equityIncidence, witnessPackage]
  · norm_num [equityLeg, ComputeLossIncidence.equityIncidence, witnessPackage]
  · norm_num [firstBearerLeg, cappedLeg, ComputeLossIncidence.cappedIncidence, witnessPackage]
  · norm_num [residualBearerLeg, cappedLeg, ComputeLossIncidence.cappedIncidence, witnessPackage]
  · norm_num [totalDues, witnessPackage]
  · norm_num [waterfallShortfall, totalDues, witnessPackage]
  · norm_num [supplierPayment, ComputeSupplierOwnerLossPriority.paySupplier, witnessPackage]
  · norm_num [replacementPayment, ComputeSupplierOwnerLossPriority.payReplacement, witnessPackage]
  · norm_num [ownerPayment, ComputeSupplierOwnerLossPriority.payOwner, witnessPackage]
  · norm_num [supplierShortfall, supplierPayment, ComputeSupplierOwnerLossPriority.paySupplier, witnessPackage]
  · norm_num [replacementShortfall, replacementPayment, ComputeSupplierOwnerLossPriority.payReplacement, witnessPackage]
  · norm_num [ownerShortfall, ownerPayment, ComputeSupplierOwnerLossPriority.payOwner, witnessPackage]
  · norm_num [legIncidence, ComputeSupplierOwnerLossPriority.shortfallLeg, witnessPackage]
  · norm_num [legIncidence, ComputeSupplierOwnerLossPriority.shortfallLeg, witnessPackage]
  · norm_num [legIncidence, ComputeSupplierOwnerLossPriority.shortfallLeg, witnessPackage]

#print axioms DistributionalIncidenceAndLossAllocation.witness_1356

end DistributionalIncidenceAndLossAllocation
