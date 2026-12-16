/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AmendmentCycles
import BoundaryAtlas
import ComputeProjectViabilityPath
import ConcentrationBounds
import EscFinancedProject
import FundingProvider
import IssuanceFloorFixedPoint
import ReserveExit
import StochasticComputeSolvency
import ViabilityForever

/-!
# Unified boundary and failure atlas (Stage 1357)

Stage 1039 (`BoundaryAtlas`) collected the boundary and counterexample
theorems of Stages 984--1038 into one indexed list, and expressly claimed no
completeness beyond the theorems listed. The stages since then have added
failure results subsystem by subsystem -- viability legs that bind alone
(Stage 1156), expected solvency that is not solvency (Stage 1192), deficits
that defeat every finite reserve (Stage 1275), vote caps that do not bound
cash-flow concentration (Stage 1262), a majority cycle with no unbeaten
constitution (Stage 1267), an issuance floor with no pure governance fixed
point (Stage 1285), unrecognised work that cannot fund a project (Stage B2)
-- beside the older reserve-run and funding-gap boundaries (Stages 1033,
1032) that Stage 1039 already indexed. Each was proved in its own vocabulary.
This stage keys a coherent selection of them to one common frame, so that
"the economy fails" is always replaced by a named leg, a named mode, and a
cited theorem.

The common frame is four viability legs, in the TEER reading: physical
reproduction `V_P` (capacity and upkeep), financial reproduction `V_F`
(cash, reserves, solvency), institutional reproduction `V_I` (recognition,
ownership concentration, issuance rules), and coordination `V_C` (clearing
and collective choice). A state of the frame is a `LegMargins`: one signed
margin per leg, nonnegative exactly when that leg holds. The margins are
supplied coordinates, not derived from a canonical economy; joining them to
the canonical economy of Stage 1317 is the stated gap below, and nothing
here silently performs that join. What is derived is the logic of the frame
itself: the legs are separable, no aggregate or single-leg scalar certifies
all four, the weakest-leg scalar does, and simultaneous failures are not a
single catalogue entry.

**Atlas.** Each entry is a cited landed theorem, restated in full in the
`cited_…` theorem named in the last column and used as proved in its stage, not re-derived.

| Mode | Leg | Failure | Landed stage / theorem | Cited as |
|---|---|---|---|---|
| `upkeepDeficit` | physical | harmonic deficits tend to `0` yet defeat every finite reserve; summable deficits have exact prefix deficit `2` | 1275 `ViabilityForever.deficit_boundary_cases` | `cited_upkeep_deficit` |
| `viabilityLegBinding` | coordination | clearing, capacity, solvency and reserve legs each bind alone; no leg is redundant | 1156 `ComputeProjectViabilityPath.constraints_independent` | `cited_viability_legs_independent` |
| `reserveRun` | financial | reserve `1/10` below the sharp `6/25` does not honour exits `1/5` after loss `1/20`; stayers get `31/40 < 19/20` | 1033 `ReserveExit.example_run`, via 1039 `BoundaryAtlas.b35_reserve_sharp` | `cited_reserve_run`, `cited_prior_atlas_entry` |
| `fundingGap` | financial | principal `1` against output `0`/`4`: the interest-free loan returns `1/2` in expectation, the fair ownership share `1/2` returns `1` | 1032 `FundingProvider.example_gap` | `cited_funding_gap` |
| `stochasticInsolvency` | financial | expected cash `1 > 0` with insolvent mass `1/2`; law and pathwise solvency fail; refill reserve strictly stronger than solvency | 1192 `StochasticComputeSolvency.expected_solvent_not_pathwise`, `refill_reserve_strict` | `cited_stochastic_solvency`, `cited_refill_reserve_strict` |
| `concentrationCapture` | institutional | vote cap holds, no singleton decisive at capped weights, yet top share `3/5 > 1/2` and Herfindahl index `11/25 > 1/4` | 1262 `ConcentrationBounds.cap_bounds_vote_not_shares` | `cited_concentration_capture` |
| `issuanceFloor` | institutional | floor `1/8` strictly below every grant share, yet no interior pure governance fixed point exists | 1285 `IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist` | `cited_issuance_floor` |
| `recognitionShortfall` | institutional | nothing recognised: settled receipts are `0`, cash falls by at least `s > 0` per date, every opening cash is exhausted, buffer needed at least `n * s` | B2 `EscFinancedProject.unrecognised_cannot_fund` | `cited_recognition_shortfall` |
| `governanceCycle` | coordination | majority beats cycle A > B > C > A; no constitution on the menu is unbeaten | 1267 `AmendmentCycles.majority_cycle` | `cited_governance_cycle` |

**Results.**

* `catalogue_length`, `leg_coverage`: nine modes, and every leg carries at
  least one. Coverage of the legs is claimed; coverage of all failure modes
  is not.
* `modeLeg_not_injective_NEGATIVE` (NEGATIVE): the leg does not determine
  the mode -- reserve runs and funding gaps are distinct modes on the same
  financial leg, so a leg-level diagnosis is coarser than a mode-level one.
* `allHold_iff`, `someFail_iff_not_allHold`, `weakest_le_margin`,
  `weakest_nonneg_iff_allHold`, `deficit_eq_zero_iff_allHold`,
  `deficit_pos_iff_someFail`: the frame logic. All legs hold iff each margin
  is nonnegative iff the weakest margin is nonnegative iff the deficit
  `max (-weakest) 0` is zero; some leg fails iff not all hold iff the
  deficit is positive.
* `allHold_mono`, `failure_antitone`, `allHold_add`: margins compose.
  Weakly larger margins preserve all-hold and cannot repair a failure of
  the larger state; adding margin vectors preserves all-hold.
* `boundary_sharp`: margin `0` holds and margin `-ε` fails for every
  `ε > 0`; the classification has no slack at the boundary itself.
* `each_leg_fails_alone`, `leg_separability`: each leg can be the unique
  failing leg while the other three hold, matching in margin coordinates
  what Stage 1156 proved for its viability definition.
* `same_aggregate_NEGATIVE` (NEGATIVE): five states with the same aggregate
  margin `4` -- one with all legs holding and four each failing a different
  single leg. The aggregate sees neither whether a leg failed nor which.
* `no_aggregate_certificate_NEGATIVE` (NEGATIVE, headline): no function of
  the aggregate margin alone certifies all four legs; it assigns the same
  verdict to the all-holding state and to a same-aggregate single-leg
  failure. `no_threshold_certificate_NEGATIVE` is the threshold form: no
  buffer level `t` with `t ≤ aggregate` equivalent to all legs holding.
* `no_single_leg_certificate_NEGATIVE` (NEGATIVE): no function of any one
  leg's margin certifies all four legs; each leg can sit at margin `1`,
  exactly as in the all-holding state, while another leg fails.
* `weakest_is_certificate`: the positive contrast. A scalar certificate
  exists, but it must be the weakest leg: `0 ≤ weakest` is equivalent to
  all legs holding. Scalar monitoring is possible only as weakest-leg
  monitoring.
* `aggregate_unbounded_despite_failure_NEGATIVE` (NEGATIVE): for every bound
  `B` a state has aggregate above `B`, the physical leg failing, and the
  other three legs holding. No aggregate buffer excludes a leg failure.
* `simultaneous_failure_not_single_mode_NEGATIVE` (NEGATIVE): the state
  failing physical and financial legs together is not any single catalogue
  entry; joint failures need joint entries, not supplied here.
* The nine `cited_…` theorems: the atlas entries of the table, each
  restated in full and proved by the landed theorem.
* `atlas_package` (headline): leg coverage, separability, the certificate
  NEGATIVEs, the weakest-leg certificate, the simultaneous-failure
  NEGATIVE, and the sharpest cited conclusion from six subsystems, in one
  conjunction. `witness_atlas`: non-vacuity at concrete numbers.

**Supplied:** the four legs and the assignment of modes to legs; the margins
of any state discussed; in the cited legs, the deficit paths, budgets,
reserve and exit parameters, output distribution, shock law and cash states,
share profile and cap, patience profile and issuance rule, recognition
record and budget lines, and constitution menu of the cited stages.
**Derived:** leg coverage, coarseness of the leg classification, the frame
logic and composition rules, boundary sharpness, separability, the
same-aggregate exhibits, non-existence of aggregate, threshold and
single-leg certificates, existence of the weakest-leg certificate,
unbounded aggregate despite failure, and non-representability of a
simultaneous failure by a single mode.

**Built on.** Stage 1275 (`ViabilityForever`), Stage 1156
(`ComputeProjectViabilityPath`), Stage 1033 (`ReserveExit`) through Stage
1039 (`BoundaryAtlas`), Stage 1032 (`FundingProvider`), Stage 1192
(`StochasticComputeSolvency`), Stage 1262 (`ConcentrationBounds`), Stage
1285 (`IssuanceFloorFixedPoint`), Stage B2 (`EscFinancedProject`), Stage
1267 (`AmendmentCycles`). Every cited name and signature was checked against
the landed modules; cited statements are used as proved there. Stage
1324 is context only and is not imported; no draft module is imported.

**Status: PARTIAL.** The catalogue keys nine landed failure results to a
common four-leg frame and proves the frame logic, but the margins are
supplied coordinates: they are not derived from, or joined to, a canonical
economy, and that keying remains pending the Stage 1317 integration. The
catalogue is a selection across subsystems, not a census.

**Not claimed.** That the atlas is exhaustive: failure modes outside the
nine entries, joint modes beyond the one simultaneous-failure NEGATIVE, and
boundaries stated only in stage notes are not catalogued, and no
completeness theorem is stated or implied. That the four legs are the only
possible classification, or that a mode's leg assignment is forced. That
margins of a real or canonical economy take any stated value. Any empirical
claim.
-/

namespace UnifiedBoundaryAndFailureAtlas

/-- The four viability legs: physical (capacity and upkeep), financial
(cash, reserves, solvency), institutional (recognition, concentration,
issuance rules), coordination (clearing and collective choice). The
classification is supplied; what is derived is its logic. -/
inductive ViabilityLeg where
  | physical : ViabilityLeg
  | financial : ViabilityLeg
  | institutional : ViabilityLeg
  | coordination : ViabilityLeg
deriving DecidableEq, Repr
#print axioms UnifiedBoundaryAndFailureAtlas.ViabilityLeg

/-- The nine catalogued failure modes, one constructor per atlas entry.
Distinct modes may share a leg; see `modeLeg_not_injective_NEGATIVE`. -/
inductive FailureMode where
  | upkeepDeficit : FailureMode
  | viabilityLegBinding : FailureMode
  | reserveRun : FailureMode
  | fundingGap : FailureMode
  | stochasticInsolvency : FailureMode
  | concentrationCapture : FailureMode
  | issuanceFloor : FailureMode
  | recognitionShortfall : FailureMode
  | governanceCycle : FailureMode
deriving DecidableEq, Repr
#print axioms UnifiedBoundaryAndFailureAtlas.FailureMode

/-- The leg each catalogued mode is keyed to, stated once so every atlas
entry is read against the same frame. -/
def modeLeg (mode : FailureMode) : ViabilityLeg := match mode with
  | FailureMode.upkeepDeficit => ViabilityLeg.physical
  | FailureMode.viabilityLegBinding => ViabilityLeg.coordination
  | FailureMode.reserveRun => ViabilityLeg.financial
  | FailureMode.fundingGap => ViabilityLeg.financial
  | FailureMode.stochasticInsolvency => ViabilityLeg.financial
  | FailureMode.concentrationCapture => ViabilityLeg.institutional
  | FailureMode.issuanceFloor => ViabilityLeg.institutional
  | FailureMode.recognitionShortfall => ViabilityLeg.institutional
  | FailureMode.governanceCycle => ViabilityLeg.coordination
#print axioms UnifiedBoundaryAndFailureAtlas.modeLeg

/-- The catalogue as a list, in header-table order. Membership in this list
is the whole content of "catalogued"; exhaustiveness is not claimed. -/
def catalogue : List FailureMode := [FailureMode.upkeepDeficit,
    FailureMode.viabilityLegBinding, FailureMode.reserveRun,
    FailureMode.fundingGap, FailureMode.stochasticInsolvency,
    FailureMode.concentrationCapture, FailureMode.issuanceFloor,
    FailureMode.recognitionShortfall, FailureMode.governanceCycle]
#print axioms UnifiedBoundaryAndFailureAtlas.catalogue

/-- A state of the common frame: one signed margin per leg. Margin `0` is
the boundary; nonnegative holds, negative fails. Margins are supplied
coordinates. Each field on its own line with its own type. -/
structure LegMargins where
  physicalMargin : ℝ
  financialMargin : ℝ
  institutionalMargin : ℝ
  coordinationMargin : ℝ
#print axioms UnifiedBoundaryAndFailureAtlas.LegMargins

/-- The margin of a named leg of a state. -/
def margin (m : LegMargins) (leg : ViabilityLeg) : ℝ := match leg with
  | ViabilityLeg.physical => m.physicalMargin
  | ViabilityLeg.financial => m.financialMargin
  | ViabilityLeg.institutional => m.institutionalMargin
  | ViabilityLeg.coordination => m.coordinationMargin
#print axioms UnifiedBoundaryAndFailureAtlas.margin

/-- A leg holds when its margin is nonnegative; margin `0` holds. -/
def LegHolds (m : LegMargins) (leg : ViabilityLeg) : Prop := 0 ≤ margin m leg
#print axioms UnifiedBoundaryAndFailureAtlas.LegHolds

/-- A leg fails when its margin is strictly negative. -/
def LegFails (m : LegMargins) (leg : ViabilityLeg) : Prop := margin m leg < 0
#print axioms UnifiedBoundaryAndFailureAtlas.LegFails

/-- All four legs hold: the property a certificate would have to certify. -/
def AllHold (m : LegMargins) : Prop := ∀ leg : ViabilityLeg, LegHolds m leg
#print axioms UnifiedBoundaryAndFailureAtlas.AllHold

/-- Some leg fails: the existential form of not all holding. -/
def SomeFail (m : LegMargins) : Prop := ∃ leg : ViabilityLeg, LegFails m leg
#print axioms UnifiedBoundaryAndFailureAtlas.SomeFail

/-- The aggregate margin: the sum of the four leg margins. No function of
this scalar certifies all four legs; see the headline NEGATIVE. -/
def aggregate (m : LegMargins) : ℝ := m.physicalMargin + m.financialMargin + m.institutionalMargin
    + m.coordinationMargin
#print axioms UnifiedBoundaryAndFailureAtlas.aggregate

/-- The weakest margin: the minimum of the four leg margins. Unlike the
aggregate, this scalar does certify all four legs. -/
def weakest (m : LegMargins) : ℝ := min (min m.physicalMargin m.financialMargin)
    (min m.institutionalMargin m.coordinationMargin)
#print axioms UnifiedBoundaryAndFailureAtlas.weakest

/-- The deficit: how far the weakest leg is below its boundary, or zero
when every leg holds. -/
def deficit (m : LegMargins) : ℝ := max (-weakest m) 0
#print axioms UnifiedBoundaryAndFailureAtlas.deficit

/-- Margin-wise order: every leg margin of `m` is weakly below `n`'s. -/
def MarginsLE (m n : LegMargins) : Prop := ∀ leg : ViabilityLeg, margin m leg ≤ margin n leg
#print axioms UnifiedBoundaryAndFailureAtlas.MarginsLE

/-- Componentwise addition: buffers add leg by leg, never across legs. -/
def addMargins (m n : LegMargins) : LegMargins where
  physicalMargin := m.physicalMargin + n.physicalMargin
  financialMargin := m.financialMargin + n.financialMargin
  institutionalMargin := m.institutionalMargin + n.institutionalMargin
  coordinationMargin := m.coordinationMargin + n.coordinationMargin
#print axioms UnifiedBoundaryAndFailureAtlas.addMargins

/-- **The catalogue has nine entries.** Counted, not claimed complete: no
theorem here bounds the number of failure modes there are. -/
theorem catalogue_length : catalogue.length = 9 := by
  rfl
#print axioms UnifiedBoundaryAndFailureAtlas.catalogue_length

/-- **Every leg carries a catalogued mode**: upkeep deficit (physical),
reserve run (financial), concentration capture (institutional), governance
cycle (coordination). Leg coverage is proved; exhaustiveness is not. -/
theorem leg_coverage :
    ∀ leg : ViabilityLeg, ∃ mode : FailureMode, modeLeg mode = leg := by
  intro leg
  cases leg
  · exact ⟨FailureMode.upkeepDeficit, rfl⟩
  · exact ⟨FailureMode.reserveRun, rfl⟩
  · exact ⟨FailureMode.concentrationCapture, rfl⟩
  · exact ⟨FailureMode.governanceCycle, rfl⟩
#print axioms UnifiedBoundaryAndFailureAtlas.leg_coverage

/-- **NEGATIVE: the leg does not determine the mode.** A reserve run and a
funding gap are distinct modes on the same financial leg, with different
cited theorems and different remedies. -/
theorem modeLeg_not_injective_NEGATIVE :
    ∃ mode₁ mode₂ : FailureMode, mode₁ ≠ mode₂ ∧ modeLeg mode₁ = modeLeg mode₂ := by
  exact ⟨FailureMode.reserveRun, FailureMode.fundingGap, by decide, rfl⟩
#print axioms UnifiedBoundaryAndFailureAtlas.modeLeg_not_injective_NEGATIVE

/-- **All legs hold iff each margin is nonnegative**, leg by leg. -/
theorem allHold_iff (m : LegMargins) :
    (AllHold m ↔ 0 ≤ m.physicalMargin ∧ 0 ≤ m.financialMargin ∧
        0 ≤ m.institutionalMargin ∧ 0 ≤ m.coordinationMargin) := by
  constructor
  · intro h
    exact ⟨h ViabilityLeg.physical, h ViabilityLeg.financial,
      h ViabilityLeg.institutional, h ViabilityLeg.coordination⟩
  · rintro ⟨hp, hf, hi, hc⟩ leg
    cases leg
    · exact hp
    · exact hf
    · exact hi
    · exact hc
#print axioms UnifiedBoundaryAndFailureAtlas.allHold_iff

/-- **Some leg fails iff not all legs hold**, so a failure always has a
named leg. -/
theorem someFail_iff_not_allHold (m : LegMargins) :
    (SomeFail m ↔ ¬ AllHold m) := by
  constructor
  · rintro ⟨leg, hfail⟩ hall
    have hhold : 0 ≤ margin m leg := hall leg
    have hlt : margin m leg < 0 := hfail
    linarith
  · intro hnot
    by_contra hno
    apply hnot
    intro leg
    by_contra hleg
    apply hno
    refine ⟨leg, ?_⟩
    have hge : ¬ 0 ≤ margin m leg := hleg
    exact lt_of_not_ge hge
#print axioms UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold

/-- **The weakest margin is weakly below every leg margin.** -/
theorem weakest_le_margin (m : LegMargins)
    (leg : ViabilityLeg) :
    weakest m ≤ margin m leg := by
  cases leg
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
#print axioms UnifiedBoundaryAndFailureAtlas.weakest_le_margin

/-- **The weakest margin is nonnegative iff all legs hold.** One scalar,
correctly chosen, carries the whole verdict. -/
theorem weakest_nonneg_iff_allHold (m : LegMargins) :
    (0 ≤ weakest m ↔ AllHold m) := by
  constructor
  · intro h leg
    exact le_trans h (weakest_le_margin m leg)
  · intro h
    have hp : 0 ≤ m.physicalMargin := h ViabilityLeg.physical
    have hf : 0 ≤ m.financialMargin := h ViabilityLeg.financial
    have hi : 0 ≤ m.institutionalMargin := h ViabilityLeg.institutional
    have hc : 0 ≤ m.coordinationMargin := h ViabilityLeg.coordination
    exact le_min (le_min hp hf) (le_min hi hc)
#print axioms UnifiedBoundaryAndFailureAtlas.weakest_nonneg_iff_allHold

/-- **A scalar certificate exists: the weakest leg.** Scalar monitoring is
possible exactly as weakest-leg monitoring; compare the aggregate and
single-leg NEGATIVEs below. -/
theorem weakest_is_certificate :
    ∃ cert : ℝ → Prop, ∀ m : LegMargins, (cert (weakest m) ↔ AllHold m) := by
  exact ⟨fun (w : ℝ) => 0 ≤ w,
    fun (m : LegMargins) => weakest_nonneg_iff_allHold m⟩
#print axioms UnifiedBoundaryAndFailureAtlas.weakest_is_certificate

/-- **The deficit is zero iff all legs hold.** -/
theorem deficit_eq_zero_iff_allHold (m : LegMargins) :
    (deficit m = 0 ↔ AllHold m) := by
  constructor
  · intro h
    have hle : -weakest m ≤ deficit m := le_max_left _ _
    rw [h] at hle
    exact (weakest_nonneg_iff_allHold m).mp (by linarith)
  · intro h
    have hw : 0 ≤ weakest m := (weakest_nonneg_iff_allHold m).mpr h
    exact max_eq_right (by linarith)
#print axioms UnifiedBoundaryAndFailureAtlas.deficit_eq_zero_iff_allHold

/-- **The deficit is positive iff some leg fails.** With the previous
theorem, the deficit sign is a complete two-valued summary of the frame. -/
theorem deficit_pos_iff_someFail (m : LegMargins) :
    (0 < deficit m ↔ SomeFail m) := by
  constructor
  · intro hpos
    rw [someFail_iff_not_allHold]
    intro hall
    have hzero : deficit m = 0 := (deficit_eq_zero_iff_allHold m).mpr hall
    linarith
  · intro hfail
    have hge : 0 ≤ deficit m := le_max_right _ _
    have hne : deficit m ≠ 0 := by
      intro hzero
      have hall : AllHold m := (deficit_eq_zero_iff_allHold m).mp hzero
      exact (someFail_iff_not_allHold m).mp hfail hall
    exact lt_of_le_of_ne hge (Ne.symm hne)
#print axioms UnifiedBoundaryAndFailureAtlas.deficit_pos_iff_someFail

/-- **Weakly larger margins preserve all-hold.** -/
theorem allHold_mono (m n : LegMargins)
    (hle : MarginsLE m n) (hm : AllHold m) :
    AllHold n := by
  intro leg
  have h1 : 0 ≤ margin m leg := hm leg
  have h2 : margin m leg ≤ margin n leg := hle leg
  show 0 ≤ margin n leg
  linarith
#print axioms UnifiedBoundaryAndFailureAtlas.allHold_mono

/-- **Failure is antitone in the margins**: worsening margins cannot repair
a failure of the larger state. -/
theorem failure_antitone (m n : LegMargins)
    (hle : MarginsLE m n) (leg : ViabilityLeg)
    (hfail : LegFails n leg) :
    LegFails m leg := by
  have h1 : margin m leg ≤ margin n leg := hle leg
  have h2 : margin n leg < 0 := hfail
  show margin m leg < 0
  linarith
#print axioms UnifiedBoundaryAndFailureAtlas.failure_antitone

/-- **Adding margin vectors preserves all-hold.** A buffer on one leg does
not substitute for a buffer on another. -/
theorem allHold_add (m n : LegMargins)
    (hm : AllHold m) (hn : AllHold n) :
    AllHold (addMargins m n) := by
  have hp1 : 0 ≤ m.physicalMargin := hm ViabilityLeg.physical
  have hp2 : 0 ≤ n.physicalMargin := hn ViabilityLeg.physical
  have hf1 : 0 ≤ m.financialMargin := hm ViabilityLeg.financial
  have hf2 : 0 ≤ n.financialMargin := hn ViabilityLeg.financial
  have hi1 : 0 ≤ m.institutionalMargin := hm ViabilityLeg.institutional
  have hi2 : 0 ≤ n.institutionalMargin := hn ViabilityLeg.institutional
  have hc1 : 0 ≤ m.coordinationMargin := hm ViabilityLeg.coordination
  have hc2 : 0 ≤ n.coordinationMargin := hn ViabilityLeg.coordination
  intro leg
  cases leg
  · show 0 ≤ m.physicalMargin + n.physicalMargin
    linarith
  · show 0 ≤ m.financialMargin + n.financialMargin
    linarith
  · show 0 ≤ m.institutionalMargin + n.institutionalMargin
    linarith
  · show 0 ≤ m.coordinationMargin + n.coordinationMargin
    linarith
#print axioms UnifiedBoundaryAndFailureAtlas.allHold_add

/-- **The leg boundary is sharp.** Margin `0` holds and margin `-ε` fails
for every `ε > 0`, other legs at `1`: arbitrarily small shortfalls are
failures, which is why the cited sharpness results are exact thresholds. -/
theorem boundary_sharp (ε : ℝ) (hε : 0 < ε) :
    LegHolds ⟨0, 1, 1, 1⟩ ViabilityLeg.physical ∧ LegFails ⟨-ε, 1, 1, 1⟩ ViabilityLeg.physical := by
  refine ⟨?_, ?_⟩
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · show (-ε : ℝ) < 0
    linarith
#print axioms UnifiedBoundaryAndFailureAtlas.boundary_sharp

/-- The all-holding exhibit: every leg at margin `1`, aggregate `4`. -/
def goodState : LegMargins where
  physicalMargin := 1
  financialMargin := 1
  institutionalMargin := 1
  coordinationMargin := 1
#print axioms UnifiedBoundaryAndFailureAtlas.goodState

/-- Physical leg alone failing: margins `-1, 2, 2, 1`, aggregate `4`. -/
def failPhysicalState : LegMargins where
  physicalMargin := -1
  financialMargin := 2
  institutionalMargin := 2
  coordinationMargin := 1
#print axioms UnifiedBoundaryAndFailureAtlas.failPhysicalState

/-- Financial leg alone failing: margins `2, -1, 2, 1`, aggregate `4`. -/
def failFinancialState : LegMargins where
  physicalMargin := 2
  financialMargin := -1
  institutionalMargin := 2
  coordinationMargin := 1
#print axioms UnifiedBoundaryAndFailureAtlas.failFinancialState

/-- Institutional leg alone failing: margins `2, 2, -1, 1`, aggregate `4`. -/
def failInstitutionalState : LegMargins where
  physicalMargin := 2
  financialMargin := 2
  institutionalMargin := -1
  coordinationMargin := 1
#print axioms UnifiedBoundaryAndFailureAtlas.failInstitutionalState

/-- Coordination leg alone failing: margins `2, 2, 1, -1`, aggregate `4`. -/
def failCoordinationState : LegMargins where
  physicalMargin := 2
  financialMargin := 2
  institutionalMargin := 1
  coordinationMargin := -1
#print axioms UnifiedBoundaryAndFailureAtlas.failCoordinationState

/-- Simultaneous physical and financial failure: margins `-1, -1, 3, 3`,
aggregate `4`. -/
def doubleFailState : LegMargins where
  physicalMargin := -1
  financialMargin := -1
  institutionalMargin := 3
  coordinationMargin := 3
#print axioms UnifiedBoundaryAndFailureAtlas.doubleFailState

/-- **Each leg can fail alone**, the other three holding. No leg's failure
implies another's; compare Stage 1156 `constraints_independent`, cited
below in its own vocabulary. -/
theorem each_leg_fails_alone :
    (LegFails failPhysicalState ViabilityLeg.physical ∧
      LegHolds failPhysicalState ViabilityLeg.financial ∧
      LegHolds failPhysicalState ViabilityLeg.institutional ∧
      LegHolds failPhysicalState ViabilityLeg.coordination) ∧
    (LegFails failFinancialState ViabilityLeg.financial ∧
      LegHolds failFinancialState ViabilityLeg.physical ∧
      LegHolds failFinancialState ViabilityLeg.institutional ∧
      LegHolds failFinancialState ViabilityLeg.coordination) ∧ (LegFails failInstitutionalState
        ViabilityLeg.institutional ∧ LegHolds failInstitutionalState ViabilityLeg.physical ∧
      LegHolds failInstitutionalState ViabilityLeg.financial ∧ LegHolds failInstitutionalState
        ViabilityLeg.coordination) ∧ (LegFails failCoordinationState
        ViabilityLeg.coordination ∧ LegHolds failCoordinationState ViabilityLeg.physical ∧
      LegHolds failCoordinationState ViabilityLeg.financial ∧ LegHolds failCoordinationState
        ViabilityLeg.institutional) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [LegFails, LegHolds, margin, failPhysicalState,
      failFinancialState, failInstitutionalState, failCoordinationState]
#print axioms UnifiedBoundaryAndFailureAtlas.each_leg_fails_alone

/-- **Separability, quantified.** For every leg, a state failing that leg
and holding every other: viability is a conjunction with no redundant
conjunct. -/
theorem leg_separability :
    ∀ leg : ViabilityLeg, ∃ m : LegMargins, LegFails m leg ∧ ∀ other : ViabilityLeg, other ≠ leg →
            LegHolds m other := by
  intro leg
  cases leg
  · refine ⟨failPhysicalState, each_leg_fails_alone.1.1, fun (other : ViabilityLeg)
        (hne : other ≠ ViabilityLeg.physical) => ?_⟩
    cases other <;>
      simp_all [LegHolds, margin, failPhysicalState]
  · refine ⟨failFinancialState, each_leg_fails_alone.2.1.1, fun (other : ViabilityLeg)
        (hne : other ≠ ViabilityLeg.financial) => ?_⟩
    cases other <;>
      simp_all [LegHolds, margin, failFinancialState]
  · refine ⟨failInstitutionalState, each_leg_fails_alone.2.2.1.1, fun (other : ViabilityLeg)
        (hne : other ≠ ViabilityLeg.institutional) => ?_⟩
    cases other <;>
      simp_all [LegHolds, margin, failInstitutionalState]
  · refine ⟨failCoordinationState, each_leg_fails_alone.2.2.2.1, fun (other : ViabilityLeg)
        (hne : other ≠ ViabilityLeg.coordination) => ?_⟩
    cases other <;>
      simp_all [LegHolds, margin, failCoordinationState]
#print axioms UnifiedBoundaryAndFailureAtlas.leg_separability

/-- **NEGATIVE: the same aggregate, every verdict.** Five states share
aggregate `4`: all legs holding, and each single leg failing in turn.
Surplus on one leg exactly cancels shortfall on another in the sum, and in
nothing else. -/
theorem same_aggregate_NEGATIVE :
    aggregate goodState = 4 ∧ aggregate failPhysicalState = 4 ∧
    aggregate failFinancialState = 4 ∧ aggregate failInstitutionalState = 4 ∧
    aggregate failCoordinationState = 4 ∧ AllHold goodState ∧
    ¬ AllHold failPhysicalState ∧ ¬ AllHold failFinancialState ∧
    ¬ AllHold failInstitutionalState ∧ ¬ AllHold failCoordinationState := by
  refine ⟨by norm_num [aggregate, goodState], by norm_num [aggregate, failPhysicalState],
    by norm_num [aggregate, failFinancialState], by norm_num [aggregate, failInstitutionalState],
    by norm_num [aggregate, failCoordinationState],
    fun (leg : ViabilityLeg) => by
      cases leg <;> norm_num [LegHolds, margin, goodState],
    fun (h : AllHold failPhysicalState) => by
      have h1 := h ViabilityLeg.physical
      norm_num [LegHolds, margin, failPhysicalState] at h1,
    fun (h : AllHold failFinancialState) => by
      have h1 := h ViabilityLeg.financial
      norm_num [LegHolds, margin, failFinancialState] at h1,
    fun (h : AllHold failInstitutionalState) => by
      have h1 := h ViabilityLeg.institutional
      norm_num [LegHolds, margin, failInstitutionalState] at h1,
    fun (h : AllHold failCoordinationState) => by
      have h1 := h ViabilityLeg.coordination
      norm_num [LegHolds, margin, failCoordinationState]
        at h1⟩
#print axioms UnifiedBoundaryAndFailureAtlas.same_aggregate_NEGATIVE

/-- **NEGATIVE (headline): no aggregate certificate.** No predicate on the
aggregate margin alone -- buffer index, score, or threshold rule computed
from the sum -- holds exactly when all four legs hold: the all-holding and
physical-failure states share aggregate `4`, so any such predicate is wrong
on one of them. Certification must look at the legs, or the weakest leg. -/
theorem no_aggregate_certificate_NEGATIVE :
    ¬ ∃ cert : ℝ → Prop, ∀ m : LegMargins, (cert (aggregate m) ↔ AllHold m) := by
  rintro ⟨cert, hcert⟩
  have hgood : cert 4 := by
    have h := (hcert goodState).mpr
      same_aggregate_NEGATIVE.2.2.2.2.2.1
    rwa [same_aggregate_NEGATIVE.1] at h
  have hfail : cert (aggregate failPhysicalState) := by
    rw [same_aggregate_NEGATIVE.2.1]
    exact hgood
  exact same_aggregate_NEGATIVE.2.2.2.2.2.2.1
    ((hcert failPhysicalState).mp hfail)
#print axioms UnifiedBoundaryAndFailureAtlas.no_aggregate_certificate_NEGATIVE

/-- **NEGATIVE: no aggregate threshold certifies.** No buffer level `t` has
`t ≤ aggregate` equivalent to all legs holding; raising `t` does not repair
the aggregate, since failing states clear every threshold. -/
theorem no_threshold_certificate_NEGATIVE :
    ¬ ∃ t : ℝ, ∀ m : LegMargins, (t ≤ aggregate m ↔ AllHold m) := by
  rintro ⟨t, ht⟩
  exact no_aggregate_certificate_NEGATIVE
    ⟨fun (a : ℝ) => t ≤ a, ht⟩
#print axioms UnifiedBoundaryAndFailureAtlas.no_threshold_certificate_NEGATIVE

/-- **NEGATIVE: no single-leg certificate.** For every leg, no predicate on
that leg's margin alone certifies all four legs: the named leg can sit at
margin `1`, as in the all-holding state, while another leg fails at `-1`.
Watching one leg certifies nothing about the rest. -/
theorem no_single_leg_certificate_NEGATIVE :
    ∀ leg : ViabilityLeg, ¬ ∃ cert : ℝ → Prop,
        ∀ m : LegMargins, (cert (margin m leg) ↔ AllHold m) := by
  intro leg
  cases leg
  · rintro ⟨cert, hcert⟩
    have hgood : cert 1 := by
      have h := (hcert goodState).mpr
        same_aggregate_NEGATIVE.2.2.2.2.2.1
      rwa [show margin goodState ViabilityLeg.physical = 1 by
        norm_num [margin, goodState]] at h
    have hbad : AllHold (⟨1, -1, 1, 1⟩ : LegMargins) := (hcert _).mp (by
        rw [show margin (⟨1, -1, 1, 1⟩ : LegMargins)
            ViabilityLeg.physical = 1 by norm_num [margin]]
        exact hgood)
    have hf := hbad ViabilityLeg.financial
    norm_num [LegHolds, margin] at hf
  · rintro ⟨cert, hcert⟩
    have hgood : cert 1 := by
      have h := (hcert goodState).mpr
        same_aggregate_NEGATIVE.2.2.2.2.2.1
      rwa [show margin goodState ViabilityLeg.financial = 1 by
        norm_num [margin, goodState]] at h
    have hbad : AllHold (⟨-1, 1, 1, 1⟩ : LegMargins) := (hcert _).mp (by
        rw [show margin (⟨-1, 1, 1, 1⟩ : LegMargins)
            ViabilityLeg.financial = 1 by norm_num [margin]]
        exact hgood)
    have hf := hbad ViabilityLeg.physical
    norm_num [LegHolds, margin] at hf
  · rintro ⟨cert, hcert⟩
    have hgood : cert 1 := by
      have h := (hcert goodState).mpr
        same_aggregate_NEGATIVE.2.2.2.2.2.1
      rwa [show margin goodState ViabilityLeg.institutional
          = 1 by norm_num [margin, goodState]] at h
    have hbad : AllHold (⟨-1, 1, 1, 1⟩ : LegMargins) := (hcert _).mp (by
        rw [show margin (⟨-1, 1, 1, 1⟩ : LegMargins)
            ViabilityLeg.institutional = 1 by norm_num [margin]]
        exact hgood)
    have hf := hbad ViabilityLeg.physical
    norm_num [LegHolds, margin] at hf
  · rintro ⟨cert, hcert⟩
    have hgood : cert 1 := by
      have h := (hcert goodState).mpr
        same_aggregate_NEGATIVE.2.2.2.2.2.1
      rwa [show margin goodState ViabilityLeg.coordination
          = 1 by norm_num [margin, goodState]] at h
    have hbad : AllHold (⟨-1, 1, 1, 1⟩ : LegMargins) := (hcert _).mp (by
        rw [show margin (⟨-1, 1, 1, 1⟩ : LegMargins)
            ViabilityLeg.coordination = 1 by norm_num [margin]]
        exact hgood)
    have hf := hbad ViabilityLeg.physical
    norm_num [LegHolds, margin] at hf
#print axioms UnifiedBoundaryAndFailureAtlas.no_single_leg_certificate_NEGATIVE

/-- **NEGATIVE: unbounded aggregate despite failure.** For every bound `B`
a state has aggregate above `B`, the physical leg failing, and the other
three legs holding: the surplus sits on other legs and does not reproduce
the failing one. -/
theorem aggregate_unbounded_despite_failure_NEGATIVE :
    ∀ B : ℝ, ∃ m : LegMargins, B < aggregate m ∧ LegFails m ViabilityLeg.physical ∧
        LegHolds m ViabilityLeg.financial ∧ LegHolds m ViabilityLeg.institutional ∧
        LegHolds m ViabilityLeg.coordination := by
  intro B
  refine ⟨⟨-1, max B 0 + 2, 2, 1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show B < -1 + (max B 0 + 2) + 2 + 1
    have h := le_max_left B (0 : ℝ)
    linarith
  · show (-1 : ℝ) < 0
    norm_num
  · show (0 : ℝ) ≤ max B 0 + 2
    have h := le_max_right B (0 : ℝ)
    linarith
  · show (0 : ℝ) ≤ 2
    norm_num
  · show (0 : ℝ) ≤ 1
    norm_num
#print axioms UnifiedBoundaryAndFailureAtlas.aggregate_unbounded_despite_failure_NEGATIVE

/-- **NEGATIVE: a simultaneous failure is not a single catalogue entry.**
`doubleFailState` fails physical and financial legs together at aggregate
`4`; no single mode's leg matches exactly its failing set. Joint failures
need joint entries, not supplied here -- one reason the atlas is not
claimed exhaustive. -/
theorem simultaneous_failure_not_single_mode_NEGATIVE :
    LegFails doubleFailState ViabilityLeg.physical ∧
    LegFails doubleFailState ViabilityLeg.financial ∧ aggregate doubleFailState = 4 ∧
    ¬ ∃ mode : FailureMode, ∀ leg : ViabilityLeg,
        (LegFails doubleFailState leg ↔ modeLeg mode = leg) := by
  refine ⟨by norm_num [LegFails, margin, doubleFailState],
    by norm_num [LegFails, margin, doubleFailState], by norm_num [aggregate, doubleFailState], ?_⟩
  rintro ⟨mode, h⟩
  have hp : modeLeg mode = ViabilityLeg.physical := (h ViabilityLeg.physical).mp
      (by norm_num [LegFails, margin, doubleFailState])
  have hf : modeLeg mode = ViabilityLeg.financial := (h ViabilityLeg.financial).mp
      (by norm_num [LegFails, margin, doubleFailState])
  rw [hp] at hf
  simp at hf
#print axioms UnifiedBoundaryAndFailureAtlas.simultaneous_failure_not_single_mode_NEGATIVE

/-- **Atlas entry, physical leg: upkeep deficits.** Stage 1275
`deficit_boundary_cases`, cited. Summable deficits `-(1/2)^t` have exact
prefix deficit `2`; harmonic deficits `-1/(t+1)`, also tending to zero,
defeat every finite reserve `R`. The dividing line is summability, not the
limit: the physical leg fails by accumulation, not by one large shock. -/
theorem cited_upkeep_deficit :
    ViabilityForever.prefixDeficit
        (fun (s : ℕ) => (-(1 / 2 : ℝ) ^ s)) = 2 ∧ ∀ R : ℝ, ∃ t : ℕ,
      R + ∑ s ∈ Finset.range t, (-(1 / ((s : ℝ) + 1))) < 0 := by
  obtain ⟨-, -, hprefix, -, hharmonic⟩ := ViabilityForever.deficit_boundary_cases
  exact ⟨hprefix, hharmonic⟩
#print axioms UnifiedBoundaryAndFailureAtlas.cited_upkeep_deficit

/-- **Atlas entry, coordination leg: viability legs bind alone.** Stage
1156 `constraints_independent`, cited in full: clearing, capacity and
reserve integrity can hold while solvency fails, and likewise for capacity
and clearing. The landed independence `leg_separability` mirrors. -/
theorem cited_viability_legs_independent :
    (∃ (b : ComputeFirmBudgetPath.Budget)
        (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ), (∀ t : ℕ, t < 1 → Clearing t) ∧
      (∀ t : ℕ, t ≤ 1 → B ≤ Kc t) ∧ (∀ t : ℕ, t ≤ 1 → b.reserve t ≤ b.cash t) ∧
      ¬ b.Solvent 1) ∧ (∃ (b : ComputeFirmBudgetPath.Budget)
        (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ), (∀ t : ℕ, t < 1 → Clearing t) ∧ b.Solvent 1 ∧
      (∀ t : ℕ, t ≤ 1 → b.reserve t ≤ b.cash t) ∧ ¬ ∀ t : ℕ, t ≤ 1 → B ≤ Kc t) ∧
    (∃ (b : ComputeFirmBudgetPath.Budget)
        (Kc _I _δw _δr _δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (B : ℝ), (∀ t : ℕ, t ≤ 1 → B ≤ Kc t) ∧ b.Solvent 1 ∧
      (∀ t : ℕ, t ≤ 1 → b.reserve t ≤ b.cash t) ∧ ¬ ∀ t : ℕ, t < 1 → Clearing t) :=
  ComputeProjectViabilityPath.constraints_independent
#print axioms UnifiedBoundaryAndFailureAtlas.cited_viability_legs_independent

/-- **Atlas entry, financial leg: the reserve run.** Stage 1033
`example_run`, cited. The sharp reserve for exits `1/5` and losses `1/20`
is `6/25`; reserve `1/10` does not honour that exit after that loss, and
stayers recover `31/40 < 19/20`. Below the sharp reserve the run incentive
is arithmetic, not sentiment. -/
theorem cited_reserve_run :
    ReserveExit.rstar (1 / 5) (1 / 20) = 6 / 25 ∧ ¬ ReserveExit.Honoured (1 / 10) (1 / 20) (1 / 5) ∧
    ReserveExit.fireStay (1 / 10) (1 / 20) (1 / 5) (1 / 2)
      = 31 / 40 ∧ (31 / 40 : ℝ) < 1 - 1 / 20 := ReserveExit.example_run
#print axioms UnifiedBoundaryAndFailureAtlas.cited_reserve_run

/-- **The prior atlas entry, connected.** Stage 1039 entry B35
(`BoundaryAtlas.b35_reserve_sharp`), cited quantified: every reserve below
the sharp level fails the maximal exit and loss. This catalogue extends
Stage 1039's list; this entry is the seam. -/
theorem cited_prior_atlas_entry :
    ∀ (ρ eb ℓb : ℝ), 0 ≤ eb → ℓb ≤ 1 → ρ < ReserveExit.rstar eb ℓb →
      ¬ ReserveExit.Honoured ρ ℓb eb := by
  intro ρ eb ℓb heb hℓb hρ
  exact BoundaryAtlas.b35_reserve_sharp
    (ρ := ρ) (eb := eb) (ℓb := ℓb) heb hℓb hρ
#print axioms UnifiedBoundaryAndFailureAtlas.cited_prior_atlas_entry

/-- **Atlas entry, financial leg: the funding gap.** Stage 1032
`example_gap`, cited. Output `0` or `4`, principal `1`: the interest-free
loan returns `1/2` in expectation, the fair ownership share `1/2` returns
exactly `1`. The failure is in the contract form, not the project's mean. -/
theorem cited_funding_gap :
    FundingProvider.expect FundingProvider.exπ
        (CostlyVerification.dpay FundingProvider.exy 1)
      = 1 / 2 ∧ FundingProvider.fairShare FundingProvider.exπ
        FundingProvider.exy 1 = 1 / 2 ∧ FundingProvider.expect FundingProvider.exπ
        (FundingProvider.shareProvider
          (FundingProvider.fairShare FundingProvider.exπ
            FundingProvider.exy 1)
          FundingProvider.exy) = 1 := FundingProvider.example_gap
#print axioms UnifiedBoundaryAndFailureAtlas.cited_funding_gap

/-- **Atlas entry, financial leg: stochastic solvency.** Stage 1192
`expected_solvent_not_pathwise`, cited in full. Cash `3` and `-1` with
equal weights: expected solvency holds, insolvent mass is `1/2`, law and
pathwise solvency fail -- the stochastic aggregate-certificate NEGATIVE. -/
theorem cited_stochastic_solvency :
    StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun (s : Fin 2) => if s = 0 then 3 else -1) ∧ (0 : ℝ) < ∑ s : Fin 2, (1 / 2 : ℝ)
        * (if s = 0 then (3 : ℝ) else -1) ∧
    StochasticComputeSolvency.insolventMass
        (fun _ : Fin 2 => 1 / 2)
        (fun (s : Fin 2) => if s = 0 then 3 else -1) = 1 / 2 ∧
    ¬ StochasticComputeSolvency.LawSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun (s : Fin 2) => if s = 0 then 3 else -1) ∧
    ¬ StochasticComputeSolvency.PathwiseSolvent (S := Fin 2)
        (fun (h : ℕ → Fin 2) (_ : ℕ) =>
          if h 0 = 0 then (3 : ℝ) else -1) :=
  StochasticComputeSolvency.expected_solvent_not_pathwise
#print axioms UnifiedBoundaryAndFailureAtlas.cited_stochastic_solvency

/-- **Atlas entry, financial leg: refill reserve against solvency.** Stage
1192 `refill_reserve_strict`, cited. Flow `+5` then `-6`, opening cash `1`:
solvent at every date, yet the window deficit reaches `6 > 1`. Two reserve
concepts, two verdicts on the same path. -/
theorem cited_refill_reserve_strict :
    ∃ (f : (ℕ → Fin 1) → ℕ → ℝ) (R0 : ℝ), (∀ h : ℕ → Fin 1,
        (StochasticComputeSolvency.budgetOf (f h) R0).Solvent
          2) ∧ ¬ (∀ (h : ℕ → Fin 1) (t : ℕ), t ≤ 2 →
        RepeatedShocks.d (fun (s : ℕ) => - f h s) t ≤ R0) :=
  StochasticComputeSolvency.refill_reserve_strict
#print axioms UnifiedBoundaryAndFailureAtlas.cited_refill_reserve_strict

/-- **Atlas entry, institutional leg: concentration behind a vote cap.**
Stage 1262 `cap_bounds_vote_not_shares`, cited in full. At shares
`![3/5, 1/5, 1/5]` the cap holds and no singleton is decisive at capped
weights, yet the top share exceeds `1/2` and the index is `11/25 > 1/4`:
the cap bounds voting weight, not cash-flow concentration. -/
theorem cited_concentration_capture :
    (∀ _t : ℕ, DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧ ∀ i : Fin 3, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧ (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
    CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
      = 11 / 25 ∧ (1 / 4 : ℝ)
      < CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] :=
  ConcentrationBounds.cap_bounds_vote_not_shares
#print axioms UnifiedBoundaryAndFailureAtlas.cited_concentration_capture

/-- **Atlas entry, institutional leg: the issuance floor.** Stage 1285
`pure_fixed_point_may_not_exist`, cited in full. The grant split
`![1/4, 3/4]` is stationary, the floor `1/8` lies below every grant share,
and yet no interior pure governance fixed point exists. A floor that never
binds does not stabilise the vote that sets it. -/
theorem cited_issuance_floor :
    ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6]
        ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] ∧ VotedOwnership.above ![1 / 4, 3 / 4] ![1 / 4, 3 / 4]
      = 3 / 4 ∧ VotedOwnership.below ![1 / 4, 3 / 4] ![1 / 4, 3 / 4]
      = 1 / 4 ∧ IssuanceFloorFixedPoint.floorOf (I := Fin 2) (1 / 3) 0
      = 1 / 8 ∧ ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
      (∀ i : Fin 2, 0 < x i) ∧ ConstrainedShares.stepK (1 / 3)
        (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6] x
        = x := IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist
#print axioms UnifiedBoundaryAndFailureAtlas.cited_issuance_floor

/-- **Atlas entry, institutional leg: recognition shortfall.** Stage B2
`unrecognised_cannot_fund`, cited quantified. Nothing recognised: settled
receipts are zero, cash falls by at least `s > 0` per date, every opening
cash is exhausted, buffer needed at least `n * s`. Productivity without
recognition is financially inert. -/
theorem cited_recognition_shortfall :
    ∀ (P : Type*) (b : RecognisedReceipts.DatedBook P)
      (lines : ComputeFirmBudgetPath.Budget)
      {adm upholds closed : ℕ → Prop} {s : ℝ}, 0 < s → (∀ t : ℕ,
        DisputeFinality.Reach adm upholds closed (b.state t)) → (∀ t : ℕ, (b.state t).recog = ∅) →
      (∀ t : ℕ, lines.resaleProceeds t = 0) → (∀ t : ℕ, lines.financeIn t = 0) →
      (∀ t : ℕ, s ≤ lines.inputCost t + lines.wages t
        + lines.maintenance t + lines.capex t
        + lines.distributions t) → (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
          ≤ lines.cash0 - T * s) ∧ ∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T ∧
        ∀ n : ℕ, n * s ≤ FormationLedgerCore.bufferNeeded
          ((List.range n).map
            (EscFinancedProject.escBudget b lines).net) := by
  intro P b lines adm upholds closed s hs hreach hrecog
    hresale hfin hout
  exact EscFinancedProject.unrecognised_cannot_fund
    (P := P) (b := b) (lines := lines)
    hs hreach hrecog hresale hfin hout
#print axioms UnifiedBoundaryAndFailureAtlas.cited_recognition_shortfall

open Classical in
/-- **Atlas entry, coordination leg: the governance cycle.** Stage 1267
`majority_cycle`, cited in full: A beats B, B beats C, C beats A, nothing
on the menu unbeaten. Agenda order, not majority preference, selects the
outcome. -/
theorem cited_governance_cycle :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA ∧
    ¬ ∃ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB, AmendmentCycles.cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        {AmendmentCycles.cycleA, AmendmentCycles.cycleB, AmendmentCycles.cycleC} c :=
  AmendmentCycles.majority_cycle
#print axioms UnifiedBoundaryAndFailureAtlas.cited_governance_cycle

open Classical in
/-- **Headline: the atlas package.** Leg coverage and separability; no
aggregate or single-leg certificate, against the weakest-leg certificate;
a simultaneous failure that is no single entry; and the sharpest cited
conclusion from six subsystems -- harmonic deficits (physical), the
dishonoured run and expected solvency without law solvency (financial),
concentration behind a cap and the floor without a fixed point
(institutional), the unbeaten-free cycle (coordination). Exhaustiveness is
not part of the package and is not claimed. -/
theorem atlas_package :
    (∀ leg : ViabilityLeg, ∃ mode : FailureMode, modeLeg mode = leg) ∧
    (∀ leg : ViabilityLeg, ∃ m : LegMargins, LegFails m leg ∧ ∀ other : ViabilityLeg, other ≠ leg →
            LegHolds m other) ∧ (¬ ∃ cert : ℝ → Prop,
      ∀ m : LegMargins, (cert (aggregate m) ↔ AllHold m)) ∧ (∀ leg : ViabilityLeg,
      ¬ ∃ cert : ℝ → Prop, ∀ m : LegMargins, (cert (margin m leg) ↔ AllHold m)) ∧
    (∃ cert : ℝ → Prop, ∀ m : LegMargins, (cert (weakest m) ↔ AllHold m)) ∧
    (¬ ∃ mode : FailureMode, ∀ leg : ViabilityLeg,
        (LegFails doubleFailState leg ↔ modeLeg mode = leg)) ∧ (∀ R : ℝ, ∃ t : ℕ,
      R + ∑ s ∈ Finset.range t, (-(1 / ((s : ℝ) + 1))) < 0) ∧
    ¬ ReserveExit.Honoured (1 / 10) (1 / 20) (1 / 5) ∧ (StochasticComputeSolvency.ExpectedSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun (s : Fin 2) => if s = 0 then 3 else -1) ∧ ¬ StochasticComputeSolvency.LawSolvent
        (fun _ : Fin 2 => 1 / 2)
        (fun (s : Fin 2) => if s = 0 then 3 else -1)) ∧ (1 / 4 : ℝ)
      < CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5] ∧
    (¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧ (∀ i : Fin 2, 0 < x i) ∧
      ConstrainedShares.stepK (1 / 3)
        (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6] x
        = x) ∧ ¬ ∃ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB, AmendmentCycles.cycleC} :
        Finset ComputeConstitutionalAmendments.Constitution),
      VotingRulesOnMenu.Unbeaten VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        {AmendmentCycles.cycleA, AmendmentCycles.cycleB, AmendmentCycles.cycleC} c := by
  exact ⟨leg_coverage, leg_separability, no_aggregate_certificate_NEGATIVE,
    no_single_leg_certificate_NEGATIVE, weakest_is_certificate,
    simultaneous_failure_not_single_mode_NEGATIVE.2.2.2,
    cited_upkeep_deficit.2, cited_reserve_run.2.1, ⟨cited_stochastic_solvency.1,
      cited_stochastic_solvency.2.2.2.1⟩, cited_concentration_capture.2.2.2,
    cited_issuance_floor.2.2.2.2, cited_governance_cycle.2.2.2⟩
#print axioms UnifiedBoundaryAndFailureAtlas.atlas_package

/-- **Non-vacuity witness.** Same-aggregate states at aggregate `4` with
weakest margins `1` and `-1`, deficits `0` and `1`; catalogue counted at
nine with two financial modes and the cycle on coordination; boundary
sharpness at `ε = 1/10`; aggregate above `100` with the physical leg
failing and the other three holding. -/
theorem witness_atlas :
    aggregate goodState = 4 ∧ aggregate failPhysicalState = 4 ∧
    aggregate doubleFailState = 4 ∧ weakest goodState = 1 ∧
    weakest failPhysicalState = -1 ∧ deficit goodState = 0 ∧
    deficit failPhysicalState = 1 ∧ catalogue.length = 9 ∧
    modeLeg FailureMode.reserveRun = ViabilityLeg.financial ∧
    modeLeg FailureMode.fundingGap = ViabilityLeg.financial ∧ modeLeg FailureMode.governanceCycle
      = ViabilityLeg.coordination ∧ (LegHolds ⟨0, 1, 1, 1⟩ ViabilityLeg.physical ∧
      LegFails ⟨-(1 / 10), 1, 1, 1⟩ ViabilityLeg.physical) ∧ ∃ m : LegMargins,
      100 < aggregate m ∧ LegFails m ViabilityLeg.physical ∧
      LegHolds m ViabilityLeg.financial ∧ LegHolds m ViabilityLeg.institutional ∧
      LegHolds m ViabilityLeg.coordination := by
  refine ⟨same_aggregate_NEGATIVE.1, same_aggregate_NEGATIVE.2.1,
    by norm_num [aggregate, doubleFailState], by norm_num [weakest, goodState],
    by norm_num [weakest, failPhysicalState], by norm_num [deficit, weakest, goodState],
    by norm_num [deficit, weakest, failPhysicalState], catalogue_length, rfl, rfl, rfl, ?_,
    aggregate_unbounded_despite_failure_NEGATIVE 100⟩
  exact boundary_sharp (1 / 10) (by norm_num)
#print axioms UnifiedBoundaryAndFailureAtlas.witness_atlas


/-- **Headline witness.** The atlas package applied at the good
state and the physical failure state. Every leg has a mode.
Each leg can fail alone. The weakest margin certifies all
legs. The good state holds. The failure state does not. -/
theorem atlas_package_witness :
    (∀ leg : ViabilityLeg, ∃ mode : FailureMode,
        modeLeg mode = leg) ∧
      (∀ leg : ViabilityLeg, ∃ m : LegMargins,
        LegFails m leg ∧ ∀ other : ViabilityLeg,
          other ≠ leg → LegHolds m other) ∧
      AllHold goodState ∧ ¬ AllHold failPhysicalState := by
  have hgood : AllHold goodState := by
    intro leg
    cases leg <;> norm_num [LegHolds, margin, goodState]
  have hfail : ¬ AllHold failPhysicalState := by
    intro h
    have hphys := h ViabilityLeg.physical
    norm_num [LegHolds, margin, failPhysicalState] at hphys
  exact ⟨atlas_package.1, atlas_package.2.1, hgood, hfail⟩

#print axioms UnifiedBoundaryAndFailureAtlas.atlas_package_witness

end UnifiedBoundaryAndFailureAtlas
