/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipShareMap
import EqualPatienceFrozen
import UnequalPatienceLimit
import ZeroCapitalExit
import LeviesAndInheritance
import ConcentrationBounds

/-!
# Ownership capstone (Stage 1263)

Milestone 2, who owns what: one assembly theorem citing Stages
1257–1262, with every supplied item listed in
`OwnershipAssumptions` or in a leg hypothesis. Assembly only; no
new dynamics, bounds or limits are proved here.

**Results.**

* `OwnershipAssumptions`: the supplied primitive set — parameters
  and validity, a constitution (the governance menu primitive of
  Milestone 3, here a single supplied constitution), the named
  identification `par.κ = weightsOf par` (Stage 1249's modelling
  choice, recorded in Stage 1257), positive patience, the low
  rule in `[0, 1]`, at least two holders, and initial shares on
  the simplex. Identity assignment is the supplied index type;
  the population is fixed. No assumption enters the capstone
  that is not listed here or in a leg hypothesis.
* `ownership_capstone` (headline): quantified conjunction legs
  at the supplied economy — successor on the simplex with the
  grant floor (1257 `successor_simplex_floor`); equal patience
  frozen iff no grant or no issuance (1258 `frozen_iff`) and
  uniform convergence under a constant grant rule (1258
  `grant_moves_shares`); unequal patience unique-maximum
  concentration (1259 `limit_no_grant_unique_max`), interior
  stationary shares under a grant (1259
  `limit_grant_interior`), and no interior stationary point
  without a floor (1259 `no_floor_no_interior`); zero absorbing
  without a grant and positive exit share with one (1260
  `zero_absorbing_no_grant`, `grant_exit_shares`); levy interior
  stationary point with floor (1261 `levy_interior_limit`) and
  levy revenue funding the per-capita grant (1261
  `levy_funds_grant`); floor bounds on top share and Herfindahl
  index, index tending to one under a unique maximum, and
  pathwise cap decisiveness bounds (1262 `floor_bounds_top`,
  `herf_tendsto_one`, `cap_holds_pathwise_joined`). Legs are
  headline components quantified over their regime hypotheses,
  not whole-conjunction restatements (Stage 1246 pattern).
* `acceptance_tests_m2`: one evaluated witness leg per stage
  1257–1262, each cited from that stage's non-vacuity witness.
* `boundaries_m2` (NEGATIVE): bundled boundaries, each cited to
  its stage NEGATIVE — distribution unidentified under equal
  patience with no grant (1258 `indeterminacy_dynamic`);
  concentration and eventual decisiveness under unequal
  patience with no floor (1262 `cap_breaks_joined`); zero
  absorbing (1260); vote caps do not bound cash-flow
  concentration (1262 `cap_bounds_vote_not_shares`); the levy
  rate is not voted or optimal — a continuum of rates is
  admissible (1261 `levy_not_voted_not_optimal`); a small levy
  does not stop concentration (1261
  `small_levy_concentration`); no exact Herfindahl recursion
  (1262 `no_exact_herf_recursion`); the limit is not identified
  from aggregates (1259 `limit_not_identified_from_aggregates`).
* `worked_example_ownership` (non-vacuity witness): the Stage
  1257 witness economy (`Fin 2`, patience `(1/2, 5/6)`, equal
  initial shares) satisfies every field of
  `OwnershipAssumptions`, the capstone applies to it, and the
  successor, concentration, grant-interior and grant-exit legs
  are evaluated at explicit numbers. The equal-patience leg
  needs its own parameter instance and is exhibited separately
  from Stage 1258's witness, not in the same economy.
* `capstone_regressions`: Stage 1131 distribution-freedom form
  (through 1258 `ge_regression`), Stage 1181 concentration form
  (through 1259), interior stationary limit (through 1259),
  Stage 1231 cap exhibit (through 1262), and Stage 1262 static
  bounds, recovered at specialisations.

**Built on.** Stages 1257 (`weightsOf`, `shareSuccessor`,
`successor_simplex_floor`, `share_map_witness`), 1258
(`frozen_iff`, `grant_moves_shares`, `indeterminacy_dynamic`,
`ge_regression`, `equal_patience_witness`), 1259
(`limit_no_grant_unique_max`, `limit_grant_interior`,
`no_floor_no_interior`, `limit_not_identified_from_aggregates`,
`unequal_patience_witness`), 1260 (`zero_absorbing_no_grant`,
`grant_exit_shares`, `zero_exit_witness`), 1261
(`levy_interior_limit`, `levy_funds_grant`,
`small_levy_concentration`, `levy_not_voted_not_optimal`,
`levy_witness`), 1262 (`floor_bounds_top`, `herf_tendsto_one`,
`cap_holds_pathwise_joined`, `cap_bounds_vote_not_shares`,
`cap_breaks_joined`, `no_exact_herf_recursion`,
`bounds_regressions`, `concentration_witness`).

**Status.** PARTIAL. The finite-index instances
`[Fintype κ] [Fintype J] [DecidableEq J]` of Stages
1257–1259 are assumed throughout, as in those stages.
Constant-regime legs only: date-varying
issuance rate or rule along the joined path is Stage 1259's
open item, inherited. The constitution is supplied, not chosen
(Milestone 3); share-path limits are not infinite-horizon
equilibrium (Milestone 5); CRRA existence under shocks is open
(Milestone 6); interior floor design costs are open
(Milestone 7, Stages 1285–1286). Identity/Sybil assignment is
supplied; the population is fixed, with no entry, death or
heir type change.

**Not claimed.** A unique ownership distribution in general
(the NEGATIVE bundle is the opposite in the equal-patience and
aggregate-identification legs); that caps decentralise
cash-flow ownership; that any levy rate is optimal or voted;
welfare rankings of the limit distributions.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

namespace OwnershipCapstone

variable {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]

/-- The supplied primitive set of Milestone 2, listed in full.
Every field is a supplied item; derived objects (weights,
successor, limits, bounds) appear only in theorem conclusions.
Fields each on their own line with their own type. -/
structure OwnershipAssumptions where
  par : ComputeEquilibriumParams I κ J
  con : ComputeConstitutionalAmendments.Constitution
  valid : ParamsValid par
  identification : par.κ = OwnershipShareMap.weightsOf par
  patience_pos : ∀ i, 0 < par.βi i
  lo_nonneg : 0 ≤ con.lo
  lo_le_one : con.lo ≤ 1
  two_holders : ∃ i j : I, i ≠ j
  x0 : I → ℝ
  x0_simplex : VotedOwnership.Simplex x0

#print axioms OwnershipCapstone.OwnershipAssumptions

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Headline.** Who owns what in the joined restricted model:
successor and floor (1257), equal-patience freezing and grant
convergence (1258), unequal-patience concentration, grant
interiority and no-floor non-interiority (1259), zero exit
(1260), levy interiority and revenue-funded grant (1261), and
concentration bounds (1262), each leg quantified over its
regime hypotheses at the supplied economy. -/
theorem ownership_capstone (A : OwnershipAssumptions (I := I)
    (κ := κ) (J := J)) :
    (∀ γi : ℝ, 0 ≤ γi →
      VotedOwnership.Simplex
          (OwnershipShareMap.shareSuccessor A.par A.con γi A.x0)
        ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
              A.con A.x0) * γi / (Fintype.card I : ℝ) / (1 + γi)
            ≤ OwnershipShareMap.shareSuccessor A.par A.con γi
              A.x0 i)
    ∧ (∀ (c : ℝ), 0 < c → (∀ i, A.par.βi i = c) →
        ∀ γi lam : ℝ, 0 ≤ γi →
          ((∀ x : I → ℝ, VotedOwnership.Simplex x →
            ConstrainedShares.stepK γi lam
              (OwnershipShareMap.weightsOf A.par) x = x)
            ↔ lam = 1 ∨ γi = 0))
    ∧ (∀ (c : ℝ), 0 < c → (∀ i, A.par.βi i = c) →
        ∀ γi lam : ℝ, 0 < γi → 0 ≤ lam → lam < 1 →
          (∀ t, GovernanceFeedbackAndAmendment.lamUsed A.con
            (EqualPatienceFrozen.sharePathOf A.par A.con γi
              A.x0 t) = lam) →
          (∃ i, A.x0 i ≠ 1 / (Fintype.card I : ℝ)) →
          ∀ i, Tendsto
            (fun t => EqualPatienceFrozen.sharePathOf A.par
              A.con γi A.x0 t i)
            atTop (𝓝 (1 / (Fintype.card I : ℝ))))
    ∧ (∀ γ : ℝ, 0 ≤ γ → ∀ i : I, 0 < A.x0 i →
        (∀ j, j ≠ i → A.par.βi j < A.par.βi i) →
        Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf A.par) A.x0 t i)
            atTop (𝓝 1)
          ∧ ∀ j, j ≠ i → Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1
                (OwnershipShareMap.weightsOf A.par) A.x0 t j)
              atTop (𝓝 0))
    ∧ (∀ γ lam : ℝ, 0 < γ → 0 ≤ lam → lam < 1 →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss
          ∧ ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf A.par) ss = ss
          ∧ ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ)
                / (1 + γ) ≤ ss i ∧ 0 < ss i)
    ∧ (∀ γ : ℝ, 0 ≤ γ → (∃ i j, A.par.βi i ≠ A.par.βi j) →
        ¬ ∃ x : I → ℝ, VotedOwnership.Simplex x
          ∧ (∀ i, 0 < x i)
          ∧ ConstrainedShares.stepK γ 1
              (OwnershipShareMap.weightsOf A.par) x = x)
    ∧ (∀ γi : ℝ, 0 ≤ γi → ∀ (w : I → ℝ) (i : I), A.x0 i = 0 →
        ∀ t, ConstrainedShares.pathK γi 1 (fun _ => w) A.x0 t i
          = 0)
    ∧ (∀ γi lam : ℝ, 0 < γi → 0 ≤ lam → lam < 1 → ∀ i : I,
        (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
          ≤ ConstrainedShares.stepK γi lam
            (OwnershipShareMap.weightsOf A.par) A.x0 i
        ∧ 0 < ConstrainedShares.stepK γi lam
            (OwnershipShareMap.weightsOf A.par) A.x0 i)
    ∧ (∀ (γi lam τ wmin wmax : ℝ), 0 ≤ γi → 0 ≤ lam → lam ≤ 1 →
        0 < τ → τ ≤ 1 →
        (∀ i, wmin ≤ OwnershipShareMap.weightsOf A.par i) →
        (∀ i, OwnershipShareMap.weightsOf A.par i ≤ wmax) →
        0 < wmin →
        ∃ xstar : I → ℝ, VotedOwnership.Simplex xstar
          ∧ LeviesAndInheritance.levySuccessor γi lam
              (OwnershipShareMap.weightsOf A.par) τ xstar = xstar
          ∧ ∀ i, τ / (Fintype.card I : ℝ) ≤ xstar i)
    ∧ (∀ (τ V γi lam : ℝ) (j : I), 0 ≤ τ → τ ≤ 1 → 0 < V →
        0 < γi → lam < 1 →
        (∑ _i : I, LeviesAndInheritance.grantPerCapita (I := I) τ V)
            = LeviesAndInheritance.levyRevenue τ V
          ∧ (A.x0 j = 0 →
              LeviesAndInheritance.levyStep τ A.x0 j * V
                = LeviesAndInheritance.grantPerCapita (I := I)
                  τ V))
    ∧ (∀ f : ℝ, (∀ i, f ≤ A.x0 i) →
        (∀ i, A.x0 i
            ≤ 1 - ((Fintype.card I : ℝ) - 1) * f)
          ∧ CaptureConcentration.herf A.x0
            ≤ 1 - ((Fintype.card I : ℝ) - 1) * f
          ∧ 1 / (Fintype.card I : ℝ)
            ≤ CaptureConcentration.herf A.x0)
    ∧ (∀ γ : ℝ, 0 ≤ γ → ∀ i : I, 0 < A.x0 i →
        (∀ j, j ≠ i → A.par.βi j < A.par.βi i) →
        Tendsto (fun t => CaptureConcentration.herf
          (UnequalPatienceComputeGE.sharePath γ 1
            (OwnershipShareMap.weightsOf A.par) A.x0 t))
          atTop (𝓝 1))
    ∧ (∀ (x : ℕ → I → ℝ) (f κcap q : ℝ),
        (∀ t i, 0 ≤ x t i) → (∀ t, ∑ i, x t i = 1) →
        (∀ t i, f ≤ x t i) → 0 < f → f ≤ κcap →
        0 ≤ q → q ≤ 1 →
        κcap ≤ q * ((Fintype.card I : ℝ) * min f κcap) →
        (∀ t i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights κcap (x t))
            q {i})
          ∧ ∀ t, (∀ i, ¬ VotingPower.Decisive (x t) q {i}) →
              CaptureConcentration.herf (x t) ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γi hγi
    have h := OwnershipShareMap.successor_simplex_floor A.par
      A.valid A.con A.lo_nonneg A.lo_le_one γi hγi A.x0
      A.x0_simplex
    exact ⟨h.1, h.2.1⟩
  · intro c hc hβeq γi lam hγi
    exact EqualPatienceFrozen.frozen_iff A.par hc hβeq γi lam
      hγi A.two_holders
  · intro c hc hβeq γi lam hγi hl0 hl1 hlam hmove
    exact (EqualPatienceFrozen.grant_moves_shares A.par hc hβeq
      A.con γi lam hγi hl0 hl1 A.x0 A.x0_simplex hlam
      hmove).2.1
  · intro γ hγ i hi hmax
    have h := UnequalPatienceLimit.limit_no_grant_unique_max
      A.par γ hγ A.patience_pos A.x0 A.x0_simplex i hi hmax
    exact ⟨h.2.2.1, h.2.1⟩
  · intro γ lam hγ hl0 hl1
    obtain ⟨ss, hss, hfix, -, -, -, hfloor⟩ :=
      UnequalPatienceLimit.limit_grant_interior A.par γ lam hγ
        hl0 hl1 A.patience_pos
    exact ⟨ss, hss, hfix, hfloor⟩
  · intro γ hγ hne
    exact (UnequalPatienceLimit.no_floor_no_interior A.par γ hγ
      A.patience_pos).1 hne
  · intro γi hγi w i hi t
    exact (ZeroCapitalExit.zero_absorbing_no_grant.{_, 0} γi hγi w
      A.x0 i hi).1 t
  · intro γi lam hγi hl0 hl1 i
    have h := ZeroCapitalExit.grant_exit_shares γi lam hγi hl0
      hl1 (OwnershipShareMap.weightsOf A.par) A.x0
      A.patience_pos A.x0_simplex.1 i
    exact ⟨h.1, h.2.1⟩
  · intro γi lam τ wmin wmax hγi hl0 hl1 hτ0 hτ1 hwmin hwmax
      hwminpos
    have h := LeviesAndInheritance.levy_interior_limit
      (γi := γi) (lam := lam) (τ := τ)
      (w := OwnershipShareMap.weightsOf A.par) (x0 := A.x0)
      (wmin := wmin) (wmax := wmax) hγi hl0 hl1 hτ0 hτ1 hwmin
      hwmax hwminpos A.x0_simplex
    exact h.2.2.1
  · intro τ V γi lam j hτ0 hτ1 hV hγi hl1
    have h := LeviesAndInheritance.levy_funds_grant (I := I)
      (τ := τ) (V := V) (γi := γi) (lam := lam) (x := A.x0)
      (j := j) hτ0 hτ1 hV A.x0_simplex hγi hl1
    exact ⟨h.1, h.2.2.2.1⟩
  · intro f hf
    exact ConcentrationBounds.floor_bounds_top (x := A.x0)
      (f := f) A.x0_simplex.1 A.x0_simplex.2 hf
  · intro γ hγ i hi hmax
    exact ConcentrationBounds.herf_tendsto_one A.par γ hγ
      A.patience_pos A.x0 A.x0_simplex i hi hmax
  · intro x f κcap q hx0 hx hf hf0 hfκ hq0 hq1 hcap
    exact ConcentrationBounds.cap_holds_pathwise_joined
      (x := x) (f := f) (κcap := κcap) (q := q) hx0 hx hf hf0
      hfκ hq0 hq1 hcap

#print axioms OwnershipCapstone.ownership_capstone

/-- Acceptance tests for Milestone 2: one evaluated witness leg
per stage 1257–1262, cited from each stage's non-vacuity
witness. Supplied/derived status per leg is in the stage
note. -/
theorem acceptance_tests_m2 :
    (OwnershipShareMap.shareSuccessor
        (OwnershipShareMap.witnessParamsOf 1)
        OwnershipShareMap.witnessConstitution (1 / 4)
        ![1 / 2, 1 / 2] = ![3 / 8, 5 / 8])
    ∧ (∀ t, EqualPatienceFrozen.sharePathOf
        EqualPatienceFrozen.witnessParams
        EqualPatienceFrozen.witnessConstitution (1 / 4)
        ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4])
    ∧ Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1)
    ∧ (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
        ![0, 1] 0 = 1 / 10)
    ∧ (LeviesAndInheritance.levySuccessor (1 / 4) 1
        ![1 / 2, 5 / 6] (1 / 4) ![1 / 4, 3 / 4]
        = ![1 / 4, 3 / 4])
    ∧ (CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25) := by
  obtain ⟨-, -, -, -, -, -, -, h1257, -, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  obtain ⟨-, -, -, -, -, -, h1258, -, -, -⟩ :=
    EqualPatienceFrozen.equal_patience_witness
  obtain ⟨-, -, h1259, -, -, -⟩ :=
    UnequalPatienceLimit.unequal_patience_witness
  obtain ⟨h1260, -, -, -⟩ := ZeroCapitalExit.zero_exit_witness
  obtain ⟨-, h1261, -, -, -, -, -, -⟩ :=
    LeviesAndInheritance.levy_witness
  obtain ⟨-, -, h1262, -, -, -⟩ :=
    ConcentrationBounds.concentration_witness
  exact ⟨h1257, h1258, h1259, h1260, h1261, h1262⟩

#print axioms OwnershipCapstone.acceptance_tests_m2

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE bundle.** The boundaries of Milestone 2, each
leg cited to its stage NEGATIVE: unidentified distribution
under equal patience, concentration under unequal patience,
absorbing zero, caps not bounding cash-flow concentration,
levy rate not voted or optimal, small levy not stopping
concentration, no exact Herfindahl recursion, limit not
identified from aggregates. -/
theorem boundaries_m2 :
    (∀ (par : ComputeEquilibriumParams I κ J) (c : ℝ), 0 < c →
      (∀ i, par.βi i = c) →
      ∀ (con : ComputeConstitutionalAmendments.Constitution),
        con.lo = 1 → ∀ γi lam : ℝ, 0 < γi → lam < 1 →
        {x : I → ℝ | VotedOwnership.Simplex x
            ∧ OwnershipShareMap.shareSuccessor par con γi x = x}
          = {x : I → ℝ | VotedOwnership.Simplex x})
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ : ℝ),
        0 ≤ γ → (∀ j, 0 < par.βi j) → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 → ∀ i : I, 0 < x0 i →
            (∀ j, j ≠ i → par.βi j < par.βi i) →
            ∀ q : ℝ, q < 1 → ∀ᶠ t in atTop,
              VotingPower.Decisive
                (UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t) q {i}
              ∧ q < CaptureConcentration.herf
                  (UnequalPatienceComputeGE.sharePath γ 1
                    (OwnershipShareMap.weightsOf par) x0 t))
    ∧ (∀ γi : ℝ, 0 ≤ γi → ∀ (w x0 : I → ℝ) (i : I),
        x0 i = 0 → ∀ t,
          ConstrainedShares.pathK γi 1 (fun _ => w) x0 t i = 0)
    ∧ ((1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0
        ∧ CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
          = 11 / 25
        ∧ ∀ i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i})
    ∧ (∀ γi lam : ℝ, 0 ≤ γi → 0 ≤ lam → lam ≤ 1 →
        ∀ (w x : I → ℝ), (∀ i, 0 < w i) →
          VotedOwnership.Simplex x →
          ∃ τ1 τ2 : ℝ, τ1 ≠ τ2 ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ 0 < τ2
            ∧ τ2 ≤ 1
            ∧ VotedOwnership.Simplex
                (LeviesAndInheritance.levySuccessor γi lam w τ1 x)
            ∧ VotedOwnership.Simplex
                (LeviesAndInheritance.levySuccessor γi lam w τ2 x))
    ∧ (∀ (a b B τ γi : ℝ) (x : Fin 2 → ℝ), 0 < a → a < b →
        1 / 2 < B → B < 1 → 0 < τ →
        τ ≤ (1 - B) * (b - a) / b → 0 ≤ γi →
        VotedOwnership.Simplex x →
        LeviesAndInheritance.levySuccessor γi 1 ![a, b] τ x = x →
        B ≤ x 1)
    ∧ (¬ ∃ G : ℝ → ℝ, ∀ sv x : Fin 2 → ℝ,
        CaptureConcentration.herf
            (ReciprocalOwnership.saveStep 1 sv x)
          = G (CaptureConcentration.herf x))
    ∧ ((2 / 3 : ℝ) ≠ 1 / 3
        ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
              (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) t 0)
            atTop (𝓝 (2 / 3))
        ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              (![5 / 6, 5 / 6, 1 / 2] : Fin 3 → ℝ)
              (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) t 0)
            atTop (𝓝 (1 / 3))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro par c hc hβeq con hlo γi lam hγi hl1
    exact (EqualPatienceFrozen.indeterminacy_dynamic par hc
      hβeq con hlo γi lam hγi hl1).2.1
  · intro par γ hγ hβ x0 hx0 i hi hmax q hq
    exact ConcentrationBounds.cap_breaks_joined par γ hγ hβ x0
      hx0 i hi hmax hq
  · intro γi hγi w x0 i hi t
    exact (ZeroCapitalExit.zero_absorbing_no_grant.{_, 0} γi hγi w x0
      i hi).1 t
  · have h := ConcentrationBounds.cap_bounds_vote_not_shares
    exact ⟨h.2.1, h.2.2.1, (h.1 0).2⟩
  · intro γi lam hγi hl0 hl1 w x hw hx
    obtain ⟨τ1, τ2, hne, h10, h11, h20, h21, hs1, hs2, -, -⟩ :=
      LeviesAndInheritance.levy_not_voted_not_optimal
        (γi := γi) (lam := lam) (w := w) (x := x) hγi hl0 hl1
        hw hx
    exact ⟨τ1, τ2, hne, h10, h11, h20, h21, hs1, hs2⟩
  · intro a b B τ γi x ha hab hB1 hB2 hτ0 hτle hγi hx hfix
    exact (LeviesAndInheritance.small_levy_concentration
      (I := Fin 2) (a := a) (b := b) (B := B) (τ := τ)
      (γi := γi) (x := x)
      ha hab hB1 hB2 hτ0 hτle hγi hx hfix).1
  · exact ConcentrationBounds.no_exact_herf_recursion
  · have h :=
      UnequalPatienceLimit.limit_not_identified_from_aggregates
    exact ⟨h.2.2.2.2, h.1, h.2.1⟩

#print axioms OwnershipCapstone.boundaries_m2

/-- The worked-example economy as an `OwnershipAssumptions`
instance: Stage 1257's witness parameters and constitution,
equal initial shares. -/
def witnessAssumptions : OwnershipAssumptions (I := Fin 2)
    (κ := Fin 1) (J := Fin 1) where
  par := OwnershipShareMap.witnessParamsOf 1
  con := OwnershipShareMap.witnessConstitution
  valid := OwnershipShareMap.witness_valid 1 (by norm_num)
  identification := by
    obtain ⟨-, -, -, -, -, hid, -, -, -, -, -⟩ :=
      OwnershipShareMap.share_map_witness
    exact hid
  patience_pos := fun i => by
    fin_cases i <;> norm_num [OwnershipShareMap.witnessParamsOf]
  lo_nonneg := by
    norm_num [OwnershipShareMap.witnessConstitution]
  lo_le_one := by
    norm_num [OwnershipShareMap.witnessConstitution]
  two_holders := ⟨0, 1, by decide⟩
  x0 := ![1 / 2, 1 / 2]
  x0_simplex := ⟨fun i => by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_two]⟩

#print axioms OwnershipCapstone.witnessAssumptions

/-- **Non-vacuity witness.** Every field of
`OwnershipAssumptions` holds at `witnessAssumptions` (by
construction, field by field above), the capstone applies,
and its successor, concentration, grant-interior and
grant-exit legs are evaluated: successor shares `(3/8, 5/8)`
at issuance `1/4`; the patient type's share tends to one at
full pro rata; a grant stationary point exists with floor
`1/20`; the grant-exit floor at `γi = 1/4`, `lam = 0` is
`1/10`. The equal-patience leg is exhibited at its own
parameter instance from Stage 1258's witness. -/
theorem worked_example_ownership :
    witnessAssumptions.par
        = OwnershipShareMap.witnessParamsOf 1
    ∧ witnessAssumptions.x0 = ![1 / 2, 1 / 2]
    ∧ VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor witnessAssumptions.par
          witnessAssumptions.con (1 / 4) witnessAssumptions.x0)
    ∧ OwnershipShareMap.shareSuccessor witnessAssumptions.par
          witnessAssumptions.con (1 / 4) witnessAssumptions.x0
        = ![3 / 8, 5 / 8]
    ∧ Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            (OwnershipShareMap.weightsOf witnessAssumptions.par)
            witnessAssumptions.x0 t 1) atTop (𝓝 1)
    ∧ (∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss
        ∧ ConstrainedShares.stepK (1 / 4) (1 / 2)
            (OwnershipShareMap.weightsOf witnessAssumptions.par)
            ss = ss
        ∧ ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i)
    ∧ (1 / 10 : ℝ) ≤ ConstrainedShares.stepK (1 / 4) 0
          (OwnershipShareMap.weightsOf witnessAssumptions.par)
          witnessAssumptions.x0 0
    ∧ (∀ t, EqualPatienceFrozen.sharePathOf
          EqualPatienceFrozen.witnessParams
          EqualPatienceFrozen.witnessConstitution (1 / 4)
          ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4]) := by
  have hcap := ownership_capstone witnessAssumptions
  have hsucc := (hcap.1 (1 / 4) (by norm_num)).1
  have hconc := (hcap.2.2.2.1 (1 / 4) (by norm_num) 1
    (by norm_num [witnessAssumptions]) (fun j hj => by
      fin_cases j
      · norm_num [witnessAssumptions,
          OwnershipShareMap.witnessParamsOf]
      · exact absurd rfl hj)).1
  obtain ⟨ss, hss, hfix, hfloor⟩ :=
    hcap.2.2.2.2.1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
  have hexit := (hcap.2.2.2.2.2.2.2.1 (1 / 4) 0 (by norm_num)
    (by norm_num) (by norm_num) 0).1
  obtain ⟨-, -, -, -, -, -, -, hsuccval, -, -, -⟩ :=
    OwnershipShareMap.share_map_witness
  obtain ⟨-, -, -, -, -, -, heq, -, -, -⟩ :=
    EqualPatienceFrozen.equal_patience_witness
  refine ⟨rfl, rfl, hsucc, ?_, hconc, ⟨ss, hss, hfix, ?_⟩, ?_,
    heq⟩
  · exact hsuccval
  · intro i
    have h := hfloor i
    norm_num [Fintype.card_fin] at h ⊢
    exact h
  · have h := hexit
    norm_num [Fintype.card_fin] at h ⊢
    exact h

#print axioms OwnershipCapstone.worked_example_ownership

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Regressions: Stage 1131 distribution-freedom form, Stage
1181 concentration form, interior stationary limit, Stage
1231 cap exhibit and Stage 1262 static bounds, recovered from
the capstone stages at specialisations. -/
theorem capstone_regressions :
    (∀ (par : ComputeEquilibriumParams I κ J) (c : ℝ), 0 < c →
      (∀ i, par.βi i = c) →
      ∀ (con : ComputeConstitutionalAmendments.Constitution),
        con.lo = 1 → ∀ γi : ℝ, 0 ≤ γi → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 →
          ∀ t, EqualPatienceFrozen.sharePathOf par con γi x0 t
            = x0)
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ : ℝ),
        0 ≤ γ → (∀ j, 0 < par.βi j) → ∀ x0 : I → ℝ,
          VotedOwnership.Simplex x0 → ∀ i : I, 0 < x0 i →
            (∀ j, j ≠ i → par.βi j < par.βi i) →
            Tendsto (fun t =>
                UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t i)
                atTop (𝓝 1))
    ∧ (∀ (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ),
        0 < γ → 0 ≤ lam → lam < 1 → (∀ j, 0 < par.βi j) →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss
          ∧ ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf par) ss = ss
          ∧ ∀ i, 0 < ss i)
    ∧ (DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
          ![3 / 5, 1 / 5, 1 / 5]
        ∧ ∀ i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i})
    ∧ (∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        1 / (Fintype.card I : ℝ)
          ≤ CaptureConcentration.herf x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro par c hc hβeq con hlo γi hγi x0 hx0 t
    exact (EqualPatienceFrozen.ge_regression.{_, _, _, 0} par
      hc hβeq con hlo γi hγi x0 hx0).1 t
  · intro par γ hγ hβ x0 hx0 i hi hmax
    exact (UnequalPatienceLimit.limit_no_grant_unique_max par γ
      hγ hβ x0 hx0 i hi hmax).2.2.1
  · intro par γ lam hγ hl0 hl1 hβ
    obtain ⟨ss, hss, hfix, -, -, -, hfloor⟩ :=
      UnequalPatienceLimit.limit_grant_interior par γ lam hγ
        hl0 hl1 hβ
    exact ⟨ss, hss, hfix, fun i => (hfloor i).2⟩
  · have h := ConcentrationBounds.cap_bounds_vote_not_shares
    exact ⟨(h.1 0).1, (h.1 0).2⟩
  · intro x hx0 hx
    exact (ConcentrationBounds.bounds_regressions (x := x) hx0
      hx).1

#print axioms OwnershipCapstone.capstone_regressions

end OwnershipCapstone

end
