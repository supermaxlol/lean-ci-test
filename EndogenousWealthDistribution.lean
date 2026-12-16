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
import StochasticOwnershipLimit
import UnequalPatienceComputeGE

/-!
# Endogenous wealth distribution (Stage 1352)

Milestone 8 (distribution and welfare), first stage. The
ownership milestone (Stages 1257-1263) proved the pieces of
distribution dynamics separately: one share successor (1257),
equal-patience freeze (1258), unequal-patience limit (1259, on
Stage 1181 drift), zero-capital exit (1260), levies and
inheritance (1261), concentration bounds (1262). Stage 1282
added the stochastic leg. None states the dynamics as one
object: a regime (issuance rate, pro-rata fraction, levy rate,
saving weights, initial split), its plain and levy paths,
wealth as share times aggregate value along them, and the
long-run distribution regime by regime. That join is this
stage. No new dynamics: plain path is Stage 1181 `sharePath`,
levy path Stage 1261 `levyPath`, successor Stage 1257
`shareSuccessor`, index Stage 1083 `herf` in 1262 form.

**Results.**

* `wealth_conservation`, `plainPath_conservation`: holdings at
  a simplex split sum to exactly aggregate value; along a
  regime's plain path the split stays on the simplex, positive
  shares stay positive (1181 `share_dynamics`), and aggregate
  wealth never moves. Dynamics redistributes a conserved total.
* `successor_floor_joined`: one Stage 1257 step stays on the
  simplex and floors every holder at the equal-part issuance
  floor, positive exactly when issuance is positive and the
  used rule is below full pro rata (1257, cited exact).
* `drift_direction`: above-mean patience strictly gains share
  at full pro rata; unequal patience admits no interior
  stationary split; interior stationarity holds exactly at
  equal patience (1181 composed).
* `concentration_limit_joined`, `tied_max_limit_joined`: full
  pro rata with a unique patience maximum sends the top share
  monotonically to one, others to zero at exact ratio rate
  `(β j / β i) ^ t`, index to one, every cap below one
  eventually exceeded (1259, 1262, 1181); tied maximum keeps
  the initial split inside the patient set (1259).
* `equal_patience_regime`: equal patience with low rule one
  freezes the joined path at the initial split at any issuance
  rate; the successor is bare issuance (1258).
* `grant_interior_limit_joined`: positive issuance with rule
  below full pro rata gives a unique interior stationary
  distribution, global convergence, patience order, issuance
  floor, and the Stage 1262 floor bound on top share and
  index. The rule decides vertex versus interior long run.
* `levy_path_floor_bounds`, `levy_incidence_signed`: a
  positive levy floors every holder at `τ / card I` from date
  one at any ranking and rule, bounding top share and index
  along the path (1261 + 1262); incidence is signed by
  position against the equal split, gaps contract by `1 - τ`,
  revenue exactly funds the equal grant (signs derived here
  from 1261 `levy_funds_grant`).
* `inheritance_joined`: division among `k` heirs beats
  patience exactly when `wmax < k * wmin`; dynasty share tends
  to zero there (1261, cited exact).
* `zero_exit_joined`: zero is absorbing without a grant; a
  grant floors a zero holder into positive ownership that
  persists, financed inside the conserved total (1260).
* `stochastic_joined`: realised-return map preserves the
  simplex, equal returns freeze shares, luck concentrates on
  every realised path (index `1 / 2` to `5 / 9`) while the
  expected split is frozen (1282).
* `long_run_distribution_characterisation`: four regimes in
  one statement — vertex limit, grant interior limit, floored
  levy stationary distribution (unique with convergence above
  the contraction threshold), equal-patience freeze. Each
  limit is the one its stage proved.

**NEGATIVE results.**

* `equal_start_unequal_patience_NEGATIVE`: equal initial
  shares `(1 / 2, 1 / 2)` at patience `(1 / 2, 5 / 6)` under
  full pro rata tend to `(0, 1)`, not to the equal start.
  Initial equality is not preserved by unequal patience.
* `small_levy_does_not_prevent_concentration_NEGATIVE`: levy
  `1 / 20`, the Stage 1261 threshold for bound `3 / 4`, at
  weights `(1 / 2, 5 / 6)`: a stationary distribution exists,
  everyone is floored at `1 / 40`, top share at least `3 / 4`
  (1261 existence composed with 1261 small-levy bound, which
  neither stage states together). A levy's existence is not
  deconcentration; its rate against the patience gap is.
* `floor_on_one_holder_NEGATIVE`: floor `1 / 4` on one of
  three holders admits `(1 / 4, 3 / 4, 0)`, top share above
  the all-holders bound `1 / 2`. The 1262 bound needs the
  floor at every holder, participation included.
* `levy_rate_not_selected_NEGATIVE`: distinct positive rates
  satisfy the same conclusions; the rate is not derived from
  voting or welfare (1261).

**Witness.** `witness_distribution`: patience `(1 / 2, 5 / 6)`,
equal start, issuance `1 / 4`; one step `(3 / 8, 5 / 8)`,
index `17 / 32` (the 1257 witness successor), limits zero and
one; `(3 / 4, 1 / 4)` index `5 / 8` within floor bound `3 / 4`;
levy `1 / 4` makes `(1 / 4, 3 / 4)` stationary, levy `1 / 20`
still admits stationary top share at least `3 / 4`; grant at
rule `1 / 2` floors a zero holder at `1 / 20`; holdings at
value `8` sum to `8`; luck index `1 / 2` to `5 / 9` both
states. All headline hypotheses discharged at numbers.

**Supplied:** the regime, aggregate value, constitution and
parameters in joined-successor legs, weight bounds in levy
legs, named sign/ranking/threshold conditions. **Derived:**
conservation along paths, drift direction, limits with index
limit, freeze, grant interior limit with floor bound, levy
path bounds, signed incidence, inheritance regime, zero exit
inside the conserved total, stochastic legs, four-regime
characterisation, NEGATIVEs.

**Built on.** Stage 1181 `UnequalPatienceComputeGE`
(`sharePath`, `share_dynamics`, `patient_concentration`,
`stationary_distribution`, `no_interior_stationary_unequal`,
`aggPatience`); 1257 `OwnershipShareMap` (`shareSuccessor`,
`weightsOf`, `successor_simplex_floor`, `share_map_witness`);
1258 `EqualPatienceFrozen` (`sharePathOf`, `frozen_lo_one`,
`successor_eq_issue`); 1259 `UnequalPatienceLimit`
(`limit_no_grant_unique_max`, `limit_no_grant_tied_max`,
`limit_grant_interior`, `patientSetOfW_nonempty`); 1260
`ZeroCapitalExit` (`holdings`, `zero_absorbing_no_grant`,
`grant_exit_shares`, `grant_exit_capital`); 1261
`LeviesAndInheritance` (`levyStep`, `levySuccessor`,
`levyPath`, `levy_interior_limit`, `levy_funds_grant`,
`small_levy_concentration`, `inheritance_division_limit`,
`levy_not_voted_not_optimal`, `levy_witness`); 1262
`ConcentrationBounds` (`floor_bounds_top`, `herf_tendsto_one`);
1282 `StochasticOwnershipLimit` (`returnStep`,
`share_map_stochastic_simplex`, `equal_returns_frozen`,
`luck_concentrates`, `expected_share_frozen`,
`floor_blocks_luck`). Draft 1297 is context only, not imported.

**Status: PARTIAL.** Joined on the ownership milestone's share
paths at constant regime parameters. The canonical-path gap
remains: paths are not identified with the share component of
a canonical equilibrium path (prices, funds, issuance rate and
retaken rule read off the equilibrium each date), inheritance
is Stage 1261's dynasty-share bound rather than generational
turnover of the holder set, and the stochastic leg is the
one-step realised-return map, not a process on the canonical
path with floors and levies active. Date-varying rates, rules
and levies are named open, as in the base stages.

**Not claimed.** No welfare ranking of distributions (Stage
1353), no derivation of rule, levy rate or patience, no
minimum participation derived rather than supplied as a floor
(Stage 1355), no number about a real economy.
-/

noncomputable section

namespace EndogenousWealthDistribution

open Finset Filter Topology
open scoped Classical
open DynamicComputeEquilibriumState

variable {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- Wealth holdings at a split: share times aggregate value.
Stage 1260 `holdings` in path form. -/
def wealthOf (x : I → ℝ) (V : ℝ) : I → ℝ :=
  fun i => x i * V

#print axioms EndogenousWealthDistribution.wealthOf

/-- A distribution regime: constant issuance rate, pro-rata
fraction and levy rate, saving weights, initial split on the
simplex. Each field on its own line with its own type.
Supplied; the theorems are properties of its paths. -/
structure Regime (I : Type*) [Fintype I] where
  gamma : ℝ
  lam : ℝ
  tau : ℝ
  weights : I → ℝ
  initial : I → ℝ
  gamma_nonneg : 0 ≤ gamma
  lam_nonneg : 0 ≤ lam
  lam_le_one : lam ≤ 1
  tau_nonneg : 0 ≤ tau
  tau_le_one : tau ≤ 1
  weights_pos : ∀ i, 0 < weights i
  initial_simplex : VotedOwnership.Simplex initial

#print axioms EndogenousWealthDistribution.Regime

/-- The plain distribution path of a regime: Stage 1181
`sharePath` at the regime parameters, no levy. -/
def plainPath (r : Regime I) : ℕ → I → ℝ :=
  UnequalPatienceComputeGE.sharePath r.gamma r.lam r.weights
    r.initial

#print axioms EndogenousWealthDistribution.plainPath

/-- The levy distribution path of a regime: Stage 1261
`levyPath` at the regime parameters. -/
def levyRegimePath (r : Regime I) : ℕ → I → ℝ :=
  LeviesAndInheritance.levyPath r.gamma r.lam r.weights r.tau
    r.initial

#print axioms EndogenousWealthDistribution.levyRegimePath

omit [DecidableEq I] [Nonempty I] in
/-- The plain path is Stage 1181 `sharePath` at the regime
parameters, by definition. -/
theorem plainPath_eq_sharePath (r : Regime I) :
    plainPath r = UnequalPatienceComputeGE.sharePath r.gamma
      r.lam r.weights r.initial :=
  rfl

#print axioms EndogenousWealthDistribution.plainPath_eq_sharePath

omit [DecidableEq I] [Nonempty I] in
/-- The levy regime path is Stage 1261 `levyPath` at the
regime parameters, by definition. -/
theorem levyRegimePath_eq_levyPath (r : Regime I) :
    levyRegimePath r = LeviesAndInheritance.levyPath r.gamma
      r.lam r.weights r.tau r.initial :=
  rfl

#print axioms EndogenousWealthDistribution.levyRegimePath_eq_levyPath

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- `wealthOf` is Stage 1260 `holdings`, holder by holder. -/
theorem wealthOf_eq_holdings (x : I → ℝ) (V : ℝ) (i : I) :
    wealthOf x V i = ZeroCapitalExit.holdings x V i :=
  rfl

#print axioms EndogenousWealthDistribution.wealthOf_eq_holdings

omit [DecidableEq I] [Nonempty I] in
/-- **Wealth conservation at a split.** Holdings at a simplex
split sum to exactly aggregate value, each between zero and
the whole at positive value. -/
theorem wealth_conservation {x : I → ℝ} {V : ℝ}
    (hx : VotedOwnership.Simplex x) (hV : 0 < V) :
    (∑ i, wealthOf x V i) = V
      ∧ ∀ i, 0 ≤ wealthOf x V i ∧ wealthOf x V i ≤ V := by
  constructor
  · unfold wealthOf
    rw [← Finset.sum_mul, hx.2, one_mul]
  · intro i
    unfold wealthOf
    refine ⟨mul_nonneg (hx.1 i) hV.le, ?_⟩
    have hi : x i ≤ 1 := by
      have h := Finset.single_le_sum (fun j _ => hx.1 j)
        (Finset.mem_univ i)
      rwa [hx.2] at h
    calc x i * V ≤ 1 * V :=
          mul_le_mul_of_nonneg_right hi hV.le
      _ = V := one_mul V

#print axioms EndogenousWealthDistribution.wealth_conservation

omit [DecidableEq I] in
/-- **Conservation along the plain path.** Simplex at every
date, positive shares stay positive (Stage 1181
`share_dynamics`), aggregate wealth constant along the path. -/
theorem plainPath_conservation (r : Regime I) (V : ℝ)
    (hV : 0 < V) :
    (∀ t, VotedOwnership.Simplex (plainPath r t))
      ∧ (∀ i, 0 < r.initial i → ∀ t, 0 < plainPath r t i)
      ∧ (∀ t i, plainPath r (t + 1) i
          = VotedOwnership.issue r.gamma r.lam
              (ConstrainedShares.saveStep r.weights
                (plainPath r t)) i)
      ∧ ∀ t, (∑ i, wealthOf (plainPath r t) V i) = V := by
  obtain ⟨hsimplex, hpos, hstep⟩ :=
    UnequalPatienceComputeGE.share_dynamics
      (γ := r.gamma) (lam := r.lam) (β := r.weights)
      (x0 := r.initial) r.gamma_nonneg r.lam_nonneg
      r.lam_le_one r.weights_pos r.initial_simplex
  refine ⟨hsimplex, hpos, hstep, fun t => ?_⟩
  exact (wealth_conservation (hsimplex t) hV).1

#print axioms EndogenousWealthDistribution.plainPath_conservation

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **One joined step floors every holder.** Stage 1257
`successor_simplex_floor` in exact form. -/
theorem successor_floor_joined
    (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor par c γi x)
      ∧ (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed c x)
            * γi / (Fintype.card I : ℝ) / (1 + γi)
          ≤ OwnershipShareMap.shareSuccessor par c γi x i)
      ∧ ((0 < (1 - GovernanceFeedbackAndAmendment.lamUsed c x)
            * γi / (Fintype.card I : ℝ) / (1 + γi))
        ↔ 0 < γi
          ∧ GovernanceFeedbackAndAmendment.lamUsed c x < 1)
      ∧ (0 < γi
          → GovernanceFeedbackAndAmendment.lamUsed c x < 1
          → ∀ i, 0
              < OwnershipShareMap.shareSuccessor par c γi x i) :=
  OwnershipShareMap.successor_simplex_floor par V c hlo0 hlo1
    γi hγi x hx

#print axioms EndogenousWealthDistribution.successor_floor_joined

omit [DecidableEq I] in
/-- **Drift direction.** Above-mean patience strictly gains at
full pro rata; unequal patience admits no interior stationary
split; interior stationarity exactly at equal patience.
Stages 1181 composed. -/
theorem drift_direction {γ : ℝ} {β x : I → ℝ}
    (hγ : 0 ≤ γ) (hβ : ∀ i, 0 < β i)
    (hx : VotedOwnership.Simplex x)
    (hxpos : ∀ i, 0 < x i) :
    (∀ i, UnequalPatienceComputeGE.aggPatience β x < β i
        → x i < ConstrainedShares.stepK γ 1 β x i)
      ∧ (∀ i j, β i ≠ β j
          → ConstrainedShares.stepK γ 1 β x ≠ x)
      ∧ (ConstrainedShares.stepK γ 1 β x = x
          ↔ ∀ i j, β i = β j) := by
  have hdrift :=
    UnequalPatienceComputeGE.no_interior_stationary_unequal
      (γ := γ) (β := β) (x := x) hγ hβ hx hxpos
  have hstat :=
    (UnequalPatienceComputeGE.stationary_distribution
      (γ := γ) (lam := 1) (β := β) (x := x) hγ (by norm_num)
      (le_refl 1) hβ hx).1 rfl hxpos
  exact ⟨hdrift.2, hdrift.1, hstat⟩

#print axioms EndogenousWealthDistribution.drift_direction

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Concentration limit, joined.** Unique patience maximum
at full pro rata: top share monotone to one, others to zero,
exact ratio rate, index to one, caps eventually exceeded.
Stages 1259, 1262 and 1181 composed. -/
theorem concentration_limit_joined
    (par : ComputeEquilibriumParams I κ J) (γ : ℝ)
    (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < par.βi j) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) (i : I)
    (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → par.βi j < par.βi i) :
    Monotone (fun t =>
        UnequalPatienceComputeGE.sharePath γ 1
          (OwnershipShareMap.weightsOf par) x0 t i)
      ∧ (∀ j, j ≠ i → Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t j)
          atTop (𝓝 0))
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i)
          atTop (𝓝 1)
      ∧ (∀ j t, UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t j
            / UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i
          = (par.βi j / par.βi i) ^ t * (x0 j / x0 i))
      ∧ Tendsto (fun t => CaptureConcentration.herf
            (UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t))
          atTop (𝓝 1)
      ∧ ∀ cap : ℝ, cap < 1 → ∃ t, cap
          < UnequalPatienceComputeGE.sharePath γ 1
              (OwnershipShareMap.weightsOf par) x0 t i := by
  obtain ⟨hmono, hvanish, hlim, hratio⟩ :=
    UnequalPatienceLimit.limit_no_grant_unique_max par γ hγ hβ
      x0 hx0 i hi0 hmax
  refine ⟨hmono, hvanish, hlim, hratio,
    ConcentrationBounds.herf_tendsto_one par γ hγ hβ x0 hx0 i
      hi0 hmax, fun cap hcap => ?_⟩
  exact (hlim.eventually (eventually_gt_nhds hcap)).exists

#print axioms EndogenousWealthDistribution.concentration_limit_joined

/-- **Tied maximum.** The limit keeps the initial split inside
the maximal-patience set and sends everyone else to zero.
Stage 1259 `limit_no_grant_tied_max` in exact form. -/
theorem tied_max_limit_joined (γ : ℝ) (hγ : 0 ≤ γ)
    (w x0 : I → ℝ) (hw : ∀ k, 0 < w k)
    (hx0 : VotedOwnership.Simplex x0)
    (hP : 0 < ∑ j ∈ UnequalPatienceLimit.patientSetOfW w, x0 j)
    (i : I) :
    (UnequalPatienceLimit.patientSetOfW w).Nonempty
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1 w x0 t i)
          atTop
          (𝓝 (if i ∈ UnequalPatienceLimit.patientSetOfW w then
            x0 i
              / ∑ j ∈ UnequalPatienceLimit.patientSetOfW w, x0 j
            else 0)) :=
  ⟨UnequalPatienceLimit.patientSetOfW_nonempty w,
    UnequalPatienceLimit.limit_no_grant_tied_max γ hγ w x0 hw
      hx0 hP i⟩

#print axioms EndogenousWealthDistribution.tied_max_limit_joined

omit [DecidableEq I] [Nonempty I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Equal patience regime.** Low rule one freezes the joined
path at the initial split; the successor is bare issuance.
Stage 1258 composed. -/
theorem equal_patience_regime
    (par : ComputeEquilibriumParams I κ J) {c : ℝ}
    (hc : 0 < c) (hβeq : ∀ i, par.βi i = c)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo : con.lo = 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x0 : I → ℝ)
    (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, EqualPatienceFrozen.sharePathOf par con γi x0 t = x0)
      ∧ OwnershipShareMap.shareSuccessor par con γi x0
          = VotedOwnership.issue γi
              (GovernanceFeedbackAndAmendment.lamUsed con x0)
              x0 :=
  ⟨EqualPatienceFrozen.frozen_lo_one par hc hβeq con hlo γi hγi
      x0 hx0,
    EqualPatienceFrozen.successor_eq_issue par hc hβeq con γi
      x0 hx0⟩

#print axioms EndogenousWealthDistribution.equal_patience_regime

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Grant regime: interior long-run distribution.** Unique
interior stationary split, global convergence, patience
order, issuance floor, Stage 1262 floor bound on top share
and index. Stages 1259 and 1262 composed. -/
theorem grant_interior_limit_joined
    (par : ComputeEquilibriumParams I κ J) (γ lam : ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ j, 0 < par.βi j) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss
      ∧ ConstrainedShares.stepK γ lam
            (OwnershipShareMap.weightsOf par) ss = ss
      ∧ (∀ x0 : I → ℝ, VotedOwnership.Simplex x0 → ∀ i,
          Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ lam
                (OwnershipShareMap.weightsOf par) x0 t i)
            atTop (𝓝 (ss i)))
      ∧ (∀ ss' : I → ℝ, VotedOwnership.Simplex ss'
          → ConstrainedShares.stepK γ lam
                (OwnershipShareMap.weightsOf par) ss' = ss'
          → ss' = ss)
      ∧ (∀ i j, par.βi i < par.βi j → ss i < ss j)
      ∧ (∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
            ≤ ss i ∧ 0 < ss i)
      ∧ (∀ i, ss i ≤ 1 - ((Fintype.card I : ℝ) - 1)
            * ((1 - lam) * γ / (Fintype.card I : ℝ)
              / (1 + γ)))
      ∧ CaptureConcentration.herf ss
          ≤ 1 - ((Fintype.card I : ℝ) - 1)
            * ((1 - lam) * γ / (Fintype.card I : ℝ)
              / (1 + γ))
      ∧ 1 / (Fintype.card I : ℝ)
          ≤ CaptureConcentration.herf ss := by
  obtain ⟨ss, hsimplex, hfix, hconv, huniq, horder, hfloor⟩ :=
    UnequalPatienceLimit.limit_grant_interior par γ lam hγ hl0
      hl1 hβ
  obtain ⟨htop, hherf, hherf_ge⟩ :=
    ConcentrationBounds.floor_bounds_top (I := I)
      hsimplex.1 hsimplex.2 (fun i => (hfloor i).1)
  exact ⟨ss, hsimplex, hfix, hconv, huniq, horder, hfloor,
    htop, hherf, hherf_ge⟩

#print axioms EndogenousWealthDistribution.grant_interior_limit_joined

/-- **Levy path floor bounds.** Positive levy floors every
holder at `τ / card I` from date one at any ranking and
rule, bounding top share and index along the path.
Stages 1261 and 1262 composed. -/
theorem levy_path_floor_bounds {γi lam τ : ℝ} {w x0 : I → ℝ}
    {wmin wmax : ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hwmin : ∀ i, wmin ≤ w i) (hwmax : ∀ i, w i ≤ wmax)
    (hwminpos : 0 < wmin) (hx0 : VotedOwnership.Simplex x0) :
    (∀ t, VotedOwnership.Simplex
        (LeviesAndInheritance.levyPath γi lam w τ x0 t))
      ∧ (∀ t i, τ / (Fintype.card I : ℝ)
          ≤ LeviesAndInheritance.levyPath γi lam w τ x0
              (t + 1) i)
      ∧ (∀ t i, LeviesAndInheritance.levyPath γi lam w τ x0
              (t + 1) i
            ≤ 1 - ((Fintype.card I : ℝ) - 1)
              * (τ / (Fintype.card I : ℝ)))
      ∧ (∀ t, CaptureConcentration.herf
            (LeviesAndInheritance.levyPath γi lam w τ x0
              (t + 1))
          ≤ 1 - ((Fintype.card I : ℝ) - 1)
            * (τ / (Fintype.card I : ℝ)))
      ∧ ∀ t, 1 / (Fintype.card I : ℝ)
          ≤ CaptureConcentration.herf
            (LeviesAndInheritance.levyPath γi lam w τ x0
              (t + 1)) := by
  obtain ⟨hsimplex, hfloor, -, -⟩ :=
    LeviesAndInheritance.levy_interior_limit
      (γi := γi) (lam := lam) (τ := τ) (w := w) (x0 := x0)
      (wmin := wmin) (wmax := wmax) hγi hl0 hl1 hτ0 hτ1 hwmin
      hwmax hwminpos hx0
  refine ⟨hsimplex, hfloor, fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · exact (ConcentrationBounds.floor_bounds_top (I := I)
      (hsimplex (t + 1)).1 (hsimplex (t + 1)).2
      (fun i => hfloor t i)).1
  · exact (ConcentrationBounds.floor_bounds_top (I := I)
      (hsimplex (t + 1)).1 (hsimplex (t + 1)).2
      (fun i => hfloor t i)).2.1
  · exact (ConcentrationBounds.floor_bounds_top (I := I)
      (hsimplex (t + 1)).1 (hsimplex (t + 1)).2
      (fun i => hfloor t i)).2.2

#print axioms EndogenousWealthDistribution.levy_path_floor_bounds

omit [DecidableEq I] in
/-- **Signed levy incidence.** Below-mean holders gain,
above-mean lose, gaps contract by `1 - τ`, revenue funds the
grant, zero holder receives the per-capita grant. Signs
derived here from Stage 1261 `levy_funds_grant`. -/
theorem levy_incidence_signed {τ V γi lam : ℝ} {x : I → ℝ}
    {j : I}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hV : 0 < V)
    (hx : VotedOwnership.Simplex x)
    (hγi : 0 < γi) (hl1 : lam < 1) :
    (∑ _i : I, LeviesAndInheritance.grantPerCapita (I := I) τ V)
        = LeviesAndInheritance.levyRevenue τ V
      ∧ (∑ i, LeviesAndInheritance.levyStep τ x i * V) = V
      ∧ (∀ i, x i < 1 / (Fintype.card I : ℝ)
          → x i < LeviesAndInheritance.levyStep τ x i)
      ∧ (∀ i, 1 / (Fintype.card I : ℝ) < x i
          → LeviesAndInheritance.levyStep τ x i < x i)
      ∧ (∀ i k, LeviesAndInheritance.levyStep τ x i
            - LeviesAndInheritance.levyStep τ x k
          = (1 - τ) * (x i - x k))
      ∧ (x j = 0
          → LeviesAndInheritance.levyStep τ x j * V
            = LeviesAndInheritance.grantPerCapita (I := I)
                τ V) := by
  obtain ⟨hfunds, hsum, hformula, hzero, hgap, -⟩ :=
    LeviesAndInheritance.levy_funds_grant
      (τ := τ) (V := V) (γi := γi) (lam := lam) (x := x)
      (j := j) hτ0.le hτ1 hV hx hγi hl1
  refine ⟨hfunds, hsum, fun i hi => ?_, fun i hi => ?_, hgap,
    hzero⟩
  · have h := hformula i
    have hpos : 0 < τ * (1 / (Fintype.card I : ℝ) - x i) :=
      mul_pos hτ0 (by linarith)
    linarith
  · have h := hformula i
    have hneg : τ * (1 / (Fintype.card I : ℝ) - x i) < 0 :=
      mul_neg_of_pos_of_neg hτ0 (by linarith)
    linarith

#print axioms EndogenousWealthDistribution.levy_incidence_signed

/-- **Inheritance division regime.** `wmax < k * wmin` sends a
dynasty share obeying the step bound to zero. Stage 1261
`inheritance_division_limit` in exact form. -/
theorem inheritance_joined {k wmin wmax : ℝ} {x : ℕ → ℝ}
    (hk : wmax < k * wmin) (hk2 : 2 ≤ k)
    (hwminpos : 0 < wmin) (hwmaxpos : 0 < wmax)
    (hx0 : 0 ≤ x 0)
    (hstep : ∀ t, x (t + 1) ≤ (wmax / (k * wmin)) * x t)
    (hxnn : ∀ t, 0 ≤ x t) :
    Tendsto x atTop (𝓝 0)
      ∧ Tendsto (Inheritance.divide k (x 0)) atTop (𝓝 0)
      ∧ ∀ (g s0 : ℝ) (n : ℕ), 1 + g ≠ 0
          → ControlInheritance.iter g 0 (1 / 2) s0 n = s0 :=
  LeviesAndInheritance.inheritance_division_limit
    (k := k) (wmin := wmin) (wmax := wmax) (x := x) hk hk2
    hwminpos hwmaxpos hx0 hstep hxnn

#print axioms EndogenousWealthDistribution.inheritance_joined

/-- **Zero exit inside the conserved total.** Zero absorbing
without a grant; grant floors a zero holder into positive
ownership that persists; holdings still sum to aggregate
capital. Stage 1260 composed. -/
theorem zero_exit_joined (γi lam : ℝ) (hγi : 0 < γi)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (κw x : I → ℝ) (hκw : ∀ j, 0 < κw j)
    (hx : VotedOwnership.Simplex x) (i : I) (hi : x i = 0)
    (K : ℝ) (hK : 0 < K) :
    (∀ t, ConstrainedShares.pathK γi 1 (fun _ => κw) x t i
        = 0)
      ∧ (1 - lam) * γi / (Fintype.card I : ℝ) / (1 + γi)
          ≤ ConstrainedShares.stepK γi lam κw x i
      ∧ 0 < ConstrainedShares.stepK γi lam κw x i
      ∧ (∀ t, 0 < ConstrainedShares.pathK γi 1 (fun _ => κw)
            (ConstrainedShares.stepK γi lam κw x) t i)
      ∧ 0 < ZeroCapitalExit.holdings
            (ConstrainedShares.stepK γi lam κw x) K i
      ∧ (∑ j, ZeroCapitalExit.holdings
            (ConstrainedShares.stepK γi lam κw x) K j) = K
      ∧ (∑ j ∈ Finset.univ \ {i}, ZeroCapitalExit.holdings
            (ConstrainedShares.stepK γi lam κw x) K j) < K := by
  obtain ⟨hfloor, hpos, hpersist⟩ :=
    ZeroCapitalExit.grant_exit_shares γi lam hγi hl0 hl1 κw x
      hκw hx.1 i
  obtain ⟨hhold, hsum, -, hothers⟩ :=
    ZeroCapitalExit.grant_exit_capital γi lam hγi hl0 hl1 κw x
      hκw hx i hi K hK
  exact ⟨(ZeroCapitalExit.zero_absorbing_no_grant.{_, 0} γi hγi.le κw
      x i hi).1,
    hfloor, hpos, hpersist, hhold, hsum, hothers⟩

#print axioms EndogenousWealthDistribution.zero_exit_joined

omit [DecidableEq I] [Nonempty I] in
/-- **Stochastic leg.** Return map preserves the simplex,
equal returns freeze shares, luck concentrates on every
realised path while the expected split is frozen.
Stage 1282 composed. -/
theorem stochastic_joined {R x : I → ℝ}
    (hR : ∀ i, 0 < R i) (hx : VotedOwnership.Simplex x)
    (hden : 0 < ∑ j, x j * R j) :
    VotedOwnership.Simplex
        (StochasticOwnershipLimit.returnStep R x)
      ∧ (∀ c : ℝ, 0 < c
          → StochasticOwnershipLimit.returnStep (fun _ => c) x
            = x)
      ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
      ∧ (∀ s : Fin 2, CaptureConcentration.herf
            (StochasticOwnershipLimit.returnStep
              (StochasticOwnershipLimit.luckReturns s)
              StochasticOwnershipLimit.luckStart) = 5 / 9
          ∧ 1 / 2 < CaptureConcentration.herf
              (StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns s)
                StochasticOwnershipLimit.luckStart)
          ∧ ∃ i : Fin 2,
              StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns s)
                  StochasticOwnershipLimit.luckStart i
                = 2 / 3)
      ∧ (fun i => (1 / 2 : ℝ)
            * StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns 0)
                StochasticOwnershipLimit.luckStart i
            + (1 / 2 : ℝ)
              * StochasticOwnershipLimit.returnStep
                  (StochasticOwnershipLimit.luckReturns 1)
                  StochasticOwnershipLimit.luckStart i)
          = StochasticOwnershipLimit.luckStart
      ∧ ∀ f : ℝ, 1 / 3 < f → ∀ s : Fin 2,
          ¬ ∀ i : Fin 2, f
            ≤ StochasticOwnershipLimit.returnStep
                (StochasticOwnershipLimit.luckReturns s)
                StochasticOwnershipLimit.luckStart i := by
  obtain ⟨hstart, hluck⟩ :=
    StochasticOwnershipLimit.luck_concentrates
  exact ⟨StochasticOwnershipLimit.share_map_stochastic_simplex
        (R := R) (x := x) hR hx hden,
    fun c hc => StochasticOwnershipLimit.equal_returns_frozen
      (c := c) (x := x) hc hx,
    hstart, hluck,
    StochasticOwnershipLimit.expected_share_frozen.1,
    fun f hf => StochasticOwnershipLimit.floor_blocks_luck
      (f := f) hf⟩

#print axioms EndogenousWealthDistribution.stochastic_joined

omit [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Long-run distribution characterisation.** Four regimes
in one statement: vertex limit, grant interior limit, floored
levy stationary distribution with contraction-threshold
uniqueness, equal-patience freeze. Each limit as proved by
its stage; no regime's limit claimed for another. -/
theorem long_run_distribution_characterisation
    (par : ComputeEquilibriumParams I κ J)
    (con : ComputeConstitutionalAmendments.Constitution)
    (γ lam τ : ℝ) (x0 : I → ℝ) (i : I)
    (hx0 : VotedOwnership.Simplex x0)
    (hβ : ∀ j, 0 < par.βi j) :
    ((0 ≤ γ → 0 < x0 i
        → (∀ j, j ≠ i → par.βi j < par.βi i)
        → Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1
                (OwnershipShareMap.weightsOf par) x0 t i)
            atTop (𝓝 1)
          ∧ (∀ j, j ≠ i → Tendsto (fun t =>
                UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t j)
              atTop (𝓝 0))
          ∧ Tendsto (fun t => CaptureConcentration.herf
                (UnequalPatienceComputeGE.sharePath γ 1
                  (OwnershipShareMap.weightsOf par) x0 t))
              atTop (𝓝 1))
      ∧ (0 < γ → 0 ≤ lam → lam < 1
          → ∃ ss : I → ℝ, VotedOwnership.Simplex ss
              ∧ ConstrainedShares.stepK γ lam
                    (OwnershipShareMap.weightsOf par) ss = ss
              ∧ (∀ y0 : I → ℝ, VotedOwnership.Simplex y0
                  → ∀ k, Tendsto (fun t =>
                        UnequalPatienceComputeGE.sharePath
                          γ lam
                          (OwnershipShareMap.weightsOf par)
                          y0 t k)
                      atTop (𝓝 (ss k)))
              ∧ (∀ i j, par.βi i < par.βi j → ss i < ss j)
              ∧ ∀ k, (1 - lam) * γ / (Fintype.card I : ℝ)
                    / (1 + γ) ≤ ss k ∧ 0 < ss k)
      ∧ (∀ wmin wmax : ℝ, 0 ≤ γ → 0 ≤ lam → lam ≤ 1
          → 0 < τ → τ ≤ 1
          → (∀ k, wmin ≤ OwnershipShareMap.weightsOf par k)
          → (∀ k, OwnershipShareMap.weightsOf par k ≤ wmax)
          → 0 < wmin
          → (∀ t, VotedOwnership.Simplex
                (LeviesAndInheritance.levyPath γ lam
                  (OwnershipShareMap.weightsOf par) τ x0 t))
              ∧ (∀ t k, τ / (Fintype.card I : ℝ)
                  ≤ LeviesAndInheritance.levyPath γ lam
                      (OwnershipShareMap.weightsOf par) τ x0
                      (t + 1) k)
              ∧ (∃ xstar, VotedOwnership.Simplex xstar
                  ∧ LeviesAndInheritance.levySuccessor γ lam
                        (OwnershipShareMap.weightsOf par) τ
                        xstar = xstar
                  ∧ ∀ k, τ / (Fintype.card I : ℝ) ≤ xstar k)
              ∧ ((1 - τ) * (wmax / wmin
                    + (Fintype.card I : ℝ) * wmax ^ 2
                      / wmin ^ 2) < 1
                  → ∃! xstar, VotedOwnership.Simplex xstar
                      ∧ LeviesAndInheritance.levySuccessor
                            γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ xstar = xstar
                      ∧ Tendsto
                          (LeviesAndInheritance.levyPath γ lam
                            (OwnershipShareMap.weightsOf par)
                            τ x0)
                          atTop (𝓝 xstar)))
      ∧ ∀ c : ℝ, 0 < c → (∀ k, par.βi k = c)
          → con.lo = 1 → 0 ≤ γ
          → ∀ t, EqualPatienceFrozen.sharePathOf par con γ
              x0 t = x0) := by
  refine ⟨fun hγ hi0 hmax => ?_, fun hγ hl0 hl1 => ?_,
    fun wmin wmax hγ hl0 hl1 hτ0 hτ1 hwmin hwmax hwminpos =>
      ?_,
    fun c hc hβeq hlo hγ =>
      EqualPatienceFrozen.frozen_lo_one par hc hβeq con hlo γ
        hγ x0 hx0⟩
  · obtain ⟨-, hvanish, hlim, -⟩ :=
      UnequalPatienceLimit.limit_no_grant_unique_max par γ hγ
        hβ x0 hx0 i hi0 hmax
    exact ⟨hlim, hvanish,
      ConcentrationBounds.herf_tendsto_one par γ hγ hβ x0 hx0
        i hi0 hmax⟩
  · obtain ⟨ss, hsimplex, hfix, hconv, -, horder, hfloor⟩ :=
      UnequalPatienceLimit.limit_grant_interior par γ lam hγ
        hl0 hl1 hβ
    exact ⟨ss, hsimplex, hfix, hconv, horder, hfloor⟩
  · exact LeviesAndInheritance.levy_interior_limit
      (γi := γ) (lam := lam) (τ := τ)
      (w := OwnershipShareMap.weightsOf par) (x0 := x0)
      (wmin := wmin) (wmax := wmax) hγ hl0 hl1 hτ0 hτ1 hwmin
      hwmax hwminpos hx0

#print axioms EndogenousWealthDistribution.long_run_distribution_characterisation

/-- **NEGATIVE: equal initial shares do not imply an equal
limit.** Patience `(1 / 2, 5 / 6)`, equal start, full pro
rata: shares tend to `(0, 1)`, and the top share does not
tend to `1 / 2`. Stage 1181 at the exhibit, non-limit by
uniqueness of limits. -/
theorem equal_start_unequal_patience_NEGATIVE :
    Monotone (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
          atTop (𝓝 0)
      ∧ ¬ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 (1 / 2)) := by
  have hsimplex : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hmax : ∀ j : Fin 2, j ≠ 1
      → (![1 / 2, 5 / 6] : Fin 2 → ℝ) j
        < (![1 / 2, 5 / 6] : Fin 2 → ℝ) 1 := by
    intro j hj
    fin_cases j
    · norm_num
    · exact absurd rfl hj
  obtain ⟨hmono, hvanish, hlim⟩ :=
    UnequalPatienceComputeGE.patient_concentration
      (γ := (1 / 4 : ℝ)) (β := ![1 / 2, 5 / 6])
      (x0 := ![1 / 2, 1 / 2]) (i := (1 : Fin 2))
      (by norm_num)
      (fun j => by fin_cases j <;> norm_num) hsimplex
      (by norm_num) hmax
  refine ⟨hmono, hlim, hvanish 0 (by norm_num), fun hhalf => ?_⟩
  have huniq := tendsto_nhds_unique hlim hhalf
  norm_num at huniq

#print axioms EndogenousWealthDistribution.equal_start_unequal_patience_NEGATIVE

/-- **NEGATIVE: a small positive levy does not prevent
concentration.** Levy `1 / 20` at weights `(1 / 2, 5 / 6)`,
full pro rata: stationary distribution exists, everyone
floored at `1 / 40`, top share at least `3 / 4`. Stage 1261
existence composed with its small-levy bound. -/
theorem small_levy_does_not_prevent_concentration_NEGATIVE :
    ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x
      ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
            ![1 / 2, 5 / 6] (1 / 20) x = x
      ∧ (∀ i, (1 / 40 : ℝ) ≤ x i)
      ∧ (3 / 4 : ℝ) ≤ x 1 := by
  have hsimplex : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  obtain ⟨-, -, ⟨xstar, hxsimplex, hxfix, hxfloor⟩, -⟩ :=
    LeviesAndInheritance.levy_interior_limit
      (γi := (1 / 4 : ℝ)) (lam := (1 : ℝ)) (τ := (1 / 20 : ℝ))
      (w := ![1 / 2, 5 / 6]) (x0 := ![1 / 2, 1 / 2])
      (wmin := (1 / 2 : ℝ)) (wmax := (5 / 6 : ℝ))
      (by norm_num) (by norm_num) (le_refl 1) (by norm_num)
      (by norm_num)
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
      (by norm_num) hsimplex
  have htop : (3 / 4 : ℝ) ≤ xstar 1 :=
    (LeviesAndInheritance.small_levy_concentration
      (I := Fin 2) (a := (1 / 2 : ℝ)) (b := (5 / 6 : ℝ))
      (B := (3 / 4 : ℝ)) (τ := (1 / 20 : ℝ))
      (γi := (1 / 4 : ℝ)) (x := xstar)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hxsimplex
      hxfix).1
  refine ⟨xstar, hxsimplex, hxfix, fun i => ?_, htop⟩
  have h := hxfloor i
  norm_num [Fintype.card_fin] at h
  exact h

#print axioms EndogenousWealthDistribution.small_levy_does_not_prevent_concentration_NEGATIVE

/-- **NEGATIVE: a floor on one holder does not bound the top
share without participation by everyone.** Split
`(1 / 4, 3 / 4, 0)` respects a `1 / 4` floor on holder zero
and exceeds the all-holders bound `1 / 2`. Direct exhibit. -/
theorem floor_on_one_holder_NEGATIVE :
    ∃ x : Fin 3 → ℝ, VotedOwnership.Simplex x
      ∧ (1 / 4 : ℝ) ≤ x 0
      ∧ x 2 = 0
      ∧ (3 / 4 : ℝ) ≤ x 1
      ∧ ¬ ∀ i, x i ≤ 1 - ((3 : ℝ) - 1) * (1 / 4) := by
  refine ⟨![1 / 4, 3 / 4, 0],
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_three]⟩,
    by norm_num, by norm_num, by norm_num, fun hall => ?_⟩
  have h := hall 1
  norm_num at h

#print axioms EndogenousWealthDistribution.floor_on_one_holder_NEGATIVE

omit [DecidableEq I] in
/-- **NEGATIVE: the levy rate is not selected by the model.**
Distinct positive rates satisfy the same conclusions.
Stage 1261 `levy_not_voted_not_optimal` in exact form. -/
theorem levy_rate_not_selected_NEGATIVE {γi lam : ℝ}
    {w x : I → ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hw : ∀ i, 0 < w i) (hx : VotedOwnership.Simplex x) :
    ∃ τ1 τ2 : ℝ, τ1 ≠ τ2 ∧ 0 < τ1 ∧ τ1 ≤ 1 ∧ 0 < τ2
      ∧ τ2 ≤ 1
      ∧ VotedOwnership.Simplex
          (LeviesAndInheritance.levySuccessor γi lam w τ1 x)
      ∧ VotedOwnership.Simplex
          (LeviesAndInheritance.levySuccessor γi lam w τ2 x)
      ∧ (∀ i, τ1 / (Fintype.card I : ℝ)
          ≤ LeviesAndInheritance.levySuccessor γi lam w τ1 x i)
      ∧ ∀ i, τ2 / (Fintype.card I : ℝ)
          ≤ LeviesAndInheritance.levySuccessor γi lam w τ2 x i :=
  LeviesAndInheritance.levy_not_voted_not_optimal
    (γi := γi) (lam := lam) (w := w) (x := x) hγi hl0 hl1 hw
    hx

#print axioms EndogenousWealthDistribution.levy_rate_not_selected_NEGATIVE

/-- **Non-vacuity witness.** Patience `(1 / 2, 5 / 6)`, equal
start, issuance `1 / 4`: one step `(3 / 8, 5 / 8)`, limits
zero and one, floor bound, stationary levy splits at rates
`1 / 4` and `1 / 20`, grant floor `1 / 20`, holdings sum,
luck index `1 / 2` to `5 / 9`. Hypotheses discharged at
numbers; nothing above is vacuous. -/
theorem witness_distribution :
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      ∧ UnequalPatienceComputeGE.sharePath (1 / 4) 1
            ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] 1
          = ![3 / 8, 5 / 8]
      ∧ CaptureConcentration.herf (![3 / 8, 5 / 8] : Fin 2 → ℝ)
          = 17 / 32
      ∧ OwnershipShareMap.shareSuccessor
            (OwnershipShareMap.witnessParamsOf 1)
            OwnershipShareMap.witnessConstitution (1 / 4)
            ![1 / 2, 1 / 2]
          = ![3 / 8, 5 / 8]
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 1)
          atTop (𝓝 1)
      ∧ Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath (1 / 4) 1
              ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] t 0)
          atTop (𝓝 0)
      ∧ CaptureConcentration.herf (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          = 5 / 8
      ∧ CaptureConcentration.herf (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          ≤ 3 / 4
      ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
            ![1 / 2, 5 / 6] (1 / 4) ![1 / 4, 3 / 4]
          = ![1 / 4, 3 / 4]
      ∧ (∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x
          ∧ LeviesAndInheritance.levySuccessor (1 / 4) 1
                ![1 / 2, 5 / 6] (1 / 20) x = x
          ∧ (∀ i, (1 / 40 : ℝ) ≤ x i)
          ∧ (3 / 4 : ℝ) ≤ x 1)
      ∧ (1 - 1 / 2 : ℝ) * (1 / 4) / (Fintype.card (Fin 2) : ℝ)
            / (1 + 1 / 4) = 1 / 20
      ∧ 0 < ConstrainedShares.stepK (1 / 4) (1 / 2)
            ![1 / 2, 5 / 6] ![0, 1] 0
      ∧ (∑ i, wealthOf (![3 / 4, 1 / 4] : Fin 2 → ℝ) 8 i) = 8
      ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2
      ∧ ∀ s : Fin 2, CaptureConcentration.herf
            (StochasticOwnershipLimit.returnStep
              (StochasticOwnershipLimit.luckReturns s)
              StochasticOwnershipLimit.luckStart) = 5 / 9 := by
  have hsimplex : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hstep : UnequalPatienceComputeGE.sharePath (1 / 4) 1
        ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] 1
      = ![3 / 8, 5 / 8] := by
    have h := (UnequalPatienceComputeGE.share_dynamics
      (γ := (1 / 4 : ℝ)) (lam := (1 : ℝ))
      (β := ![1 / 2, 5 / 6]) (x0 := ![1 / 2, 1 / 2])
      (by norm_num) (by norm_num) (le_refl 1)
      (fun j => by fin_cases j <;> norm_num) hsimplex).2.2 0
    simp only [zero_add] at h
    have h0 : UnequalPatienceComputeGE.sharePath (1 / 4) 1
          ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] 0
        = ![1 / 2, 1 / 2] := rfl
    funext i
    rw [h i, VotedOwnership.issue_one (1 / 4) _ (by norm_num), h0]
    fin_cases i <;>
      norm_num [ConstrainedShares.saveStep, Fin.sum_univ_two]
  have hfloorbound : CaptureConcentration.herf
        (![3 / 4, 1 / 4] : Fin 2 → ℝ) ≤ 3 / 4 := by
    have h := (ConcentrationBounds.floor_bounds_top
      (I := Fin 2)
      (x := ![3 / 4, 1 / 4]) (f := (1 / 4 : ℝ))
      (fun i => by fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two])
      (fun i => by fin_cases i <;> norm_num)).2.1
    norm_num [Fintype.card_fin] at h
    exact h
  have hgrant : 0 < ConstrainedShares.stepK (1 / 4) (1 / 2)
      ![1 / 2, 5 / 6] ![0, 1] 0 :=
    (ZeroCapitalExit.grant_exit_shares (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
      ![1 / 2, 5 / 6] ![0, 1]
      (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num) 0).2.1
  obtain ⟨-, hluck⟩ := StochasticOwnershipLimit.luck_concentrates
  refine ⟨hsimplex, hstep,
    by norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
    OwnershipShareMap.share_map_witness.2.2.2.2.2.2.2.1,
    equal_start_unequal_patience_NEGATIVE.2.1,
    equal_start_unequal_patience_NEGATIVE.2.2.1,
    by norm_num [CaptureConcentration.herf, Fin.sum_univ_two],
    hfloorbound,
    LeviesAndInheritance.levy_witness.2.1,
    small_levy_does_not_prevent_concentration_NEGATIVE,
    by norm_num [Fintype.card_fin],
    hgrant,
    by norm_num [wealthOf, Fin.sum_univ_two],
    StochasticOwnershipLimit.luck_concentrates.1,
    fun s => (hluck s).1⟩

#print axioms EndogenousWealthDistribution.witness_distribution


/-- **Headline witness.** The long run characterisation applied
at patience one half and five sixths. The start is equal. The
patient holder tends to share one. The other tends to zero. -/
theorem long_run_distribution_characterisation_witness :
    Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath (1 / 4) 1
            (OwnershipShareMap.weightsOf
              (OwnershipShareMap.witnessParamsOf 1))
            ![1 / 2, 1 / 2] t 1)
        atTop (𝓝 1) ∧
      ∀ j : Fin 2, j ≠ 1 →
        Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath (1 / 4) 1
                (OwnershipShareMap.weightsOf
                  (OwnershipShareMap.witnessParamsOf 1))
                ![1 / 2, 1 / 2] t j)
            atTop (𝓝 0) := by
  have hx0 : VotedOwnership.Simplex
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    refine ⟨fun j => by fin_cases j <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  have hβ : ∀ j : Fin 2,
      0 < (OwnershipShareMap.witnessParamsOf 1).βi j := by
    intro j
    fin_cases j <;>
      norm_num [OwnershipShareMap.witnessParamsOf]
  have h := long_run_distribution_characterisation
    (OwnershipShareMap.witnessParamsOf 1)
    OwnershipShareMap.witnessConstitution (1 / 4) (1 / 2) (1 / 4)
    ![1 / 2, 1 / 2] 1 hx0 hβ
  have hleg := h.1 (by norm_num) (by norm_num) (by
    intro j hj
    fin_cases j
    · norm_num [OwnershipShareMap.witnessParamsOf]
    · exact absurd rfl hj)
  exact ⟨hleg.1, hleg.2.1⟩

#print axioms EndogenousWealthDistribution.long_run_distribution_characterisation_witness

end EndogenousWealthDistribution

end
