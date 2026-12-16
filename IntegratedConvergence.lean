/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryIntegratedPath
import ComputeTransitionStability
import RamseyConverge

/-!
# Integrated convergence (Stage 1274)

**Route chosen: the reduced one-dimensional map.** Eliminating the
compute quantity through the derived selection and the compute stock
through funding closure leaves goods capital following
`K' = reducedMap par alloc K = (1 - par.δ) * K + alloc K`, where
`alloc` is the dated allocation rule the selection implements. The
two-dimensional log-gap contraction was rejected as the headline
route: Stage 1185's goods leg is a full-depreciation leg and cannot
be bound to the Stage 1273 tuple without exactly the reduced-map
identification made here. Monotonicity, diagonal crossing and
continuity of the reduced map are **not** proved at general
parameters anywhere in the base; they are named basin clauses, and
the sub-region where they hold is the basin. That is the honest
content of this stage.

**Supplied:** a Stage 1273 stationary point, a derived-clearing path
in the Stage 1254 domain under the Stage 1255 regime, the allocation
rule, and the basin clauses — reduced-map regularity, a common gap
contraction rate for the non-goods components, and eventual
constancy of constitution and access. **Derived:** convergence of
every projection component to the stationary projection, a geometric
rate, and identification of any convergent limit.

* `integrated_converges` (headline): goods capital converges by
  Stage 999 `RamseyConverge.converge`; compute stock, shares, hours,
  serviceable slice, cash, reserve and derived labour converge by
  the basin gap contraction; constitution and access are eventually
  constant. Cash and reserve are included only because the basin
  contraction is assumed for them — without it only boundedness
  would follow, and no drift claim is made either way.
* `convergence_rate`: the goods gap is bounded by `q ^ t` times the
  initial gap under the basin contraction clause; the decoupled leg
  rates are cited — Stage 1185 `goods_log_gap` at rate `α` and
  Stage 1162 `gap_multiplier` at multiplier `1 - δc - γ`. No coupled
  rate beyond the common basin rate is claimed.
* `limit_identified`: any convergent reduced path with positive
  limit limits at a fixed point of the reduced map, and under the
  crossing clauses that fixed point is the stationary stock —
  identification without convergence, kept separate as in Stage
  1245.
* `clearing_not_convergence_integrated` (NEGATIVE): Stage 1185
  `clearing_not_stability` transported — at gain `γ = 2 - δc` every
  date's stock-flow recursion holds and the path is an exact
  two-cycle; and Stage 1254 `domain_not_attracting`'s boundary leg.
  The basin clauses are therefore necessary in exhibited form.
* `convergence_regressions`: the full-depreciation log leg recovers
  Stage 1131 `converges`; decoupled legs recover Stage 1185
  `stability_region`. Stage 1016 `integrated_converge` is the
  constant-saving-share pattern this stage parallels; it is not
  identified with this economy and not restated.
* `convergence_witness` (non-vacuity): the Stage 1273 stationary
  instance with the constant path, constant allocation
  `alloc = par.δ`, and rate `q = 1 - par.δ` satisfies every basin
  clause, with first reduced iterate computed. Nothing is proved
  vacuously.

**Built on.** Stage 1273 (`StationaryIntegrated`, `projState`,
`stationary_witness`), Stage 1256 (`Step'`, `equilibrium_witness`
through 1273), Stage 1255 (`DerivedSelection`, `DerivedRegime`),
Stage 1254 (`InvariantStates`, `domain_not_attracting`), Stage 999
(`RamseyConverge.converge`), Stage 1185 (`convergence`,
`goods_log_gap`, `stability_region`, `clearing_not_stability`),
Stage 1162 (`gap_multiplier`), Stage 1131 (`converges`).

**Status: PARTIAL.** Convergence to the Stage 1273 stationary
projection from the named basin, with rate and limit identification.
**Not claimed:** that the basin is the whole domain, that reduced-map
monotonicity or crossing holds at general parameters, convergence of
compute quantity or output (their continuity in `(K, L)` through the
derived selection is not landed), share limits beyond the basin
contraction (Milestone 2 regime results are not joined here), or
governance convergence beyond eventual constancy as a basin clause.
-/

noncomputable section

namespace IntegratedConvergence

open Filter Topology
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence
open StationaryIntegratedPath

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The reduced goods-capital map: undepreciated stock plus the
allocation the derived selection implements at that stock. The
compute quantity and compute stock are eliminated before this map
is formed (Stages 1255, 1251); what remains is one-dimensional. -/
def reducedMap (par : ComputeEquilibriumParams I κ J)
    (alloc : ℝ → ℝ) (K : ℝ) : ℝ :=
  (1 - par.δ) * K + alloc K

#print axioms IntegratedConvergence.reducedMap

/-- **Gap contraction implies convergence**, at geometric rate.
The engine for every non-goods projection component. -/
theorem gap_tendsto {v : ℕ → ℝ} {L q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1)
    (hgap : ∀ t, |v (t + 1) - L| ≤ q * |v t - L|) :
    Tendsto v atTop (𝓝 L) ∧
      ∀ t, |v t - L| ≤ q ^ t * |v 0 - L| := by
  have hbound : ∀ t, |v t - L| ≤ q ^ t * |v 0 - L| := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      calc |v (n + 1) - L| ≤ q * |v n - L| := hgap n
        _ ≤ q * (q ^ n * |v 0 - L|) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * |v 0 - L| := by rw [pow_succ]; ring
  refine ⟨?_, hbound⟩
  have hlim : Tendsto (fun t => q ^ t * |v 0 - L|) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      |v 0 - L|
    simpa using h
  have hsub : Tendsto (fun t => v t - L) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun t => by rw [Real.norm_eq_abs]; exact hbound t) hlim
  have := hsub.add (tendsto_const_nhds (x := L))
  simpa using this

#print axioms IntegratedConvergence.gap_tendsto

/-- **The basin.** A derived-clearing path in the domain whose goods
stock follows the reduced map, with the regularity clauses the
convergence proof consumes, each named on its own line: reduced-map
monotonicity, diagonal crossing both ways, continuity, a common gap
contraction rate for the remaining projection components, and
eventual constancy of constitution and access. Adequacy and regime
persistence enter through domain membership and the per-date regime;
return equalisation is not a clause (Stage 1254). -/
structure Basin (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b) where
  state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J
  sel : ℕ → DerivedSelection J
  alloc : ℝ → ℝ
  q : ℝ
  inDomain : ∀ t, state t ∈
    InvariantDomainAndTruncation.InvariantStates par menu b
  regime : ∀ t, DerivedRegime par b (state t) (sel t)
  step : ∀ t, Step' par (sel t) (state t) (state (t + 1))
  reduced : ∀ t, (state (t + 1)).K
    = reducedMap par alloc (state t).K
  alloc_fix : alloc st.sStar.K = par.δ * st.sStar.K
  map_mono : ∀ a b : ℝ, 0 < a → a ≤ b →
    reducedMap par alloc a ≤ reducedMap par alloc b
  map_up : ∀ K : ℝ, 0 < K → K < st.sStar.K →
    K < reducedMap par alloc K
  map_down : ∀ K : ℝ, st.sStar.K < K →
    reducedMap par alloc K < K
  map_cont : ∀ K : ℝ, 0 < K →
    ContinuousAt (reducedMap par alloc) K
  map_contract : ∀ K : ℝ, 0 < K →
    |reducedMap par alloc K - st.sStar.K| ≤ q * |K - st.sStar.K|
  Kstar_pos : 0 < st.sStar.K
  K_pos : ∀ t, 0 < (state t).K
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  kc_gap : ∀ t, |(state (t + 1)).Kc - st.sStar.Kc|
    ≤ q * |(state t).Kc - st.sStar.Kc|
  x_gap : ∀ (i : I) (t : ℕ),
    |(state (t + 1)).x i - st.sStar.x i|
      ≤ q * |(state t).x i - st.sStar.x i|
  ell_gap : ∀ (i : I) (t : ℕ),
    |(state (t + 1)).ℓ i - st.sStar.ℓ i|
      ≤ q * |(state t).ℓ i - st.sStar.ℓ i|
  serv_gap : ∀ (j : J) (t : ℕ),
    |(state (t + 1)).stocks.serviceable j
        - st.sStar.stocks.serviceable j|
      ≤ q * |(state t).stocks.serviceable j
        - st.sStar.stocks.serviceable j|
  cash_gap : ∀ t, |(state (t + 1)).stocks.cash
        - st.sStar.stocks.cash|
      ≤ q * |(state t).stocks.cash - st.sStar.stocks.cash|
  reserve_gap : ∀ t, |(state (t + 1)).stocks.reserve
        - st.sStar.stocks.reserve|
      ≤ q * |(state t).stocks.reserve - st.sStar.stocks.reserve|
  labour_gap : ∀ t, |(sel (t + 1)).L - st.sel.L|
    ≤ q * |(sel t).L - st.sel.L|
  constitution_eventually : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    (state t).constitution = st.sStar.constitution
  access_eventually : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    (state t).access = st.sStar.access

#print axioms IntegratedConvergence.Basin

omit [DecidableEq J] [Nonempty I] in
/-- The stationary stock is a fixed point of the reduced map, from
the basin allocation clause: allocation exactly replaces depreciated
goods capital there (Stage 1273 `stationary_balances` form). -/
theorem reducedMap_fix (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (B : Basin (P := P) par menu b st) :
    reducedMap par B.alloc st.sStar.K = st.sStar.K := by
  unfold reducedMap
  rw [B.alloc_fix]
  ring

#print axioms IntegratedConvergence.reducedMap_fix

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: convergence from the basin.** Every component of
the Stage 1273 projection converges to the stationary projection:
goods capital by Stage 999's monotone-map machinery, the remaining
scalar components by the basin gap contraction, constitution and
access by eventual constancy. Derived labour converges with them.
Compute quantity and output are not included: their continuity
through the derived selection is not landed. -/
theorem integrated_converges (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (B : Basin (P := P) par menu b st) :
    Tendsto (fun t => (B.state t).K) atTop (𝓝 st.sStar.K) ∧
    Tendsto (fun t => (B.state t).Kc) atTop (𝓝 st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (B.state t).x i) atTop
      (𝓝 (st.sStar.x i))) ∧
    (∀ i : I, Tendsto (fun t => (B.state t).ℓ i) atTop
      (𝓝 (st.sStar.ℓ i))) ∧
    (∀ j : J, Tendsto (fun t => (B.state t).stocks.serviceable j)
      atTop (𝓝 (st.sStar.stocks.serviceable j))) ∧
    Tendsto (fun t => (B.state t).stocks.cash) atTop
      (𝓝 st.sStar.stocks.cash) ∧
    Tendsto (fun t => (B.state t).stocks.reserve) atTop
      (𝓝 st.sStar.stocks.reserve) ∧
    Tendsto (fun t => (B.sel t).L) atTop (𝓝 st.sel.L) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (B.state t).constitution = st.sStar.constitution) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (B.state t).access = st.sStar.access) := by
  have hK : Tendsto (fun t => (B.state t).K) atTop
      (𝓝 st.sStar.K) :=
    RamseyConverge.converge (reducedMap par B.alloc) st.sStar.K
      (fun t => (B.state t).K) B.Kstar_pos
      (reducedMap_fix par menu b st B) B.map_mono B.map_up
      B.map_down B.map_cont B.reduced (B.K_pos 0)
  refine ⟨hK,
    (gap_tendsto B.q_nonneg B.q_lt_one B.kc_gap).1,
    fun i => (gap_tendsto B.q_nonneg B.q_lt_one (B.x_gap i)).1,
    fun i => (gap_tendsto B.q_nonneg B.q_lt_one (B.ell_gap i)).1,
    fun j => (gap_tendsto B.q_nonneg B.q_lt_one (B.serv_gap j)).1,
    (gap_tendsto B.q_nonneg B.q_lt_one B.cash_gap).1,
    (gap_tendsto B.q_nonneg B.q_lt_one B.reserve_gap).1,
    (gap_tendsto B.q_nonneg B.q_lt_one B.labour_gap).1,
    B.constitution_eventually, B.access_eventually⟩

#print axioms IntegratedConvergence.integrated_converges

omit [DecidableEq J] [Nonempty I] in
/-- **Rate.** Under the basin contraction clause the goods gap
decays at least geometrically at rate `q`; the decoupled legs keep
their exact landed rates — goods log gap at `α` (Stage 1185) and
compute gap multiplier `1 - δc - γ` (Stage 1162) — cited, with the
coupled rate claimed only as the common basin rate. -/
theorem convergence_rate (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (B : Basin (P := P) par menu b st)
    {A α β K0 δc γ Kcstar Kc0 : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    |(B.state t).K - st.sStar.K|
        ≤ B.q ^ t * |(B.state 0).K - st.sStar.K| ∧
      Real.log (JointHouseholdSaving.Kp A α β K0 t)
          - Real.log (EndogenousStationaryGE.Ks A α β)
        = α ^ t * (Real.log K0
            - Real.log (EndogenousStationaryGE.Ks A α β)) ∧
      ComputeCapacityCycles.cycleK δc γ Kcstar Kc0 t - Kcstar
        = (1 - δc - γ) ^ t * (Kc0 - Kcstar) := by
  have hgap : ∀ t, |(B.state (t + 1)).K - st.sStar.K|
      ≤ B.q * |(B.state t).K - st.sStar.K| := by
    intro t
    rw [B.reduced t]
    exact B.map_contract _ (B.K_pos t)
  refine ⟨(gap_tendsto (v := fun t => (B.state t).K)
      (L := st.sStar.K) B.q_nonneg B.q_lt_one hgap).2 t,
    ComputeTransitionStability.goods_log_gap (A := A) (α := α)
      (β := β) (K0 := K0) hA hα hα1 hβ hK0 t,
    ComputeCapacityCycles.gap_multiplier δc γ Kcstar Kc0 t⟩

#print axioms IntegratedConvergence.convergence_rate

omit [DecidableEq J] [Nonempty I] in
/-- **Limit identification.** A convergent reduced path with
positive limit limits at a fixed point of the reduced map; under
the basin crossing clauses the only such limit is the stationary
stock. Identification is proved without assuming convergence to
the stationary point — the two are kept separate, as in Stage
1245. -/
theorem limit_identified (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (B : Basin (P := P) par menu b st)
    {k : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hstep : ∀ t, k (t + 1) = reducedMap par B.alloc (k t))
    (hlim : Tendsto k atTop (𝓝 L)) :
    reducedMap par B.alloc L = L ∧ L = st.sStar.K := by
  have hshift : Tendsto (fun t => k (t + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun t => reducedMap par B.alloc (k t)) atTop
      (𝓝 (reducedMap par B.alloc L)) :=
    (B.map_cont L hL).tendsto.comp hlim
  have hfix : reducedMap par B.alloc L = L :=
    tendsto_nhds_unique hg (hshift.congr fun t => hstep t)
  refine ⟨hfix, ?_⟩
  rcases lt_trichotomy L st.sStar.K with h | h | h
  · exact absurd hfix (ne_of_gt (B.map_up L hL h))
  · exact h
  · exact absurd hfix (ne_of_lt (B.map_down L h))

#print axioms IntegratedConvergence.limit_identified

/-- **Clearing is not convergence (NEGATIVE).** At boundary gain
`γ = 2 - δc` the compute path satisfies its dated stock-flow
recursion at every date — each date clears — yet does not converge
from any other initial stock (Stage 1185, transported verbatim);
the same boundary leg is Stage 1254 `domain_not_attracting`'s
second component. Basin regularity clauses are therefore necessary
in exhibited form: dated clearing plus domain membership does not
imply convergence. -/
theorem clearing_not_convergence_integrated
    {δc Kcstar Kc0 M : ℝ} (hd : Kc0 ≠ Kcstar) :
    (∀ t, ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0
          (t + 1)
        = (1 - δc)
            * ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 t
          + ComputeCapacityCycles.cycleI δc (2 - δc) Kcstar Kc0 t)
      ∧ ¬ Tendsto
          (fun t => ComputeCapacityCycles.cycleK δc (2 - δc)
            Kcstar Kc0 t)
          atTop (𝓝 Kcstar) :=
  ComputeTransitionStability.clearing_not_stability (M := M) hd

#print axioms IntegratedConvergence.clearing_not_convergence_integrated

/-- **Regressions.** The full-depreciation log leg converges to
Stage 1131's `Ks` (the `δ = 1` regression), and the decoupled
goods/compute legs keep Stage 1185's exact stability region
`|1 - δc - γ| < 1`. Neither leg is identified with the coupled
derived economy; binding their limits to the Stage 1273 tuple is
exactly what the basin clauses do, and only there. -/
theorem convergence_regressions {A α β K0 δc γ Kcstar Kc0 M : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hK0 : 0 < K0) (hd : Kc0 ≠ Kcstar) (hKs : Kcstar ≠ 0) :
    Tendsto (JointHouseholdSaving.Kp A α β K0) atTop
        (𝓝 (EndogenousStationaryGE.Ks A α β)) ∧
      ((Tendsto (fun t => ComputeCapacityCycles.cycleK δc γ
              Kcstar Kc0 t)
            atTop (𝓝 Kcstar)
          ∧ Tendsto (fun t => M
              / ComputeCapacityCycles.cycleK δc γ Kcstar Kc0 t)
              atTop (𝓝 (M / Kcstar))
          ∧ Tendsto (fun t => ComputeCapacityCycles.cycleI δc γ
              Kcstar Kc0 t)
              atTop (𝓝 (δc * Kcstar)))
        ↔ |1 - δc - γ| < 1) :=
  ⟨EndogenousStationaryGE.converges (A := A) (α := α) (β := β)
      (K0 := K0) hA hα hα1 hβ hK0,
    (ComputeTransitionStability.stability_region (A := A) (α := α)
      (β := β) (K0 := K0) hA hα hα1 hβ hK0 hd hKs).2⟩

#print axioms IntegratedConvergence.convergence_regressions

/-- **Non-vacuity witness.** The Stage 1273 stationary instance —
unit stocks, derived labour `1/4`, compute quantity `1`, output
`4` — with the constant path, constant allocation rule
`alloc = par.δ` and rate `q = 1 - par.δ` satisfies every basin
clause: reduced map `(1 - par.δ) * K + par.δ` is monotone, crosses
the diagonal only at `K = 1`, is continuous and contracts at rate
`1 - par.δ`; every gap clause is `0 ≤ 0` on the constant path.
The headline then yields convergence at a concrete economy, and
the first reduced iterate at the stationary stock is computed.
Nothing is proved vacuously. -/
theorem convergence_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegrated (P := Unit) par menu b)
      (B : Basin (P := Unit) par menu b st),
      st.sel.L = 1 / 4 ∧ st.sStar.K = 1 ∧ st.sStar.Kc = 1 ∧
      B.q = 1 - par.δ ∧
      reducedMap par B.alloc 1 = 1 ∧
      Tendsto (fun t => (B.state t).K) atTop (𝓝 st.sStar.K) ∧
      Tendsto (fun t => (B.state t).Kc) atTop (𝓝 st.sStar.Kc) := by
  obtain ⟨par, V, menu, b, st, -, -, -, hL, -, -, hK, hKc, -⟩ :=
    stationary_witness
  have hδ0 : 0 < par.δ := V.toValid.hδ
  have hδ1 : par.δ < 1 := V.toValid.hδ1
  let B : Basin (P := Unit) par menu b st :=
    { state := fun _ => st.sStar
      sel := fun _ => st.sel
      alloc := fun _ => par.δ
      q := 1 - par.δ
      inDomain := fun _ => st.inDomain
      regime := fun _ => st.regime
      step := fun _ => st.step_self
      reduced := by
        intro t
        show st.sStar.K = (1 - par.δ) * st.sStar.K + par.δ
        rw [hK]
        ring
      alloc_fix := by rw [hK]; ring
      map_mono := by
        intro a b' _ hab
        show (1 - par.δ) * a + par.δ ≤ (1 - par.δ) * b' + par.δ
        have h1 : (0 : ℝ) ≤ 1 - par.δ := by linarith
        linarith [mul_le_mul_of_nonneg_left hab h1]
      map_up := by
        intro K hKpos hKlt
        rw [hK] at hKlt
        show K < (1 - par.δ) * K + par.δ
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKlt)]
      map_down := by
        intro K hKgt
        rw [hK] at hKgt
        show (1 - par.δ) * K + par.δ < K
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKgt)]
      map_cont := by
        intro K _
        show ContinuousAt (fun K : ℝ => (1 - par.δ) * K + par.δ) K
        exact (continuousAt_const.mul continuousAt_id).add
          continuousAt_const
      map_contract := by
        intro K _
        show |(1 - par.δ) * K + par.δ - st.sStar.K|
          ≤ (1 - par.δ) * |K - st.sStar.K|
        rw [hK, show (1 - par.δ) * K + par.δ - 1
            = (1 - par.δ) * (K - 1) by ring, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - par.δ)]
      Kstar_pos := by rw [hK]; norm_num
      K_pos := fun _ => by rw [hK]; norm_num
      q_nonneg := by linarith
      q_lt_one := by linarith
      kc_gap := fun _ => by simp
      x_gap := fun _ _ => by simp
      ell_gap := fun _ _ => by simp
      serv_gap := fun _ _ => by simp
      cash_gap := fun _ => by simp
      reserve_gap := fun _ => by simp
      labour_gap := fun _ => by simp
      constitution_eventually := ⟨0, fun _ _ => rfl⟩
      access_eventually := ⟨0, fun _ _ => rfl⟩ }
  have hconv := integrated_converges par menu b st B
  refine ⟨par, V, menu, b, st, B, hL, hK, hKc, rfl, ?_,
    hconv.1, hconv.2.1⟩
  show (1 - par.δ) * 1 + par.δ = 1
  ring

#print axioms IntegratedConvergence.convergence_witness

end IntegratedConvergence
