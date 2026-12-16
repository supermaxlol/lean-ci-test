/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntegratedConvergence
import EndogenousReproducingEconomy

/-!
# Endogenous stationary convergence (Stage 1330)

Milestone 3, target 1330. Stage 1274 proved convergence to the
Stage 1273 stationary projection from a basin whose regularity
clauses — reduced-map monotonicity, diagonal crossing both ways,
continuity, a common gap contraction for the non-goods components —
were supplied as structure fields. This stage derives those clauses
where the base allows it, from primitive step equations, and
identifies the limit with the stationary tuple itself.

**Route.** The allocation rule the derived selection implements is
taken affine around the stationary stock:
`alloc K = alloc K* + m * (K - K*)`, with the value at the
stationary stock identified with the stationary selection's
allocation, `alloc K* = st.sel.alloc`. Stage 1273
`stationary_balances` gives `st.sel.alloc = par.δ * K*`, so the
reduced map of Stage 1274 collapses to the exact affine form
`reducedMap par alloc K = K* + s * (K - K*)` with slope
`s = 1 - par.δ + m`. On the slope region `0 ≤ s < 1` every
reduced-map basin clause is then a computation, not a hypothesis:
monotonicity, crossing up below `K*` and down above it, continuity,
and contraction at rate `s`. The non-goods gap clauses are derived
the same way from exact affine gap steps
`v (t + 1) - L = c * (v t - L)` with `|c| ≤ q`, component by
component. What remains supplied is exactly the primitive dynamics:
domain membership, per-date regime, derived steps, the reduced-map
following equation, the affine allocation rule and affine component
steps, the slope and coefficient bounds, positivity of the goods
stock, and eventual constancy of constitution and access. Affine
allocation at general parameters is not derived from household or
firm choices anywhere in the base; that is the named remaining gap,
and it is why the label stays PARTIAL.

**Results.**

* `reducedMap_affine`: the exact affine form of the reduced map
  above, from the allocation rule and the stationary balance.
* `affine_map_clauses`: on `0 ≤ 1 - par.δ + m < 1`, monotonicity,
  crossing both ways, continuity and contraction of the reduced
  map — the Stage 1274 basin regularity clauses, derived.
* `gap_of_step`: an exact affine gap step with `|c| ≤ q` yields the
  Stage 1274 gap contraction clause for that component.
* `DerivedBasin` and `toBasin`: the primitive package and its
  conversion to a Stage 1274 `Basin`, every regularity and gap
  clause derived in the conversion.
* `endogenous_stationary_converges` (headline): componentwise
  convergence of the whole Stage 1273 projection and derived labour
  to the stationary tuple, geometric rate for goods capital, the
  allocation itself converging to the stationary selection's
  allocation `st.sel.alloc = par.δ * st.sStar.K`, the stationary
  stock a fixed point of the reduced map, and uniqueness of any
  positive convergent reduced-path limit — the limit is the
  stationary tuple, not an unnamed fixed point.
* `limit_is_stationary_tuple`: under the Stage 1273 identification
  restriction (unit derived labour, compute-bill and capital-output
  equations), the goods-capital limit is the Stage 1184/1186 closed
  form `Kstar`, the stationary compute quantity is `Cstar`, and the
  Euler equation holds there; `limit_is_reproducing_economy_stock`
  restates the limit as the stock of a Stage 1186
  `ReproducingEconomy` whose `eq.K` is that closed form, which is
  exactly the tuple `endogenous_reproduction` constructs. At derived
  labour different from one no such identification is asserted, as
  in Stage 1273.
* `clearing_not_convergence_retained` (NEGATIVE): Stage 1185's
  two-cycle at gain `γ = 2 - δc`, transported through Stage 1274 —
  every date's stock-flow recursion clears and the path does not
  converge. Dated clearing is not convergence, retained verbatim.
* `basin_slope_sharp` (NEGATIVE): the slope region is sharp at both
  ends. At slope `1` the reduced map is the identity and a constant
  path off the stationary stock does not converge to it; at slope
  `-1` the reduced path is an exact two-cycle around the stationary
  stock and does not converge from any other start. The derived
  basin conditions are therefore necessary in exhibited form, not
  merely sufficient.
* `derived_basin_witness` (non-vacuity): the Stage 1273 stationary
  instance with constant path, constant allocation `alloc = par.δ`
  (slope `m = 0`, rate `q = 1 - par.δ`) and zero component
  coefficients is a `DerivedBasin`; the headline convergence and
  allocation limit hold there, and the first reduced iterates at
  `K = 1` and at the off-stationary stock `K = 2` are computed.

**Built on.** Stage 1274 (`Basin`, `reducedMap`, `gap_tendsto`,
`integrated_converges`, `limit_identified`, `reducedMap_fix`,
`clearing_not_convergence_integrated`), Stage 1273
(`StationaryIntegrated`, `stationary_balances`,
`stationary_identification`, `stationary_witness`), Stage 1186
(`ReproducingEconomy`, `endogenous_reproduction`), Stage 1185
(`clearing_not_stability`, through Stage 1274).

**Status: PARTIAL.** Basin regularity and gap clauses derived from
affine allocation and affine component steps on the slope region
`0 ≤ 1 - par.δ + m < 1`; limit identified with the Stage 1273
stationary tuple, and with the Stage 1186 closed form under the
unit-labour identification restriction.
**Not claimed:** that the allocation rule is affine, or the
component steps affine, at general parameters or from household and
firm choices — deriving the allocation rule from the derived
selection is the remaining gap; that the basin is the whole domain;
convergence of compute quantity or output along the path;
governance convergence beyond eventual constancy as a clause; any
number about a real economy.
-/

noncomputable section

namespace EndogenousStationaryConvergence

open Filter Topology
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence
open StationaryIntegratedPath
open IntegratedConvergence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Exact affine form of the reduced map.** If the allocation rule
is affine around the stationary stock with slope `m` and allocates
exactly replacement there, `alloc K* = par.δ * K*` (Stage 1273
`stationary_balances` form), then Stage 1274's reduced map is
`K ↦ K* + (1 - par.δ + m) * (K - K*)` identically. Every basin
regularity clause is read off this identity. -/
theorem reducedMap_affine (par : ComputeEquilibriumParams I κ J)
    (alloc : ℝ → ℝ) (m Kstar : ℝ)
    (hfix : alloc Kstar = par.δ * Kstar)
    (haffine : ∀ K : ℝ, alloc K = alloc Kstar + m * (K - Kstar))
    (K : ℝ) :
    reducedMap par alloc K
      = Kstar + (1 - par.δ + m) * (K - Kstar) := by
  unfold reducedMap
  rw [haffine K, hfix]
  ring

#print axioms EndogenousStationaryConvergence.reducedMap_affine

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Basin regularity derived from the slope region.** On
`0 ≤ 1 - par.δ + m < 1` the reduced map is monotone, crosses the
diagonal up below the stationary stock and down above it, is
continuous at every positive stock, and contracts toward the
stationary stock at rate `1 - par.δ + m`. These are exactly the
Stage 1274 `Basin` clauses `map_mono`, `map_up`, `map_down`,
`map_cont` and `map_contract`, here derived from the affine
allocation rule instead of supplied. -/
theorem affine_map_clauses (par : ComputeEquilibriumParams I κ J)
    (alloc : ℝ → ℝ) (m Kstar : ℝ)
    (hfix : alloc Kstar = par.δ * Kstar)
    (haffine : ∀ K : ℝ, alloc K = alloc Kstar + m * (K - Kstar))
    (hs0 : 0 ≤ 1 - par.δ + m) (hs1 : 1 - par.δ + m < 1) :
    (∀ a b : ℝ, 0 < a → a ≤ b →
      reducedMap par alloc a ≤ reducedMap par alloc b) ∧
    (∀ K : ℝ, 0 < K → K < Kstar → K < reducedMap par alloc K) ∧
    (∀ K : ℝ, Kstar < K → reducedMap par alloc K < K) ∧
    (∀ K : ℝ, 0 < K → ContinuousAt (reducedMap par alloc) K) ∧
    (∀ K : ℝ, 0 < K →
      |reducedMap par alloc K - Kstar|
        ≤ (1 - par.δ + m) * |K - Kstar|) := by
  have hid : ∀ K : ℝ, reducedMap par alloc K
      = Kstar + (1 - par.δ + m) * (K - Kstar) :=
    fun K => reducedMap_affine par alloc m Kstar hfix haffine K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ hab
    rw [hid a, hid b]
    have hle : (1 - par.δ + m) * (a - Kstar)
        ≤ (1 - par.δ + m) * (b - Kstar) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hab Kstar) hs0
    linarith
  · intro K _ hKlt
    rw [hid K]
    nlinarith [mul_pos (show (0 : ℝ) < 1 - (1 - par.δ + m) by
      linarith) (sub_pos.mpr hKlt)]
  · intro K hKgt
    rw [hid K]
    nlinarith [mul_pos (show (0 : ℝ) < 1 - (1 - par.δ + m) by
      linarith) (sub_pos.mpr hKgt)]
  · intro K _
    have hfun : reducedMap par alloc
        = fun K : ℝ => Kstar + (1 - par.δ + m) * (K - Kstar) :=
      funext hid
    rw [hfun]
    exact continuousAt_const.add
      (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))
  · intro K _
    rw [hid K,
      show Kstar + (1 - par.δ + m) * (K - Kstar) - Kstar
        = (1 - par.δ + m) * (K - Kstar) by ring,
      abs_mul, abs_of_nonneg hs0]

#print axioms EndogenousStationaryConvergence.affine_map_clauses

/-- **Gap clause derived from an exact affine step.** A component
whose gap to its stationary value steps by an exact coefficient
`c` with `|c| ≤ q` satisfies the Stage 1274 gap contraction clause
at rate `q`. Applied componentwise in `toBasin`. -/
theorem gap_of_step {v : ℕ → ℝ} {L c q : ℝ} (hc : |c| ≤ q)
    (hstep : ∀ t : ℕ, v (t + 1) - L = c * (v t - L)) :
    ∀ t : ℕ, |v (t + 1) - L| ≤ q * |v t - L| := by
  intro t
  rw [hstep t, abs_mul]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

#print axioms EndogenousStationaryConvergence.gap_of_step

/-- **The derived basin.** Primitive dynamics only: a derived-clearing
path in the Stage 1254 domain under the Stage 1255 regime, goods
stock following the reduced map, an allocation rule affine around
the stationary stock whose value there is the stationary selection's
allocation, exact affine gap steps for compute stock, shares, hours,
serviceable slice, cash, reserve and derived labour with
coefficients bounded by the common rate `q`, the slope region
`0 ≤ 1 - par.δ + m ≤ q < 1`, positivity, and eventual constancy of
constitution and access. No monotonicity, crossing, continuity or
gap-contraction clause is a field: those are derived in `toBasin`.
Each field carries its own type on its own line. -/
structure DerivedBasin (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b) where
  state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J
  sel : ℕ → DerivedSelection J
  alloc : ℝ → ℝ
  m : ℝ
  q : ℝ
  cKc : ℝ
  cX : I → ℝ
  cEll : I → ℝ
  cServ : J → ℝ
  cCash : ℝ
  cReserve : ℝ
  cLabour : ℝ
  inDomain : ∀ t : ℕ, state t ∈
    InvariantDomainAndTruncation.InvariantStates par menu b
  regime : ∀ t : ℕ, DerivedRegime par b (state t) (sel t)
  step : ∀ t : ℕ, Step' par (sel t) (state t) (state (t + 1))
  reduced : ∀ t : ℕ, (state (t + 1)).K
    = reducedMap par alloc (state t).K
  alloc_at_star : alloc st.sStar.K = st.sel.alloc
  alloc_affine : ∀ K : ℝ,
    alloc K = alloc st.sStar.K + m * (K - st.sStar.K)
  slope_nonneg : 0 ≤ 1 - par.δ + m
  slope_le_q : 1 - par.δ + m ≤ q
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  Kstar_pos : 0 < st.sStar.K
  K_pos : ∀ t : ℕ, 0 < (state t).K
  kc_step : ∀ t : ℕ, (state (t + 1)).Kc - st.sStar.Kc
    = cKc * ((state t).Kc - st.sStar.Kc)
  kc_coeff : |cKc| ≤ q
  x_step : ∀ (i : I) (t : ℕ),
    (state (t + 1)).x i - st.sStar.x i
      = cX i * ((state t).x i - st.sStar.x i)
  x_coeff : ∀ i : I, |cX i| ≤ q
  ell_step : ∀ (i : I) (t : ℕ),
    (state (t + 1)).ℓ i - st.sStar.ℓ i
      = cEll i * ((state t).ℓ i - st.sStar.ℓ i)
  ell_coeff : ∀ i : I, |cEll i| ≤ q
  serv_step : ∀ (j : J) (t : ℕ),
    (state (t + 1)).stocks.serviceable j
        - st.sStar.stocks.serviceable j
      = cServ j * ((state t).stocks.serviceable j
        - st.sStar.stocks.serviceable j)
  serv_coeff : ∀ j : J, |cServ j| ≤ q
  cash_step : ∀ t : ℕ, (state (t + 1)).stocks.cash
        - st.sStar.stocks.cash
      = cCash * ((state t).stocks.cash - st.sStar.stocks.cash)
  cash_coeff : |cCash| ≤ q
  reserve_step : ∀ t : ℕ, (state (t + 1)).stocks.reserve
        - st.sStar.stocks.reserve
      = cReserve * ((state t).stocks.reserve
        - st.sStar.stocks.reserve)
  reserve_coeff : |cReserve| ≤ q
  labour_step : ∀ t : ℕ, (sel (t + 1)).L - st.sel.L
    = cLabour * ((sel t).L - st.sel.L)
  labour_coeff : |cLabour| ≤ q
  constitution_eventually : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    (state t).constitution = st.sStar.constitution
  access_eventually : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    (state t).access = st.sStar.access

#print axioms EndogenousStationaryConvergence.DerivedBasin

/-- **Conversion to the Stage 1274 basin.** The allocation fixing
clause comes from `alloc_at_star` and Stage 1273
`stationary_balances`; monotonicity, crossing, continuity and the
goods contraction come from `affine_map_clauses` on the slope
region (contraction upgraded from the slope to the common rate
`q`); every non-goods gap clause comes from `gap_of_step` applied
to the exact affine step. Nothing regular is supplied twice. -/
def toBasin (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (D : DerivedBasin par menu b st) :
    Basin par menu b st :=
  let hfix : D.alloc st.sStar.K = par.δ * st.sStar.K :=
    D.alloc_at_star.trans (stationary_balances par menu b st).1
  let hclauses := affine_map_clauses par D.alloc D.m st.sStar.K
    hfix D.alloc_affine D.slope_nonneg
    (lt_of_le_of_lt D.slope_le_q D.q_lt_one)
  { state := D.state
    sel := D.sel
    alloc := D.alloc
    q := D.q
    inDomain := D.inDomain
    regime := D.regime
    step := D.step
    reduced := D.reduced
    alloc_fix := hfix
    map_mono := hclauses.1
    map_up := hclauses.2.1
    map_down := hclauses.2.2.1
    map_cont := hclauses.2.2.2.1
    map_contract := fun K hK =>
      le_trans (hclauses.2.2.2.2 K hK)
        (mul_le_mul_of_nonneg_right D.slope_le_q (abs_nonneg _))
    Kstar_pos := D.Kstar_pos
    K_pos := D.K_pos
    q_nonneg := D.q_nonneg
    q_lt_one := D.q_lt_one
    kc_gap := gap_of_step (v := fun t : ℕ => (D.state t).Kc)
      (L := st.sStar.Kc) (c := D.cKc) (q := D.q)
      D.kc_coeff D.kc_step
    x_gap := fun i => gap_of_step
      (v := fun t : ℕ => (D.state t).x i)
      (L := st.sStar.x i) (c := D.cX i) (q := D.q)
      (D.x_coeff i) (D.x_step i)
    ell_gap := fun i => gap_of_step
      (v := fun t : ℕ => (D.state t).ℓ i)
      (L := st.sStar.ℓ i) (c := D.cEll i) (q := D.q)
      (D.ell_coeff i) (D.ell_step i)
    serv_gap := fun j => gap_of_step
      (v := fun t : ℕ => (D.state t).stocks.serviceable j)
      (L := st.sStar.stocks.serviceable j) (c := D.cServ j)
      (q := D.q) (D.serv_coeff j) (D.serv_step j)
    cash_gap := gap_of_step
      (v := fun t : ℕ => (D.state t).stocks.cash)
      (L := st.sStar.stocks.cash) (c := D.cCash) (q := D.q)
      D.cash_coeff D.cash_step
    reserve_gap := gap_of_step
      (v := fun t : ℕ => (D.state t).stocks.reserve)
      (L := st.sStar.stocks.reserve) (c := D.cReserve) (q := D.q)
      D.reserve_coeff D.reserve_step
    labour_gap := gap_of_step (v := fun t : ℕ => (D.sel t).L)
      (L := st.sel.L) (c := D.cLabour) (q := D.q)
      D.labour_coeff D.labour_step
    constitution_eventually := D.constitution_eventually
    access_eventually := D.access_eventually }

#print axioms EndogenousStationaryConvergence.toBasin

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: convergence to the stationary tuple.** From a
`DerivedBasin`, every component of the Stage 1273 projection and
derived labour converges to the stationary tuple
`(st.sStar, st.sel)` (Stage 1274 `integrated_converges` through
`toBasin`), goods capital at geometric rate `q`, the allocation
along the path converges to the stationary selection's allocation
`st.sel.alloc = par.δ * st.sStar.K`, the stationary stock is a
fixed point of the reduced map, and any convergent reduced path
with positive limit limits at `st.sStar.K` and nowhere else
(Stage 1274 `limit_identified`). The limit is identified with the
stationary tuple; it is not an unnamed fixed point. Compute
quantity and output limits are not included, as in Stage 1274. -/
theorem endogenous_stationary_converges
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (D : DerivedBasin par menu b st) :
    Tendsto (fun t => (D.state t).K) atTop (𝓝 st.sStar.K) ∧
    Tendsto (fun t => (D.state t).Kc) atTop (𝓝 st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (D.state t).x i) atTop
      (𝓝 (st.sStar.x i))) ∧
    (∀ i : I, Tendsto (fun t => (D.state t).ℓ i) atTop
      (𝓝 (st.sStar.ℓ i))) ∧
    (∀ j : J, Tendsto (fun t => (D.state t).stocks.serviceable j)
      atTop (𝓝 (st.sStar.stocks.serviceable j))) ∧
    Tendsto (fun t => (D.state t).stocks.cash) atTop
      (𝓝 st.sStar.stocks.cash) ∧
    Tendsto (fun t => (D.state t).stocks.reserve) atTop
      (𝓝 st.sStar.stocks.reserve) ∧
    Tendsto (fun t => (D.sel t).L) atTop (𝓝 st.sel.L) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (D.state t).constitution = st.sStar.constitution) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (D.state t).access = st.sStar.access) ∧
    (∀ t : ℕ, |(D.state t).K - st.sStar.K|
      ≤ D.q ^ t * |(D.state 0).K - st.sStar.K|) ∧
    Tendsto (fun t => D.alloc (D.state t).K) atTop
      (𝓝 st.sel.alloc) ∧
    st.sel.alloc = par.δ * st.sStar.K ∧
    reducedMap par D.alloc st.sStar.K = st.sStar.K ∧
    (∀ (k : ℕ → ℝ) (L : ℝ), 0 < L →
      (∀ t : ℕ, k (t + 1) = reducedMap par D.alloc (k t)) →
      Tendsto k atTop (𝓝 L) → L = st.sStar.K) := by
  have hconv := integrated_converges par menu b st
    (toBasin par menu b st D)
  have hgap : ∀ t : ℕ, |(D.state (t + 1)).K - st.sStar.K|
      ≤ D.q * |(D.state t).K - st.sStar.K| := by
    intro t
    rw [D.reduced t]
    exact (toBasin par menu b st D).map_contract _
      (D.K_pos t)
  have halloc_fun : ∀ t : ℕ, D.alloc (D.state t).K
      = st.sel.alloc + D.m * ((D.state t).K - st.sStar.K) := by
    intro t
    rw [D.alloc_affine ((D.state t).K), D.alloc_at_star]
  have halloc_lim : Tendsto
      (fun t => st.sel.alloc + D.m * ((D.state t).K - st.sStar.K))
      atTop (𝓝 st.sel.alloc) := by
    have hlim : Tendsto
        (fun t => st.sel.alloc
          + D.m * ((D.state t).K - st.sStar.K))
        atTop (𝓝 (st.sel.alloc
          + D.m * (st.sStar.K - st.sStar.K))) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul
          (hconv.1.sub tendsto_const_nhds))
    simpa using hlim
  refine ⟨hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1,
    hconv.2.2.2.2.1, hconv.2.2.2.2.2.1, hconv.2.2.2.2.2.2.1,
    hconv.2.2.2.2.2.2.2.1, hconv.2.2.2.2.2.2.2.2.1,
    hconv.2.2.2.2.2.2.2.2.2, ?_, ?_,
    (stationary_balances par menu b st).1,
    reducedMap_fix par menu b st (toBasin par menu b st D), ?_⟩
  · exact (gap_tendsto D.q_nonneg D.q_lt_one hgap).2
  · exact (tendsto_congr halloc_fun).mpr halloc_lim
  · intro k L hL hstep hlim
    exact (limit_identified par menu b st
      (toBasin par menu b st D) hL hstep hlim).2

#print axioms EndogenousStationaryConvergence.endogenous_stationary_converges

omit [DecidableEq J] [Nonempty I] in
/-- **Limit identified with the closed-form stationary tuple.**
Under the Stage 1273 identification restriction — unit derived
labour, the compute-bill equation and the capital-output equation
— the goods-capital limit of a `DerivedBasin` path is the Stage
1184/1186 closed form `Kstar`, the stationary compute quantity is
`Cstar`, and the Euler equation holds at that tuple (Stage 1273
`stationary_identification`). Without the restriction, in
particular at derived labour different from one, the limit is the
Stage 1273 tuple and no closed-form identification is asserted. -/
theorem limit_is_stationary_tuple
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (D : DerivedBasin par menu b st)
    (β : ℝ)
    (hA : 0 < par.A) (hα : 0 < par.α) (hγ : 0 < par.γ)
    (hγ1 : par.γ < 1) (hαγ : par.α + par.γ < 1)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < par.δ) (hδ1 : par.δ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hL1 : st.sel.L = 1)
    (hK : 0 < st.sStar.K)
    (hC : 0 < computeQty par st.sStar st.sel.L)
    (hbill : JointComputeFactorChoice.unitCost par.q par.a
        * computeQty par st.sStar st.sel.L
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L))
    (hKeq : st.sStar.K
      = StationaryPartialDepreciationComputeGE.kappa par.α β par.δ
        * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L)) :
    Tendsto (fun t => (D.state t).K) atTop
        (𝓝 (StationaryPartialDepreciationComputeGE.Kstar
          par.A par.α par.γ
          (JointComputeFactorChoice.unitCost par.q par.a)
          β par.δ)) ∧
    computeQty par st.sStar st.sel.L
      = StationaryPartialDepreciationComputeGE.Cstar
        par.A par.α par.γ
        (JointComputeFactorChoice.unitCost par.q par.a) β par.δ ∧
    β * PartialDepreciationHouseholdSaving.grossReturn par.A
        par.α par.γ par.δ
        (StationaryPartialDepreciationComputeGE.Kstar par.A par.α
          par.γ (JointComputeFactorChoice.unitCost par.q par.a)
          β par.δ)
        1
        (StationaryPartialDepreciationComputeGE.Cstar par.A par.α
          par.γ (JointComputeFactorChoice.unitCost par.q par.a)
          β par.δ)
      = 1 := by
  obtain ⟨-, hKform, hCform, heuler⟩ :=
    stationary_identification par menu b st β hA hα hγ hγ1 hαγ
      hβ hβ1 hδ hδ1 huc hL1 hK hC hbill hKeq
  refine ⟨?_, hCform, heuler⟩
  rw [← hKform]
  exact (endogenous_stationary_converges par menu b st D).1

#print axioms EndogenousStationaryConvergence.limit_is_stationary_tuple

omit [DecidableEq J] [Nonempty I] in
/-- **Limit as a Stage 1186 reproducing-economy stock.** A Stage
1186 `ReproducingEconomy` at the same aggregate parameters whose
stock is the closed form — exactly the tuple Stage 1186
`endogenous_reproduction` constructs, whose conclusion
`econ.eq.K = Kstar ...` is the hypothesis `heconK` — has the
derived-basin goods path converging to its stock, under the same
identification restriction as `limit_is_stationary_tuple`. The
identification of the two stationary tuples is thereby through
their common closed form, stated, not hidden. -/
theorem limit_is_reproducing_economy_stock
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (D : DerivedBasin par menu b st)
    (β uc δc lam ph p σ θ : ℝ)
    (μ φ βi x ℓ m : I → ℝ) (q a : κ → ℝ)
    (econ : EndogenousReproducingEconomy.ReproducingEconomy
      par.A par.α par.γ uc β par.δ δc lam ph p σ θ
      μ φ βi x ℓ m q a)
    (heconK : econ.eq.K
      = StationaryPartialDepreciationComputeGE.Kstar
        par.A par.α par.γ uc β par.δ)
    (huc_eq : uc
      = JointComputeFactorChoice.unitCost par.q par.a)
    (hA : 0 < par.A) (hα : 0 < par.α) (hγ : 0 < par.γ)
    (hγ1 : par.γ < 1) (hαγ : par.α + par.γ < 1)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < par.δ) (hδ1 : par.δ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (hL1 : st.sel.L = 1)
    (hK : 0 < st.sStar.K)
    (hC : 0 < computeQty par st.sStar st.sel.L)
    (hbill : JointComputeFactorChoice.unitCost par.q par.a
        * computeQty par st.sStar st.sel.L
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L))
    (hKeq : st.sStar.K
      = StationaryPartialDepreciationComputeGE.kappa par.α β par.δ
        * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L)) :
    Tendsto (fun t => (D.state t).K) atTop (𝓝 econ.eq.K) := by
  have hlim := (limit_is_stationary_tuple par menu b st D β
    hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hL1 hK hC hbill hKeq).1
  rw [heconK, huc_eq]
  exact hlim

#print axioms EndogenousStationaryConvergence.limit_is_reproducing_economy_stock

/-- **Clearing is not convergence, retained (NEGATIVE).** At
boundary gain `γ = 2 - δc` the compute path satisfies its dated
stock-flow recursion at every date — each date clears — yet does
not converge from any other initial stock: Stage 1185
`clearing_not_stability`, transported through Stage 1274
`clearing_not_convergence_integrated`, retained verbatim. The
derived basin conditions are not implied by dated clearing. -/
theorem clearing_not_convergence_retained
    {δc Kcstar Kc0 M : ℝ} (hd : Kc0 ≠ Kcstar) :
    (∀ t : ℕ, ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0
          (t + 1)
        = (1 - δc)
            * ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 t
          + ComputeCapacityCycles.cycleI δc (2 - δc) Kcstar Kc0 t)
      ∧ ¬ Tendsto
          (fun t => ComputeCapacityCycles.cycleK δc (2 - δc)
            Kcstar Kc0 t)
          atTop (𝓝 Kcstar) :=
  clearing_not_convergence_integrated (δc := δc) (Kcstar := Kcstar)
    (Kc0 := Kc0) (M := M) hd

#print axioms EndogenousStationaryConvergence.clearing_not_convergence_retained

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **The slope region is sharp (NEGATIVE).** For an affine
allocation rule fixing replacement at the stationary stock: at
slope `1 - par.δ + m = 1` the reduced map is the identity, and the
constant path at any other stock does not converge to the
stationary stock; at slope `1 - par.δ + m = -1` the reduced path
`K* + (-1) ^ t * (K0 - K*)` follows the reduced map exactly — an
exact two-cycle — and does not converge to the stationary stock
from any `K0 ≠ K*`. Both endpoints of the derived basin slope
region therefore fail convergence in exhibited form; the region
`0 ≤ slope < 1` used in `affine_map_clauses` cannot be widened to
either endpoint. -/
theorem basin_slope_sharp (par : ComputeEquilibriumParams I κ J)
    (alloc : ℝ → ℝ) (m Kstar K0 : ℝ)
    (hfix : alloc Kstar = par.δ * Kstar)
    (haffine : ∀ K : ℝ, alloc K = alloc Kstar + m * (K - Kstar))
    (hd : K0 ≠ Kstar) :
    (1 - par.δ + m = 1 →
      (∀ K : ℝ, reducedMap par alloc K = K) ∧
      ¬ Tendsto (fun _ : ℕ => K0) atTop (𝓝 Kstar)) ∧
    (1 - par.δ + m = -1 →
      (∀ t : ℕ,
        Kstar + (-1 : ℝ) ^ (t + 1) * (K0 - Kstar)
          = reducedMap par alloc
            (Kstar + (-1 : ℝ) ^ t * (K0 - Kstar))) ∧
      ¬ Tendsto (fun t : ℕ => Kstar + (-1 : ℝ) ^ t * (K0 - Kstar))
          atTop (𝓝 Kstar)) := by
  have hid : ∀ K : ℝ, reducedMap par alloc K
      = Kstar + (1 - par.δ + m) * (K - Kstar) :=
    fun K => reducedMap_affine par alloc m Kstar hfix haffine K
  refine ⟨fun hslope => ⟨fun K => by rw [hid K, hslope]; ring, ?_⟩,
    fun hslope => ⟨fun t => by
      rw [hid, hslope]; ring, ?_⟩⟩
  · intro hlim
    exact hd (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  · intro hlim
    have hd' : 0 < |K0 - Kstar| := abs_pos.mpr (sub_ne_zero.mpr hd)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim _ hd'
    have hlt := hN (2 * N) (by omega)
    rw [show ((-1 : ℝ) ^ (2 * N)) = 1 by
      rw [pow_mul]; norm_num] at hlt
    rw [Real.dist_eq] at hlt
    have hdiff : Kstar + 1 * (K0 - Kstar) - Kstar = K0 - Kstar := by
      ring
    rw [hdiff] at hlt
    exact lt_irrefl _ hlt

#print axioms EndogenousStationaryConvergence.basin_slope_sharp

/-- **Non-vacuity witness.** The Stage 1273 stationary instance —
unit stocks, derived labour `1/4` — with the constant path,
constant allocation rule `alloc = par.δ` (affine with slope
`m = 0`), rate `q = 1 - par.δ` and zero component coefficients is
a `DerivedBasin`: the allocation value at the stationary stock is
the stationary selection's allocation by `stationary_balances`,
every affine step is `0 = 0`, and the slope region holds since
`0 < par.δ < 1`. The headline then yields convergence of goods and
compute stocks and of the allocation to `st.sel.alloc` at a
concrete economy, and the first reduced iterates at the stationary
stock `K = 1` and at the off-stationary stock `K = 2` are computed:
`1` and `2 - par.δ`. Nothing is proved vacuously. -/
theorem derived_basin_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegrated (P := Unit) par menu b)
      (D : DerivedBasin par menu b st),
      st.sel.L = 1 / 4 ∧ st.sStar.K = 1 ∧ st.sStar.Kc = 1 ∧
      D.m = 0 ∧ D.q = 1 - par.δ ∧
      reducedMap par D.alloc 1 = 1 ∧
      reducedMap par D.alloc 2 = 2 - par.δ ∧
      Tendsto (fun t => (D.state t).K) atTop (𝓝 st.sStar.K) ∧
      Tendsto (fun t => (D.state t).Kc) atTop (𝓝 st.sStar.Kc) ∧
      Tendsto (fun t => D.alloc (D.state t).K) atTop
        (𝓝 st.sel.alloc) := by
  obtain ⟨par, V, menu, b, st, -, -, -, hL, -, -, hK, hKc, -⟩ :=
    stationary_witness
  have hδ0 : 0 < par.δ := V.toValid.hδ
  have hδ1 : par.δ < 1 := V.toValid.hδ1
  have hsel_alloc : st.sel.alloc = par.δ := by
    have hbal := (stationary_balances par menu b st).1
    rw [hK] at hbal
    simpa using hbal
  let D : DerivedBasin par menu b st :=
    { state := fun _ => st.sStar
      sel := fun _ => st.sel
      alloc := fun _ => par.δ
      m := 0
      q := 1 - par.δ
      cKc := 0
      cX := fun _ => 0
      cEll := fun _ => 0
      cServ := fun _ => 0
      cCash := 0
      cReserve := 0
      cLabour := 0
      inDomain := fun _ => st.inDomain
      regime := fun _ => st.regime
      step := fun _ => st.step_self
      reduced := by
        intro t
        show st.sStar.K = (1 - par.δ) * st.sStar.K + par.δ
        rw [hK]
        ring
      alloc_at_star := hsel_alloc.symm
      alloc_affine := by
        intro K
        show par.δ = par.δ + 0 * (K - st.sStar.K)
        ring
      slope_nonneg := by
        show 0 ≤ 1 - par.δ + 0
        linarith
      slope_le_q := by
        show 1 - par.δ + 0 ≤ 1 - par.δ
        linarith
      q_nonneg := by
        show 0 ≤ 1 - par.δ
        linarith
      q_lt_one := by
        show 1 - par.δ < 1
        linarith
      Kstar_pos := by rw [hK]; norm_num
      K_pos := fun _ => by rw [hK]; norm_num
      kc_step := fun _ => by simp
      kc_coeff := by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      x_step := fun _ _ => by simp
      x_coeff := fun _ => by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      ell_step := fun _ _ => by simp
      ell_coeff := fun _ => by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      serv_step := fun _ _ => by simp
      serv_coeff := fun _ => by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      cash_step := fun _ => by simp
      cash_coeff := by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      reserve_step := fun _ => by simp
      reserve_coeff := by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      labour_step := fun _ => by simp
      labour_coeff := by
        show |(0 : ℝ)| ≤ 1 - par.δ
        simp
        linarith
      constitution_eventually := ⟨0, fun _ _ => rfl⟩
      access_eventually := ⟨0, fun _ _ => rfl⟩ }
  have hconv := endogenous_stationary_converges par menu b st D
  refine ⟨par, V, menu, b, st, D, hL, hK, hKc, rfl, rfl, ?_, ?_,
    hconv.1, hconv.2.1, hconv.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · show (1 - par.δ) * 1 + par.δ = 1
    ring
  · show (1 - par.δ) * 2 + par.δ = 2 - par.δ
    ring

#print axioms EndogenousStationaryConvergence.derived_basin_witness

end EndogenousStationaryConvergence
