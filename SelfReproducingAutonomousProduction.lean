/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import OWRVUpkeepBridge

/-!
# Self-reproducing autonomous production (Stage 1426)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1426, the
milestone capstone: establish conditions for autonomous productive
capacity to reproduce itself. Milestone 21 showed production without
human labour is a coherent technology condition; this milestone has
charged that production for allocation (1422), wear and maintenance
(1423), energy and compute supply (1424) and financing (1425). The
capstone joins the charges: output at zero human labour must cover
replacement investment, energy cost and a positive distribution,
with the stock held constant, period after period.

The restricted layer is a one-sector steady state. Output is
`A * min K (E / e)` at zero human labour, in Stage 1421's bottleneck
form with conventional capital and resources folded into the
autonomous stock. Holding the stock constant requires replacement
investment `δ * K` (Stage 1423's condition at effective wear `δ`).
Full utilisation requires energy `E = e * K` at price `pE`.
Self-reproduction with distribution at least `d * K` is the funds
condition `δ * K + pE * E + d * K ≤ Y` (Stage 1425's accounting).
Existence under a stated productivity threshold, non-existence below
it, and constancy of the stock path are derived. The threshold is
the content: productivity must cover wear, energy and distribution
per unit of stock, and when it does not, no positive steady state of
this form exists -- the shortfall cannot be financed away inside
the accounting.

**Results.**

* `steady_state_exists`: if `δ + pE * e + d ≤ A`, there is a
  positive stock, energy supply, replacement investment and
  distribution satisfying full utilisation, exact replacement and
  the funds condition at zero human labour.
* `steady_state_requires_threshold` (NEGATIVE): if
  `A < δ + pE * e + d`, no positive stock with full utilisation,
  exact replacement, distribution at least `d * K` and the funds
  condition exists. Below the threshold, self-reproduction with
  that distribution is impossible in this layer, not merely
  unfinanced.
* `threshold_sharp`: the two directions meet -- the threshold
  condition is exactly the boundary between existence and
  non-existence at the stated distribution rate.
* `stock_path_constant`: a stock replaced exactly every period
  stays at its initial level for all periods, by induction.
* `distribution_bound`: in any such steady state the distribution
  rate satisfies `d ≤ A - δ - pE * e`; reproduction caps what can
  be distributed per unit of stock.
* `one_good_bridge`: by Stages 872--877 one-good arithmetic in
  `SelfReproduction.one_good_stock`, an input coefficient below one
  reproduces consumption with the stated stock, and at coefficient
  one positive consumption cannot be reproduced
  (`no_reproduction_one_good`) -- the same threshold shape in the
  earlier programme's terms.
* `witness_nonvacuous`: stated numbers above the threshold with an
  explicit steady state, and stated numbers below it.

**Built on.** Stage 872--877 (`SelfReproduction.one_good_stock`,
`no_reproduction_one_good`, `leontief_solution` -- reproduction as a
threshold on the input coefficient). Stages 1421--1425 in prose:
the bottleneck output form, replacement condition, energy
requirement and funds accounting joined here; their statements are
restated in this layer's variables rather than imported, so the
join is visible and checkable.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| productivity `A`, wear rate `δ` | existence of a positive steady state |
| energy intensity `e`, energy price `pE` | exact productivity threshold |
| distribution rate `d` per unit stock | cap on the distribution rate |
| bottleneck output form, zero labour | constancy of the replaced stock path |
| funds accounting of Stage 1425 | non-existence below the threshold |

**Status: PARTIAL.** A one-sector, zero-labour steady state with
exact replacement, paid energy and a positive distribution exists
exactly above the stated threshold, as proved. Household income
from the distribution, ownership of the stock, market clearing,
growth, shocks and governance are Milestones 23--29. This stage
proves the productive system can reproduce itself; it does not
prove anyone can live on it.

**Not claimed.** That any real productivity clears the threshold,
that the distribution reaches households, or any infinite-horizon
equilibrium of a complete economy.
-/

noncomputable section

namespace SelfReproducingAutonomousProduction

/-- Output at zero human labour: productivity times the smaller of
stock and energy-supported stock. -/
def output (A e K E : ℝ) : ℝ :=
  A * min K (E / e)

/-- A self-reproducing steady state at distribution rate `d`:
positive stock, full energy utilisation, exact replacement, and
output covering replacement, energy cost and distribution. -/
def SteadyState (A δ e pE d K E I D : ℝ) : Prop :=
  0 < K ∧ E = e * K ∧ I = δ * K ∧ d * K ≤ D ∧
    I + pE * E + D ≤ output A e K E

/-- Above the threshold, a positive self-reproducing steady state
exists. -/
theorem steady_state_exists {A δ e pE d : ℝ}
    (he : 0 < e) (h : δ + pE * e + d ≤ A) :
    ∃ K E I D, SteadyState A δ e pE d K E I D := by
  refine ⟨1, e, δ, d, one_pos, by ring, by ring, by simp, ?_⟩
  unfold output
  have hmin : min (1 : ℝ) (e / e) = 1 := by
    rw [div_self he.ne']
    exact min_self 1
  rw [hmin]
  nlinarith [h]

/-- NEGATIVE: below the threshold, no such steady state exists. -/
theorem steady_state_requires_threshold {A δ e pE d : ℝ}
    (he : 0 < e) (h : A < δ + pE * e + d) :
    ¬ ∃ K E I D, SteadyState A δ e pE d K E I D := by
  rintro ⟨K, E, I, D, hK, hE, hI, hD, hfunds⟩
  unfold output at hfunds
  have hmin : min K (E / e) = K := by
    rw [hE, mul_div_cancel_left₀ K he.ne']
    exact min_self K
  rw [hmin, hI, hE] at hfunds
  have h2 : (δ + pE * e + d) * K ≤ A * K := by
    nlinarith [hfunds, hD]
  have h3 : δ + pE * e + d ≤ A :=
    le_of_mul_le_mul_right h2 hK
  linarith

/-- The threshold is sharp: existence exactly at or above it. -/
theorem threshold_sharp {A δ e pE d : ℝ} (he : 0 < e) :
    (∃ K E I D, SteadyState A δ e pE d K E I D)
      ↔ δ + pE * e + d ≤ A := by
  constructor
  · intro hex
    by_contra hcon
    push Not at hcon
    exact steady_state_requires_threshold he hcon hex
  · intro h
    exact steady_state_exists he h

/-- In any steady state, the distribution rate is capped by
productivity net of wear and energy cost. -/
theorem distribution_bound {A δ e pE d K E I D : ℝ}
    (he : 0 < e) (hss : SteadyState A δ e pE d K E I D) :
    d ≤ A - δ - pE * e := by
  obtain ⟨hK, hE, hI, hD, hfunds⟩ := hss
  unfold output at hfunds
  have hmin : min K (E / e) = K := by
    rw [hE, mul_div_cancel_left₀ K he.ne']
    exact min_self K
  rw [hmin, hI, hE] at hfunds
  have h2 : (δ + pE * e + d) * K ≤ A * K := by
    nlinarith [hfunds, hD]
  have h3 : δ + pE * e + d ≤ A := le_of_mul_le_mul_right h2 hK
  linarith

/-- Stock path under exact replacement every period. -/
def stockPath (δ K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => (1 - δ) * stockPath δ K0 t + δ * stockPath δ K0 t

/-- Exact replacement holds the stock constant for all periods. -/
theorem stock_path_constant (δ K0 : ℝ) (t : ℕ) :
    stockPath δ K0 t = K0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [stockPath, ih]
      ring

/-- Bridge to Stages 872--877 one-good reproduction arithmetic. -/
theorem one_good_bridge {a c : ℝ} (ha : a < 1) (hc : 0 < c) :
    c / (1 - a) = a * (c / (1 - a)) + c ∧
      ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec (fun _ _ => (1 : ℝ)) x g + c :=
  ⟨SelfReproduction.one_good_stock ha,
    SelfReproduction.no_reproduction_one_good hc⟩

/-- Non-vacuity: productivity `2` clears wear `1 / 10`, energy cost
`1 / 2` and distribution `1 / 5` per unit stock; productivity `1 / 2`
does not. -/
theorem witness_nonvacuous :
    (∃ K E I D, SteadyState 2 (1 / 10) 1 (1 / 2) (1 / 5) K E I D) ∧
      ¬ ∃ K E I D, SteadyState (1 / 2) (1 / 10) 1 (1 / 2) (1 / 5)
        K E I D := by
  constructor
  · exact steady_state_exists one_pos (by norm_num)
  · exact steady_state_requires_threshold one_pos (by norm_num)


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `OWRVUpkeepBridge.sustainable_iff`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {q δB r X g : ℝ},
  0 < q →
    0 ≤ δB →
      0 ≤ X →
        0 ≤ r → ((OWRV.RecursiveViability.Kern (OWRVUpkeepBridge.projectSys q δB r X g)).Nonempty ↔ δB ≤ r ∧ q * δB ≤ g) :=
  @OWRVUpkeepBridge.sustainable_iff
#print axioms SelfReproducingAutonomousProduction.headline_bridge

end SelfReproducingAutonomousProduction

#print axioms SelfReproducingAutonomousProduction.steady_state_exists
#print axioms SelfReproducingAutonomousProduction.steady_state_requires_threshold
#print axioms SelfReproducingAutonomousProduction.threshold_sharp
#print axioms SelfReproducingAutonomousProduction.witness_nonvacuous
