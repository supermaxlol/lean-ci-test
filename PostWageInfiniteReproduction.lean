/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import ViabilityForever

/-!
# Post-wage infinite reproduction (Stage 1445)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1445: prove
infinite-horizon reproduction under specified viability conditions. A
reserve -- retained production, energy and compute credits, spare parts
and settlement balances in one stated stock -- is topped up by a stated
surplus sequence and drawn down by a stated upkeep sequence, the cost
of keeping autonomous capital alive. The viability condition is that
surplus covers upkeep at every date. Under it the reserve never falls
below its starting level, at any date, without bound on the horizon:
that is the infinite-reproduction content of this layer. The converse
direction is exhibited too: a constant shortfall, however small,
exhausts any finite reserve eventually. Both directions are proved,
not assumed.

**Results.**

* `reserve_recursion`: next period's reserve is this period's plus
  surplus less upkeep.
* `viable_forever`: if surplus covers upkeep at every date, the reserve
  at every date is at least the initial reserve -- infinite-horizon
  reproduction of the reserve stock.
* `reserve_monotone`: under the same condition the reserve never falls
  from one date to the next.
* `constant_shortfall_exhausts`: if upkeep exceeds surplus by a fixed
  positive amount every period, the reserve is eventually negative,
  whatever the initial reserve.
* `post_wage_infinite_reproduction` (headline): recursion, viability at
  every date and monotonicity jointly under the covering condition.
* `small_shortfall_NEGATIVE` (NEGATIVE): initial reserve `100`, surplus
  `24`, upkeep `25` every period: reserve `99`, `98`, `0` at dates `1`,
  `2`, `100`, and negative thereafter. A one-unit shortfall is not a
  rounding error over an infinite horizon; it is eventual exhaustion.
* `zero_surplus_NEGATIVE` (NEGATIVE): surplus `0` against upkeep `25`
  takes reserve `100` to `75`, `50`, `25`, `0` in four periods.
  Autonomous production that retains nothing reproduces nothing.
* `cited_reproduction_legs`: landed legs cited whole -- a productive
  technology reproduces non-negative consumption, and positive
  consumption cannot be reproduced at unit input coefficient
  (`SelfReproduction`); viability forever is characterised by the
  cumulative condition in the landed viability layer
  (`ViabilityForever`, cited in prose for its statement shape, with the
  one-good stock formula cited in Lean below).
* `witness_concrete`: initial reserve `100`, surplus `30`, upkeep `25`:
  reserve `105`, `110`, `150` at dates `1`, `2`, `10`, never below
  `100`, at zero wage income throughout.

**Supplied:** the initial reserve and the surplus and upkeep sequences.
Where surplus comes from -- production, prices, ownership claims -- is
not supplied in this layer.
**Derived:** the dated reserve path, viability at every date under the
covering condition, monotonicity, eventual exhaustion under constant
shortfall, and both NEGATIVEs.

**Built on.** `SelfReproduction`, `ViabilityForever`, cited as proved
there, not re-derived. Stages 1442--1444 are prose-cited only; the
drafts are separate.

**Status: PARTIAL.** The one-reserve stated-sequence viability
arithmetic is complete as stated, including the infinite horizon. Not
yet joined: endogenous surplus from production and demand (1437--1441),
many reserves with different upkeep, shocks, governance of the reserve,
and the capstone join (1446).

**Not claimed.** No claim that surplus covers upkeep in any real
economy, forever or at all; the covering condition is a hypothesis
whose discharge is the empirical and institutional work, not this
proof.
-/

namespace PostWageInfiniteReproduction

noncomputable section

/-- One stated infinite-reproduction system. Each field on its own line
with its own type. -/
structure ReproductionSystem where
  initialReserve : ℝ
  surplus : ℕ → ℝ
  upkeep : ℕ → ℝ
#print axioms PostWageInfiniteReproduction.ReproductionSystem

/-- Reserve at a stated date, by the reproduction recursion. -/
def reserveAt (s : ReproductionSystem) : ℕ → ℝ
  | 0 => s.initialReserve
  | t + 1 => reserveAt s t + s.surplus t - s.upkeep t
#print axioms PostWageInfiniteReproduction.reserveAt

theorem reserve_recursion (s : ReproductionSystem) (t : ℕ) :
    reserveAt s (t + 1) =
      reserveAt s t + s.surplus t - s.upkeep t :=
  rfl
#print axioms PostWageInfiniteReproduction.reserve_recursion

theorem viable_forever (s : ReproductionSystem)
    (hcover : ∀ t : ℕ, s.upkeep t ≤ s.surplus t) :
    ∀ t : ℕ, s.initialReserve ≤ reserveAt s t
  | 0 => le_refl _
  | t + 1 => by
      have h := viable_forever s hcover t
      have hc := hcover t
      simp [reserveAt]
      linarith
#print axioms PostWageInfiniteReproduction.viable_forever

theorem reserve_monotone (s : ReproductionSystem)
    (hcover : ∀ t : ℕ, s.upkeep t ≤ s.surplus t) (t : ℕ) :
    reserveAt s t ≤ reserveAt s (t + 1) := by
  have hc := hcover t
  simp [reserveAt]
  linarith
#print axioms PostWageInfiniteReproduction.reserve_monotone

theorem constant_reserve_formula (r surplus upkeep : ℝ) :
    ∀ t : ℕ,
      reserveAt ⟨r, fun _ => surplus, fun _ => upkeep⟩ t =
        r + t * (surplus - upkeep)
  | 0 => by simp [reserveAt]
  | t + 1 => by
      have h := constant_reserve_formula r surplus upkeep t
      simp [reserveAt, h]
      ring
#print axioms PostWageInfiniteReproduction.constant_reserve_formula

theorem constant_shortfall_exhausts (r surplus upkeep : ℝ)
    (hshort : surplus < upkeep) :
    ∃ t : ℕ,
      reserveAt ⟨r, fun _ => surplus, fun _ => upkeep⟩ t < 0 := by
  obtain ⟨t, ht⟩ := exists_nat_gt (r / (upkeep - surplus))
  refine ⟨t, ?_⟩
  rw [constant_reserve_formula]
  have hpos : 0 < upkeep - surplus := by linarith
  have hmul : r < t * (upkeep - surplus) := by
    have h := (div_lt_iff₀ hpos).1 ht
    linarith [h]
  linarith
#print axioms PostWageInfiniteReproduction.constant_shortfall_exhausts

/-- Headline: recursion, viability at every date and monotonicity. -/
theorem post_wage_infinite_reproduction (s : ReproductionSystem)
    (hcover : ∀ t : ℕ, s.upkeep t ≤ s.surplus t) (t : ℕ) :
    (reserveAt s (t + 1) =
      reserveAt s t + s.surplus t - s.upkeep t) ∧
    (s.initialReserve ≤ reserveAt s t) ∧
    (reserveAt s t ≤ reserveAt s (t + 1)) := by
  exact ⟨reserve_recursion s t, viable_forever s hcover t,
    reserve_monotone s hcover t⟩
#print axioms PostWageInfiniteReproduction.post_wage_infinite_reproduction

/-- NEGATIVE: a one-unit constant shortfall exhausts a reserve of one
hundred in one hundred periods. -/
theorem small_shortfall_NEGATIVE :
    reserveAt ⟨100, fun _ => 24, fun _ => 25⟩ 1 = 99 ∧
    reserveAt ⟨100, fun _ => 24, fun _ => 25⟩ 100 = 0 ∧
    reserveAt ⟨100, fun _ => 24, fun _ => 25⟩ 101 = -1 := by
  rw [constant_reserve_formula, constant_reserve_formula,
    constant_reserve_formula]
  norm_num
#print axioms PostWageInfiniteReproduction.small_shortfall_NEGATIVE

/-- NEGATIVE: retaining nothing against positive upkeep ends quickly. -/
theorem zero_surplus_NEGATIVE :
    reserveAt ⟨100, fun _ => 0, fun _ => 25⟩ 1 = 75 ∧
    reserveAt ⟨100, fun _ => 0, fun _ => 25⟩ 4 = 0 := by
  rw [constant_reserve_formula, constant_reserve_formula]
  norm_num
#print axioms PostWageInfiniteReproduction.zero_surplus_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_reproduction_legs :
    (∀ (a c : ℝ), a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ c : ℝ, 0 < c →
      ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec (fun _ _ => (1 : ℝ)) x g +
          c) := by
  constructor
  · intro a c ha
    exact SelfReproduction.one_good_stock ha
  · intro c hc
    exact SelfReproduction.no_reproduction_one_good hc
#print axioms PostWageInfiniteReproduction.cited_reproduction_legs

/-- Non-vacuity witness: surplus above upkeep grows the reserve. -/
def witnessSystem : ReproductionSystem :=
  ⟨100, fun _ => 30, fun _ => 25⟩
#print axioms PostWageInfiniteReproduction.witnessSystem

theorem witness_concrete :
    reserveAt witnessSystem 1 = 105 ∧
    reserveAt witnessSystem 2 = 110 ∧
    reserveAt witnessSystem 10 = 150 ∧
    (∀ t : ℕ, (100 : ℝ) ≤ reserveAt witnessSystem t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show witnessSystem = ⟨100, fun _ => 30, fun _ => 25⟩ from rfl,
      constant_reserve_formula]
    norm_num
  · rw [show witnessSystem = ⟨100, fun _ => 30, fun _ => 25⟩ from rfl,
      constant_reserve_formula]
    norm_num
  · rw [show witnessSystem = ⟨100, fun _ => 30, fun _ => 25⟩ from rfl,
      constant_reserve_formula]
    norm_num
  · intro t
    exact viable_forever witnessSystem (fun _ => by norm_num [witnessSystem]) t
#print axioms PostWageInfiniteReproduction.witness_concrete

end

end PostWageInfiniteReproduction
