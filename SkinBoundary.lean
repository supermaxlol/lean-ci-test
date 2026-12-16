/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import BoundaryInterior

/-!
# Skin boundary (Stage 1482)

Full Formula roadmap 1467--1516, Stage 1482: `SkinBoundary`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `netInflux`
* `skinSlack`
* `slack_nonneg_iff`
* `net_influx_le_inflow`
* `inflow_above_capacity_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the inflow, the outflow and the boundary capacity.
**Derived:** net influx, skin slack and its sign criterion, and the NEGATIVE.

**Built on.** `BoundaryInterior`: `boundary_improvable`, `optimum_interior`, `sqrt_lip`, `sqrt_inada`. This stage states boundary influx against capacity; no boundary optimum is redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that the boundary filters harmful influx by itself, or a measured influx. Witness numbers are stated
numbers, not measurements.
-/

namespace SkinBoundary

noncomputable section

def netInflux (inflow : ℝ) (outflow : ℝ) : ℝ := inflow - outflow

def skinSlack (capacity : ℝ) (inflow : ℝ) : ℝ := capacity - inflow

theorem slack_nonneg_iff (capacity : ℝ) (inflow : ℝ) :
    0 ≤ skinSlack capacity inflow ↔ inflow ≤ capacity := by
  unfold skinSlack; constructor <;> intro h <;> linarith

theorem net_influx_le_inflow (inflow : ℝ) (outflow : ℝ)
    (h : 0 ≤ outflow) : netInflux inflow outflow ≤ inflow := by
  unfold netInflux; linarith

/-- NEGATIVE: inflow above capacity gives negative skin slack. -/
theorem inflow_above_capacity_NEGATIVE :
    skinSlack 5 8 = -3 ∧ skinSlack 5 8 < 0 ∧ netInflux 8 1 = 7 := by
  unfold skinSlack netInflux; norm_num

theorem headline (capacity : ℝ) (inflow : ℝ) (outflow : ℝ)
    (h1 : inflow ≤ capacity) (h2 : 0 ≤ outflow) :
    0 ≤ skinSlack capacity inflow ∧ netInflux inflow outflow ≤ inflow :=
  ⟨(slack_nonneg_iff capacity inflow).2 h1,
   net_influx_le_inflow inflow outflow h2⟩

theorem witness_concrete :
    skinSlack 10 4 = 6 ∧ netInflux 4 1 = 3 := by
  unfold skinSlack netInflux; norm_num

/-- Cited landed leg: `BoundaryInterior.sqrt_lip`. -/
theorem cited_leg (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, ∀ c : ℝ, ∀ d : ℝ, a ≤ d → d ≤ c →
      Real.sqrt c - Real.sqrt d ≤ M * (c - d) :=
  BoundaryInterior.sqrt_lip a ha

#print axioms SkinBoundary.netInflux
#print axioms SkinBoundary.skinSlack
#print axioms SkinBoundary.slack_nonneg_iff
#print axioms SkinBoundary.net_influx_le_inflow
#print axioms SkinBoundary.inflow_above_capacity_NEGATIVE
#print axioms SkinBoundary.headline
#print axioms SkinBoundary.witness_concrete
#print axioms SkinBoundary.cited_leg

end

end SkinBoundary
