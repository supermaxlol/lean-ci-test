/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EnergyAllocation

/-!
# Autonomous energy and compute supply (Stage 1424)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1424: energy
and computational infrastructure as endogenous production inputs.
Stage 1421 proved energy is essential in the bottleneck technology;
this stage derives how much energy and hardware a target compute
service requires, and what investment in generation closes an energy
gap. Scarcity does not disappear in the post-wage regime, and energy
is where it binds first.

The restricted layer is the two-cap compute technology: compute
services are the smaller of installed hardware `H` and energy-
supported compute `E / e`, where `e > 0` is energy per unit compute.
Requirements for a target service level, the idle-input boundaries
and the generation-investment threshold are derived exactly.
Generation supply is `E0 + η * I_E`: existing supply plus supplied
yield `η` per unit of generation investment. Prices are not derived
here; Stage 1134 derived energy and compute prices in the earlier
programme, and joining quantities to those prices is later work.

**Results.**

* `compute_le_hardware`, `compute_le_energy`: compute services are
  capped by hardware and by energy separately.
* `compute_pos_iff`: compute services are positive exactly when
  hardware and energy are both positive.
* `target_feasible_iff`: a target service level `C0` is feasible
  exactly when hardware covers it and energy covers `e * C0`. Both
  requirements are necessary; neither substitutes for the other.
* `energy_requirement`: the energy required for target `C0` is
  exactly `e * C0`, as a threshold: supply at or above it (with
  hardware in place) delivers the target, supply below it does not.
* `generation_threshold`: generation investment closes the gap to a
  target exactly when it reaches `(e * C0 - E0) / η`; the threshold
  is derived, not asserted.
* `extra_energy_idle` (NEGATIVE): once energy supports all installed
  hardware, more energy adds no compute services. Energy investment
  beyond the hardware cap is idle.
* `extra_hardware_idle` (NEGATIVE): once hardware exceeds what
  energy supports, more hardware adds no compute services. The two
  idle boundaries are symmetric; only the binding input has a
  marginal product.
* `allocation_bridge`: by Stage 815's allocation arithmetic in
  `EnergyAllocation.q_le`, allocated compute is capped by energy
  per unit compute among its other caps.
* `witness_nonvacuous`: stated numbers at which energy binds,
  hardware is partly idle, and the generation threshold is exact.

**Built on.** Stage 815 (`EnergyAllocation.Q`, `q_le`,
`more_energy_useless` -- bottleneck allocation with energy among the
caps). Stage 1421 in prose: the essentiality of energy that makes
this stage necessary. Stage 1134 in prose: energy supply chosen by
producers, whose prices this quantity layer does not re-derive.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| hardware `H`, energy supply `E` | compute services and their caps |
| energy per unit compute `e > 0` | exact feasibility condition for a target |
| target service level `C0` | energy requirement `e * C0` |
| existing supply `E0`, generation yield `η` | generation-investment threshold |
| two-cap technology form | idle-input boundaries on both sides |

**Status: PARTIAL.** Quantity requirements and thresholds are proved
as stated. Energy and compute prices, generation cost, storage,
intermittency and grid constraints are not in this layer; supply is
a quantity with a supplied yield, not yet an investment decision
under prices.

**Not claimed.** That any real system has this energy intensity,
that generation investment yields `η`, or any capacity number.
-/

noncomputable section

namespace AutonomousEnergyAndComputeSupply

/-- Compute services: the smaller of hardware and energy-supported
compute. -/
def computeServices (H E e : ℝ) : ℝ :=
  min H (E / e)

theorem compute_le_hardware (H E e : ℝ) :
    computeServices H E e ≤ H :=
  min_le_left _ _

theorem compute_le_energy (H E e : ℝ) :
    computeServices H E e ≤ E / e :=
  min_le_right _ _

theorem compute_pos_iff {H E e : ℝ} (he : 0 < e) :
    0 < computeServices H E e ↔ 0 < H ∧ 0 < E := by
  unfold computeServices
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le h (min_le_left _ _),
      (div_pos_iff_of_pos_right he).1
        (lt_of_lt_of_le h (min_le_right _ _))⟩
  · rintro ⟨hH, hE⟩
    exact lt_min hH (div_pos hE he)

/-- A target service level is feasible exactly when hardware and
energy each cover it. -/
theorem target_feasible_iff {H E e C0 : ℝ} (he : 0 < e) :
    C0 ≤ computeServices H E e ↔ C0 ≤ H ∧ e * C0 ≤ E := by
  unfold computeServices
  constructor
  · intro h
    refine ⟨le_trans h (min_le_left _ _), ?_⟩
    have h2 : C0 ≤ E / e := le_trans h (min_le_right _ _)
    have h3 := (le_div_iff₀ he).1 h2
    linarith
  · rintro ⟨hH, hE⟩
    exact le_min hH ((le_div_iff₀ he).2 (by linarith))

/-- The energy requirement for a target is exactly `e * C0`, as a
threshold on both sides. -/
theorem energy_requirement {H e C0 : ℝ} (he : 0 < e) (hH : C0 ≤ H) :
    (∀ E, e * C0 ≤ E → C0 ≤ computeServices H E e) ∧
      (∀ E, E < e * C0 → computeServices H E e < C0) := by
  constructor
  · intro E hE
    exact (target_feasible_iff he).2 ⟨hH, hE⟩
  · intro E hE
    unfold computeServices
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [div_lt_iff₀ he]
    linarith [hE]

/-- Generation investment closes the energy gap to a target exactly
at the derived threshold. -/
theorem generation_threshold {E0 η e C0 IE : ℝ} (hη : 0 < η) :
    e * C0 ≤ E0 + η * IE ↔ (e * C0 - E0) / η ≤ IE := by
  rw [div_le_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- NEGATIVE: energy beyond what installed hardware can use adds no
compute services. -/
theorem extra_energy_idle {H E E' e : ℝ} (he : 0 < e)
    (hH : H ≤ E / e) (hE : E ≤ E') :
    computeServices H E' e = computeServices H E e := by
  unfold computeServices
  have h1 : H ≤ E' / e :=
    le_trans hH (div_le_div_of_nonneg_right hE he.le)
  rw [min_eq_left h1, min_eq_left hH]

/-- NEGATIVE: hardware beyond what energy supports adds no compute
services. -/
theorem extra_hardware_idle {H H' E e : ℝ}
    (hE : E / e ≤ H) (hH : H ≤ H') :
    computeServices H' E e = computeServices H E e := by
  unfold computeServices
  rw [min_eq_right (le_trans hE hH), min_eq_right hE]

/-- Bridge to Stage 815 allocation caps. -/
theorem allocation_bridge (H Eg e C N Dm : ℝ) :
    EnergyAllocation.Q H Eg e C N Dm ≤ Eg / e :=
  (EnergyAllocation.q_le H Eg e C N Dm).2.1

/-- Non-vacuity: hardware `10`, energy `12` at intensity `2` gives
`6` units of compute with energy binding; the generation threshold
for a target of `10` from existing supply `12` at yield `2` is
investment `4`. -/
theorem witness_nonvacuous :
    computeServices 10 12 2 = 6 ∧
      computeServices 20 12 2 = 6 ∧
      computeServices 10 40 2 = 10 ∧
      (2 * 10 - 12) / 2 = 4 ∧
      (2 : ℝ) * 10 ≤ 12 + 2 * 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [computeServices]

end AutonomousEnergyAndComputeSupply

#print axioms AutonomousEnergyAndComputeSupply.target_feasible_iff
#print axioms AutonomousEnergyAndComputeSupply.generation_threshold
#print axioms AutonomousEnergyAndComputeSupply.extra_energy_idle
#print axioms AutonomousEnergyAndComputeSupply.witness_nonvacuous
