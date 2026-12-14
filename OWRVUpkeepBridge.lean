/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OpenWorldRecursiveViability.Resources.CapacityCost
import HardwareObsolescenceShocks

/-!
# Bridge to the OWRV library: upkeep of a compute project (Stage 1139)

The OWRV library (`OpenWorldRecursiveViabilityLib`, pinned by commit) proves when a system that pays
for its responses out of a reserve can stay inside its band forever. Its `CapacityCost` model is

  e' = (1 - η) e + v - u,   R' = R + g - κ |u|,   viable while `|e| ≤ X` and `R ≥ 0`.

Here it is read as a compute project. `e` is the hardware stock's gap from its target, `v = δB` the
capacity lost each period, `u` the replacement bought, `r` the most that can be bought in a period,
`κ = q` the price of hardware, `g` the rent the project earns, `R` its cash reserve, and `η = 0`.
The reading is a definition (`projectSys`), so nothing about the mapping is assumed.

* `sustainable_iff`: the project can keep its capacity in band forever, from some start, exactly
  when `δB ≤ r` and `q δB ≤ g` (OWRV `kern_nonempty_iff`).
* `competitive_sustainable`: at Stage 1125's competitive rent `g = q (δh + ρ) B` a project with
  `δh B ≤ r` is sustainable, and `owners_surplus`: what is left after upkeep is `q ρ B`, the
  owners' return.
* `obsolete_unsustainable` (NEGATIVE): after Stage 1138's shock, when the new net rent per unit
  `c' - u` falls below `q δh`, no start is sustainable. A reserve only delays the end
  (OWRV `upkeep_necessary`, and Stage 1138's `reserve_not_insurance`).

**Built on.** OWRV `CapacityCost` (`costSys`, `kern_nonempty_iff`), Stage 1138 (`V`,
`capital_loss`), Stage 1125 (holding cost `q (δh + ρ)`).

**Status: PROVED** for the stated model: linear decay, constant prices, one project.

**Not claimed.** Anything from OWRV's empirical or simulation work. Uncertain shocks.
-/

namespace OWRVUpkeepBridge

open OWRV.RecursiveViability OWRV.CapacityCost

/-- A compute project as an OWRV upkeep system. -/
noncomputable abbrev projectSys (q δB r X g : ℝ) := costSys 0 δB r X q g

/-- **Sustainable exactly when replacement is feasible and paid for out of rent.** -/
theorem sustainable_iff {q δB r X g : ℝ} (hq : 0 < q) (hd : 0 ≤ δB) (hX : 0 ≤ X) (hr : 0 ≤ r) :
    (Kern (projectSys q δB r X g)).Nonempty ↔ δB ≤ r ∧ q * δB ≤ g := by
  have h := kern_nonempty_iff (v := δB) (r := r) (X := X) (κ := q) (g := g) le_rfl zero_le_one
    (by simpa using hd) hX hr hq
  simpa using h

/-- **At the competitive rent the project is sustainable.** -/
theorem competitive_sustainable {q δh ρ B r X : ℝ} (hq : 0 < q) (hδ : 0 ≤ δh) (hρ : 0 ≤ ρ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hcap : δh * B ≤ r) :
    (Kern (projectSys q (δh * B) r X (q * (δh + ρ) * B))).Nonempty := by
  have hd : 0 ≤ δh * B := mul_nonneg hδ hB
  refine (sustainable_iff hq hd hX (le_trans hd hcap)).mpr ⟨hcap, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hq.le hρ) hB]

/-- **The surplus over upkeep is the owners' return.** -/
theorem owners_surplus (q δh ρ B : ℝ) : q * (δh + ρ) * B - q * (δh * B) = q * ρ * B := by ring

/-- **NEGATIVE: after an obsolescence shock that cuts net rent below upkeep, no start is
sustainable.** -/
theorem obsolete_unsustainable {q δh B r X c' u : ℝ} (hq : 0 < q) (hδ : 0 ≤ δh) (hB : 0 < B)
    (hX : 0 ≤ X) (hr : 0 ≤ r) (hshock : c' - u < q * δh) :
    Kern (projectSys q (δh * B) r X ((c' - u) * B)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, sustainable_iff hq (mul_nonneg hδ hB.le) hX hr]
  rintro ⟨-, h⟩
  nlinarith

/-- The shock that ends sustainability is the one that pushes the used value below
`q δh / (δh + ρ)`, linked to Stage 1138's value. -/
theorem shock_in_value {q u δh ρ c' : ℝ} (hr : 0 < δh + ρ) :
    c' - u < q * δh ↔ HardwareObsolescenceShocks.V u δh ρ c' < q * δh / (δh + ρ) := by
  unfold HardwareObsolescenceShocks.V; exact (div_lt_div_iff_of_pos_right hr).symm

end OWRVUpkeepBridge

#print axioms OWRVUpkeepBridge.sustainable_iff
#print axioms OWRVUpkeepBridge.competitive_sustainable
#print axioms OWRVUpkeepBridge.owners_surplus
#print axioms OWRVUpkeepBridge.obsolete_unsustainable
#print axioms OWRVUpkeepBridge.shock_in_value
