/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DemographyAndMigration

/-!
# Entrant dilution race (Stage 1764)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §5): population entry versus issuance,
composing the exact published base `DemographyAndMigration`
(Stage 1375; lifecycle 1372, intergenerational 1376, human
capital 1599 and the 1732 bridge are cited, not reproved). No
equilibrium predicate is redefined and no separate draft is
imported.

**Headline.** The race has an exact threshold. If total ownership
claims grow by factor `g` while the entrant population grows by
factor `h > g`, ownership per capita is multiplied by exactly
`g / h < 1` and strictly falls (`issuance_race_threshold`).
Issuance growing in exact proportion to population holds capital
per capita constant (`issuance_matching_entrants_preserves`,
composing `DemographyAndMigration.capital_and_ownership_dilution`),
while entrant children at fixed adults strictly raise the
dependency ratio (`entrant_dependency_rises`, composing
`DemographyAndMigration.dependency_and_support`). Entrants must
acquire claims at the population growth rate merely to stand
still.

**Kill criterion applied.** Fertility/mortality/pension dynamics,
the entrants' claim-acquisition path over time, and the
identification of population/shares with the Stage 1656/1716
joint tuple would each be a new supplied field; they are
labelled PARTIAL below and the stage stops there.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Initial claims `S`, population `p`, growth factors `g, h` | Supplied hypotheses |
| Demographic economy fields (child-rearing cost etc.) | Supplied (base structure) |
| Exact dilution factor `g / h`; matching-issuance constancy; dependency rise | Derived in-proof from the named base theorems |
| Fertility/mortality/pension dynamics; entrant acquisition path; tuple identification | Not claimed; PARTIAL residual |

**NEGATIVE.** `fixed_shares_dilute_NEGATIVE`: with total shares
fixed, any entrant population growth strictly lowers ownership
per capita -- no issuance-free stationarity.

**Non-vacuity.** `witness_concrete`: claims `100` over population
`10` is `10` per capita; issuance factor `3/2` against population
factor `2` gives `15/2 < 10`.

**Status: PARTIAL.** The race threshold is exact; the demographic
dynamics and tuple-identification residuals above are not
discharged.
-/

namespace EntrantDilutionRace

open DemographyAndMigration

/-- **Headline.** Issuance factor `g` below entrant-population
factor `h` multiplies ownership per capita by exactly `g / h`
and strictly dilutes it. -/
theorem issuance_race_threshold {S p g h : ℝ}
    (hS : 0 < S) (hp : 0 < p) (hg : 0 < g) (hgh : g < h) :
    ownershipPerCapita (g * S) (h * p)
        = (g / h) * ownershipPerCapita S p ∧
    ownershipPerCapita (g * S) (h * p)
        < ownershipPerCapita S p := by
  have hh : 0 < h := lt_trans hg hgh
  have heq : ownershipPerCapita (g * S) (h * p)
      = (g / h) * ownershipPerCapita S p := by
    unfold ownershipPerCapita
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < ownershipPerCapita S p := by
    unfold ownershipPerCapita
    positivity
  have hlt : g / h < 1 := (div_lt_one hh).mpr hgh
  nlinarith [mul_pos (show (0 : ℝ) < 1 - g / h by linarith) hpos]

/-- **Matching issuance (separate leg).** Capital scaled in exact
proportion to population holds capital per capita constant,
composed from `capital_and_ownership_dilution`. -/
theorem issuance_matching_entrants_preserves
    {capital p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    capitalPerCapita (capital * (p₂ / p₁)) p₂
      = capitalPerCapita capital p₁ :=
  capital_and_ownership_dilution.2.2.1 capital p₁ p₂ hp₁ hp₂

/-- **Dependency leg (separate).** More entrant children at fixed
adults and old strictly raise the dependency ratio, composed
from `dependency_and_support`. -/
theorem entrant_dependency_rises {e : DemographicEconomy}
    (hcost : 0 < e.childRearingCost)
    {c₁ c₂ adults old : ℝ} (ha : 0 < adults) (hc : c₁ < c₂) :
    dependencyRatio c₁ adults old
      < dependencyRatio c₂ adults old :=
  (dependency_and_support hcost).2.1 c₁ c₂ adults old ha hc

/-- **NEGATIVE.** Fixed total shares plus entrant growth strictly
dilutes ownership per capita. -/
theorem fixed_shares_dilute_NEGATIVE {S p₁ p₂ : ℝ}
    (hS : 0 < S) (hp₁ : 0 < p₁) (hp₂ : p₁ < p₂) :
    ownershipPerCapita S p₂ < ownershipPerCapita S p₁ ∧
    ownershipPerCapita S p₂ ≠ ownershipPerCapita S p₁ :=
  ⟨capital_and_ownership_dilution.2.1 S p₁ p₂ hS hp₁ hp₂,
   ne_of_lt
     (capital_and_ownership_dilution.2.1 S p₁ p₂ hS hp₁ hp₂)⟩

/-- **Non-vacuity witness.** `100/10 = 10`; factor `3/2` issuance
against factor `2` population gives `15/2 < 10`. -/
theorem witness_concrete :
    ownershipPerCapita 100 10 = 10 ∧
    ownershipPerCapita ((3 / 2) * 100) (2 * 10) = 15 / 2 ∧
    ownershipPerCapita ((3 / 2) * 100) (2 * 10)
      < ownershipPerCapita 100 10 := by
  norm_num [ownershipPerCapita]

end EntrantDilutionRace

#print axioms EntrantDilutionRace.issuance_race_threshold
#print axioms EntrantDilutionRace.issuance_matching_entrants_preserves
#print axioms EntrantDilutionRace.entrant_dependency_rises
#print axioms EntrantDilutionRace.fixed_shares_dilute_NEGATIVE
#print axioms EntrantDilutionRace.witness_concrete
