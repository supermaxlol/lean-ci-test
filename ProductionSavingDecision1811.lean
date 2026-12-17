/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointMarketOwnershipBalance1810
import ComputeAugmentedProduction

/-!
# Production, saving and restated-target decisions
(Stage 1811, Closures A and B)

Status: PARTIAL. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL.

Decisions formalised, not parameter fits. First, the
restated Strong target of Stage 1807 is adopted as the
target predicate: its derived legs hold at the witness
while legacy `s_eq` and the esc book-stock identification
fail there, so the legacy condition is not forced by
solving a parameter. Second, production restatement uses
the existing Stage 1167 Cobb-Douglas technology with
labour, productive capital and compute capital inside
production: factor prices are positive marginal products,
the wage is the labour derivative, and marginal-product
payments exhaust output. This contrasts with Stage 1803
linear production, where labour is absent, its marginal
product is zero and interior hours are not a firm optimum
at a positive wage (Stage 1808). Third, saving remains
the derived log-regime household optimum inside the
restated target, and the Euler candidate is exactly the
income-growth condition of Stage 1809, not a consequence
of the saving rule.

Not claimed: Cobb-Douglas production is not yet integrated
into the Stage 1803 successor, income, saving, price and
ownership functions; that migration, firm quantity choice
and entry optimisation, infinite-horizon household
optimisation, and general Strong existence remain OPEN.
This stage is the decision and interface layer, honestly
labelled, built only on existing modules.

Juxtaposition label: the Cobb-Douglas factor-price legs
and the Stage 1803 successor, income, saving, price and
ownership legs are juxtaposed in one headline package.
They are not one integrated production economy. No
theorem here identifies Cobb-Douglas output, wage or
factor payments with Stage 1803 output, wage, income or
successor coordinates, and the witness values differ
across the two representations. Translation between the
two production ontologies is partial and lossy until a
migration theorem proves which coordinates correspond,
which are lost, and which conclusions survive.
-/

namespace ProductionSavingDecision1811

open ConstructiveDatedEconomy1803 CanonicalBridge1804
open RestatedStrongTarget1807 FirmContestability1808
open JointMarketOwnershipBalance1810

/-- Restated production output: Stage 1167 Cobb-Douglas
with productive capital, labour and compute capital. -/
noncomputable def productionOutput
    (A alpha gamma K L Kc : ℝ) : ℝ :=
  ComputeAugmentedProduction.Y A alpha gamma K L Kc

/-- Headline PARTIAL decision package. Cobb-Douglas factor
prices are positive, marginal-product payments exhaust
output, and the wage is the labour derivative; by contrast
Stage 1803 interior hours are not a firm optimum at a
positive wage. The restated target holds at its witness
while legacy `s_eq` fails. The Euler candidate at one step
is exactly income growth. Composition only: Stage 1167
`prices_pos`, `euler_augmented`, `hasDerivAt_L`; Stage 1808
`interior_hours_not_optimum`; Stage 1807
`legacy_not_restated`; Stage 1809
`euler_claimPrice_iff`. -/
theorem headline_PARTIAL {I J : Type*} [Fintype I]
    [Nonempty I] (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) (hw : 0 < wage par t z)
    {A alpha gamma K L Kc : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hsum : alpha + gamma < 1) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hKc : 0 < Kc)
    (z' : DatedState I) (i : I)
    (hbeta : par.beta i ≠ -1) :
    (0 < ComputeAugmentedProduction.rentC A alpha gamma K L Kc
      ∧ 0 < ComputeAugmentedProduction.wageC A alpha gamma K L Kc
      ∧ 0 < ComputeAugmentedProduction.rC A alpha gamma K L Kc)
    ∧ ComputeAugmentedProduction.rentC A alpha gamma K L Kc * K
        + ComputeAugmentedProduction.wageC A alpha gamma K L Kc * L
        + ComputeAugmentedProduction.rC A alpha gamma K L Kc * Kc
      = productionOutput A alpha gamma K L Kc
    ∧ HasDerivAt
        (fun x => productionOutput A alpha gamma K x Kc)
        (ComputeAugmentedProduction.wageC A alpha gamma K L Kc) L
    ∧ firmProfitAtLabour par t z (Fintype.card I : ℝ)
        < firmProfitAtLabour par t z 0
    ∧ RestatedStrongTarget witnessPar 0 witnessState
    ∧ ¬ SEqCondition witnessPar 0 witnessState
    ∧ (consumption par (t + 1) z' i
          = par.beta i * (1 / claimPrice par t z)
            * consumption par t z i
        ↔ income par (t + 1) z' i
          = par.beta i * (1 / claimPrice par t z)
            * income par t z i) :=
  ⟨ComputeAugmentedProduction.prices_pos A alpha gamma K L Kc
      halpha hgamma hsum hA hK hL hKc,
    ComputeAugmentedProduction.euler_augmented A alpha gamma
      K L Kc hK hL hKc,
    ComputeAugmentedProduction.hasDerivAt_L A alpha gamma K L Kc hL,
    interior_hours_not_optimum par t z hw,
    legacy_not_restated.1, legacy_not_restated.2.1,
    EulerGovernanceTVC1809.euler_claimPrice_iff par t z z' i
      hbeta⟩

/-- Witness applying the headline: Cobb-Douglas
`A = 1`, `alpha = 1 / 2`, `gamma = 1 / 4`, `K = Kc = 1`,
`L = 16`, so output is `2` and factor payments are
`1`, `1 / 2`, `1 / 2`; Stage 1803 witness wage `3 / 4`
positive; Euler leg at the witness successor. -/
theorem headline_witness :
    productionOutput 1 (1 / 2) (1 / 4) 1 16 1 = 2
      ∧ ComputeAugmentedProduction.rentC 1 (1 / 2) (1 / 4)
            1 16 1 * 1
          + ComputeAugmentedProduction.wageC 1 (1 / 2) (1 / 4)
              1 16 1 * 16
          + ComputeAugmentedProduction.rC 1 (1 / 2) (1 / 4)
              1 16 1 * 1
        = 2
      ∧ RestatedStrongTarget witnessPar 0 witnessState
      ∧ ¬ SEqCondition witnessPar 0 witnessState := by
  have h := headline_PARTIAL witnessPar 0 witnessState
    (by norm_num [wage, labour, output, witnessPar,
      witnessState])
    (A := 1) (alpha := 1 / 2) (gamma := 1 / 4)
    (K := 1) (L := 16) (Kc := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (successor witnessPar 0 witnessState) 0
    (by norm_num [witnessPar])
  have hY : productionOutput 1 (1 / 2) (1 / 4) 1 16 1 = 2 := by
    norm_num [productionOutput, ComputeAugmentedProduction.Y]
  exact ⟨hY, h.2.1.trans hY, h.2.2.2.2.1,
    h.2.2.2.2.2.1⟩

/-- NEGATIVE, same decision model: essential compute at
zero compute capital gives zero Cobb-Douglas output while
the Stage 1803 linear witness output is positive, and the
Euler candidate fails at the Stage 1803 witness path.
Production restatement changes the economy; it is not a
reinterpretation of the linear definitions. Composition
with Stage 1167 `no_compute_no_output` and Stage 1809
`euler_NEGATIVE`. -/
theorem restatement_NEGATIVE :
    productionOutput 1 (1 / 2) (1 / 4) 1 16 0 = 0
      ∧ output witnessPar 0 witnessState = 3
      ∧ ¬ EulerGovernanceTVC1809.EulerCandidate witnessPar
          EulerGovernanceTVC1809.witnessPath := by
  refine ⟨?_, ConstructiveDatedEconomy1803.witness_concrete.1,
    EulerGovernanceTVC1809.euler_NEGATIVE⟩
  have h := ComputeAugmentedProduction.no_compute_no_output
    1 (1 / 2) (1 / 4) 1 16 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.1

end ProductionSavingDecision1811

#print axioms ProductionSavingDecision1811.headline_PARTIAL
#print axioms ProductionSavingDecision1811.headline_witness
#print axioms ProductionSavingDecision1811.restatement_NEGATIVE
