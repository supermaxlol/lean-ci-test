/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import EndogenousWealthDistribution

/-!
# Universal productive ownership (Stage 1429)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1429: study
mechanisms for distributing productive ownership broadly. Universal
ownership is derived as an institutional arrangement (equal issuance),
not assumed to arise from automation.

**Results.**

* `equal_shares_sum_one`: equal shares over a non-empty finite
  household set sum to one.
* `equal_dividend_positive`: at the equal share, positive profit pays
  every household a positive dividend.
* `equal_issuance_converges`: if a positive fraction of new units is
  issued equally while the stock grows, every household's share
  converges to the equal share, from any starting share (Stage 251).
* `pro_rata_never_equalises_NEGATIVE` (NEGATIVE): with zero equal
  issuance, an unequal starting share stays unequal forever; automation
  with pro-rata issuance does not broaden ownership.
* `witness_concrete`: four households, equal share `1/4`, profit `80`
  pays each household `20`.

**Supplied:** household count, profit, growth rate, equal-issuance
fraction, starting share.
**Derived:** equal-share accounting, dividend positivity, convergence,
the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.universal_issuance_converges` and
`pro_rata_preserves` (Stage 251), cited as proved there.

**Status: PARTIAL.** The equal-issuance mechanism is proved as stated
for one share path. Not yet joined: who issues, legal form of units,
population change, secondary trading undoing equality, governance
rights attached to shares.

**Not claimed.** No claim that equal issuance is adopted, lawful, or
stable under trading; no claim about any real distribution.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`EndogenousWealthDistribution.grant_interior_limit_joined`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace UniversalProductiveOwnership

noncomputable section

open Finset Filter Topology

variable {H : Type*} [Fintype H]

/-- The equal share among `n` households. -/
def equalShare (n : ℕ) : ℝ := 1 / n

theorem equal_shares_sum_one [Nonempty H] :
    ∑ _h : H, equalShare (Fintype.card H) = 1 := by
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, equalShare]
  field_simp

theorem equal_dividend_positive (n : ℕ) (hn : 0 < n) (profit : ℝ)
    (hp : 0 < profit) : 0 < equalShare n * profit := by
  apply mul_pos _ hp
  unfold equalShare
  exact div_pos one_pos (by exact_mod_cast hn)

theorem equal_issuance_converges (n : ℕ) (growth frac start : ℝ)
    (hg : 0 < growth) (hf : 0 < frac) (hf1 : frac ≤ 1) :
    Tendsto (AutomationOwnership.shareAt growth frac (equalShare n) start)
      atTop (𝓝 (equalShare n)) :=
  AutomationOwnership.universal_issuance_converges growth frac
    (equalShare n) start hg hf hf1

/-- NEGATIVE: pro-rata issuance freezes inequality forever. -/
theorem pro_rata_never_equalises_NEGATIVE (n : ℕ) (growth start : ℝ)
    (hg : 1 + growth ≠ 0) (hne : start ≠ equalShare n) (t : ℕ) :
    AutomationOwnership.shareAt growth 0 (equalShare n) start t ≠
      equalShare n := by
  rw [AutomationOwnership.pro_rata_preserves growth (equalShare n) start hg t]
  exact hne

theorem witness_concrete :
    equalShare 4 = 1 / 4 ∧ equalShare 4 * 80 = 20 ∧
    ∑ _h : Fin 4, equalShare 4 = 1 := by
  refine ⟨by norm_num [equalShare], by norm_num [equalShare], ?_⟩
  norm_num [equalShare, Finset.sum_const, Finset.card_univ]

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `EndogenousWealthDistribution.grant_interior_limit_joined`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {I : Type*} {κ : Type*} {J : Type*}
  [inst : Fintype I] [DecidableEq I] [Nonempty I] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
  (γ lam : ℝ),
  0 < γ →
    0 ≤ lam →
      lam < 1 →
        (∀ (j : I), 0 < par.βi j) →
          ∃ ss,
            VotedOwnership.Simplex ss ∧
              ConstrainedShares.stepK γ lam (OwnershipShareMap.weightsOf par) ss = ss ∧
                (∀ (x0 : I → ℝ),
                    VotedOwnership.Simplex x0 →
                      ∀ (i : I),
                        Filter.Tendsto
                          (fun t => UnequalPatienceComputeGE.sharePath γ lam (OwnershipShareMap.weightsOf par) x0 t i)
                          Filter.atTop (nhds (ss i))) ∧
                  (∀ (ss' : I → ℝ),
                      VotedOwnership.Simplex ss' →
                        ConstrainedShares.stepK γ lam (OwnershipShareMap.weightsOf par) ss' = ss' → ss' = ss) ∧
                    (∀ (i j : I), par.βi i < par.βi j → ss i < ss j) ∧
                      (∀ (i : I), (1 - lam) * γ / ↑(Fintype.card I) / (1 + γ) ≤ ss i ∧ 0 < ss i) ∧
                        (∀ (i : I),
                            ss i ≤ 1 - (↑(Fintype.card I) - 1) * ((1 - lam) * γ / ↑(Fintype.card I) / (1 + γ))) ∧
                          CaptureConcentration.herf ss ≤
                              1 - (↑(Fintype.card I) - 1) * ((1 - lam) * γ / ↑(Fintype.card I) / (1 + γ)) ∧
                            1 / ↑(Fintype.card I) ≤ CaptureConcentration.herf ss :=
  @EndogenousWealthDistribution.grant_interior_limit_joined
#print axioms UniversalProductiveOwnership.headline_bridge

end UniversalProductiveOwnership

#print axioms UniversalProductiveOwnership.equal_shares_sum_one
#print axioms UniversalProductiveOwnership.equal_dividend_positive
#print axioms UniversalProductiveOwnership.equal_issuance_converges
#print axioms UniversalProductiveOwnership.pro_rata_never_equalises_NEGATIVE
#print axioms UniversalProductiveOwnership.witness_concrete
