/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLabourAndHours

/-!
# Transition labour and dividends (Stage 1671)

Roadmap Closure 1667--1716, Milestone 46, Stage 1671:
`TransitionLabourDividends`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit.

Stages 1628/1641/1650 read dated labour at one date or tuple.
This stage states the transition reading quantified over every
date, with non-labour income derived as in Stage 1669 (dated
dividend on ownership shares plus named transfers, defined here
as `derivedM` in the same form so this file stands alone):
at every date, hours are the Stage 1003 optimum at derived
income, lie in `[0, 1)`, aggregate to mass-weighted labour
between zero and total mass (Stage 1179 `hours_path`), and
aggregate derived income equals the net return on the dated
stock plus aggregate transfers (in-file identity). Labour supply
along the whole transition is therefore a function of derived
dividends, ownership and wages — no supplied `m_i` path enters.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, wage/return/capital paths, shares path, transfers | Supplied (transfers named) |
| Shares sum to one at every date | Supplied hypothesis |
| Derived income path; hours optimal at it at every date, in `[0,1)` | Derived (Stage 1179) |
| Aggregate labour definition and bounds at every date | Derived (Stage 1179) |
| Aggregate derived income `= ρ t * Kpath t + ∑ μ_i tr t i` at every date | Derived (in-file) |
| Wage/return paths generated; ownership law for shares path | Not here; Stages 1672/1674 |
| Positive hours for every type at every date | Not derived; NEGATIVE below |

**NEGATIVE.** `idle_corner_on_transition_NEGATIVE`: at any date, a
type at or beyond the idle corner on derived income works zero
hours while aggregate labour stays positive when some type is
interior (Stage 1179 `idle_corner_path`). The transition labour
path is not interior type by type.

**Non-vacuity.** `witness_concrete`: unit data, wage `2`, zero
transfers — derived income `1` at date `0`, hours in `[0, 1)`,
aggregate labour at most total mass.

**Status: PARTIAL (COMPOSE).** Transition labour is derived from
dividends and ownership at every date, modulo named transfers and
supplied wage/return/share paths, whose generation is Stages
1672/1674.
-/

namespace TransitionLabourDividends

open scoped BigOperators

/-- Derived non-labour income, as in Stage 1669: dated dividend
plus named transfers. -/
noncomputable def derivedM {I : Type*} (ρ : ℕ → ℝ) (x : ℕ → I → ℝ)
    (Kpath : ℕ → ℝ) (μ : I → ℝ) (tr : ℕ → I → ℝ)
    (t : ℕ) (i : I) : ℝ :=
  TransitionDividendLabour.dividend ρ x Kpath μ i t + tr t i

/-- **Headline (COMPOSE, PARTIAL).** At every date of the
transition: hours optimal at derived income, in `[0, 1)`,
aggregate labour mass-bounded, and aggregate derived income
equal to the net return on the stock plus aggregate transfers. -/
theorem transition_labour_dividends_PARTIAL
    {I : Type*} [Fintype I] [Nonempty I]
    (μ φ : I → ℝ) (w ρ Kpath : ℕ → ℝ) (x : ℕ → I → ℝ)
    (tr : ℕ → I → ℝ)
    (hw : ∀ t, 0 < w t) (hρ : ∀ t, 0 ≤ ρ t)
    (hx : ∀ t i, 0 ≤ x t i) (hKpath : ∀ t, 0 ≤ Kpath t)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (htr : ∀ t i, 0 ≤ tr t i)
    (hxsum : ∀ t, ∑ i, x t i = 1) :
    ∀ t : ℕ,
      (∀ i, TransitionDividendLabour.hours w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ i t
        = LabourAllTypes.lopt (w t) (derivedM ρ x Kpath μ tr t i)
            (φ i)) ∧
      (∀ i, 0 ≤ TransitionDividendLabour.hours w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ i t ∧
        TransitionDividendLabour.hours w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ i t < 1) ∧
      TransitionDividendLabour.labourAgg μ w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ t
        = ∑ i, μ i * TransitionDividendLabour.hours w
            (fun t i => derivedM ρ x Kpath μ tr t i) φ i t ∧
      0 ≤ TransitionDividendLabour.labourAgg μ w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ t ∧
      TransitionDividendLabour.labourAgg μ w
          (fun t i => derivedM ρ x Kpath μ tr t i) φ t
        ≤ ∑ i, μ i ∧
      (∑ i, μ i * derivedM ρ x Kpath μ tr t i
        = ρ t * Kpath t + ∑ i, μ i * tr t i) := by
  have hm : ∀ t i, 0 ≤ derivedM ρ x Kpath μ tr t i := by
    intro t i
    apply add_nonneg _ (htr t i)
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t))) (hμ i).le
  intro t
  obtain ⟨hhours, hbounds, haggdef, hagg0, haggmass⟩ :=
    TransitionDividendLabour.hours_path hw hm hφ
      (fun i => (hμ i).le) t
  have hagg : ∑ i, μ i * derivedM ρ x Kpath μ tr t i
      = ρ t * Kpath t + ∑ i, μ i * tr t i := by
    have hterm : ∀ i, μ i * derivedM ρ x Kpath μ tr t i
        = ρ t * Kpath t * x t i + μ i * tr t i := by
      intro i
      unfold derivedM TransitionDividendLabour.dividend
      field_simp [(hμ i).ne']
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      ← Finset.mul_sum, hxsum t, mul_one]
  exact ⟨hhours, hbounds, haggdef, hagg0, haggmass, hagg⟩

/-- **NEGATIVE.** At any date, a type at or beyond the idle corner
on derived income works zero hours, not positive hours, while
aggregate labour remains positive when some type is interior
(Stage 1179 `idle_corner_path`). -/
theorem idle_corner_on_transition_NEGATIVE
    {I : Type*} [Fintype I] {μ φ : I → ℝ} {w ρ Kpath : ℕ → ℝ}
    {x : ℕ → I → ℝ} {tr : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hρ : ∀ t, 0 ≤ ρ t)
    (hx : ∀ t i, 0 ≤ x t i) (hKpath : ∀ t, 0 ≤ Kpath t)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (htr : ∀ t i, 0 ≤ tr t i) (t : ℕ) (i : I)
    (hj : ∃ j, φ j * derivedM ρ x Kpath μ tr t j < w t)
    (hidle : w t ≤ φ i * derivedM ρ x Kpath μ tr t i) :
    TransitionDividendLabour.hours w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ i t = 0 ∧
    ¬ 0 < TransitionDividendLabour.hours w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ i t ∧
    0 < TransitionDividendLabour.labourAgg μ w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ t := by
  have hm : ∀ t i, 0 ≤ derivedM ρ x Kpath μ tr t i := by
    intro t i
    apply add_nonneg _ (htr t i)
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t))) (hμ i).le
  obtain ⟨hcorner, haggpos⟩ :=
    TransitionDividendLabour.idle_corner_path hw hm hφ hμ t i hj
  have hzero : TransitionDividendLabour.hours w
      (fun t i => derivedM ρ x Kpath μ tr t i) φ i t = 0 :=
    hcorner.mpr hidle
  exact ⟨hzero, by rw [hzero]; exact lt_irrefl 0, haggpos⟩

/-- **Non-vacuity witness.** Unit data, wage `2`, zero transfers:
derived income `1`, hours in `[0, 1)`, aggregate labour at most
total mass at date `0`. -/
theorem witness_concrete :
    derivedM (fun _ => 1) (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ _ => 0) 0 (0 : Fin 1) = 1 ∧
    (∀ i : Fin 1, 0 ≤ TransitionDividendLabour.hours (fun _ => 2)
        (fun t i => derivedM (fun _ => 1) (fun _ _ => 1)
          (fun _ => 1) (fun _ => 1) (fun _ _ => (0 : ℝ)) t i)
        (fun _ => 1) i 0 ∧
      TransitionDividendLabour.hours (fun _ => 2)
        (fun t i => derivedM (fun _ => 1) (fun _ _ => 1)
          (fun _ => 1) (fun _ => 1) (fun _ _ => (0 : ℝ)) t i)
        (fun _ => 1) i 0 < 1) ∧
    TransitionDividendLabour.labourAgg (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => 2)
        (fun t (i : Fin 1) => derivedM (fun _ => 1) (fun _ _ => 1)
          (fun _ => 1) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ _ => (0 : ℝ)) t i) (fun _ : Fin 1 => (1 : ℝ)) 0
      ≤ ∑ i : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) i := by
  have hm : ∀ t (i : Fin 1), 0 ≤ derivedM (fun _ => (1 : ℝ))
      (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => (0 : ℝ)) t i := by
    intro t i
    unfold derivedM TransitionDividendLabour.dividend
    norm_num
  obtain ⟨-, hbounds, -, -, haggmass⟩ :=
    TransitionDividendLabour.hours_path (I := Fin 1)
      (m := fun t (i : Fin 1) => derivedM (fun _ => (1 : ℝ))
        (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => (0 : ℝ)) t i)
      (μ := fun _ : Fin 1 => (1 : ℝ))
      (φ := fun _ : Fin 1 => (1 : ℝ)) (w := fun _ : ℕ => (2 : ℝ))
      (fun _ => by norm_num) hm (fun _ => by norm_num)
      (fun _ => by norm_num) 0
  refine ⟨?_, hbounds, haggmass⟩
  unfold derivedM TransitionDividendLabour.dividend
  norm_num

end TransitionLabourDividends

#print axioms TransitionLabourDividends.derivedM
#print axioms TransitionLabourDividends.transition_labour_dividends_PARTIAL
#print axioms TransitionLabourDividends.idle_corner_on_transition_NEGATIVE
#print axioms TransitionLabourDividends.witness_concrete
