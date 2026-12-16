/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLabourAndHours

/-!
# M from dividends and ownership (Stage 1669)

Roadmap Closure 1667--1716, Milestone 46, Stage 1669:
`MFromDividendsOwnership`. Separate draft; not integrated and not
published. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.m` a supplied field. Stage 1628 bridged three
readings of non-labour income. This stage defines the derived
object once, `derivedM ρ x Kpath μ tr t i` = dated dividend income
`ρ t * (x t i * Kpath t) / μ i` (Stage 1179
`TransitionDividendLabour.dividend`) plus named transfers, and
proves its characterisation: chosen hours are optimal at the
derived income and lie in `[0, 1)`, aggregate labour is bounded by
total mass (Stage 1179 `hours_path`), the aggregate derived income
is exactly the net return on the stock plus aggregate transfers
(proved in-file from the dividend definition), Stage 1248 dividend
income aggregates to the rent bill
(`EndogenousLabourAndHours.dividendIncome_aggregate`), and a
stationary tuple exists at which non-labour income is stationary
dividend income with hours optimal at it (Stage 1107
`DividendHours.dividend_equilibrium`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, fractions `κ`, wage/return/capital paths, shares path, transfers `tr` | Supplied (transfers named, not derived) |
| Technology `A, α, δ, lam, β`; parameters `par`, state `s`, `L, C` | Supplied |
| `derivedM` at each date/type; hours optimal at it, in `[0,1)`; aggregate labour bounds | Derived (Stage 1179 in the proof) |
| Aggregate identity `∑ μ_i derivedM = ρK + ∑ μ_i tr_i` | Derived (in-file) |
| Stage 1248 aggregate dividend = rent bill | Derived (Stage 1248) |
| Stationary `ms i = (rs - δ) * (xs i * Ks) / μ i`, hours optimal, Euler | Derived (Stage 1107) |
| Transfers derived from institutions; coincidence of dated/stationary/compute readings at one tuple | Not claimed; M49 |
| Return path `ρ` itself generated | Not here; Stage 1672 |

**NEGATIVE.** `high_dividend_type_not_positive_hours_NEGATIVE`: a
type at or beyond the idle corner on its derived income works zero
hours, not positive hours, while aggregate labour stays positive
(Stage 1179 `idle_corner_path`). Derived `m` does not imply
positive labour supply type by type.

**Non-vacuity.** `witness_concrete`: unit mass/taste/return/share/
capital, wage `2`, zero transfers — derived income is `1`, hours
in `[0, 1)`, aggregate labour at most total mass.

**Status: PARTIAL (COMPOSE).** `m` is derived from dividends and
ownership plus named transfers; transfers and the return path
remain supplied here, and the three readings are not identified at
one tuple. Quoting derived `m` without the transfer term
overclaims by exactly that term.
-/

namespace MFromDividendsOwnership

open scoped BigOperators

/-- The derived non-labour income of type `i` at date `t`: dated
dividend income on ownership shares plus named transfers. Defined
once here so later closure stages substitute this object, not a
supplied `m` field. -/
noncomputable def derivedM {I : Type*} (ρ : ℕ → ℝ) (x : ℕ → I → ℝ)
    (Kpath : ℕ → ℝ) (μ : I → ℝ) (tr : ℕ → I → ℝ)
    (t : ℕ) (i : I) : ℝ :=
  TransitionDividendLabour.dividend ρ x Kpath μ i t + tr t i

/-- **Headline (COMPOSE, PARTIAL).** Hours are optimal at derived
income, lie in `[0, 1)`, aggregate labour is mass-bounded, the
aggregate derived income is the net return on the stock plus
aggregate transfers, Stage 1248 dividend income aggregates to the
rent bill, and stationary non-labour income is stationary dividend
income with optimal hours and the Euler equation. -/
theorem m_from_dividends_ownership_PARTIAL
    {I κt J P : Type*} [Fintype I] [Nonempty I]
    (μ φ κ : I → ℝ) (w ρ Kpath : ℕ → ℝ) (x : ℕ → I → ℝ)
    (tr : ℕ → I → ℝ) (A α δ lam β : ℝ)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κt J)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (L C : ℝ)
    (hw : ∀ t, 0 < w t) (hρ : ∀ t, 0 ≤ ρ t)
    (hx : ∀ t i, 0 ≤ x t i) (hKpath : ∀ t, 0 ≤ Kpath t)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hκ : ∀ i, 0 < κ i)
    (htr : ∀ t i, 0 ≤ tr t i)
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hparμ : ∀ i, 0 < par.μ i)
    (hxsimplex : VotedOwnership.Simplex s.x)
    (t : ℕ) (hxsum : ∑ i, x t i = 1) :
    (∀ i, TransitionDividendLabour.hours w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ i t
      = LabourAllTypes.lopt (w t) (derivedM ρ x Kpath μ tr t i)
          (φ i)) ∧
    (∀ i, 0 ≤ TransitionDividendLabour.hours w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ i t ∧
      TransitionDividendLabour.hours w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ i t < 1) ∧
    0 ≤ TransitionDividendLabour.labourAgg μ w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ t ∧
    TransitionDividendLabour.labourAgg μ w
        (fun t i => derivedM ρ x Kpath μ tr t i) φ t
      ≤ ∑ i, μ i ∧
    (∑ i, μ i * derivedM ρ x Kpath μ tr t i
      = ρ t * Kpath t + ∑ i, μ i * tr t i) ∧
    (∑ i, par.μ i
        * EndogenousLabourAndHours.dividendIncome par s L C i
      = ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L C
        * s.K) ∧
    ∃ Ks Ls ws rs γs : ℝ, ∃ ℓ xs ms : I → ℝ,
      IntegratedStationary.IsStationary μ ms φ κ A α
          (LabourConverge.sstar α β δ) δ lam Ks Ls ws rs γs ℓ xs ∧
        (∀ i, ms i = (rs - δ) * (xs i * Ks) / μ i) ∧
        (∀ i, ℓ i = LabourAllTypes.lopt ws (ms i) (φ i)) ∧
        β * (1 - δ + rs) = 1 := by
  have hm : ∀ t i, 0 ≤ derivedM ρ x Kpath μ tr t i := by
    intro t i
    apply add_nonneg _ (htr t i)
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t))) (hμ i).le
  obtain ⟨hhours, hbounds, -, hagg0, haggmass⟩ :=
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
      ← Finset.mul_sum, hxsum, mul_one]
  have hrentbill :=
    EndogenousLabourAndHours.dividendIncome_aggregate par s L C hparμ
      hxsimplex
  have hstationary :=
    DividendHours.dividend_equilibrium hμ hφ hκ hα hα1 hA hδ hδ1 hl0
      hl1 hβ hβ1
  exact ⟨hhours, hbounds, hagg0, haggmass, hagg, hrentbill,
    hstationary⟩

/-- **NEGATIVE.** A type at or beyond the idle corner on its
derived income works zero hours, not positive hours, while
aggregate labour remains strictly positive when some type is
interior (Stage 1179 `idle_corner_path`). -/
theorem high_dividend_type_not_positive_hours_NEGATIVE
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
derived income is `1`, hours in `[0, 1)`, aggregate labour at
most total mass. -/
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

end MFromDividendsOwnership

#print axioms MFromDividendsOwnership.derivedM
#print axioms MFromDividendsOwnership.m_from_dividends_ownership_PARTIAL
#print axioms
  MFromDividendsOwnership.high_dividend_type_not_positive_hours_NEGATIVE
#print axioms MFromDividendsOwnership.witness_concrete
