/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLabourAndHours

/-!
# Endogenous non-labour income (Stage 1628)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1628: `EndogenousNonLabourIncome`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: dated dividend income inside the hours
decision already exists (Stage 1179), mass-weighted dividend income
exhausting the rent bill already exists (Stage 1248), and stationary
dividend income inside the hours decision already exists
(Stage 1107). This file redefines no income, hours or dividend
object. It only identifies the non-labour income fed into the dated
hours decision as the Stage 1179 dated dividend plus explicitly
named transfers, and reads that identification alongside the
Stage 1248 rent-bill aggregate and the Stage 1107 stationary form.
Endogenising the paths `ρ`, `x`, `Kpath` themselves at one joint
tuple is Stage 1636; deriving dividends and wages jointly from one
production/ownership state is Stage 1641.

**Results.** `dated_nonlabour_income_is_dividend_plus_transfers`
composes, inside its proof,
`TransitionDividendLabour.hours_path` (Stage 1179, applied at
non-labour income `dividend ρ x Kpath μ i t + tr t i`, with
non-negativity of that income derived from the sign hypotheses on
the dividend primitives and on transfers, not supplied as a free
income path), `EndogenousLabourAndHours.dividendIncome_aggregate`
(Stage 1248) and `DividendHours.dividend_equilibrium`
(Stage 1107). No identification is supplied or claimed between the
dated paths `ρ`, `x`, `Kpath`, the Stage 1248 state `s` and
parameters `par`, and the Stage 1107 stationary tuple: the three
base models share no common state, so the headline is an
identification of what `m_{i,t}` is in each reading, not a proof
that the three readings coincide at one tuple. That coincidence is
exactly the joint fixed point of Stages 1636 and 1647.

**Built on.** Stage 1179 (`TransitionDividendLabour.dividend`,
`hours`, `labourAgg`, `hours_path`, `idle_corner_path`),
Stage 1248 (`EndogenousLabourAndHours.dividendIncome`,
`dividendIncome_aggregate`), Stage 1107
(`DividendHours.dividend_equilibrium`), Stage 1003
(`LabourAllTypes.lopt`, inside the Stage 1179 hours object).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, saving fractions `κ` | Supplied |
| Wage path `w`, net-return path `ρ`, ownership shares `x`, capital path `Kpath` | Supplied paths; endogenising them at the joint tuple is Stage 1636 |
| Transfers `tr t i` | Supplied and named explicitly, so no non-dividend income re-enters unnamed; their financing is not derived here |
| Stationary parameters `A`, `α`, `δ`, `lam`, `β` | Supplied, in the Stage 1107 ranges |
| Stage 1248 parameters `par`, state `s`, aggregate labour `L`, compute `C`, simplex shares `s.x` | Supplied |
| Dated non-labour income `dividend ρ x Kpath μ i t + tr t i` and its non-negativity | Derived from the dividend primitives and transfers (Stage 1179 dividend definition) |
| Dated chosen hours at that income, in `[0, 1)`, and aggregate labour between zero and total mass | Derived (Stage 1179 `hours_path`) |
| Mass-weighted Stage 1248 dividend income equals the rent bill `rentC … * s.K` | Derived (Stage 1248 `dividendIncome_aggregate`) |
| Stationary tuple with `m i = (r - δ) * (x i * K) / μ i`, hours optimal at that income, `β * (1 - δ + r) = 1` | Derived (Stage 1107 `dividend_equilibrium`) |
| Coincidence of the dated, Stage 1248 and stationary readings at one tuple; transfer financing; derived `κ` | Not claimed; Stages 1630, 1636, 1641, 1647 |

**NEGATIVE.** `high_dividend_type_not_positive_hours_NEGATIVE`: a
type whose dividend-plus-transfer income is high enough that
`w t ≤ φ i * (dividend … i t + tr t i)` works zero hours, by the
Stage 1179 idle-corner characterisation, while aggregate labour
stays strictly positive if some other type is interior. Positive
hours cannot be asserted for every type once non-labour income is
genuinely dividend income; the idle corner is part of the
identification, not an exception to it.

**Non-vacuity.** `witness_concrete` inhabits the dated leg at
concrete values on `Fin 1`: unit mass, taste, net return, share and
capital, wage `2`, zero transfers, so dated dividend income is `1`,
chosen hours lie in `[0, 1)` and aggregate labour is at most total
mass. The Stage 1248 parameters/state and the Stage 1107 parameter
ranges remain supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The identification of dated
non-labour income as Stage 1179 dividend income plus named
transfers, read with the Stage 1248 aggregate and the Stage 1107
stationary form, is proved as stated from the three named base
theorems. This is not a derivation of the return, ownership or
capital paths, not a financing rule for transfers, and not the
joint fixed point: those remain supplied or later-stage objects
exactly as tabled above.
-/

namespace EndogenousNonLabourIncome

open scoped BigOperators

/-- **Headline (BRIDGE).** Dated non-labour income is the Stage 1179
dividend `ρ t * (x t i * Kpath t) / μ i` plus named transfers
`tr t i`: chosen hours are the Stage 1003 optimum at that income,
lie in `[0, 1)`, and aggregate to mass-weighted labour between zero
and total mass. Alongside, Stage 1248 dividend income aggregates to
exactly the rent bill, and a Stage 1107 stationary tuple exists at
which non-labour income is stationary dividend income with hours
optimal at it. No coincidence of the three readings at one tuple is
claimed. -/
theorem dated_nonlabour_income_is_dividend_plus_transfers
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
    (hxsimplex : VotedOwnership.Simplex s.x) (t : ℕ) :
    (∀ i, TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ i t
      = LabourAllTypes.lopt (w t)
          (TransitionDividendLabour.dividend ρ x Kpath μ i t
            + tr t i) (φ i)) ∧
    (∀ i, 0 ≤ TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ i t ∧
      TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ i t < 1) ∧
    TransitionDividendLabour.labourAgg μ w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ t
      = ∑ i, μ i * TransitionDividendLabour.hours w
          (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
            + tr t i) φ i t ∧
    0 ≤ TransitionDividendLabour.labourAgg μ w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ t ∧
    TransitionDividendLabour.labourAgg μ w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ t
      ≤ ∑ i, μ i ∧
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
  have hm : ∀ t i, 0 ≤ TransitionDividendLabour.dividend ρ x Kpath μ i t
      + tr t i := by
    intro t i
    apply add_nonneg _ (htr t i)
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t))) (hμ i).le
  obtain ⟨hhours, hbounds, haggdef, hagg0, haggmass⟩ :=
    TransitionDividendLabour.hours_path hw hm hφ
      (fun i => (hμ i).le) t
  have hrentbill :=
    EndogenousLabourAndHours.dividendIncome_aggregate par s L C hparμ
      hxsimplex
  have hstationary :=
    DividendHours.dividend_equilibrium hμ hφ hκ hα hα1 hA hδ hδ1 hl0
      hl1 hβ hβ1
  exact ⟨hhours, hbounds, haggdef, hagg0, haggmass, hrentbill,
    hstationary⟩

/-- **NEGATIVE.** A type at or beyond the idle corner on its
dividend-plus-transfer income works zero hours, not positive hours,
while aggregate labour remains strictly positive when some type is
interior (Stage 1179 `idle_corner_path`). -/
theorem high_dividend_type_not_positive_hours_NEGATIVE
    {I : Type*} [Fintype I] {μ φ : I → ℝ} {w ρ Kpath : ℕ → ℝ}
    {x : ℕ → I → ℝ} {tr : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hρ : ∀ t, 0 ≤ ρ t)
    (hx : ∀ t i, 0 ≤ x t i) (hKpath : ∀ t, 0 ≤ Kpath t)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (htr : ∀ t i, 0 ≤ tr t i) (t : ℕ) (i : I)
    (hj : ∃ j, φ j
      * (TransitionDividendLabour.dividend ρ x Kpath μ j t + tr t j)
      < w t)
    (hidle : w t ≤ φ i
      * (TransitionDividendLabour.dividend ρ x Kpath μ i t + tr t i)) :
    TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ i t = 0 ∧
    ¬ 0 < TransitionDividendLabour.hours w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ i t ∧
    0 < TransitionDividendLabour.labourAgg μ w
        (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
          + tr t i) φ t := by
  have hm : ∀ t i, 0 ≤ TransitionDividendLabour.dividend ρ x Kpath μ i t
      + tr t i := by
    intro t i
    apply add_nonneg _ (htr t i)
    unfold TransitionDividendLabour.dividend
    exact div_nonneg
      (mul_nonneg (hρ t) (mul_nonneg (hx t i) (hKpath t))) (hμ i).le
  obtain ⟨hcorner, haggpos⟩ :=
    TransitionDividendLabour.idle_corner_path hw hm hφ hμ t i hj
  have hzero : TransitionDividendLabour.hours w
      (fun t i => TransitionDividendLabour.dividend ρ x Kpath μ i t
        + tr t i) φ i t = 0 :=
    hcorner.mpr hidle
  exact ⟨hzero, by rw [hzero]; exact lt_irrefl 0, haggpos⟩

/-- **Non-vacuity witness.** On `Fin 1` with unit mass, taste, net
return, ownership share and capital, wage `2` and zero transfers,
dated dividend income is `1`, chosen hours lie in `[0, 1)` and
aggregate labour is at most total mass. -/
theorem witness_concrete :
    TransitionDividendLabour.dividend (fun _ => 1) (fun _ _ => 1)
        (fun _ => 1) (fun _ => 1) (0 : Fin 1) 0 = 1 ∧
    (∀ i : Fin 1, 0 ≤ TransitionDividendLabour.hours (fun _ => 2)
        (fun t i => TransitionDividendLabour.dividend (fun _ => 1)
          (fun _ _ => 1) (fun _ => 1) (fun _ => 1) i t
          + (fun _ _ => (0 : ℝ)) t i) (fun _ => 1) i 0 ∧
      TransitionDividendLabour.hours (fun _ => 2)
        (fun t i => TransitionDividendLabour.dividend (fun _ => 1)
          (fun _ _ => 1) (fun _ => 1) (fun _ => 1) i t
          + (fun _ _ => (0 : ℝ)) t i) (fun _ => 1) i 0 < 1) ∧
    TransitionDividendLabour.labourAgg (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => 2)
        (fun t (i : Fin 1) => TransitionDividendLabour.dividend
          (fun _ => 1) (fun _ _ => 1) (fun _ => 1)
          (fun _ : Fin 1 => (1 : ℝ)) i t
          + (fun _ _ => (0 : ℝ)) t i) (fun _ : Fin 1 => (1 : ℝ)) 0
      ≤ ∑ i : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) i := by
  have hm : ∀ t (i : Fin 1), 0 ≤ TransitionDividendLabour.dividend
      (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) i t + (fun _ _ => (0 : ℝ)) t i := by
    intro t i
    unfold TransitionDividendLabour.dividend
    norm_num
  obtain ⟨-, hbounds, -, -, haggmass⟩ :=
    TransitionDividendLabour.hours_path (I := Fin 1)
      (m := fun t (i : Fin 1) =>
        TransitionDividendLabour.dividend (fun _ => (1 : ℝ))
          (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) i t + (fun _ _ => (0 : ℝ)) t i)
      (μ := fun _ : Fin 1 => (1 : ℝ))
      (φ := fun _ : Fin 1 => (1 : ℝ)) (w := fun _ : ℕ => (2 : ℝ))
      (fun _ => by norm_num) hm (fun _ => by norm_num)
      (fun _ => by norm_num) 0
  refine ⟨?_, hbounds, haggmass⟩
  unfold TransitionDividendLabour.dividend
  norm_num

end EndogenousNonLabourIncome

#print axioms EndogenousNonLabourIncome.dated_nonlabour_income_is_dividend_plus_transfers
#print axioms EndogenousNonLabourIncome.high_dividend_type_not_positive_hours_NEGATIVE
#print axioms EndogenousNonLabourIncome.witness_concrete
