/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StationaryDividendEquilibrium
import EndToEnd

/-!
# Stationary joint endogenous equilibrium (Stage 1649)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1649: `StationaryJointEndogenousEquilibrium`. Separate draft;
not integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: a stationary joint equilibrium with
derived saving share and dividend income already exists (the
stationary dividend equilibrium, single patience, supplied `κ`
split), so this file proves no new existence theorem and redefines
no state, tuple or equilibrium predicate. It identifies that tuple
with the Stage 1024 economy of Stage 1028 and reads off exactly
which Stage 1028 / 1106 / 1107 objects are recovered, at which
supplied identifications, and which one is not recovered at all.
Draft Stage 1630 is a separate draft and is not imported; its
derived-`κ` identification enters here only as the named supplied
hypothesis `hκ`, in the single-patience form `e.κ i = β`.

**Headline.** `stationary_joint_recovers_PARTIAL` composes, inside
its proof, `StationaryDividendEquilibrium.equilibrium_exists_unique`
(existence and uniqueness of the stationary tuple at the derived
share `sstar`, dividends as non-labour income, hours chosen on
dividends, Euler condition), `StationaryDividendEquilibrium.resources`
(weighted consumption plus replacement exhausts output),
`StationaryDividendEquilibrium.ratio_eq_ks` (capital per unit
labour is the replacement intensity), `StationaryDividendEquilibrium.saving_share_unique`
(Stage 1106's pin: no other share satisfies Euler at a stationary
state) and `EndToEnd.productive_ownership` (Stage 1028, through its
`StationaryUnique` and `PatientRamsey` components). The recovery is
then a comparison, not a conjunction: under the supplied
identifications `e.s = sstar` and `e.κ i = β`, the Stage 1028
stationary tuple and the dividend tuple have the same
capital-labour ratio, the same rent and the same issuance rate.
What does not coincide is non-labour income: Stage 1028's tuple is
stationary at the supplied `e.m` with `e.m e.i0 = 0`, the dividend
tuple at derived dividends, and the NEGATIVE below shows the two
income vectors differ whenever the wage-only type holds a positive
share. Aggregates and prices are recovered; the income vector, and
with it hours and the split as Stage 1028 states them, are not.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1024 economy `e`, validity `V`, `e.lam < 1` | Supplied |
| Positive masses `hμ : ∀ i, 0 < e.μ i` | Supplied; strictly stronger than `V.hμ` (`0 ≤ e.μ i`), and required by `equilibrium_exists_unique` |
| Patience `β` with `0 < β < 1` | Supplied, single patience for all types |
| Identification `hs : e.s = LabourConverge.sstar e.α β e.δ` | Supplied hypothesis, the same equality Stage 1028's `PatientRamsey` component quantifies over; `sstar` itself is derived from `α, β, δ` |
| Identification `hκ : ∀ i, e.κ i = β` | Supplied hypothesis, the single-patience form of draft Stage 1630's named identification; no derivation of `e.κ` from optimisation in this economy is claimed, and the scale non-identification of Stages 1249/1318 is untouched |
| Supplied incomes `e.m`, growth `e.g`, initial data `e.K0, e.x0` | Supplied; `e.m` is not the dividend vector (NEGATIVE) |
| Stationary tuple `K, L, w, r, γ, ℓ, x` and dividends `m i = (r - e.δ) * (x i * K) / e.μ i`, hours `ℓ i = lopt w (m i) (e.φ i)`, Euler `β * (1 - e.δ + r) = 1`, uniqueness of the tuple | Derived (`equilibrium_exists_unique`, Stage 1107 dated to the stationary state) |
| Resource identity, ratio `K / L = ks … (sstar …)`, issuance rate `γ = e.δ / (1 - e.δ)` | Derived (`resources`, `ratio_eq_ks`, `IntegratedStationary.gamma_eq`) |
| No share other than `sstar` satisfies Euler at a stationary state | Derived (`saving_share_unique`, Stage 1106 `saving_pinned`) |
| Stage 1028 stationary tuple with the same ratio, rent and issuance rate as the dividend tuple | Derived (`productive_ownership` components, compared through `hs`) |
| Equality of the two tuples, of `e.m` with dividends, of hours or shares across the two statements; heterogeneous patience; transition behaviour | Not claimed; the income mismatch is the NEGATIVE, transition is Stage 1650 |

**NEGATIVE.** `dividend_income_not_supplied_income_NEGATIVE`: at a
dividend tuple satisfying Euler, if the wage-only type holds a
positive share then its dividend income is strictly positive, while
Stage 1028 validity normalises `e.m e.i0 = 0`; hence the derived
income vector is not the supplied one. The stationary recovery of
Stage 1028 is therefore at the level of ratio, rent and issuance
rate only, and any capstone identifying the two tuples wholesale
overclaims by exactly this income vector.

**Non-vacuity.** `witness_concrete` applies
`equilibrium_exists_unique` at one type with unit masses, leisure
weights and saving fractions and `A = 1`, `α = δ = lam = β = 1 / 2`:
a stationary dividend tuple with the Euler condition exists at
concrete primitives, so the headline's derived tuple is inhabited.
The Stage 1024 economy, `hs` and `hκ` are not witnessed there and
remain supplied.

**Status: PARTIAL (BRIDGE).** The stationary joint equilibrium is
recovered as stated: derived share, dividend income, chosen hours,
Euler, uniqueness, resources, and coincidence of ratio, rent and
issuance rate with Stage 1028's stationary tuple under the named
identifications. It is not a new existence theorem, not a
derivation of `e.κ` or of `e.s` inside the Stage 1024 economy, and
not an identification of the dividend tuple with Stage 1028's
tuple: `hμ`, `hs`, `hκ` and the income mismatch remain exactly as
tabled, and the non-stationary path is Stage 1650.
-/

namespace StationaryJointEndogenousEquilibrium

/-- **Headline (BRIDGE, PARTIAL).** For a valid Stage 1024 economy
with positive masses, under the supplied identifications
`e.s = sstar e.α β e.δ` and `e.κ i = β`, there is a unique
stationary tuple at the derived share with dividend income, chosen
hours and the Euler condition, exhausting resources, at the
replacement intensity and stationary issuance rate; no other
saving share satisfies Euler at a stationary state; and Stage
1028's stationary tuple has the same capital-labour ratio, rent
and issuance rate. The income vectors are not identified. -/
theorem stationary_joint_recovers_PARTIAL {I : Type*} [Fintype I]
    (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    (hl : e.lam < 1) (hμ : ∀ i, 0 < e.μ i)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hs : e.s = LabourConverge.sstar e.α β e.δ)
    (hκ : ∀ i, e.κ i = β) :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : I → ℝ,
      (IntegratedStationary.IsStationary e.μ m e.φ e.κ e.A e.α
          (LabourConverge.sstar e.α β e.δ) e.δ e.lam K L w r γ ℓ x ∧
        (∀ i, m i = (r - e.δ) * (x i * K) / e.μ i) ∧
        (∀ i, ℓ i = LabourAllTypes.lopt w (m i) (e.φ i)) ∧
        β * (1 - e.δ + r) = 1) ∧
      (∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' m' : I → ℝ,
        IntegratedStationary.IsStationary e.μ m' e.φ e.κ e.A e.α
            (LabourConverge.sstar e.α β e.δ) e.δ e.lam
            K' L' w' r' γ' ℓ' x' →
        (∀ i, m' i = (r' - e.δ) * (x' i * K') / e.μ i) →
        (∀ i, ℓ' i = LabourAllTypes.lopt w' (m' i) (e.φ i)) →
        β * (1 - e.δ + r') = 1 →
        K' = K ∧ L' = L ∧ w' = w ∧ r' = r ∧ γ' = γ ∧ ℓ' = ℓ ∧
          x' = x ∧ m' = m) ∧
      (∑ i, e.μ i * (m i + w * ℓ i)) + e.δ * K
        = FactorPrices.output e.A e.α K L ∧
      K / L = LabourTransition.ks e.A e.α
        (LabourConverge.sstar e.α β e.δ) e.δ ∧
      γ = e.δ / (1 - e.δ) ∧
      (∀ i, e.κ i = β) ∧
      (∀ (s' : ℝ) (K' L' w' r' γ' : ℝ) (ℓ' x' m' : I → ℝ),
        IntegratedStationary.IsStationary e.μ m' e.φ e.κ e.A e.α s'
            e.δ e.lam K' L' w' r' γ' ℓ' x' →
        0 < s' → β * (1 - e.δ + r') = 1 →
        s' = LabourConverge.sstar e.α β e.δ) ∧
      ∃ Ks Ls ws rs γs : ℝ, ∃ ℓs xs : I → ℝ,
        e.Stationary Ks Ls ws rs γs ℓs xs ∧
        γs = e.δ / (1 - e.δ) ∧ Ks / Ls = K / L ∧ rs = r ∧ γs = γ := by
  have : Nonempty I := V.nonempty
  obtain ⟨K, L, w, r, γ, ℓ, x, m, ⟨S, hm, hℓ, hEuler⟩, huniq⟩ :=
    StationaryDividendEquilibrium.equilibrium_exists_unique
      hμ V.hφ V.hκ V.hα V.hα1 V.hA V.hδ V.hδ1 V.hl0 hl hβ hβ1
  have hspos : 0 < LabourConverge.sstar e.α β e.δ :=
    LabourConverge.sstar_pos V.hα hβ hβ1 V.hδ
  have hresources :=
    StationaryDividendEquilibrium.resources S hm hμ
  have hratio :=
    StationaryDividendEquilibrium.ratio_eq_ks V.hα1 V.hA hspos V.hδ S
  have hγ : γ = e.δ / (1 - e.δ) :=
    IntegratedStationary.gamma_eq V.hδ1 S
  have h1028 := EndToEnd.productive_ownership V hl
  obtain ⟨⟨Ks, Ls, ws, rs, γs, ℓs, xs, SE, hγs⟩, -, hratioE⟩ :=
    h1028.2.2.2.1
  have hpat := h1028.2.2.2.2.2.2.1 β hβ hβ1 hs
  have hratio1028 : Ks / Ls = K / L := by
    have h1 := (hratioE Ks Ls ws rs γs ℓs xs SE).1
    rw [hs] at h1
    exact h1.trans hratio.symm
  have hrent1028 : rs = r := by
    have h1 : β * (1 - e.δ + rs) = 1 :=
      (hpat.1 Ks Ls ws rs γs ℓs xs SE).2
    have h2 : β * (1 - e.δ + rs) = β * (1 - e.δ + r) := by
      rw [h1, hEuler]
    have h3 := mul_left_cancel₀ hβ.ne' h2
    linarith
  refine ⟨K, L, w, r, γ, ℓ, x, m, ⟨S, hm, hℓ, hEuler⟩, huniq,
    hresources, hratio, hγ, hκ, ?_,
    Ks, Ls, ws, rs, γs, ℓs, xs, SE, hγs, hratio1028, hrent1028,
    hγs.trans hγ.symm⟩
  intro s' K' L' w' r' γ' ℓ' x' m' S' hs' hEuler'
  exact StationaryDividendEquilibrium.saving_share_unique S' hs' hβ
    hβ1 V.hδ hEuler'

/-- **NEGATIVE.** Dividend income at the wage-only type is strictly
positive when that type holds a positive share at an Euler
stationary tuple, while validity normalises its supplied income to
zero: the derived income vector is not Stage 1028's supplied
`e.m`, so the two stationary tuples cannot be identified
wholesale. -/
theorem dividend_income_not_supplied_income_NEGATIVE {I : Type*}
    [Fintype I] (e : ProductiveOwnershipEconomy I) (V : e.Valid)
    {β K r : ℝ} {x m : I → ℝ}
    (hm : ∀ i, m i = (r - e.δ) * (x i * K) / e.μ i)
    (hEuler : β * (1 - e.δ + r) = 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) (hx0 : 0 < x e.i0) :
    0 < m e.i0 ∧ m ≠ e.m := by
  have hrd : 0 < r - e.δ := by
    have h1 : 1 - e.δ + r = 1 / β := by
      rw [eq_div_iff hβ.ne', mul_comm]
      exact hEuler
    have h2 : 1 < 1 / β := by
      rw [lt_div_iff₀ hβ]
      linarith
    linarith
  have hmpos : 0 < m e.i0 := by
    rw [hm e.i0]
    exact div_pos (mul_pos hrd (mul_pos hx0 hK)) V.hμ0
  refine ⟨hmpos, ?_⟩
  intro h
  have h0 : m e.i0 = 0 := by rw [h]; exact V.hm0
  linarith

/-- **Non-vacuity witness.** One type, unit masses, leisure weights
and saving fractions, `A = 1`, `α = δ = lam = β = 1 / 2`: a
stationary dividend tuple satisfying Euler exists at concrete
primitives. -/
theorem witness_concrete :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : Fin 1 → ℝ,
      IntegratedStationary.IsStationary (1 : Fin 1 → ℝ) m 1 1 1
          (1 / 2) (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2))
          (1 / 2) (1 / 2) K L w r γ ℓ x ∧
        (∀ i, m i = (r - 1 / 2) * (x i * K) / (1 : Fin 1 → ℝ) i) ∧
        (∀ i, ℓ i = LabourAllTypes.lopt w (m i) ((1 : Fin 1 → ℝ) i)) ∧
        (1 / 2 : ℝ) * (1 - 1 / 2 + r) = 1 := by
  obtain ⟨K, L, w, r, γ, ℓ, x, m, ⟨S, hm, hℓ, hEuler⟩, -⟩ :=
    StationaryDividendEquilibrium.equilibrium_exists_unique
      (μ := (1 : Fin 1 → ℝ)) (φ := (1 : Fin 1 → ℝ))
      (κ := (1 : Fin 1 → ℝ)) (A := 1) (α := 1 / 2) (δ := 1 / 2)
      (lam := 1 / 2) (β := 1 / 2)
      (by intro i; rw [Pi.one_apply]; norm_num)
      (by intro i; rw [Pi.one_apply]; norm_num)
      (by intro i; rw [Pi.one_apply]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨K, L, w, r, γ, ℓ, x, m, S, hm, hℓ, hEuler⟩

end StationaryJointEndogenousEquilibrium

#print axioms
  StationaryJointEndogenousEquilibrium.stationary_joint_recovers_PARTIAL
#print axioms
  StationaryJointEndogenousEquilibrium.dividend_income_not_supplied_income_NEGATIVE
#print axioms StationaryJointEndogenousEquilibrium.witness_concrete
