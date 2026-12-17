/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstructiveDatedEconomy1803
import CanonicalBridge1804

/-!
# Euler exact condition, governance ballots, TVC (Stage 1809)

Status: PARTIAL. Counts unchanged 0 / 2 / 10, no upgrade.

Worked in the Stage 1803 types only. Stage 1806 is not
imported, since it carries duplicate primitive types; its
Euler and TVC patterns are reproved here against the Stage
1803 definitions, with the Stage 1804 bridge used only for
the ballot identification `ballot = x`.

Exact results. The log-regime saving rule gives the first
order identity `savingAmount = beta * consumption`, with
`consumption = income / (1 + beta)` and
`savingAmount = beta * income / (1 + beta)`. For arbitrary
dated states at dates `t` and `t + 1` and any gross return
`R`, the Euler equation
`consumption (t + 1) = beta * R * consumption t` holds if
and only if the income growth condition
`income (t + 1) = beta * R * income t` holds. With
`R = 1 / claimPrice` this is exact: the Euler candidate is
equivalent to a named income growth condition, and it is
not derived from the saving rule. At the Stage 1803
witness successor, `c₁ = 15 / 8` while
`beta * (1 / ph) * c₀ = 3 / 2`, so the candidate fails.

Governance identities are exact but limited. Ballot weights
are the ownership shares themselves, so ballot weighted
income decomposes into a dividend term weighted by squared
shares, ballot weighted endowment, and the wage. A share
cap `x i ≤ 1 - phi` with shares summing to one forces the
other holders to hold at least `phi` in total and forces
`x i < 1`. Retained earnings satisfy
`dividend + retained = profit` and
`retained = retainedShare * profit` by definition. The
honest gap, proved below as a NEGATIVE, is that neither
the ballot nor the floor rule feeds back into the Stage
1803 derived functions: changing `floorRule` changes
neither the successor, income, saving, consumption nor
the claim price, and two retained shares give the same
bridge ballot but different retained earnings when profit
is nonzero. A governance menu choice that selects
retained share, floor or policy from ballots remains OPEN.

Transversality is derived only under named bounds. If
patience lies in `Ico 0 1`, aggregate saving and retained
earnings are nonnegative, investment is positive, and
consumption is bounded below by a positive constant along
a dated state sequence, then the claim price lies in
`[0, 1]`, the shadow ratio is bounded by the reciprocal
consumption floor, and discounted shadow TVC
`beta ^ t * ph / c_t → 0` follows by squeezing. TVC from
primitives alone, with no consumption floor and no sign
bounds, remains OPEN, and patience one with unit shadow
ratio is a NEGATIVE: the discounted term does not vanish.
-/

namespace EulerGovernanceTVC1809

open ConstructiveDatedEconomy1803 Filter Topology

/-! ## Log first order identity -/

/-- Consumption is income divided by `1 + beta`, exact
whenever `beta ≠ -1`. -/
theorem consumption_eq {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (i : I) (hbeta : par.beta i ≠ -1) :
    consumption par t z i
      = income par t z i / (1 + par.beta i) := by
  have hb : (1 : ℝ) + par.beta i ≠ 0 := by
    intro h
    apply hbeta
    linarith
  simp [consumption, savingAmount, saveRate]
  field_simp
  ring

/-- Saving amount is `beta * income / (1 + beta)`, exact
whenever `beta ≠ -1` (the identity in fact needs no
hypothesis, since both sides unfold to the same ratio). -/
theorem savingAmount_eq {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (i : I) :
    savingAmount par t z i
      = par.beta i * income par t z i / (1 + par.beta i) := by
  simp [savingAmount, saveRate]
  ring

/-- Algebraic saving identity for the defined log-regime
rate: saving amount is exactly `beta` times consumption.
Optimality of the rate itself is Stage 1803
`household_optimum`; this identity alone is not an
intertemporal Euler equation. -/
theorem saving_eq_beta_mul_consumption {I J : Type*}
    [Fintype I] (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) (i : I) (hbeta : par.beta i ≠ -1) :
    savingAmount par t z i
      = par.beta i * consumption par t z i := by
  rw [savingAmount_eq, consumption_eq par t z i hbeta]
  ring

/-! ## Euler exact condition -/

/-- Euler exact condition. For arbitrary dated states `z`
at date `t` and `z'` at date `t + 1`, and any gross return
`R`, the Euler equation in consumption holds if and only
if the same growth condition holds in income. The saving
rule contributes only the common factor `1 / (1 + beta)`
on both dates, which cancels. Nothing here derives the
income growth condition itself. -/
theorem euler_iff_income_growth {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ)
    (z z' : DatedState I) (i : I) (R : ℝ)
    (hbeta : par.beta i ≠ -1) :
    consumption par (t + 1) z' i
        = par.beta i * R * consumption par t z i
      ↔ income par (t + 1) z' i
        = par.beta i * R * income par t z i := by
  have hb : (1 : ℝ) + par.beta i ≠ 0 := by
    intro h
    apply hbeta
    linarith
  rw [consumption_eq par (t + 1) z' i hbeta,
    consumption_eq par t z i hbeta,
    show par.beta i * R
        * (income par t z i / (1 + par.beta i))
      = (par.beta i * R * income par t z i)
        / (1 + par.beta i) by ring,
    div_eq_div_iff hb hb]
  constructor
  · intro h
    exact mul_right_cancel₀ hb h
  · intro h
    rw [h]

/-- Euler candidate with gross claim return `1 / ph`,
stated only to be tested against the exact condition. -/
def EulerCandidate {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (z : ℕ → DatedState I) :
    Prop :=
  ∀ t i, consumption par (t + 1) (z (t + 1)) i
    = par.beta i * (1 / claimPrice par t (z t))
      * consumption par t (z t) i

/-- The Euler candidate at one step holds if and only if
income grows by the factor `beta / ph`. This is the exact
obstruction: income growth is a property of the dated
economy path, not a consequence of the log saving rule. -/
theorem euler_claimPrice_iff {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ)
    (z z' : DatedState I) (i : I)
    (hbeta : par.beta i ≠ -1) :
    consumption par (t + 1) z' i
        = par.beta i * (1 / claimPrice par t z)
          * consumption par t z i
      ↔ income par (t + 1) z' i
        = par.beta i * (1 / claimPrice par t z)
          * income par t z i :=
  euler_iff_income_growth par t z z' i _ hbeta

/-- Witness path in Stage 1803 types: iterate the derived
successor from the Stage 1803 witness state. -/
noncomputable def witnessPath : ℕ → DatedState (Fin 1)
  | 0 => witnessState
  | t + 1 => successor witnessPar t (witnessPath t)

/-- Witness values: income `9 / 4`, consumption `3 / 2`,
saving `3 / 4` at date zero with `beta = 1 / 2`, so the
FOC identity reads `3 / 4 = (1 / 2) * (3 / 2)`. At the
successor date, consumption is `15 / 8` while the Euler
candidate right hand side is `3 / 2`. Ballot weighted
income for the single holder is the income itself,
`9 / 4`. -/
theorem witness_values :
    income witnessPar 0 witnessState 0 = 9 / 4
      ∧ consumption witnessPar 0 witnessState 0 = 3 / 2
      ∧ savingAmount witnessPar 0 witnessState 0 = 3 / 4
      ∧ savingAmount witnessPar 0 witnessState 0
        = witnessPar.beta 0
          * consumption witnessPar 0 witnessState 0
      ∧ (∑ i, witnessState.x i
          * income witnessPar 0 witnessState i) = 9 / 4
      ∧ consumption witnessPar 1
          (successor witnessPar 0 witnessState) 0 = 15 / 8
      ∧ witnessPar.beta 0
          * (1 / claimPrice witnessPar 0 witnessState)
          * consumption witnessPar 0 witnessState 0
        = 3 / 2 := by
  norm_num [successor, consumption, savingAmount, saveRate,
    income, nonLabourIncome, wage, labour, dividend,
    retained, profit, output, claimPrice, aggregateSaving,
    investment, invK, invC, legacyValue,
    CanonicalJointTuple.postIssuanceShares, witnessPar,
    witnessState, Fin.sum_univ_one]

/-- NEGATIVE Euler candidate at the witness path:
`c₁ = 15 / 8` but `beta * (1 / ph) * c₀ = 3 / 2`. By
`euler_claimPrice_iff` the income growth condition fails
at the witness, so the Euler leg does not derive from the
log-regime saving rule on this path. It remains OPEN in
general, exactly equivalent to the named income growth
condition. -/
theorem euler_NEGATIVE :
    ¬ EulerCandidate witnessPar witnessPath := by
  intro hEuler
  have h0 := hEuler 0 0
  have hvals := witness_values
  have h0' : consumption witnessPar 1
        (successor witnessPar 0 witnessState) 0
      = witnessPar.beta 0
        * (1 / claimPrice witnessPar 0 witnessState)
        * consumption witnessPar 0 witnessState 0 := h0
  rw [hvals.2.2.2.2.2.1, hvals.2.2.2.2.2.2] at h0'
  norm_num at h0'

/-! ## Governance ballot identities -/

/-- Ballot weighted income. Ballot weights are the shares
`z.x`, income is dividend times share plus endowment plus
wage, and shares sum to one, so ballot weighted income is
the dividend weighted by squared shares, plus ballot
weighted endowment, plus the wage. This is an accounting
identity for the ballot as defined; it does not say the
ballot chooses any policy variable. -/
theorem ballot_weighted_income {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hx : ∑ i, z.x i = 1) :
    (∑ i, z.x i * income par t z i)
      = dividend par t z * (∑ i, z.x i * z.x i)
        + (∑ i, z.x i * par.endowment t i)
        + wage par t z := by
  have hterm : ∀ i, z.x i * income par t z i
      = dividend par t z * (z.x i * z.x i)
        + z.x i * par.endowment t i
        + wage par t z * z.x i := by
    intro i
    simp [income, nonLabourIncome]
    ring
  simp only [hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx]
  ring

/-- No dictator under a share cap. If every share is at
most `1 - phi`, shares sum to one and `phi` is positive,
then the holders other than `i` hold at least `phi` in
total and holder `i` holds strictly less than one. -/
theorem no_dictator_others_share {I : Type*} [Fintype I]
    [DecidableEq I]
    (x : I → ℝ) (phi : ℝ) (i : I)
    (hx : ∑ j, x j = 1) (hphi : 0 < phi)
    (hcap : ∀ j, x j ≤ 1 - phi) :
    phi ≤ ∑ j ∈ Finset.univ \ {i}, x j ∧ x i < 1 := by
  have h := Finset.add_sum_erase Finset.univ x
    (Finset.mem_univ i)
  rw [hx] at h
  rw [Finset.sdiff_singleton_eq_erase]
  constructor <;> linarith [hcap i]

/-- Retained governance split: dividend plus retained is
profit, and retained is the retained share of profit.
Both are definitions in Stage 1803; `retainedShare` is a
primitive rule parameter, not a ballot outcome. -/
theorem retained_governance {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I) :
    dividend par t z + retained par t z = profit par t z
      ∧ retained par t z
        = par.retainedShare * profit par t z := by
  refine ⟨?_, rfl⟩
  simp [dividend]

/-- NEGATIVE governance feedback. In the Stage 1804
bridge the ballot is definitionally the share vector,
and in Stage 1803 the floor rule is inert: replacing
`floorRule` by any two values changes neither the
successor state, income, saving amount, consumption nor
the claim price. So ballots and floor do not feed back
into the derived economy. A governance menu in which ballots
select retained share, floor or policy remains OPEN. -/
theorem governance_feedback_NEGATIVE {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (a b : ℝ) :
    (CanonicalBridge1804.bridgeState (Fin 1) par t z).ballot
        = z.x
      ∧ successor { par with floorRule := a } t z
        = successor { par with floorRule := b } t z
      ∧ (∀ i, income { par with floorRule := a } t z i
          = income { par with floorRule := b } t z i)
      ∧ (∀ i, savingAmount { par with floorRule := a } t z i
          = savingAmount { par with floorRule := b } t z i)
      ∧ (∀ i, consumption { par with floorRule := a } t z i
          = consumption { par with floorRule := b } t z i)
      ∧ claimPrice { par with floorRule := a } t z
        = claimPrice { par with floorRule := b } t z :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- NEGATIVE retained-share choice by ballot: changing
only `retainedShare` leaves the bridge ballot unchanged,
but retained earnings differ whenever the two shares
differ and profit is nonzero. Hence the ballot as defined
does not select the retained share. -/
theorem retained_share_not_ballot_chosen_NEGATIVE
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (a b : ℝ) (hab : a ≠ b)
    (hprofit : profit par t z ≠ 0) :
    (CanonicalBridge1804.bridgeState (Fin 1)
        { par with retainedShare := a } t z).ballot
      = (CanonicalBridge1804.bridgeState (Fin 1)
        { par with retainedShare := b } t z).ballot
      ∧ retained { par with retainedShare := a } t z
        ≠ retained { par with retainedShare := b } t z := by
  refine ⟨rfl, ?_⟩
  simp only [retained, profit, output]
  intro h
  apply hab
  exact mul_right_cancel₀ hprofit h

/-! ## Discounted shadow TVC under named bounds -/

/-- Discounted shadow TVC along a dated state sequence in
Stage 1803 types: for every holder, the discounted claim
price over consumption tends to zero. -/
def DiscountedShadowTVC {I J : Type*} [Fintype I]
    (par : DatedPrimitives I J) (z : ℕ → DatedState I) :
    Prop :=
  ∀ i, Tendsto (fun t => par.beta i ^ t
    * claimPrice par t (z t)
    / consumption par t (z t) i) atTop (𝓝 0)

/-- TVC derived under named bounds. Patience in
`Ico 0 1`, nonnegative aggregate saving and retained
earnings, positive investment and a positive uniform
consumption floor along the sequence give claim price in
`[0, 1]` at every date, hence a uniform bound
`1 / cmin` on the shadow ratio, and squeezing against
`beta ^ t * (1 / cmin)` gives discounted shadow TVC.
The bounds are named hypotheses, not derived from
primitives; TVC from primitives alone remains OPEN. -/
theorem tvc_of_bounds {I J : Type*} [Fintype I]
    {par : DatedPrimitives I J} {z : ℕ → DatedState I}
    {cmin : ℝ}
    (hbeta : ∀ i, par.beta i ∈ Set.Ico (0 : ℝ) 1)
    (hcmin : 0 < cmin)
    (hS : ∀ t, 0 ≤ aggregateSaving par t (z t))
    (hR : ∀ t, 0 ≤ retained par t (z t))
    (hI : ∀ t, 0 < investment par t (z t))
    (hcons : ∀ t i, cmin ≤ consumption par t (z t) i) :
    DiscountedShadowTVC par z := by
  intro i
  have hratio : ∀ t, |claimPrice par t (z t)
      / consumption par t (z t) i| ≤ 1 / cmin := by
    intro t
    have hph_nonneg : 0 ≤ claimPrice par t (z t) := by
      unfold claimPrice
      exact div_nonneg (hS t) (hI t).le
    have hph_le_one : claimPrice par t (z t) ≤ 1 := by
      rw [claimPrice, div_le_one (hI t)]
      simp only [investment]
      linarith [hR t]
    have hc_pos : 0 < consumption par t (z t) i :=
      lt_of_lt_of_le hcmin (hcons t i)
    rw [abs_of_nonneg (div_nonneg hph_nonneg hc_pos.le),
      div_le_div_iff₀ hc_pos hcmin]
    have h1 : claimPrice par t (z t) * cmin ≤ cmin := by
      have := mul_le_mul_of_nonneg_right hph_le_one
        hcmin.le
      simpa using this
    linarith [hcons t i]
  have hbound : ∀ t, ‖par.beta i ^ t
      * claimPrice par t (z t)
      / consumption par t (z t) i‖
      ≤ par.beta i ^ t * (1 / cmin) := by
    intro t
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_pow, abs_of_nonneg (hbeta i).1]
    exact mul_le_mul_of_nonneg_left (hratio t)
      (pow_nonneg (hbeta i).1 t)
  have hlim : Tendsto (fun t => par.beta i ^ t * (1 / cmin))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (hbeta i).1 (hbeta i).2).mul_const (1 / cmin)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) hbound hlim)

/-- NEGATIVE TVC at patience one in the same Stage 1803
economy. Changing only witness patience to one gives
consumption `9 / 8`, claim price `3 / 5`, and discounted
shadow term constantly `8 / 15` along the constant witness
state sequence. It does not tend to zero, so the patience
bound in `tvc_of_bounds` cannot be dropped. -/
theorem tvc_beta_one_NEGATIVE :
    ¬ DiscountedShadowTVC
      { witnessPar with beta := fun _ => 1 }
      (fun _ => witnessState) := by
  intro hTVC
  have h0 := hTVC 0
  have heq : (fun t : ℕ =>
        ({ witnessPar with beta := fun _ => 1 } :
          DatedPrimitives (Fin 1) (Fin 1)).beta 0 ^ t
          * claimPrice { witnessPar with beta := fun _ => 1 }
              t witnessState
          / consumption { witnessPar with beta := fun _ => 1 }
              t witnessState 0)
      = fun _t : ℕ => (8 : ℝ) / 15 := by
    funext t
    norm_num [claimPrice, consumption, savingAmount, saveRate,
      aggregateSaving, investment, income, nonLabourIncome,
      wage, labour, dividend, retained, profit, output,
      witnessPar, witnessState, Fin.sum_univ_one]
  rw [heq] at h0
  have hconst : Tendsto (fun _t : ℕ => (8 : ℝ) / 15)
      atTop (𝓝 (8 / 15)) := tendsto_const_nhds
  have huniq := tendsto_nhds_unique h0 hconst
  norm_num at huniq

/-! ## Headline -/

/-- Headline PARTIAL conjunction of conditional legs.
The dated states `z`, `z'` and sequence `w` are separate
named objects; this theorem does not identify them as one
successor path. The Euler equation is
exactly the income growth condition, ballot weighted
income decomposes as stated, the share cap gives the
no-dictator bound, the retained split holds, the floor
rule is inert, and discounted shadow TVC follows under
the named bounds. Not claimed: derivation of income
growth, a governance menu choice, or TVC from primitives
alone. Counts unchanged 0 / 2 / 10. -/
theorem euler_governance_tvc_PARTIAL {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]
    (par : DatedPrimitives I J) (t : ℕ)
    (z z' : DatedState I) (w : ℕ → DatedState I)
    (i : I) (R phi cmin : ℝ)
    (hbeta : par.beta i ≠ -1)
    (hx : ∑ j, z.x j = 1) (hphi : 0 < phi)
    (hcap : ∀ j, z.x j ≤ 1 - phi)
    (hbetaTVC : ∀ j, par.beta j ∈ Set.Ico (0 : ℝ) 1)
    (hcmin : 0 < cmin)
    (hS : ∀ s, 0 ≤ aggregateSaving par s (w s))
    (hR : ∀ s, 0 ≤ retained par s (w s))
    (hI : ∀ s, 0 < investment par s (w s))
    (hcons : ∀ s j, cmin ≤ consumption par s (w s) j) :
    (consumption par (t + 1) z' i
        = par.beta i * R * consumption par t z i
      ↔ income par (t + 1) z' i
        = par.beta i * R * income par t z i)
      ∧ (∑ j, z.x j * income par t z j)
        = dividend par t z * (∑ j, z.x j * z.x j)
          + (∑ j, z.x j * par.endowment t j)
          + wage par t z
      ∧ (phi ≤ ∑ j ∈ Finset.univ \ {i}, z.x j
          ∧ z.x i < 1)
      ∧ (dividend par t z + retained par t z
          = profit par t z
        ∧ retained par t z
          = par.retainedShare * profit par t z)
      ∧ successor { par with floorRule := (0 : ℝ) } t z
        = successor { par with floorRule := (1 : ℝ) } t z
      ∧ DiscountedShadowTVC par w :=
  ⟨euler_iff_income_growth par t z z' i R hbeta,
    ballot_weighted_income par t z hx,
    no_dictator_others_share z.x phi i hx hphi hcap,
    retained_governance par t z,
    (governance_feedback_NEGATIVE par t z 0 1).2.1,
    tvc_of_bounds hbetaTVC hcmin hS hR hI hcons⟩

/-- Two-holder equal-share state for the headline witness. -/
noncomputable def witnessStateEqual : DatedState (Fin 2) where
  K := 1
  Kc := 1
  x := fun _ => 1 / 2

/-- Non-vacuity witness applying the headline itself at
two equal holders. Income is `9 / 8`, consumption `3 / 4`,
aggregate saving `3 / 4`, retained `3 / 4`, investment
`3 / 2`, and the share cap is `phi = 1 / 2`. The sequence
for the TVC leg is the constant equal-share state; this
does not claim it is a successor path. -/
theorem headline_witness :
    (consumption CanonicalBridge1804.witnessPar2 1
          witnessStateEqual 0
        = CanonicalBridge1804.witnessPar2.beta 0 * 2
          * consumption CanonicalBridge1804.witnessPar2 0
              witnessStateEqual 0
      ↔ income CanonicalBridge1804.witnessPar2 1
          witnessStateEqual 0
        = CanonicalBridge1804.witnessPar2.beta 0 * 2
          * income CanonicalBridge1804.witnessPar2 0
              witnessStateEqual 0)
      ∧ (∑ j, witnessStateEqual.x j
          * income CanonicalBridge1804.witnessPar2 0
              witnessStateEqual j)
        = dividend CanonicalBridge1804.witnessPar2 0
              witnessStateEqual
            * (∑ j, witnessStateEqual.x j
                * witnessStateEqual.x j)
          + (∑ j, witnessStateEqual.x j
              * CanonicalBridge1804.witnessPar2.endowment 0 j)
          + wage CanonicalBridge1804.witnessPar2 0
              witnessStateEqual
      ∧ ((1 : ℝ) / 2
          ≤ ∑ j ∈ Finset.univ \ {(0 : Fin 2)},
              witnessStateEqual.x j
        ∧ witnessStateEqual.x 0 < 1)
      ∧ (dividend CanonicalBridge1804.witnessPar2 0
              witnessStateEqual
            + retained CanonicalBridge1804.witnessPar2 0
                witnessStateEqual
          = profit CanonicalBridge1804.witnessPar2 0
              witnessStateEqual
        ∧ retained CanonicalBridge1804.witnessPar2 0
              witnessStateEqual
          = CanonicalBridge1804.witnessPar2.retainedShare
            * profit CanonicalBridge1804.witnessPar2 0
                witnessStateEqual)
      ∧ successor
          { CanonicalBridge1804.witnessPar2 with
              floorRule := (0 : ℝ) } 0 witnessStateEqual
        = successor
          { CanonicalBridge1804.witnessPar2 with
              floorRule := (1 : ℝ) } 0 witnessStateEqual
      ∧ DiscountedShadowTVC CanonicalBridge1804.witnessPar2
          (fun _ => witnessStateEqual) := by
  apply euler_governance_tvc_PARTIAL
    CanonicalBridge1804.witnessPar2 0 witnessStateEqual
    witnessStateEqual (fun _ => witnessStateEqual) 0 2
    (1 / 2) (3 / 4)
  · norm_num [CanonicalBridge1804.witnessPar2]
  · norm_num [witnessStateEqual, Fin.sum_univ_two]
  · norm_num
  · intro j
    norm_num [witnessStateEqual]
  · intro j
    norm_num [CanonicalBridge1804.witnessPar2]
  · norm_num
  · intro s
    norm_num [aggregateSaving, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained, profit,
      output, CanonicalBridge1804.witnessPar2, witnessStateEqual,
      Fin.sum_univ_two]
  · intro s
    norm_num [retained, profit, output,
      CanonicalBridge1804.witnessPar2, witnessStateEqual]
  · intro s
    norm_num [investment, aggregateSaving, savingAmount, saveRate,
      income, nonLabourIncome, wage, labour, dividend, retained,
      profit, output, CanonicalBridge1804.witnessPar2,
      witnessStateEqual, Fin.sum_univ_two]
  · intro s j
    norm_num [consumption, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained, profit,
      output, CanonicalBridge1804.witnessPar2, witnessStateEqual]

/-- Concrete witness applying the headline pieces: FOC
identity with `3 / 4 = (1 / 2) * (3 / 2)`, ballot weighted
income `9 / 4`, retained split at the witness, and the
Euler candidate failing with `15 / 8` against `3 / 2`. -/
theorem witness_concrete :
    savingAmount witnessPar 0 witnessState 0
        = witnessPar.beta 0
          * consumption witnessPar 0 witnessState 0
      ∧ (∑ i, witnessState.x i
          * income witnessPar 0 witnessState i) = 9 / 4
      ∧ dividend witnessPar 0 witnessState
          + retained witnessPar 0 witnessState
        = profit witnessPar 0 witnessState
      ∧ ¬ EulerCandidate witnessPar witnessPath
      ∧ ¬ DiscountedShadowTVC
          { witnessPar with beta := fun _ => 1 }
          (fun _ => witnessState) := by
  have hvals := witness_values
  exact ⟨hvals.2.2.2.1, hvals.2.2.2.2.1,
    (retained_governance witnessPar 0 witnessState).1,
    euler_NEGATIVE, tvc_beta_one_NEGATIVE⟩

end EulerGovernanceTVC1809

#print axioms EulerGovernanceTVC1809.euler_governance_tvc_PARTIAL
#print axioms EulerGovernanceTVC1809.euler_iff_income_growth
#print axioms EulerGovernanceTVC1809.ballot_weighted_income
#print axioms EulerGovernanceTVC1809.tvc_of_bounds
#print axioms EulerGovernanceTVC1809.euler_NEGATIVE
#print axioms EulerGovernanceTVC1809.governance_feedback_NEGATIVE
#print axioms EulerGovernanceTVC1809.witness_concrete
#print axioms EulerGovernanceTVC1809.headline_witness
#print axioms EulerGovernanceTVC1809.retained_share_not_ballot_chosen_NEGATIVE
#print axioms EulerGovernanceTVC1809.tvc_beta_one_NEGATIVE
