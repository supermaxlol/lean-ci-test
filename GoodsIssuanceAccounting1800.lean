/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalObstructionAtlas1798

/-!
# Goods and issuance accounting identity (Stage 1800)

Status: PARTIAL. Derived accounting for any canonical
`DateEquilibrium`, for arbitrary hours: aggregate consumption,
gross investment `invK + invC = S + retained` where `S` is
aggregate saving out of total income, and the exact claim price
`ph = S / (S + retained) < 1` when `S, retained > 0`. Only the
legs `x_sum`, `m_eq`, `c_eq`, `profit_split`, `goods_clearing`,
`issuance_clearing` are used. The dated witness translation
(Stage 1798 path) does not satisfy the goods, issuance or `m`
legs, so this identity does not close them for that path: goods
`19/12` against output `2`, issuance `1/4` against saving
`2/3`, required endowment `1/4` at date 0 against `3/16` at
date 1. No supplied outcome, no residual count change claimed.
-/

namespace GoodsIssuanceAccounting1800

variable {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
  {par : CanonicalJointTuple.Primitives I J} {t : ℕ}
  {z : CanonicalJointTuple.JointState I G J}

/-- Aggregate saving out of total income, derived from the
state, not a supplied coordinate. -/
def aggregateSaving (z : CanonicalJointTuple.JointState I G J) : ℝ :=
  ∑ i, z.kappaS i * (z.m i + z.w * z.hours i)

/-- **Derived consumption aggregate.** From `x_sum`, `m_eq`
and `c_eq` alone, for arbitrary hours. -/
theorem sum_consumption (h : CanonicalJointTuple.DateEquilibrium par t z) :
    (∑ i, z.c i) = z.div + (∑ i, par.endowment i)
      + z.w * (∑ i, z.hours i) - aggregateSaving z := by
  have hm : (∑ i, z.m i) = z.div + ∑ i, par.endowment i := by
    calc (∑ i, z.m i)
        = ∑ i, (z.div * z.x i + par.endowment i) :=
          Finset.sum_congr rfl fun i _ => h.m_eq i
      _ = z.div * (∑ i, z.x i) + ∑ i, par.endowment i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = z.div + ∑ i, par.endowment i := by rw [h.x_sum, mul_one]
  have hc : (∑ i, z.c i) = (∑ i, z.m i)
      + z.w * (∑ i, z.hours i) - aggregateSaving z := by
    have hterm : ∀ i ∈ Finset.univ, z.c i
        = (z.m i + z.w * z.hours i)
          - z.kappaS i * (z.m i + z.w * z.hours i) := by
      intro i _; rw [h.c_eq i]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  linarith [hm, hc]

/-- **Derived investment identity.** Adding `profit_split` and
`goods_clearing`: gross investment is aggregate saving plus
retained earnings. Endowment and the wage bill cancel. -/
theorem investment_eq (h : CanonicalJointTuple.DateEquilibrium par t z) :
    z.invK + z.invC = aggregateSaving z + z.retained := by
  have hc := sum_consumption h
  linarith [hc, h.profit_split, h.goods_clearing]

/-- **Derived issuance value.** Adding `issuance_clearing`. -/
theorem issuance_value_eq (h : CanonicalJointTuple.DateEquilibrium par t z) :
    z.ph * (aggregateSaving z + z.retained) = aggregateSaving z := by
  rw [← investment_eq h]; exact h.issuance_clearing

/-- **Exact claim price.** Positive saving and retained earnings
force `ph < 1` and pin `ph` exactly. The ratio is derived from
the legs, not defined into the state. -/
theorem price_exact (h : CanonicalJointTuple.DateEquilibrium par t z)
    (hS : 0 < aggregateSaving z) (hr : 0 < z.retained) :
    z.ph < 1 ∧ z.ph
      = aggregateSaving z / (aggregateSaving z + z.retained) := by
  have heq := issuance_value_eq h
  have hsum : 0 < aggregateSaving z + z.retained := by linarith
  constructor
  · by_contra hge
    have hge : 1 ≤ z.ph := le_of_not_gt hge
    have hle := mul_le_mul_of_nonneg_right hge hsum.le
    simp only [one_mul] at hle
    linarith [heq, hle, hr]
  · exact (eq_div_iff hsum.ne').mpr heq

/-- **Headline PARTIAL.** The three derived identities and the
exact price consequence, conditional on the canonical legs.
The dated witness below fails those legs. -/
theorem goods_issuance_accounting_PARTIAL
    (h : CanonicalJointTuple.DateEquilibrium par t z) :
    (∑ i, z.c i) = z.div + (∑ i, par.endowment i)
        + z.w * (∑ i, z.hours i) - aggregateSaving z ∧
      z.invK + z.invC = aggregateSaving z + z.retained ∧
      z.ph * (aggregateSaving z + z.retained) = aggregateSaving z ∧
      (0 < aggregateSaving z → 0 < z.retained → z.ph < 1 ∧
        z.ph = aggregateSaving z / (aggregateSaving z + z.retained)) :=
  ⟨sum_consumption h, investment_eq h, issuance_value_eq h,
    fun hS hr => price_exact h hS hr⟩

/-- **Witness.** Canonical witness state at scale one:
`S = retained = 1/2`, `ph = 1/2`, headline applied, so the
hypothesis is not vacuous. -/
theorem witness_concrete :
    aggregateSaving (CanonicalJointTuple.witnessState 1) = 1 / 2 ∧
      (CanonicalJointTuple.witnessState 1).ph < 1 ∧
      (CanonicalJointTuple.witnessState 1).ph
        = aggregateSaving (CanonicalJointTuple.witnessState 1)
          / (aggregateSaving (CanonicalJointTuple.witnessState 1)
            + (CanonicalJointTuple.witnessState 1).retained) := by
  have h := CanonicalJointTuple.witness_date (a := 1) one_pos 0
  have hS : aggregateSaving (CanonicalJointTuple.witnessState 1)
      = 1 / 2 := by
    simp [aggregateSaving, CanonicalJointTuple.witnessState]; norm_num
  have hr : 0 < (CanonicalJointTuple.witnessState 1).retained := by
    simp [CanonicalJointTuple.witnessState]
  have hpos : 0 < aggregateSaving (CanonicalJointTuple.witnessState 1) := by
    rw [hS]; norm_num
  exact ⟨hS, (price_exact h hpos hr).1, (price_exact h hpos hr).2⟩

/-- **NEGATIVE price one.** At the dated witness values
`S = 2/3`, `retained = 1/4`, the pool value `ph = 1` cannot
clear issuance; the derived price would be `8/11`. -/
theorem price_one_NEGATIVE :
    ¬ (1 : ℝ) * (2 / 3 + 1 / 4) = 2 / 3 ∧
      (2 : ℝ) / 3 / (2 / 3 + 1 / 4) = 8 / 11 := by norm_num

/-- **NEGATIVE dropped hypothesis.** With `retained = 0` the
value equation holds at `ph = 1`, so `ph < 1` needs positive
retained earnings; it is not free. -/
theorem retained_zero_NEGATIVE :
    (1 : ℝ) * (2 / 3 + 0) = 2 / 3 ∧ ¬ (1 : ℝ) < 1 := by norm_num

/-- Corrected translation of a dated witness state (1793). -/
noncomputable abbrev witnessTranslated
    (z : DatedJointExistence.JointState (Fin 1) (Fin 1) (Fin 1)) :
    CanonicalJointTuple.JointState (Fin 1) (Fin 1) (Fin 1) :=
  CanonicalIdentification1793.toCanonicalCorrected
    DatedJointExistence.witnessPar (fun _ => 0) (fun _ => 1) z

/-- Base translation, the form `canonical_m_leg_iff` uses. Its
`m`, `div`, `x` coordinates agree with the corrected
translation; only sector, active and prices differ. -/
noncomputable abbrev witnessTranslatedBase
    (z : DatedJointExistence.JointState (Fin 1) (Fin 1) (Fin 1)) :
    CanonicalJointTuple.JointState (Fin 1) (Fin 1) (Fin 1) :=
  DatedJointExistence.toCanonical DatedJointExistence.witnessPar
    (fun _ => 0) (fun _ => 1) z

/-- **NEGATIVE same-model witness.** On the Stage 1798 dated
witness path, the corrected translation at date 0 fails goods
clearing at zero endowment (`19/12` against `2`) and issuance
clearing (`1/4` against `2/3`), and no constant endowment
satisfies the canonical `m` leg at dates 0 and 1 (required
`1/4`, then `3/16`, composing `canonical_m_leg_iff`). The
identity above is conditional accounting, not a closure. -/
theorem witness_translation_NEGATIVE :
    ∃ z : ℕ → DatedJointExistence.JointState (Fin 1) (Fin 1) (Fin 1),
      DatedJointExistence.JointEquilibrium
          DatedJointExistence.witnessPar z ∧
      ¬ ((∑ i, (witnessTranslated (z 0)).c i)
          + (witnessTranslated (z 0)).invK
          + (witnessTranslated (z 0)).invC
          = (witnessTranslated (z 0)).Y + ∑ _i : Fin 1, (0 : ℝ)) ∧
      ¬ ((witnessTranslated (z 0)).ph
          * ((witnessTranslated (z 0)).invK
            + (witnessTranslated (z 0)).invC)
          = ∑ i, (witnessTranslated (z 0)).kappaS i
              * ((witnessTranslated (z 0)).m i
                + (witnessTranslated (z 0)).w
                  * (witnessTranslated (z 0)).hours i)) ∧
      ¬ ∃ e : Fin 1 → ℝ, ∀ t i, (witnessTranslatedBase (z t)).m i
            = (witnessTranslatedBase (z t)).div
              * (witnessTranslatedBase (z t)).x i + e i := by
  obtain ⟨z, hz⟩ := CanonicalObstructionAtlas1798.witness_concrete
  obtain ⟨-, -, -, -, hkappa, hs, hm, hw, -, hph, hret,
    -, -, -, -⟩ := hz.1 0
  obtain ⟨-, -, hxsum1, -, -, -, -, -, -, -, hret1, -, -, -, -⟩ := hz.1 1
  have hK0 : (z 0).K = 1 := hz.2.2.2.1
  have hx0 : (z 0).x 0 = 1 := by rw [hz.2.2.2.2]; rfl
  have hm0 : (z 0).m 0 = 1 := by
    rw [hm 0, hx0, hK0]
    norm_num [DatedJointExistence.dividendPool, DatedJointExistence.witnessPar]
  have hkappa0 : (z 0).kappa 0 = 1 / 3 := by
    rw [hkappa]
    norm_num [DatedJointExistence.focKappa, DatedJointExistence.witnessPar]
  have hw0 : (z 0).w = 1 := by
    rw [hw, hK0]; norm_num [DatedJointExistence.witnessPar]
  have hs0 : (z 0).s = 1 / 8 := by
    rw [hs, hK0, hz.2.2.2.2]
    norm_num [DatedJointExistence.sOf, DatedJointExistence.aggPatience,
      DatedJointExistence.witnessPar]
  have hph0 : (z 0).ph = 1 := by
    rw [hph, hK0]
    norm_num [DatedJointExistence.dividendPool, DatedJointExistence.witnessPar]
  have hret0 : (z 0).retained = 1 / 4 := by
    rw [hret, hK0]
    norm_num [DatedJointExistence.dividendPool, DatedJointExistence.witnessPar]
  have hK1 : (z 1).K = 3 / 4 := by
    have hstep := hz.2.1 0
    rw [hK0, hs0] at hstep
    norm_num [DatedJointExistence.witnessPar] at hstep
    linarith [hstep]
  have hx1 : (z 1).x 0 = 1 := by rwa [Fin.sum_univ_one] at hxsum1
  have hret1' : (z 1).retained = 3 / 16 := by
    rw [hret1, hK1]
    norm_num [DatedJointExistence.dividendPool, DatedJointExistence.witnessPar]
  have hc : (witnessTranslated (z 0)).c 0 = 4 / 3 := by
    show (1 - (z 0).kappa 0) * ((z 0).m 0 + (z 0).w * 1) = 4 / 3
    rw [hkappa0, hm0, hw0]; norm_num
  have hinvK : (witnessTranslated (z 0)).invK = 1 / 4 := by
    show (z 0).s * (DatedJointExistence.witnessPar.A * (z 0).K) = 1 / 4
    rw [hs0, hK0]; norm_num [DatedJointExistence.witnessPar]
  have hinvC : (witnessTranslated (z 0)).invC = 0 := rfl
  have hY : (witnessTranslated (z 0)).Y = 2 := by
    show DatedJointExistence.witnessPar.A * (z 0).K = 2
    rw [hK0]; norm_num [DatedJointExistence.witnessPar]
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · intro hg
    simp only [Fin.sum_univ_one] at hg
    rw [hc, hinvK, hinvC, hY] at hg; norm_num at hg
  · intro hi
    simp only [Fin.sum_univ_one] at hi
    have hph' : (witnessTranslated (z 0)).ph = 1 := hph0
    have hkappa' : (witnessTranslated (z 0)).kappaS 0 = 1 / 3 := hkappa0
    have hm' : (witnessTranslated (z 0)).m 0 = 1 := hm0
    have hw' : (witnessTranslated (z 0)).w = 1 := hw0
    have hhours : (witnessTranslated (z 0)).hours 0 = 1 := rfl
    rw [hph', hinvK, hinvC, hkappa', hm', hw', hhours] at hi
    norm_num at hi
  · rintro ⟨e, he⟩
    have h0 := (DatedJointExistence.canonical_m_leg_iff
      DatedJointExistence.witnessPar (fun _ => 0) (fun _ => 1)
      e (hz.1 0)).mp (he 0) 0
    have h1 := (DatedJointExistence.canonical_m_leg_iff
      DatedJointExistence.witnessPar (fun _ => 0) (fun _ => 1)
      e (hz.1 1)).mp (he 1) 0
    rw [hx0, hret0] at h0; rw [hx1, hret1'] at h1
    norm_num at h0 h1; linarith [h0, h1]

end GoodsIssuanceAccounting1800

#print axioms GoodsIssuanceAccounting1800.goods_issuance_accounting_PARTIAL
#print axioms GoodsIssuanceAccounting1800.witness_concrete
#print axioms GoodsIssuanceAccounting1800.price_one_NEGATIVE
#print axioms GoodsIssuanceAccounting1800.witness_translation_NEGATIVE
