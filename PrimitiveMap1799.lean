/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalObstructionAtlas1798
/-!
# Primitive map and free canonical legs (Stage 1799)
Status: PARTIAL. Dated primitives mapped explicitly to canonical primitives: beta,
techA, delta, lam, retainedShare, floorRule identified with dated beta, A, delta,
lam, retainedRate, floorRate. Canonical-only entryCost, sectorTech, endowment,
deltaC, techAc, shock supplied explicitly as primitives, never as outcomes.
Validity needs range hypotheses dated existence lacks. For Stage 1793 corrected
translation, free sign, simplex, kappa, hours, wage, ph, viable and K successor
legs proved by composition. Production, profit split and Kc successor are exact
iffs, not assumed: production iff techAc * Kc = 0 (shock identified as 1), profit
iff (1 - alpha) * (1 - card I / Lbar) = 0, Kc successor iff deltaC * sum cap = 0.
Under Lbar = card I, profit and retained legs hold. Not claimed: goods/issuance
clearing, m leg, entry rule, contestability, x successor mixing, transversal
bound: listed obstructions.
-/

namespace PrimitiveMap1799

open DatedJointExistence

local notation "corr" => CanonicalIdentification1793.toCanonicalCorrected

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] [Nonempty κ]

/-- Explicit primitive identification. Dated-only alpha, gamma, Lbar, K0,
x0, q, a, cap have no canonical field; canonical-only are extra arguments. -/
def toCanonicalPrimitives (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (endowment : I → ℝ) (deltaC techAc : ℝ) (shock : ℕ → ℝ) :
    CanonicalJointTuple.Primitives I J where
  beta := par.β; endowment := endowment; techA := par.A
  techAc := techAc; delta := par.δ; deltaC := deltaC; lam := par.lam
  retainedShare := par.retainedRate; floorRule := par.floorRate
  shock := shock; entryCost := entryCost; sectorTech := sectorTech

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] [Nonempty κ] in
/-- Canonical validity from explicit range hypotheses. -/
theorem toCanonicalPrimitives_valid (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (endowment : I → ℝ) (deltaC techAc : ℝ)
    (shock : ℕ → ℝ)
    (hbeta : ∀ i, 0 < par.β i) (hend : ∀ i, 0 ≤ endowment i)
    (hA : 0 ≤ par.A) (htechAc : 0 ≤ techAc)
    (hδ : 0 ≤ par.δ ∧ par.δ ≤ 1) (hdeltaC : 0 ≤ deltaC ∧ deltaC ≤ 1)
    (hlam : 0 ≤ par.lam ∧ par.lam ≤ 1) (hret : 0 ≤ par.retainedRate ∧ par.retainedRate ≤ 1)
    (hfloor : 0 ≤ par.floorRate ∧ par.floorRate ≤ 1)
    (hshock : ∀ t, 0 < shock t) (hentry : ∀ j, 0 ≤ entryCost j)
    (hsector : ∀ j, 0 ≤ sectorTech j) :
    (toCanonicalPrimitives par entryCost sectorTech endowment
      deltaC techAc shock).Valid :=
  ⟨hbeta, hend, hA, htechAc, hδ.1, hδ.2, hdeltaC.1, hdeltaC.2, hlam.1,
    hlam.2, hret.1, hret.2, hfloor.1, hfloor.2, hshock, hentry, hsector⟩

omit [Fintype I] [Nonempty I] [Nonempty κ] in
/-- Production exact iff: techA = A, shock t = 1, leg iff compute term 0. -/
theorem production_iff (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (endowment : I → ℝ) (deltaC techAc : ℝ) (shock : ℕ → ℝ) (t : ℕ)
    (z : JointState I κ J)
    (hshock : shock t = 1) :
    let q := toCanonicalPrimitives par entryCost sectorTech endowment
      deltaC techAc shock
    let c := corr par entryCost sectorTech z
    (c.Y = q.shock t * (q.techA * c.K + q.techAc * c.Kc))
      ↔ q.techAc * c.Kc = 0 := by
  show par.A * z.K = shock t * (par.A * z.K + techAc * z.Kc)
    ↔ techAc * z.Kc = 0
  rw [hshock]; constructor <;> intro h <;> linarith [h]

omit [Nonempty I] [Nonempty κ] in
/-- Kc successor exact iff: Kc constant sum cap, invC = 0. -/
theorem kc_succ_iff (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (endowment : I → ℝ) (deltaC techAc : ℝ) (shock : ℕ → ℝ)
    {z z' : JointState I κ J}
    (hz : StateLegs par z) (hz' : StateLegs par z') :
    let q := toCanonicalPrimitives par entryCost sectorTech endowment
      deltaC techAc shock
    let c := corr par entryCost sectorTech z
    let c' := corr par entryCost sectorTech z'
    (c'.Kc = (1 - q.deltaC) * c.Kc + c.invC)
      ↔ q.deltaC * (∑ j, par.cap j) = 0 := by
  show z'.Kc = (1 - deltaC) * z.Kc + 0 ↔ deltaC * (∑ j, par.cap j) = 0
  rw [hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz'.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  constructor <;> intro h <;> linarith [h]

omit [Nonempty I] [Nonempty κ] in
/-- Profit split exact iff at nonzero output: hours fill pays each of
card I agents the wage from dividing labour share by Lbar. -/
theorem profit_split_iff (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) {z : JointState I κ J}
    (hz : StateLegs par z) (hY : par.A * z.K ≠ 0) :
    let c := corr par entryCost sectorTech z
    (c.div + c.retained = c.Y - c.w * ∑ i, c.hours i)
      ↔ (1 - par.α) * (1 - (Fintype.card I : ℝ) / par.Lbar) = 0 := by
  set c := corr par entryCost sectorTech z with hc
  have hhours : (∑ i, c.hours i) = (Fintype.card I : ℝ) := by
    show (∑ _i : I, (1 : ℝ)) = (Fintype.card I : ℝ)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hdivret : c.div + c.retained = par.α * (par.A * z.K) := by
    show (dividendPool par z.K - z.retained) + z.retained = _
    unfold dividendPool; ring
  have hws : c.w * ∑ i, c.hours i = (1 - par.α) * (par.A * z.K)
      * ((Fintype.card I : ℝ) / par.Lbar) := by
    have hw : c.w = (1 - par.α) * (par.A * z.K) / par.Lbar :=
      hz.2.2.2.2.2.2.2.1
    rw [hw, hhours]; ring
  show c.div + c.retained = c.Y - c.w * ∑ i, c.hours i ↔ _
  rw [hdivret, hws]
  show par.α * (par.A * z.K) = par.A * z.K - (1 - par.α) * (par.A * z.K)
      * ((Fintype.card I : ℝ) / par.Lbar) ↔ _
  constructor
  · intro h
    have h0 : (par.A * z.K) * ((1 - par.α)
        * (1 - (Fintype.card I : ℝ) / par.Lbar)) = 0 := by linarith [h]
    exact (mul_eq_zero.mp h0).resolve_left hY
  · intro h
    have h0 : (par.A * z.K) * ((1 - par.α)
        * (1 - (Fintype.card I : ℝ) / par.Lbar)) = 0 := by
      rw [h, mul_zero]
    linarith [h0]

omit [Nonempty κ] in
/-- Under Lbar = card I, profit and retained legs hold. -/
theorem profit_retained_of_Lbar_card (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (endowment : I → ℝ) (deltaC techAc : ℝ)
    (shock : ℕ → ℝ) {z : JointState I κ J} (hz : StateLegs par z) (hA : 0 < par.A)
    (hLbar : par.Lbar = (Fintype.card I : ℝ)) :
    let q := toCanonicalPrimitives par entryCost sectorTech endowment
      deltaC techAc shock
    let c := corr par entryCost sectorTech z
    (c.div + c.retained = c.Y - c.w * ∑ i, c.hours i) ∧
    c.retained = q.retainedShare * (c.Y - c.w * ∑ i, c.hours i) := by
  set c := corr par entryCost sectorTech z with hc
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hfactor : (1 - par.α)
      * (1 - (Fintype.card I : ℝ) / par.Lbar) = 0 := by
    rw [hLbar]; simp [hcard]
  have hprof : c.div + c.retained = c.Y - c.w * ∑ i, c.hours i :=
    (profit_split_iff par entryCost sectorTech hz
      (mul_ne_zero hA.ne' hz.1.ne')).mpr hfactor
  refine ⟨hprof, ?_⟩
  show z.retained = par.retainedRate * (c.Y - c.w * ∑ i, c.hours i)
  rw [← hprof]
  show z.retained = par.retainedRate
    * ((dividendPool par z.K - z.retained) + z.retained)
  rw [hz.2.2.2.2.2.2.2.2.2.2.1]; unfold dividendPool; ring

/-- Free legs plus exact iffs along a dated path, at mapped primitives. -/
abbrev Bundle (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (endowment : I → ℝ) (deltaC techAc : ℝ) (shock : ℕ → ℝ)
    (z : ℕ → JointState I κ J) : Prop :=
  ∀ t,
    let q := toCanonicalPrimitives par entryCost sectorTech endowment
      deltaC techAc shock
    let c := corr par entryCost sectorTech (z t)
    let c' := corr par entryCost sectorTech (z (t + 1))
    0 ≤ c.K ∧ 0 ≤ c.Kc ∧ (∀ i, 0 ≤ c.x i) ∧ (∑ i, c.x i) = 1 ∧
    (∀ i, 0 ≤ c.kappaS i) ∧ (∀ i, c.kappaS i = q.beta i / (1 + q.beta i)) ∧
    (∑ i, c.kappaS i) = ∑ i, q.beta i / (1 + q.beta i) ∧
    (∀ i, c.hours i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 ≤ c.w ∧ 0 < c.ph ∧
    (0 < c.K ∧ 0 < c.Kc) ∧ c'.K = (1 - q.delta) * c.K + c.invK ∧
    ((c.Y = q.shock t * (q.techA * c.K + q.techAc * c.Kc)) ↔ q.techAc * c.Kc = 0) ∧
    (c.div + c.retained = c.Y - c.w * ∑ i, c.hours i) ∧
    (c.retained = q.retainedShare * (c.Y - c.w * ∑ i, c.hours i)) ∧
    ((c'.Kc = (1 - q.deltaC) * c.Kc + c.invC) ↔ q.deltaC * (∑ j, par.cap j) = 0)

/-- **Headline PARTIAL.** Same dated path as Stage 1793 at explicit
canonical primitives. techAc, deltaC not set to zero; iffs are exact. -/
theorem primitive_map_PARTIAL (par : Primitives I κ J) (entryCost sectorTech : J → ℝ)
    (endowment : I → ℝ) (deltaC techAc : ℝ) (shock : ℕ → ℝ)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hα1 : par.α < 1) (hδ : 0 ≤ par.δ ∧ par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1)
    (hcap : ∀ j, 0 ≤ par.cap j) (hcapsum : 0 < ∑ j, par.cap j)
    (hend : ∀ i, 0 ≤ endowment i) (htechAc : 0 ≤ techAc)
    (hdeltaC : 0 ≤ deltaC ∧ deltaC ≤ 1) (hlam : 0 ≤ par.lam ∧ par.lam ≤ 1)
    (hret : 0 ≤ par.retainedRate ∧ par.retainedRate ≤ 1)
    (hfloor : 0 ≤ par.floorRate ∧ par.floorRate ≤ 1) (hentry : ∀ j, 0 ≤ entryCost j)
    (hsector : ∀ j, 0 ≤ sectorTech j)
    (hshock : ∀ t, shock t = 1) (hLbar : par.Lbar = (Fintype.card I : ℝ)) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (toCanonicalPrimitives par entryCost sectorTech endowment
        deltaC techAc shock).Valid ∧
      Bundle par entryCost sectorTech endowment deltaC techAc shock z := by
  have hLbarpos : 0 < par.Lbar := by
    rw [hLbar]; exact_mod_cast Fintype.card_pos
  obtain ⟨z, hz, h⟩ := CanonicalIdentification1793.canonical_identification_PARTIAL
    par entryCost sectorTech hbeta hA hα hα1 hδ.2 hK0 hx0 hx0sum hLbarpos hcap hcapsum
  have hvalid := toCanonicalPrimitives_valid par entryCost sectorTech
    endowment deltaC techAc shock hbeta hend hA.le htechAc hδ hdeltaC hlam
    hret hfloor (fun t => by rw [hshock t]; norm_num) hentry hsector
  refine ⟨z, hz, hvalid, fun t => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hK, hKc, hx, hxsum, hk,
    hkfoc, hksum, hhours, hw, hph, hKsucc⟩ := h t
  have hviable : 0 < (z t).K ∧ 0 < (z t).Kc :=
    ⟨(hz.1 t).1, by
      rw [(hz.1 t).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcapsum⟩
  have hpr := profit_retained_of_Lbar_card par entryCost sectorTech
    endowment deltaC techAc shock (hz.1 t) hA hLbar
  exact ⟨hK, hKc, hx, hxsum, hk, hkfoc, hksum, hhours, hw, hph, hviable,
    hKsucc, production_iff par entryCost sectorTech endowment deltaC techAc
      shock t (z t) (hshock t), hpr.1, hpr.2,
    kc_succ_iff par entryCost sectorTech endowment deltaC techAc shock
      (hz.1 t) (hz.1 (t + 1))⟩

/-- **Witness.** Headline at witnessPar, techAc = 1, deltaC = 1 / 2. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (toCanonicalPrimitives witnessPar (fun _ => 0) (fun _ => 1)
        (fun _ => 0) (1 / 2) 1 (fun _ => 1)).Valid ∧
      Bundle witnessPar (fun _ => 0) (fun _ => 1) (fun _ => 0) (1 / 2) 1 (fun _ => 1) z :=
  primitive_map_PARTIAL witnessPar (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (1 / 2) 1 (fun _ => 1) (fun _ => by norm_num [witnessPar]) (by norm_num [witnessPar]) (by norm_num
    [witnessPar]) (by norm_num [witnessPar]) (by norm_num [witnessPar]) (by norm_num [witnessPar]) (fun _ =>
    by norm_num [witnessPar]) (by simp [witnessPar]) (fun _ => by norm_num [witnessPar]) (by norm_num
    [witnessPar]) (fun _ => by norm_num [witnessPar]) (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar]) (by norm_num [witnessPar]) (fun _ => by norm_num
    [witnessPar]) (fun _ => by norm_num [witnessPar]) (fun _ => rfl) (by norm_num [witnessPar])

/-- **NEGATIVE production, same model.** Witness, techAc = 1, Kc = 1 / 4:
production fails, so iff is not vacuous; compute is the obstruction. -/
theorem production_NEGATIVE :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      let q := toCanonicalPrimitives witnessPar (fun _ => 0) (fun _ => 1)
        (fun _ => 0) (1 / 2) 1 (fun _ => 1)
      let c := corr witnessPar (fun _ => 0) (fun _ => 1) (z 0)
      ¬ (c.Y = q.shock 0 * (q.techA * c.K + q.techAc * c.Kc)) := by
  obtain ⟨z, hz, -, hbundle⟩ := witness_concrete
  refine ⟨z, hz, fun hprod => ?_⟩
  have hiff := (hbundle 0).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzero : (1 : ℝ) * (z 0).Kc = 0 := hiff.mp hprod
  have hKc : (z 0).Kc = 1 / 4 := by
    rw [(hz.1 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [witnessPar]
  rw [hKc] at hzero; norm_num at hzero

end PrimitiveMap1799
#print axioms PrimitiveMap1799.toCanonicalPrimitives_valid
#print axioms PrimitiveMap1799.production_iff
#print axioms PrimitiveMap1799.kc_succ_iff
#print axioms PrimitiveMap1799.profit_split_iff
#print axioms PrimitiveMap1799.primitive_map_PARTIAL
#print axioms PrimitiveMap1799.witness_concrete
#print axioms PrimitiveMap1799.production_NEGATIVE
