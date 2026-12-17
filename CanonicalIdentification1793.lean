/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import SectorAllocationDerived

/-!
# Canonical 22-field identification audit (Stage 1793)

Status: PARTIAL. Corrected translation of the same dated path
into all 22 canonical fields, with derived sector allocation
(Stage 1792), normalised goods prices, ballot, ESC, consumption
formula, corrected successor leg and capacity-active
complementary slackness proved. Exact obstruction: canonical
base leg `kappaS proportional to beta` plus supplied
`kappaNorm` is incompatible with derived FOC
`kappaS = beta/(1+beta)` for heterogeneous patience. FOC is
proportional to beta only in the constant-patience case, and
then the normalisation is derived, not supplied. Therefore
dated path is not a canonical Strong equilibrium as currently
stated for heterogeneous beta. Classification: wrong canonical
statement, not missing supplied outcome. Corrected heterogeneous
kappa adopted Stage 1791: proportional/normalisation legs
replaced by FOC leg in canonical predicate. Not claimed:
profit split, goods/issuance clearing, floor units,
contestability, entry-cost active rule, lam successor mixing.
Production, invK and stock-flow successor legs proved.
-/

namespace CanonicalIdentification1793

open DatedJointExistence SectorAllocationDerived

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I] [Nonempty κ]

/-- Corrected 22-field translation: Stage 1771 translation
with sector allocation derived (1792), active by positive
allocation, and goods prices normalised. -/
noncomputable def toCanonicalCorrected (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ) (z : JointState I κ J) :
    CanonicalJointTuple.JointState I κ J :=
  { toCanonical par entryCost sectorTech z with
    sector := sectorAlloc par z.K
    active := fun j => decide (0 < sectorAlloc par z.K j)
    p := fun _ => 1 / (Fintype.card κ : ℝ) }

/-- **NEGATIVE old formulation.** Heterogeneous old
proportionality plus FOC impossible (Stage 1791 composed). -/
theorem heterogeneous_kappa_NEGATIVE
    {kappaS : Fin 2 → ℝ}
    (hold : KappaCompatibilityAudit.OldKappaLegs ![1 / 2, 1] kappaS)
    (hfoc : ∀ i, kappaS i
      = ![1 / 2, 1] i / (1 + ![1 / 2, 1] i)) : False :=
  KappaCompatibilityAudit.heterogeneous_old_kappa_NEGATIVE hold hfoc

/-- **Headline PARTIAL.** Same dated path, corrected 22-field
translation legs proved coordinatewise; heterogeneous canonical
identification obstructed as above. -/
theorem canonical_identification_PARTIAL
    (par : Primitives I κ J)
    (entryCost sectorTech : J → ℝ)
    (hbeta : ∀ i, 0 < par.β i) (hA : 0 < par.A)
    (hα : 0 < par.α) (hα1 : par.α < 1) (hδ : par.δ ≤ 1)
    (hK0 : 0 < par.K0) (hx0 : ∀ i, 0 < par.x0 i)
    (hx0sum : (∑ i, par.x0 i) = 1) (hLbar : 0 < par.Lbar)
    (hcap : ∀ j, 0 ≤ par.cap j)
    (hcapsum : 0 < ∑ j, par.cap j) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      ∀ t, let c := toCanonicalCorrected par entryCost sectorTech (z t)
        c.ballot = c.x ∧
        c.escAssets = c.K + c.Kc ∧
        c.escLiabilities = c.escAssets ∧
        (∑ j, c.sector j) = c.K ∧
        (∀ j, 0 ≤ c.sector j) ∧
        (∀ j, c.active j = true ↔ 0 < par.cap j) ∧
        (∀ g, 0 < c.p g) ∧ (∑ g, c.p g) = 1 ∧
        (∀ i, c.c i = (1 - c.kappaS i) * (c.m i + c.w * c.hours i)) ∧
        (1 - par.δ) * c.K + c.s * c.Y
          = (∑ i, par.β i * c.x i)
            * ((1 - par.δ) * c.K + c.div + c.retained) ∧
        c.Y = par.A * c.K ∧ c.invK = c.s * c.Y ∧
        (toCanonicalCorrected par entryCost sectorTech
            (z (t + 1))).x
          = CanonicalJointTuple.postIssuanceShares c.ph 1
              (fun i => c.kappaS i * c.m i) c.x ∧
        0 ≤ c.K ∧ 0 ≤ c.Kc ∧ (∀ i, 0 ≤ c.x i) ∧
        (∑ i, c.x i) = 1 ∧ (∀ i, 0 ≤ c.kappaS i) ∧
        (∀ i, c.kappaS i = par.β i / (1 + par.β i)) ∧
        (∑ i, c.kappaS i)
          = ∑ i, par.β i / (1 + par.β i) ∧
        (∀ i, c.hours i ∈ Set.Icc (0 : ℝ) 1) ∧
        0 ≤ c.w ∧ 0 < c.ph ∧
        (toCanonicalCorrected par entryCost sectorTech
            (z (t + 1))).K = (1 - par.δ) * c.K + c.invK := by
  obtain ⟨z, hz, -, hsec⟩ :=
    sector_allocation_same_path_PARTIAL par hbeta hA hα hα1 hδ
      hK0 hx0 hx0sum hLbar hcap hcapsum
  refine ⟨z, hz, fun t => ?_⟩
  have hlegs := hz.1 t
  have hsurv := canonical_surviving_legs par entryCost sectorTech hlegs
  have hcorr := canonical_corrected_s_leg par entryCost sectorTech hA hlegs
  have hcard : (0 : ℝ) < Fintype.card κ := by
    exact_mod_cast Fintype.card_pos
  refine ⟨hsurv.1, hsurv.2.1, hsurv.2.2.1, (hsec t).1,
    (hsec t).2.1, fun j => ?_, fun g => by
      show 0 < 1 / (Fintype.card κ : ℝ); positivity, ?_,
    hsurv.2.2.2.2, hcorr, rfl, rfl, ?_, hlegs.1.le,
    (by show 0 ≤ (z t).Kc
        rw [hlegs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact Finset.sum_nonneg fun j _ => hcap j),
    fun i => (hlegs.2.1 i).le, hlegs.2.2.1,
    fun i => by
      show 0 ≤ (z t).kappa i
      rw [hlegs.2.2.2.2.1]
      exact div_nonneg (hbeta i).le (by linarith [hbeta i]),
    fun i => by
      show (z t).kappa i = par.β i / (1 + par.β i)
      rw [hlegs.2.2.2.2.1]; rfl,
    by
      show (∑ i, (z t).kappa i) = _
      rw [hlegs.2.2.2.2.1]; rfl,
    fun _ => ⟨zero_le_one, le_refl 1⟩,
    by
      show 0 ≤ (z t).w
      rw [hlegs.2.2.2.2.2.2.2.1]
      exact div_nonneg
        (mul_nonneg (by linarith) (mul_pos hA hlegs.1).le)
        hLbar.le,
    by
      show 0 < (z t).ph
      rw [hlegs.2.2.2.2.2.2.2.2.2.1]
      exact mul_pos hα (mul_pos hA hlegs.1),
    by
      show (z (t + 1)).K = (1 - par.δ) * (z t).K
        + (z t).s * (par.A * (z t).K)
      exact hz.2.1 t⟩
  · show decide (0 < sectorAlloc par (z t).K j) = true ↔ 0 < par.cap j
    simp [(hsec t).2.2 j]
  · show (∑ _g : κ, 1 / (Fintype.card κ : ℝ)) = 1
    simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']
  · show (z (t + 1)).x = _
    rw [hz.2.2.1 t]
    unfold successorShares
    congr 1
    · exact (hlegs.2.2.2.2.2.2.2.2.2.1).symm
    · funext i
      show focKappa par i
          * ((z t).x i * dividendPool par (z t).K)
        = (z t).kappa i * (z t).m i
      rw [hlegs.2.2.2.2.1, hlegs.2.2.2.2.2.2.1 i]

/-- **Witness.** Headline applied; sector sum and price sum. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z ∧
      (∑ j, (toCanonicalCorrected witnessPar (fun _ => 0)
        (fun _ => 1) (z 0)).sector j)
        = (toCanonicalCorrected witnessPar (fun _ => 0)
          (fun _ => 1) (z 0)).K ∧
      (∑ g, (toCanonicalCorrected witnessPar (fun _ => 0)
        (fun _ => 1) (z 0)).p g) = 1 := by
  obtain ⟨z, hz, h⟩ := canonical_identification_PARTIAL witnessPar
    (fun _ => 0) (fun _ => 1)
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar]) (by norm_num [witnessPar])
    (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by simp [witnessPar]) (by norm_num [witnessPar])
    (fun _ => by norm_num [witnessPar])
    (by norm_num [witnessPar])
  exact ⟨z, hz, (h 0).2.2.2.1, (h 0).2.2.2.2.2.2.2.1⟩

end CanonicalIdentification1793

#print axioms CanonicalIdentification1793.heterogeneous_kappa_NEGATIVE
#print axioms
  CanonicalIdentification1793.canonical_identification_PARTIAL
#print axioms CanonicalIdentification1793.witness_concrete
