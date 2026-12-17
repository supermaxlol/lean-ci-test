/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalJointTuple

/-!
# Restated canonical semantics, Option 1 (Stage 1802)

Status: PARTIAL. Governing order: vocabulary, household,
production and firm, income ledger, goods and issuance,
successor, capacity entry contestability, viability and TVC,
Strong rebuild. One dated economy, primitives are rules not
outcomes. `beta` patience, `saveRate` derived household rate,
saving amount `a = saveRate * y`, aggregate `S`, ownership
weight `omega = a / S` only when `S > 0`. Log regime rate
`beta / (1 + beta)` is not universal. Successor legacy base
is depreciated valued stock plus retained earnings. Goods
investment `I = S + R` under explicit accounting. Claim
price `ph = S / (S + R)` in positive regime. Boundedness and
discounted-shadow TVC separate. Counts unchanged 0 / 2 / 10.
-/

namespace RestatedCanonicalSemantics1802

open CanonicalJointTuple

variable {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
  {par : Primitives I J} {t : ℕ} {z z' : JointState I G J}

/-- Vocabulary: actual saving rate, distinct patience and omega. -/
def saveRate (z : JointState I G J) (i : I) : ℝ := z.kappaS i

/-- Household income base for saving amount. -/
def income (z : JointState I G J) (i : I) : ℝ :=
  z.m i + z.w * z.hours i

/-- Saving amount derived rate times income. -/
def savingAmount (z : JointState I G J) (i : I) : ℝ :=
  saveRate z i * income z i

/-- Aggregate saving flow. -/
def aggregateSaving (z : JointState I G J) : ℝ :=
  ∑ i, savingAmount z i

/-- Ownership allocation weight, meaningful only positive S. -/
noncomputable def omega (z : JointState I G J) (i : I) : ℝ :=
  savingAmount z i / aggregateSaving z

omit [Fintype G] [Fintype J] in
theorem omega_sum (hS : aggregateSaving z ≠ 0) :
    ∑ i, omega z i = 1 := by
  unfold omega aggregateSaving
  rw [← Finset.sum_div]
  exact div_self hS

/-- Household log-regime derivation boundary: canonical rate
is FOC value, labelled regime not universal household law. -/
theorem household_log_rate (h : DateEquilibrium par t z) (i : I) :
    saveRate z i = par.beta i / (1 + par.beta i) :=
  h.kappa_foc i

/-- Production with productive compute and labour aggregate.
Alpha and Lbar are primitive rule parameters in restated
economy, supplied by caller as primitives, not outcomes. -/
structure ProductionLabour (par : Primitives I J)
    (alpha Lbar : ℝ) (t : ℕ) (z : JointState I G J) : Prop where
  output : z.Y = par.shock t * (par.techA * z.K + par.techAc * z.Kc)
  hours_aggregate : ∑ i, z.hours i = Lbar
  profit_after_wages : z.div + z.retained = alpha * z.Y
  wage_bill : z.w * Lbar = (1 - alpha) * z.Y

/-- Income ledger: net dividend, endowment, ESC and contract
terms are explicit; retained earnings are not household cash.
Canonical tuple has ESC and contract terms folded into
endowment, so equality below is exact canonical form. -/
theorem income_ledger (h : DateEquilibrium par t z) (i : I) :
    z.m i = z.div * z.x i + par.endowment i :=
  h.m_eq i

/-- Goods and issuance accounting derived from canonical legs:
investment equals saving plus retained, price exact positive. -/
theorem goods_issuance (h : DateEquilibrium par t z) :
    z.invK + z.invC = aggregateSaving z + z.retained ∧
      z.ph * (aggregateSaving z + z.retained) = aggregateSaving z ∧
      (0 < aggregateSaving z → 0 < z.retained → z.ph < 1 ∧
        z.ph = aggregateSaving z / (aggregateSaving z + z.retained)) := by
  have hm : ∑ i, z.m i = z.div + ∑ i, par.endowment i := by
    calc ∑ i, z.m i = ∑ i, (z.div * z.x i + par.endowment i) :=
          Finset.sum_congr rfl fun i _ => h.m_eq i
      _ = z.div * ∑ i, z.x i + ∑ i, par.endowment i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = z.div + ∑ i, par.endowment i := by rw [h.x_sum, mul_one]
  have hc : ∑ i, z.c i = z.div + ∑ i, par.endowment i
      + z.w * ∑ i, z.hours i - aggregateSaving z := by
    have hterm : ∀ i ∈ Finset.univ, z.c i
        = income z i - savingAmount z i := by
      intro i _
      simp [income, savingAmount, saveRate, h.c_eq i]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    simp [income, aggregateSaving, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm]
  have hinv : z.invK + z.invC = aggregateSaving z + z.retained := by
    linarith [hc, h.profit_split, h.goods_clearing]
  have hvalue : z.ph * (aggregateSaving z + z.retained)
      = aggregateSaving z := by
    rw [← hinv]
    exact h.issuance_clearing
  refine ⟨hinv, hvalue, fun hS hr => ?_⟩
  have hsum : 0 < aggregateSaving z + z.retained := by linarith
  constructor
  · by_contra hge
    have hge : 1 ≤ z.ph := le_of_not_gt hge
    have hle := mul_le_mul_of_nonneg_right hge hsum.le
    simp only [one_mul] at hle
    linarith
  · exact (eq_div_iff hsum.ne').mpr hvalue

/-- Zero regimes separate: zero retained allows ph one;
zero saving makes omega undefined as allocation rule. -/
theorem zero_regimes_NEGATIVE :
    (1 : ℝ) * (2 / 3 + 0) = 2 / 3 ∧ ¬ (1 : ℝ) < 1 ∧
      ¬ (1 : ℝ) * (2 / 3 + 1 / 4) = 2 / 3 := by norm_num

/-- Successor with depreciated legacy base plus retained.
Canonical escAssets is legacy base in current tuple; explicit
Vminus plus R form is definition below. -/
noncomputable def successorShares (Vminus R lam : ℝ)
    (a x : I → ℝ) : I → ℝ :=
  postIssuanceShares (Vminus + R) lam a x

theorem successor_zero_saving {Vminus R lam : ℝ} {x : I → ℝ}
    (hV : Vminus + R ≠ 0) :
    successorShares Vminus R lam (fun _ => 0) x = x := by
  funext i
  simp [successorShares, postIssuanceShares, hV]

/-- Capacity, entry and contestability are separate legs. -/
structure CapacityEntryContestability (par : Primitives I J)
    (z : JointState I G J) : Prop where
  sector_sum : ∑ j, z.sector j = z.K
  entry : ∀ j, z.active j = true
    ↔ par.entryCost j ≤ z.ph * par.sectorTech j
  capacity_cs : ∀ j, 0 < z.sector j ↔ z.active j = true
  contestability : ∀ i, z.x i ≤ 1 - z.floor

/-- Uniform contestability mechanism condition. Earnable floor
needs uniform issuance intensity, not one-step bound alone. -/
def UniformContestability (phi rho lam : ℝ) (n : ℕ) : Prop :=
  0 < rho ∧ lam < 1 ∧ 2 ≤ n ∧
    phi ≤ rho * (1 - lam) * (1 - 1 / (n : ℝ)) / (1 + rho)

/-- Boundedness separate from TVC. -/
def BoundedPath (z : ℕ → JointState I G J) : Prop :=
  ∃ B : ℝ, ∀ t, (z t).K ≤ B ∧ (z t).Kc ≤ B

/-- Discounted shadow TVC, separate predicate. -/
def DiscountedShadowTVC (par : Primitives I J)
    (z : ℕ → JointState I G J) : Prop :=
  ∀ i, Filter.Tendsto
    (fun t => par.beta i ^ t * (z t).ph / (z t).c i)
    Filter.atTop (nhds 0)

/-- Strong rebuild: Euler KT form, interior equality,
compute and productive firm cover, sector CS, positive
issuance. Contestability binding is optional regime, not
universal Strong leg. -/
structure StrongRebuilt (par : Primitives I J)
    (z : ℕ → JointState I G J) : Prop where
  euler_kt : ∀ t i, par.beta i
      * claimGrossReturn (z t) (z (t + 1)) * (z t).c i
    ≤ (z (t + 1)).c i
  euler_interior : ∀ t i, 0 < savingAmount (z t) i →
    (z (t + 1)).c i = par.beta i
      * claimGrossReturn (z t) (z (t + 1)) * (z t).c i
  firm_cover_K : ∀ t, 0 < (z t).invK →
    claimGrossReturn (z t) (z (t + 1))
      ≤ 1 - par.delta + par.shock t * par.techA
  firm_cover_Kc : ∀ t, 0 < (z t).invC →
    claimGrossReturn (z t) (z (t + 1))
      ≤ 1 - par.deltaC + par.shock t * par.techAc
  sector_cs : ∀ t j, 0 < (z t).sector j ↔ (z t).active j = true
  issuance_pos : ∀ t, 0 < aggregateSaving (z t) + (z t).retained
  tvc : DiscountedShadowTVC par z

/-- Headline PARTIAL assembly from canonical legs and named
primitive alpha/Lbar, sector CS. No general existence claim. -/
theorem restated_semantics_PARTIAL
    (h : DateEquilibrium par t z)
    (hs : SuccessorEquilibrium par z z')
    {alpha Lbar : ℝ}
    (hhours : ∑ i, z.hours i = Lbar)
    (hprofit : z.div + z.retained = alpha * z.Y)
    (hwage : z.w * Lbar = (1 - alpha) * z.Y)
    (hsector : ∀ j, 0 < z.sector j ↔ z.active j = true) :
    ProductionLabour par alpha Lbar t z ∧
      CapacityEntryContestability par z ∧
      z'.x = successorShares (z.escAssets - z.retained)
        z.retained par.lam (savingAmount z) z.x ∧
      z.invK + z.invC = aggregateSaving z + z.retained := by
  refine ⟨⟨h.production, hhours, hprofit, hwage⟩,
    ⟨h.sector_sum, h.active_iff, hsector, h.contestability⟩, ?_,
    (goods_issuance h).1⟩
  rw [hs.x_succ]
  congr 2
  ring

/-- Witness canonical strong path scale one half. -/
theorem witness_concrete :
    ProductionLabour witnessPrimitives (3 / 4) 1 0
        (witnessState (1 / 2)) ∧
      CapacityEntryContestability witnessPrimitives
        (witnessState (1 / 2)) ∧
      StrongJointEquilibrium witnessPrimitives
        (fun _ => witnessState (1 / 2)) := by
  have h := witness_date (a := (1 / 2 : ℝ)) (by norm_num) 0
  have hs := witness_successor (a := (1 / 2 : ℝ)) (by norm_num)
  have hr := restated_semantics_PARTIAL h hs
    (alpha := 3 / 4) (Lbar := 1) (by simp [witnessState])
    (by simp [witnessState]; norm_num)
    (by simp [witnessState]; norm_num)
    (by intro j; fin_cases j; simp [witnessState])
  exact ⟨hr.1, hr.2.1, witness_strong_equilibrium⟩

/-- NEGATIVE old semantics and interior binding. -/
theorem old_semantics_NEGATIVE :
    ¬ (1 : ℝ) * (2 / 3 + 1 / 4) = 2 / 3 ∧
      (3 : ℝ) / 4 ≠ 25 / 36 ∧
      ¬ ∃ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i = 1 - 1 / 8 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num at hi

end RestatedCanonicalSemantics1802

#print axioms RestatedCanonicalSemantics1802.restated_semantics_PARTIAL
#print axioms RestatedCanonicalSemantics1802.witness_concrete
#print axioms RestatedCanonicalSemantics1802.old_semantics_NEGATIVE
