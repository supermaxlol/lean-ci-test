/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstructiveDatedEconomy1803
import EntryContestabilityStrong1801

/-!
# Firm, entry and contestability (Stage 1805)

Status: PARTIAL. Counts unchanged 0 / 2 / 10. Everything is on
the constructive dated economy of Stage 1803: primitives are
rules, state is `K, Kc, x`, and sector allocation, activity,
claim price and successor shares are derived functions, never
supplied outcomes. The firm leg is the restricted primitive
labour-share rule `alpha` with retained/dividend split; general
firm optimisation (choice of `K, Kc, L`, marginal-product first
order conditions, investment complementarity) is OPEN and is
not claimed. Sector allocation is capacity-proportional and
does not depend on activity, so positive-sector iff active
(complementary slackness) holds only under the exact capacity,
capital and cover conditions proved below, and fails in both
directions concretely. Successor shares obey the Stage 1801
mixing bound, earning a contestability floor that is positive
only under positive issuance; a uniform floor additionally
needs a uniform issuance-intensity hypothesis, which is stated
as a hypothesis, not derived. Domains are explicit: shares on
the simplex, omega meaningless at zero aggregate saving,
positive total capacity where allocation shares are used.
-/

namespace FirmEntryContestability1805

open ConstructiveDatedEconomy1803

variable {I J : Type*}

/-- Entry cover leg: entry cost covered by claim price times
sector technology. One half of the activity rule. -/
def cover [Fintype I] (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) (j : J) : Prop :=
  par.entryCost j ≤ claimPrice par t z * par.sectorTech j

/-- Legacy stock value plus retained earnings: the incumbent
base in the successor share rule. -/
def legacyBase [Fintype I] (par : DatedPrimitives I J) (t : ℕ)
    (z : DatedState I) : ℝ :=
  legacyValue par z + retained par t z

/-- Contestability floor earned in one step by mixing: the
equal-grant fraction of new issuance relative to the whole
post-issuance base. -/
noncomputable def earnedFloor [Fintype I] (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) : ℝ :=
  (1 - par.lam) * (1 - 1 / (Fintype.card I : ℝ))
    * aggregateSaving par t z
    / (legacyBase par t z + aggregateSaving par t z)

/-! ## Sector allocation: sum, capacity bounds, positivity -/

theorem sector_cross [Fintype J] (par : DatedPrimitives I J)
    (z : DatedState I) (j : J)
    (hcap : ∑ k, par.capacity k ≠ 0) :
    sector par z j * ∑ k, par.capacity k
      = z.K * par.capacity j := by
  simp only [sector, hcap, ↓reduceIte]
  exact div_mul_cancel₀ _ hcap

theorem sector_proportional [Fintype J] (par : DatedPrimitives I J)
    (z : DatedState I) (a b : J)
    (hcap : ∑ k, par.capacity k ≠ 0) :
    sector par z a * par.capacity b
      = sector par z b * par.capacity a := by
  simp only [sector, hcap, ↓reduceIte]
  field_simp

/-- Allocation sum (composed from Stage 1803) with capacity
bounds: under nonnegative capacities, positive total capacity
and nonnegative capital, every sector allocation lies between
zero and total capital, and allocations exhaust capital. -/
theorem sector_bounds [Fintype I] [Fintype J] [Nonempty I] (par : DatedPrimitives I J)
    (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j)
    (hK : 0 ≤ z.K) (j : J) :
    0 ≤ sector par z j ∧ sector par z j ≤ z.K ∧
      ∑ k, sector par z k = z.K := by
  have hsec : sector par z j
      = z.K * par.capacity j / ∑ k, par.capacity k := by
    simp [sector, ne_of_gt hcap_total]
  have hcap_le : par.capacity j ≤ ∑ k, par.capacity k :=
    Finset.single_le_sum (fun k _ => hcap_nonneg k)
      (Finset.mem_univ j)
  refine ⟨?_, ?_, sector_sum par z (ne_of_gt hcap_total)⟩
  · rw [hsec]
    exact div_nonneg (mul_nonneg hK (hcap_nonneg j))
      hcap_total.le
  · rw [hsec, div_le_iff₀ hcap_total]
    calc z.K * par.capacity j
        ≤ z.K * ∑ k, par.capacity k :=
          mul_le_mul_of_nonneg_left hcap_le hK
      _ = z.K * ∑ k, par.capacity k := rfl

/-- Exact positivity of a sector allocation under nonnegative
capacities and positive total capacity: positive capital and
positive own capacity, nothing else. Entry data do not enter. -/
theorem sector_pos_iff [Fintype J] (par : DatedPrimitives I J)
    (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j) (j : J) :
    0 < sector par z j ↔ 0 < z.K ∧ 0 < par.capacity j := by
  have hsec : sector par z j
      = z.K * par.capacity j / ∑ k, par.capacity k := by
    simp [sector, ne_of_gt hcap_total]
  rw [hsec]
  constructor
  · intro h
    have hnum : 0 < z.K * par.capacity j := by
      by_contra hle
      push Not at hle
      exact absurd h (not_lt.mpr
        (div_nonpos_of_nonpos_of_nonneg hle hcap_total.le))
    constructor
    · by_contra hK
      push Not at hK
      exact absurd hnum (not_lt.mpr
        (mul_nonpos_of_nonpos_of_nonneg hK (hcap_nonneg j)))
    · by_contra hc
      push Not at hc
      have : par.capacity j = 0 :=
        le_antisymm hc (hcap_nonneg j)
      rw [this, mul_zero] at hnum
      exact lt_irrefl 0 hnum
  · rintro ⟨hK, hc⟩
    exact div_pos (mul_pos hK hc) hcap_total

theorem sector_eq_zero_of_capacity_zero [Fintype J]
    (par : DatedPrimitives I J) (z : DatedState I) (j : J)
    (hj : par.capacity j = 0) : sector par z j = 0 := by
  by_cases hcap : ∑ k, par.capacity k = 0
  · simp [sector, hcap]
  · simp [sector, hcap, hj]

/-- Zero total capacity domain: with nonnegative capacities
every capacity is zero, every allocation is zero and no sector
is active, whatever the entry data. -/
theorem zero_total_capacity [Fintype I] [Fintype J]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : ∑ j, par.capacity j = 0) (j : J) :
    par.capacity j = 0 ∧ sector par z j = 0 ∧
      active par t z j = false := by
  have hj : par.capacity j = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => hcap_nonneg k)).mp hcap_total j (Finset.mem_univ j)
    exact h
  refine ⟨hj, sector_eq_zero_of_capacity_zero par z j hj, ?_⟩
  simp [active, hj]

/-! ## Firm share rule (restricted) and entry cover -/

/-- Restricted firm leg: primitive labour-share rule `alpha`,
retained/dividend split of profit. This is an accounting
identity of the defined functions, not a marginal-product or
optimisation theorem; general firm optimisation is OPEN. -/
theorem firm_share_rule_PARTIAL [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I) :
    profit par t z = par.alpha * output par t z ∧
      (Fintype.card I : ℝ) * wage par t z
        = (1 - par.alpha) * output par t z ∧
      retained par t z + dividend par t z = profit par t z ∧
      dividend par t z
        = (1 - par.retainedShare) * profit par t z := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨rfl, ?_, by simp [dividend], ?_⟩
  · simp only [wage, labour]
    field_simp
  · simp [dividend, retained]; ring

theorem firm_bounds [Fintype I] (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I)
    (halpha0 : 0 ≤ par.alpha) (halpha1 : par.alpha ≤ 1)
    (hret0 : 0 ≤ par.retainedShare)
    (hret1 : par.retainedShare ≤ 1)
    (hout : 0 ≤ output par t z) :
    0 ≤ profit par t z ∧ profit par t z ≤ output par t z ∧
      0 ≤ retained par t z ∧
      retained par t z ≤ profit par t z ∧
      0 ≤ dividend par t z := by
  have hprofit : 0 ≤ profit par t z :=
    mul_nonneg halpha0 hout
  refine ⟨hprofit, ?_, mul_nonneg hret0 hprofit, ?_, ?_⟩
  · simp only [profit]
    calc par.alpha * output par t z
        ≤ 1 * output par t z :=
          mul_le_mul_of_nonneg_right halpha1 hout
      _ = output par t z := one_mul _
  · simp only [retained]
    calc par.retainedShare * profit par t z
        ≤ 1 * profit par t z :=
          mul_le_mul_of_nonneg_right hret1 hprofit
      _ = profit par t z := one_mul _
  · have hdiv : dividend par t z
        = (1 - par.retainedShare) * profit par t z := by
      simp [dividend, retained]; ring
    rw [hdiv]
    exact mul_nonneg (by linarith) hprofit

/-- Activity is exactly positive capacity plus cover. -/
theorem active_iff [Fintype I] (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (j : J) :
    active par t z j = true
      ↔ 0 < par.capacity j ∧ cover par t z j := by
  simp [active, cover]

theorem active_false_iff [Fintype I] (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (j : J) :
    active par t z j = false
      ↔ ¬ (0 < par.capacity j ∧ cover par t z j) := by
  simp [active, cover]

/-- Cover in the positive regime, composing the Stage 1803
claim-price formula `ph = S / (S + R)`. -/
theorem cover_iff_positive_regime [Fintype I] [Fintype J]
    [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (j : J) (hS : 0 < aggregateSaving par t z)
    (hR : 0 < retained par t z) :
    cover par t z j ↔ par.entryCost j
      ≤ aggregateSaving par t z
          / (aggregateSaving par t z + retained par t z)
        * par.sectorTech j := by
  rw [cover, (claimPrice_eq par t z hS hR).1]

theorem cover_of_nonpos_cost [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (j : J) (hcost : par.entryCost j ≤ 0)
    (hph : 0 ≤ claimPrice par t z)
    (htech : 0 ≤ par.sectorTech j) : cover par t z j :=
  le_trans hcost (mul_nonneg hph htech)

theorem no_cover_of_nonpos_tech [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (j : J) (hcost : 0 < par.entryCost j)
    (hph : 0 ≤ claimPrice par t z)
    (htech : par.sectorTech j ≤ 0) : ¬ cover par t z j := by
  intro h
  have hle : claimPrice par t z * par.sectorTech j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hph htech
  unfold cover at h
  linarith

/-! ## Complementary slackness: exact success and failure -/

/-- **Exact CS condition, per sector.** Under nonnegative
capacities and positive total capacity, positive allocation
iff active holds at `j` exactly when capacity is nonpositive
(both sides false) or capital positivity matches cover. In
particular for a positive-capacity sector it holds iff
`0 < K ↔ cover`. -/
theorem cs_iff_exact [Fintype I] [Fintype J]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j) (j : J) :
    (0 < sector par z j ↔ active par t z j = true)
      ↔ par.capacity j ≤ 0 ∨ (0 < z.K ↔ cover par t z j) := by
  rw [sector_pos_iff par z hcap_nonneg hcap_total j,
    active_iff par t z j]
  by_cases hj : 0 < par.capacity j
  · simp [hj, not_le.mpr hj]
  · simp [hj, le_of_not_gt hj]

/-- CS success: positive capital and cover at every
positive-capacity sector give positive allocation iff active
at every sector. -/
theorem cs_success [Fintype I] [Fintype J]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j)
    (hK : 0 < z.K)
    (hcover : ∀ j, 0 < par.capacity j → cover par t z j)
    (j : J) :
    0 < sector par z j ↔ active par t z j = true := by
  rw [cs_iff_exact par t z hcap_nonneg hcap_total j]
  by_cases hj : 0 < par.capacity j
  · exact Or.inr ⟨fun _ => hcover j hj, fun _ => hK⟩
  · exact Or.inl (le_of_not_gt hj)

/-- CS failure, entry direction: positive capital and capacity
but no cover gives a positive allocation to an inactive
sector. Allocation does not switch off when entry fails. -/
theorem cs_failure_entry [Fintype I] [Fintype J]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j)
    (hK : 0 < z.K) (j : J) (hj : 0 < par.capacity j)
    (hcover : ¬ cover par t z j) :
    0 < sector par z j ∧ active par t z j = false := by
  refine ⟨(sector_pos_iff par z hcap_nonneg hcap_total j).mpr
    ⟨hK, hj⟩, ?_⟩
  rw [active_false_iff]
  rintro ⟨-, hcov⟩
  exact hcover hcov

/-- CS failure, capital direction: cover and positive capacity
but nonpositive capital give an active sector with
nonpositive allocation. -/
theorem cs_failure_capital [Fintype I] [Fintype J]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j)
    (hK : z.K ≤ 0) (j : J) (hj : 0 < par.capacity j)
    (hcover : cover par t z j) :
    active par t z j = true ∧ sector par z j ≤ 0 := by
  refine ⟨(active_iff par t z j).mpr ⟨hj, hcover⟩, ?_⟩
  have hsec : sector par z j
      = z.K * par.capacity j / ∑ k, par.capacity k := by
    simp [sector, ne_of_gt hcap_total]
  rw [hsec]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hK (hcap_nonneg j))
    hcap_total.le

/-! ## Successor shares: simplex, zero saving, bound, floor -/

/-- Successor shares stay on the simplex sum under the simplex
domain and a nonzero post-issuance base. -/
theorem successor_sum [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hx_sum : ∑ i, z.x i = 1)
    (hden : legacyBase par t z + aggregateSaving par t z ≠ 0) :
    ∑ i, (successor par t z).x i = 1 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hden' : legacyValue par z + retained par t z
      + ∑ j, savingAmount par t z j ≠ 0 := hden
  simp only [successor,
    CanonicalJointTuple.postIssuanceShares, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hden']
  ring

/-- Zero-saving domain: successor shares are unchanged when
every saving amount is zero and the legacy base is nonzero. -/
theorem successor_zero_saving [Fintype I] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (ha0 : ∀ i, savingAmount par t z i = 0)
    (hV : legacyBase par t z ≠ 0) :
    (successor par t z).x = z.x := by
  funext i
  have hV' : legacyValue par z + retained par t z ≠ 0 := hV
  simp only [successor, ha0, Finset.sum_const_zero,
    CanonicalJointTuple.postIssuanceShares]
  simp [hV']

/-- Zero-omega domain: at zero aggregate saving the omega
weights sum to zero, not one; omega is not an allocation rule
in that regime. -/
theorem zero_saving_omega_NEGATIVE [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hS : aggregateSaving par t z = 0) :
    ∑ i, omega par t z i = 0 ∧ ¬ ∑ i, omega par t z i = 1 := by
  have hsum : ∑ i, omega par t z i = 0 := by
    simp [omega, hS]
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- **Successor share bound with earned floor**, composing the
Stage 1801 mixing bound on the constructive successor: with
nonnegative legacy base, mixing `lam ∈ [0,1)`, nonnegative
saving amounts, share at most one, positive aggregate saving
and at least two holders, the successor share is at most
`1 - earnedFloor` and the earned floor is positive. -/
theorem successor_share_le_earnedFloor [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (i : I) (hV : 0 ≤ legacyBase par t z)
    (hlam0 : 0 ≤ par.lam) (hlam : par.lam < 1)
    (ha : ∀ j, 0 ≤ savingAmount par t z j)
    (hx : z.x i ≤ 1) (hS : 0 < aggregateSaving par t z)
    (hn : 2 ≤ Fintype.card I) :
    (successor par t z).x i ≤ 1 - earnedFloor par t z ∧
      0 < earnedFloor par t z := by
  have hbound := EntryContestabilityStrong1801.postIssuance_bound
    (V := legacyBase par t z) (lam := par.lam)
    (a := savingAmount par t z) (x := z.x) i hV hlam0 hlam ha hx
    hS hn
  have hden : legacyBase par t z + aggregateSaving par t z ≠ 0 :=
    ne_of_gt (by linarith)
  have hsucc : (successor par t z).x i
      = CanonicalJointTuple.postIssuanceShares
          (legacyBase par t z) par.lam (savingAmount par t z)
          z.x i := rfl
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hfrac : (1 : ℝ) / (Fintype.card I : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hnR
  constructor
  · rw [hsucc]
    calc CanonicalJointTuple.postIssuanceShares
            (legacyBase par t z) par.lam (savingAmount par t z)
            z.x i
        ≤ (legacyBase par t z
              + par.lam * aggregateSaving par t z
              + (1 - par.lam) * aggregateSaving par t z
                  / (Fintype.card I : ℝ))
            / (legacyBase par t z + aggregateSaving par t z) :=
          hbound.1
      _ = 1 - earnedFloor par t z := by
          unfold earnedFloor
          field_simp
          ring
  · unfold earnedFloor
    apply div_pos _ (by linarith)
    exact mul_pos (mul_pos (by linarith) (by linarith)) hS

/-- **Uniform floor from uniform issuance intensity.** If the
Stage 1802 uniform condition holds for `phi, rho` and issuance
intensity `rho * legacyBase ≤ aggregateSaving` holds at this
date, the successor share is at most `1 - phi`. The intensity
hypothesis is added, not derived from primitives. -/
theorem successor_le_of_uniform [Fintype I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (i : I) {phi rho : ℝ}
    (hU : RestatedCanonicalSemantics1802.UniformContestability
      phi rho par.lam (Fintype.card I))
    (hlam0 : 0 ≤ par.lam)
    (hV : 0 ≤ legacyBase par t z)
    (ha : ∀ j, 0 ≤ savingAmount par t z j)
    (hx : z.x i ≤ 1) (hS : 0 < aggregateSaving par t z)
    (hintensity : rho * legacyBase par t z
      ≤ aggregateSaving par t z) :
    (successor par t z).x i ≤ 1 - phi := by
  obtain ⟨hrho, hlam, hn, hphi⟩ := hU
  have hbound := (successor_share_le_earnedFloor par t z i hV
    hlam0 hlam ha hx hS hn).1
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hfrac : (1 : ℝ) / (Fintype.card I : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hnR
  have hf : 0 ≤ (1 - par.lam)
      * (1 - 1 / (Fintype.card I : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hfrac_le : rho / (1 + rho)
      ≤ aggregateSaving par t z
          / (legacyBase par t z + aggregateSaving par t z) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hintensity]
  have hearned : phi ≤ earnedFloor par t z := by
    calc phi ≤ rho * (1 - par.lam)
            * (1 - 1 / (Fintype.card I : ℝ)) / (1 + rho) := hphi
      _ = (1 - par.lam) * (1 - 1 / (Fintype.card I : ℝ))
            * (rho / (1 + rho)) := by ring
      _ ≤ (1 - par.lam) * (1 - 1 / (Fintype.card I : ℝ))
            * (aggregateSaving par t z
                / (legacyBase par t z
                    + aggregateSaving par t z)) :=
          mul_le_mul_of_nonneg_left hfrac_le hf
      _ = earnedFloor par t z := by
          unfold earnedFloor; ring
  linarith

/-- Uniform floor along a path: the same `phi` at every date
provided intensity and the one-step domains hold at every
date. Conditional; no path is constructed here. -/
theorem successor_le_of_uniform_path [Fintype I]
    (par : DatedPrimitives I J) (z : ℕ → DatedState I)
    {phi rho : ℝ}
    (hU : RestatedCanonicalSemantics1802.UniformContestability
      phi rho par.lam (Fintype.card I))
    (hlam0 : 0 ≤ par.lam)
    (hV : ∀ t, 0 ≤ legacyBase par t (z t))
    (ha : ∀ t j, 0 ≤ savingAmount par t (z t) j)
    (hx : ∀ t i, (z t).x i ≤ 1)
    (hS : ∀ t, 0 < aggregateSaving par t (z t))
    (hintensity : ∀ t, rho * legacyBase par t (z t)
      ≤ aggregateSaving par t (z t)) :
    ∀ t i, (successor par t (z t)).x i ≤ 1 - phi :=
  fun t i => successor_le_of_uniform par t (z t) i hU hlam0
    (hV t) (ha t) (hx t i) (hS t) (hintensity t)

/-! ## Headline PARTIAL assembly -/

/-- **Headline PARTIAL.** On the explicit domains (nonnegative
capacities, positive total capacity, positive capital, cover
at positive-capacity sectors, simplex shares, nonnegative
legacy base and saving amounts, positive aggregate saving,
mixing below one, at least two holders): allocations exhaust
capital within capacity bounds, CS holds at every sector,
successor shares sum to one and obey the earned-floor bound.
General firm optimisation, derived uniform intensity,
viability and Strong existence are not claimed. -/
theorem headline_PARTIAL [Fintype I] [Fintype J] [Nonempty I]
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcap_total : 0 < ∑ j, par.capacity j)
    (hK : 0 < z.K)
    (hcover : ∀ j, 0 < par.capacity j → cover par t z j)
    (hx_nonneg : ∀ i, 0 ≤ z.x i) (hx_sum : ∑ i, z.x i = 1)
    (hV : 0 ≤ legacyBase par t z)
    (hlam0 : 0 ≤ par.lam) (hlam : par.lam < 1)
    (ha : ∀ j, 0 ≤ savingAmount par t z j)
    (hS : 0 < aggregateSaving par t z)
    (hn : 2 ≤ Fintype.card I) :
    (∑ j, sector par z j = z.K) ∧
      (∀ j, 0 ≤ sector par z j ∧ sector par z j ≤ z.K) ∧
      (∀ j, 0 < sector par z j ↔ active par t z j = true) ∧
      (∑ i, (successor par t z).x i = 1) ∧
      (∀ i, (successor par t z).x i
        ≤ 1 - earnedFloor par t z) ∧
      0 < earnedFloor par t z := by
  have hx_le : ∀ i, z.x i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (fun k _ => hx_nonneg k)
      (Finset.mem_univ i)
    rw [hx_sum] at h
    exact h
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨sector_sum par z (ne_of_gt hcap_total),
    fun j => ⟨(sector_bounds par z hcap_nonneg hcap_total
      hK.le j).1,
      (sector_bounds par z hcap_nonneg hcap_total hK.le j).2.1⟩,
    fun j => cs_success par t z hcap_nonneg hcap_total hK
      hcover j,
    successor_sum par t z hx_sum (ne_of_gt (by linarith)),
    fun i => (successor_share_le_earnedFloor par t z i hV
      hlam0 hlam ha (hx_le i) hS hn).1,
    (successor_share_le_earnedFloor par t z i0 hV hlam0 hlam
      ha (hx_le i0) hS hn).2⟩

/-! ## Concrete witness and NEGATIVE examples -/

/-- Two holders, two sectors. Sector 1 has capacity but entry
cost 10 against cover `ph * sectorTech = 1 / 2`. -/
noncomputable def witnessPar1805 : DatedPrimitives (Fin 2) (Fin 2) where
  beta := fun _ => 1 / 2
  endowment := fun _ _ => 0
  techA := 2
  techAc := 1
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 1 / 8
  shock := fun _ => 1
  entryCost := ![0, 10]
  sectorTech := fun _ => 1
  capacity := ![1, 1]
  alpha := 3 / 4
  invShareK := 1 / 2

def witnessState1805 : DatedState (Fin 2) where
  K := 1
  Kc := 1
  x := ![1, 0]

/-- Exact witness values: output 3, aggregate saving 3/4,
claim price 1/2, allocations 1/2 each, sector 0 active and
sector 1 inactive, legacy base 7/4, successor share 9/10,
earned floor 3/40. -/
theorem witness_concrete :
    aggregateSaving witnessPar1805 0 witnessState1805 = 3 / 4 ∧
      claimPrice witnessPar1805 0 witnessState1805 = 1 / 2 ∧
      sector witnessPar1805 witnessState1805 0 = 1 / 2 ∧
      sector witnessPar1805 witnessState1805 1 = 1 / 2 ∧
      active witnessPar1805 0 witnessState1805 0 = true ∧
      active witnessPar1805 0 witnessState1805 1 = false ∧
      legacyBase witnessPar1805 0 witnessState1805 = 7 / 4 ∧
      (successor witnessPar1805 0 witnessState1805).x 0 = 9 / 10 ∧
      earnedFloor witnessPar1805 0 witnessState1805 = 3 / 40 := by
  norm_num [aggregateSaving, savingAmount, saveRate, income,
    nonLabourIncome, wage, labour, dividend, retained, profit,
    output, claimPrice, investment, sector, active, legacyBase,
    legacyValue, earnedFloor, successor,
    CanonicalJointTuple.postIssuanceShares, Fin.sum_univ_two,
    witnessPar1805, witnessState1805]

/-- **NEGATIVE entry/capacity, both directions on the
constructive economy.** Witness sector 1: positive allocation
1/2, inactive, cover fails. Zero-capacity variant sector 0:
cover holds, allocation zero, inactive. Zero-capital variant
sector 0: active, allocation zero. CS fails both ways without
the exact conditions of `cs_iff_exact`. -/
theorem entry_capacity_NEGATIVE :
    (0 < sector witnessPar1805 witnessState1805 1 ∧
      active witnessPar1805 0 witnessState1805 1 = false ∧
      ¬ cover witnessPar1805 0 witnessState1805 1) ∧
    (cover { witnessPar1805 with
        capacity := ![0, 1], entryCost := ![0, 0] }
        0 witnessState1805 0 ∧
      sector { witnessPar1805 with
        capacity := ![0, 1], entryCost := ![0, 0] }
        witnessState1805 0 = 0 ∧
      active { witnessPar1805 with
        capacity := ![0, 1], entryCost := ![0, 0] }
        0 witnessState1805 0 = false) ∧
    (active witnessPar1805 0
        { witnessState1805 with K := 0 } 0 = true ∧
      sector witnessPar1805 { witnessState1805 with K := 0 } 0
        = 0) := by
  norm_num [cover, aggregateSaving, savingAmount, saveRate,
    income, nonLabourIncome, wage, labour, dividend, retained,
    profit, output, claimPrice, investment, sector, active,
    Fin.sum_univ_two, witnessPar1805, witnessState1805]

/-- **NEGATIVE floor not earned at the witness.** Mixing
`lam = 1/2` with two holders and positive saving still leaves
successor share 9/10 above the `1 - 1/8` cap; the earned floor
is only 3/40. One-step mixing alone earns no named floor. -/
theorem floor_not_earned_NEGATIVE :
    (successor witnessPar1805 0 witnessState1805).x 0 = 9 / 10 ∧
      ¬ (successor witnessPar1805 0 witnessState1805).x 0
        ≤ 1 - 1 / 8 ∧
      earnedFloor witnessPar1805 0 witnessState1805 = 3 / 40 ∧
      earnedFloor witnessPar1805 0 witnessState1805 < 1 / 8 := by
  have h := witness_concrete
  refine ⟨h.2.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2, ?_⟩
  · rw [h.2.2.2.2.2.2.2.1]; norm_num
  · rw [h.2.2.2.2.2.2.2.2]; norm_num

/-- Tiny-issuance primitives: no production, endowment saving
of 1 against a legacy base of 99, equal-grant mixing
`lam = 0`. -/
noncomputable def tinyPar1805 : DatedPrimitives (Fin 2) (Fin 2) where
  beta := fun _ => 1 / 2
  endowment := fun _ i => ![3, 0] i
  techA := 0
  techAc := 0
  delta := 0
  deltaC := 0
  lam := 0
  retainedShare := 0
  floorRule := 1 / 8
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1
  capacity := ![1, 1]
  alpha := 0
  invShareK := 1 / 2

def tinyState1805 : DatedState (Fin 2) where
  K := 99
  Kc := 0
  x := ![1, 0]

/-- **NEGATIVE tiny issuance concentration.** Aggregate saving
1 against legacy base 99, even with `lam = 0` equal grants,
leaves successor share 199/200, far above `1 - 1/8`. Without a
uniform issuance-intensity lower bound there is no uniform
contestability floor. -/
theorem tiny_issuance_NEGATIVE :
    aggregateSaving tinyPar1805 0 tinyState1805 = 1 ∧
      legacyBase tinyPar1805 0 tinyState1805 = 99 ∧
      (successor tinyPar1805 0 tinyState1805).x 0 = 199 / 200 ∧
      ¬ (successor tinyPar1805 0 tinyState1805).x 0
        ≤ 1 - 1 / 8 := by
  norm_num [aggregateSaving, savingAmount, saveRate, income,
    nonLabourIncome, wage, labour, dividend, retained, profit,
    output, legacyBase, legacyValue, successor,
    CanonicalJointTuple.postIssuanceShares, Fin.sum_univ_two,
    tinyPar1805, tinyState1805]

/-- Witness application of the headline: same witness with
zero entry costs satisfies every domain hypothesis, so CS and
the earned-floor bound apply. -/
theorem witness_headline_application :
    (∀ j, 0 < sector { witnessPar1805 with
        entryCost := fun _ => 0 } witnessState1805 j
      ↔ active { witnessPar1805 with entryCost := fun _ => 0 }
          0 witnessState1805 j = true) ∧
    (successor { witnessPar1805 with entryCost := fun _ => 0 }
        0 witnessState1805).x 0
      ≤ 1 - earnedFloor { witnessPar1805 with
          entryCost := fun _ => 0 } 0 witnessState1805 := by
  have h := headline_PARTIAL
    { witnessPar1805 with entryCost := fun _ => 0 } 0
    witnessState1805
    (by intro j; fin_cases j <;> norm_num [witnessPar1805])
    (by norm_num [Fin.sum_univ_two, witnessPar1805])
    (by norm_num [witnessState1805])
    (by
      intro j _
      norm_num [cover, claimPrice, investment, aggregateSaving,
        savingAmount, saveRate, income, nonLabourIncome, wage,
        labour, dividend, retained, profit, output,
        Fin.sum_univ_two, witnessPar1805, witnessState1805])
    (by intro i; fin_cases i <;> norm_num [witnessState1805])
    (by norm_num [Fin.sum_univ_two, witnessState1805])
    (by
      norm_num [legacyBase, legacyValue, retained, profit,
        output, witnessPar1805, witnessState1805])
    (by norm_num [witnessPar1805])
    (by norm_num [witnessPar1805])
    (by
      intro j; fin_cases j <;>
        norm_num [savingAmount, saveRate, income,
          nonLabourIncome, wage, labour, dividend, retained,
          profit, output, Fin.sum_univ_two, witnessPar1805,
          witnessState1805])
    (by
      norm_num [aggregateSaving, savingAmount, saveRate, income,
        nonLabourIncome, wage, labour, dividend, retained,
        profit, output, Fin.sum_univ_two, witnessPar1805,
        witnessState1805])
    (by norm_num)
  exact ⟨h.2.2.1, h.2.2.2.2.1 0⟩

end FirmEntryContestability1805

#print axioms FirmEntryContestability1805.cs_iff_exact
#print axioms FirmEntryContestability1805.successor_share_le_earnedFloor
#print axioms FirmEntryContestability1805.successor_le_of_uniform_path
#print axioms FirmEntryContestability1805.headline_PARTIAL
#print axioms FirmEntryContestability1805.witness_concrete
#print axioms FirmEntryContestability1805.entry_capacity_NEGATIVE
#print axioms FirmEntryContestability1805.tiny_issuance_NEGATIVE
#print axioms FirmEntryContestability1805.witness_headline_application
