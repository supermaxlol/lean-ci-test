/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RestatedStrongTarget1807
import FirmContestability1808
import EulerGovernanceTVC1809

/-!
# Joint market accounting and ownership balance on one path
(Stage 1810, Closures C and D)

Status: PARTIAL. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL. This stage puts the
Stage 1803 constructive economy, the Stage 1804 canonical
bridge, the Stage 1805 sector and contestability results,
the Stage 1807 restated Strong target and the Stage 1809
ballot identities on one genuine successor path in the
Stage 1803 types. It proves successor-share nonnegativity
and simplex preservation along that path under explicit
per-date domains, and accounting uniqueness of the claim
price. It does not prove goods-price formation (bridge
goods prices are uniform by definition, proved below as a
non-formation NEGATIVE), labour or capital market clearing,
Euler payoff pricing, derived uniform issuance intensity,
governance choice, or general Strong existence. The
canonical obstructions remain exact iff conditions:
legacy `s_eq`, contestability and active capacity for date
equilibrium; entry cover for sector slackness; esc legacy
timing for the book-stock identification.
-/

namespace JointMarketOwnershipBalance1810

open ConstructiveDatedEconomy1803 CanonicalBridge1804
open FirmEntryContestability1805 RestatedStrongTarget1807

variable {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
  [Nonempty I] [Nonempty G]

/-- The genuine successor path in Stage 1803 types:
iterate the derived successor from an initial state. -/
noncomputable def path (par : DatedPrimitives I J)
    (z0 : DatedState I) : ℕ → DatedState I
  | 0 => z0
  | t + 1 => successor par t (path par z0 t)

omit [Fintype J] [Nonempty I] in
theorem path_zero (par : DatedPrimitives I J)
    (z0 : DatedState I) : path par z0 0 = z0 := rfl

omit [Fintype J] [Nonempty I] in
theorem path_succ (par : DatedPrimitives I J)
    (z0 : DatedState I) (t : ℕ) :
    path par z0 (t + 1) = successor par t (path par z0 t) :=
  rfl

omit [Fintype J] in
/-- Successor shares are nonnegative under the explicit
domain: nonnegative legacy base, nonnegative saving
amounts, nonnegative shares, mixing in `[0, 1]`, and a
positive post-issuance base. This is the simplex
nonnegativity leg missing from Stages 1803 to 1805. -/
theorem successor_x_nonneg (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) (i : I)
    (hV : 0 ≤ legacyBase par t z)
    (ha : ∀ j, 0 ≤ savingAmount par t z j)
    (hx : ∀ j, 0 ≤ z.x j)
    (hlam0 : 0 ≤ par.lam) (hlam1 : par.lam ≤ 1)
    (hden : 0 < legacyBase par t z
      + aggregateSaving par t z) :
    0 ≤ (successor par t z).x i := by
  have hS : 0 ≤ aggregateSaving par t z :=
    Finset.sum_nonneg fun j _ => ha j
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  show 0 ≤ (legacyBase par t z * z.x i
      + par.lam * savingAmount par t z i
      + (1 - par.lam) * aggregateSaving par t z
        / (Fintype.card I : ℝ))
    / (legacyBase par t z + aggregateSaving par t z)
  apply div_nonneg _ hden.le
  have h1 : 0 ≤ legacyBase par t z * z.x i :=
    mul_nonneg hV (hx i)
  have h2 : 0 ≤ par.lam * savingAmount par t z i :=
    mul_nonneg hlam0 (ha i)
  have h3 : 0 ≤ (1 - par.lam) * aggregateSaving par t z
      / (Fintype.card I : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) hS) hcard.le
  linarith

omit [Fintype J] in
/-- Simplex preservation along the genuine successor path:
if the initial shares are a simplex and the explicit
domain holds at every date, every path state is a simplex.
Composition with Stage 1805 `successor_sum` and the
nonnegativity lemma above. The per-date domain is named,
not derived from primitives. -/
theorem path_simplex (par : DatedPrimitives I J)
    (z0 : DatedState I)
    (hx0 : ∀ i, 0 ≤ z0.x i) (hsum0 : ∑ i, z0.x i = 1)
    (hV : ∀ t, 0 ≤ legacyBase par t (path par z0 t))
    (ha : ∀ t j, 0 ≤ savingAmount par t (path par z0 t) j)
    (hlam0 : 0 ≤ par.lam) (hlam1 : par.lam ≤ 1)
    (hden : ∀ t, 0 < legacyBase par t (path par z0 t)
      + aggregateSaving par t (path par z0 t)) :
    ∀ t, (∀ i, 0 ≤ (path par z0 t).x i)
      ∧ ∑ i, (path par z0 t).x i = 1 := by
  intro t
  induction t with
  | zero => exact ⟨hx0, hsum0⟩
  | succ t ih =>
    rw [path_succ]
    refine ⟨fun i => successor_x_nonneg par t (path par z0 t) i
        (hV t) (ha t) ih.1 hlam0 hlam1 (hden t), ?_⟩
    exact successor_sum par t (path par z0 t) ih.2
      (ne_of_gt (hden t))

omit [Fintype J] [Nonempty I] in
/-- Accounting uniqueness of the claim price: any price
clearing issuance value against aggregate saving at
nonzero investment equals the Stage 1803 claim price.
This is uniqueness of the accounting ratio, not price
formation from demand and supply. Composition with
Stage 1803 `claimPrice_clearing`. -/
theorem claimPrice_unique_of_clearing
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    {q : ℝ} (hI : investment par t z ≠ 0)
    (hq : q * investment par t z
      = aggregateSaving par t z) :
    q = claimPrice par t z := by
  have h := claimPrice_clearing par t z hI
  exact mul_right_cancel₀ hI (by rw [hq, h])

omit [Nonempty I] in
/-- Non-formation NEGATIVE for goods prices: bridge goods
prices are equal at every pair of goods, for all
primitives and states, because they are uniform by
definition. No relative goods price is formed by the
bridge. -/
theorem bridge_price_not_formed_NEGATIVE
    (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)
    (g₁ g₂ : G) :
    (bridgeState G par t z).p g₁
      = (bridgeState G par t z).p g₂ := rfl

/-- Headline PARTIAL, Closures C and D on one date of the
constructive economy, composed from Stages 1804, 1805
and 1807: the restated Strong target holds; canonical
date equilibrium holds iff the three named obstructions
hold; esc book stock equals the successor base iff esc
legacy timing holds; sector slackness holds iff entry
cover holds; successor shares are a simplex and obey the
earned-floor bound; and the claim price is the unique
accounting clearing price below one in the positive
regime. Obstructions stay on the iff right-hand sides,
never as hypotheses. Price formation, labour and capital
clearing, Euler pricing, derived intensity, governance
choice and general Strong existence are not claimed. -/
theorem headline_PARTIAL (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I)
    (hK : 0 < z.K) (hKc : 0 ≤ z.Kc)
    (hx_nonneg : ∀ i, 0 ≤ z.x i) (hx_sum : ∑ i, z.x i = 1)
    (hbeta : ∀ i, 0 ≤ par.beta i)
    (hwage : 0 ≤ wage par t z)
    (hph : 0 < claimPrice par t z)
    (hI : investment par t z ≠ 0)
    (hY : output par t z ≠ 0)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcapSum : 0 < ∑ j, par.capacity j)
    (h₁ : legacyValue par z + retained par t z
        + aggregateSaving par t z ≠ 0)
    (h₂ : z.K + z.Kc + aggregateSaving par t z ≠ 0)
    (hV : 0 ≤ legacyBase par t z)
    (ha : ∀ j, 0 ≤ savingAmount par t z j)
    (hlam0 : 0 ≤ par.lam) (hlam : par.lam < 1)
    (hS : 0 < aggregateSaving par t z)
    (hR : 0 < retained par t z)
    (hn : 2 ≤ Fintype.card I) :
    RestatedStrongTarget par t z
      ∧ (CanonicalJointTuple.DateEquilibrium
            (canonPar par t) t (bridgeState G par t z)
          ↔ SEqCondition par t z ∧ ContestCondition par z
            ∧ ActiveCapacityCondition par t z)
      ∧ ((bridgeState G par t z).escAssets
            = legacyValue par z + retained par t z
          ↔ EscLegacyCondition par t z)
      ∧ ((∀ j, 0 < (bridgeState G par t z).sector j
            ↔ (bridgeState G par t z).active j = true)
          ↔ EntryCoverCondition par t z)
      ∧ (∀ i, 0 ≤ (successor par t z).x i)
      ∧ ∑ i, (successor par t z).x i = 1
      ∧ (∀ i, (successor par t z).x i
          ≤ 1 - earnedFloor par t z)
      ∧ 0 < earnedFloor par t z
      ∧ (∀ q : ℝ, q * investment par t z
            = aggregateSaving par t z
          → q = claimPrice par t z)
      ∧ claimPrice par t z < 1 := by
  have hbridge := canonical_bridge_PARTIAL (G := G) par t z
    hK hKc hx_nonneg hx_sum hbeta hwage hph hI hY
    hcap_nonneg hcapSum h₁ h₂
  have hx_le : ∀ i, z.x i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum
      (fun k _ => hx_nonneg k) (Finset.mem_univ i)
    rw [hx_sum] at h
    exact h
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨restated_target_PARTIAL par t z hx_sum
      (ne_of_gt hcapSum) hI ?_,
    hbridge.1, hbridge.2.1, hbridge.2.2.1,
    fun i => successor_x_nonneg par t z i hV ha hx_nonneg
      hlam0 hlam.le (by linarith),
    successor_sum par t z hx_sum (by
      have : legacyBase par t z + aggregateSaving par t z
          ≠ 0 := ne_of_gt (by linarith)
      exact this),
    fun i => (successor_share_le_earnedFloor par t z i hV
      hlam0 hlam ha (hx_le i) hS hn).1,
    (successor_share_le_earnedFloor par t z i0 hV hlam0 hlam
      ha (hx_le i0) hS hn).2,
    fun q hq => claimPrice_unique_of_clearing par t z hI hq,
    (claimPrice_eq par t z hS hR).2⟩
  show escBase par t z + aggregateSaving par t z ≠ 0
  rw [escBase_eq_legacyBase]
  exact ne_of_gt (by linarith [hV, hS])

/-- Heterogeneous witness primitives: two holders with
patience `1 / 2` and `1 / 4`, two sectors with capacities
`1` and `2`, zero entry costs. -/
noncomputable def witnessPar1810 :
    DatedPrimitives (Fin 2) (Fin 2) where
  beta := ![1 / 2, 1 / 4]
  endowment := fun _ _ => 0
  techA := 2
  techAc := 1
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 1 / 8
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1
  capacity := ![1, 2]
  alpha := 3 / 4
  invShareK := 1 / 2

/-- Heterogeneous witness state: shares `3 / 4` and
`1 / 4`, unit productive and compute capital. -/
noncomputable def witnessState1810 : DatedState (Fin 2) where
  K := 1
  Kc := 1
  x := ![3 / 4, 1 / 4]

/-- Witness applying the headline itself at the
heterogeneous two-holder two-sector witness, with exact
output, saving and claim price values. Every domain
hypothesis is discharged by computation. -/
theorem headline_witness :
    RestatedStrongTarget witnessPar1810 0 witnessState1810
      ∧ (∀ i, 0 ≤ (successor witnessPar1810 0
            witnessState1810).x i)
      ∧ ∑ i, (successor witnessPar1810 0
            witnessState1810).x i = 1
      ∧ output witnessPar1810 0 witnessState1810 = 3
      ∧ aggregateSaving witnessPar1810 0 witnessState1810
          = 13 / 20
      ∧ claimPrice witnessPar1810 0 witnessState1810
          = 13 / 28 := by
  have h := headline_PARTIAL (G := Fin 2) witnessPar1810 0
    witnessState1810
    (by norm_num [witnessState1810])
    (by norm_num [witnessState1810])
    (by intro i; fin_cases i <;> norm_num [witnessState1810])
    (by norm_num [Fin.sum_univ_two, witnessState1810])
    (by intro i; fin_cases i <;> norm_num [witnessPar1810])
    (by norm_num [wage, labour, output, witnessPar1810,
      witnessState1810])
    (by norm_num [claimPrice, investment, aggregateSaving,
      savingAmount, saveRate, income, nonLabourIncome, wage,
      labour, dividend, retained, profit, output,
      Fin.sum_univ_two, witnessPar1810, witnessState1810])
    (by norm_num [investment, aggregateSaving, savingAmount,
      saveRate, income, nonLabourIncome, wage, labour,
      dividend, retained, profit, output, Fin.sum_univ_two,
      witnessPar1810, witnessState1810])
    (by norm_num [output, witnessPar1810, witnessState1810])
    (by intro j; fin_cases j <;> norm_num [witnessPar1810])
    (by norm_num [Fin.sum_univ_two, witnessPar1810])
    (by norm_num [legacyValue, retained, profit, output,
      aggregateSaving, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend,
      Fin.sum_univ_two, witnessPar1810, witnessState1810])
    (by norm_num [aggregateSaving, savingAmount, saveRate,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, Fin.sum_univ_two,
      witnessPar1810, witnessState1810])
    (by norm_num [legacyBase, legacyValue, retained, profit,
      output, witnessPar1810, witnessState1810])
    (by intro j; fin_cases j <;>
      norm_num [savingAmount, saveRate, income,
        nonLabourIncome, wage, labour, dividend, retained,
        profit, output, Fin.sum_univ_two, witnessPar1810,
        witnessState1810])
    (by norm_num [witnessPar1810])
    (by norm_num [witnessPar1810])
    (by norm_num [aggregateSaving, savingAmount, saveRate,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, Fin.sum_univ_two,
      witnessPar1810, witnessState1810])
    (by norm_num [retained, profit, output, witnessPar1810,
      witnessState1810])
    (by norm_num)
  refine ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, ?_, ?_⟩ <;>
    norm_num [output, claimPrice, investment,
      aggregateSaving, savingAmount, saveRate, income,
      nonLabourIncome, wage, labour, dividend, retained,
      profit, Fin.sum_univ_two, witnessPar1810,
      witnessState1810]

/-- NEGATIVE, same model family, named conditions dropped:
positive allocation to an inactive sector when entry cover
fails (Stage 1805), legacy `s_eq` failure at the restated
witness (Stage 1807), and uniform bridge goods prices with
no relative-price formation. -/
theorem obstructions_NEGATIVE :
    (0 < sector witnessPar1805 witnessState1805 1
      ∧ active witnessPar1805 0 witnessState1805 1 = false
      ∧ ¬ cover witnessPar1805 0 witnessState1805 1)
    ∧ ¬ SEqCondition witnessPar 0 witnessState
    ∧ (bridgeState (Fin 2) witnessPar1810 0
          witnessState1810).p 0
        = (bridgeState (Fin 2) witnessPar1810 0
            witnessState1810).p 1 :=
  ⟨entry_capacity_NEGATIVE.1, legacy_not_restated.2.1,
    bridge_price_not_formed_NEGATIVE witnessPar1810 0
      witnessState1810 0 1⟩

end JointMarketOwnershipBalance1810

#print axioms JointMarketOwnershipBalance1810.headline_PARTIAL
#print axioms JointMarketOwnershipBalance1810.path_simplex
#print axioms JointMarketOwnershipBalance1810.headline_witness
#print axioms JointMarketOwnershipBalance1810.obstructions_NEGATIVE
