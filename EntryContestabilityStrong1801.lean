/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CanonicalObstructionAtlas1798

/-!
# Entry, contestability and Strong obstructions (Stage 1801)

Status: PARTIAL. Audit sections 5, 7, 8, 9, 10 at head
379a001, floor restated as the rate. Entry fails both ways
for the capacity-active corrected translation. Contestability
fails at the one-holder witness, while lam below 1 mixing
bounds successor shares strictly below 1 for at least two
holders. Successor stock value, mixing and amounts all move
the two-agent share. Transversal fails at growth factor 2
and is recovered under the named factor restriction. Strong
binding, Euler and issuance-quantity legs fail concretely.
No leg is closed by a supplied outcome.
-/

namespace EntryContestabilityStrong1801

open DatedJointExistence CanonicalIdentification1793

/-- **NEGATIVE entry pair.** Capacity-active but entry cost
10 exceeds ph times sectorTech, both 1. Conversely zero
capacity is inactive although entry cost 0 satisfies the
rule. Active values are those of `toCanonicalCorrected`. -/
theorem entry_NEGATIVE_pair :
    ((toCanonicalCorrected witnessPar (fun _ => (10 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf witnessPar (1, fun _ => (1 : ℝ)))).active 0 = true ∧
      ¬ (10 : ℝ) ≤ (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
          (fun _ => (1 : ℝ))
          (stateOf witnessPar (1, fun _ => (1 : ℝ)))).ph * 1) ∧
    ((toCanonicalCorrected { witnessPar with cap := fun _ : Fin 1 => (0 : ℝ) }
        (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf { witnessPar with cap := fun _ : Fin 1 => (0 : ℝ) }
          (1, fun _ => (1 : ℝ)))).active 0 = false ∧
      (0 : ℝ) ≤ (toCanonicalCorrected
          { witnessPar with cap := fun _ : Fin 1 => (0 : ℝ) }
          (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
          (stateOf { witnessPar with cap := fun _ : Fin 1 => (0 : ℝ) }
            (1, fun _ => (1 : ℝ)))).ph * 1) := by
  constructor <;> norm_num [toCanonicalCorrected, toCanonical, stateOf,
    witnessPar, SectorAllocationDerived.sectorAlloc, dividendPool]

/-- **NEGATIVE contestability.** One holder, share 1, floor
rate 1/8: 1 is not at most 7/8. -/
theorem contestability_NEGATIVE :
    (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf witnessPar (1, fun _ => (1 : ℝ)))).x 0 = 1 ∧
    (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf witnessPar (1, fun _ => (1 : ℝ)))).floor = 1 / 8 ∧
    ¬ (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ)) (fun _ => (1 : ℝ))
          (stateOf witnessPar (1, fun _ => (1 : ℝ)))).x 0
        ≤ 1 - (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
            (fun _ => (1 : ℝ))
            (stateOf witnessPar (1, fun _ => (1 : ℝ)))).floor := by
  norm_num [toCanonicalCorrected, toCanonical, stateOf, witnessPar]

/-- **Positive invariant bound.** Nonnegative stock value V,
nonnegative saving amounts with total A > 0, share at most
1, lam in [0,1), at least two holders: successor share is
at most (V + lam*A + (1-lam)*A/n) / (V + A), below 1. A
floor rate earnable from this needs a uniform path bound. -/
theorem postIssuance_bound {I : Type*} [Fintype I] {V lam : ℝ}
    {a x : I → ℝ} (i : I) (hV : 0 ≤ V) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1) (ha : ∀ j, 0 ≤ a j) (hx : x i ≤ 1)
    (hA : 0 < ∑ j, a j) (hn : 2 ≤ Fintype.card I) :
    CanonicalJointTuple.postIssuanceShares V lam a x i
      ≤ (V + lam * (∑ j, a j)
          + (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ))
        / (V + ∑ j, a j) ∧
    (V + lam * (∑ j, a j)
        + (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ))
      / (V + ∑ j, a j) < 1 := by
  have hai : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  have hden : 0 < V + ∑ j, a j := by linarith
  have hnum : V * x i + lam * a i
        + (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ)
      ≤ V + lam * (∑ j, a j)
        + (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ) := by
    have h1 : V * x i ≤ V := by
      simpa using mul_le_mul_of_nonneg_left hx hV
    have h2 : lam * a i ≤ lam * (∑ j, a j) :=
      mul_le_mul_of_nonneg_left hai hlam0
    linarith
  constructor
  · unfold CanonicalJointTuple.postIssuanceShares
    exact div_le_div_of_nonneg_right hnum hden.le
  · rw [div_lt_one hden]
    have hcard : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
    have hpos : 0 < (1 - lam) * (∑ j, a j) :=
      mul_pos (by linarith) hA
    have hdiv : (1 - lam) * (∑ j, a j) / (Fintype.card I : ℝ)
        < (1 - lam) * (∑ j, a j) := div_lt_self hpos (by linarith)
    have hsplit : lam * (∑ j, a j) + (1 - lam) * (∑ j, a j)
        = ∑ j, a j := by ring
    linarith

/-- **Witness bound.** Bound applied at V = 1, lam = 0, unit
amounts, shares (1, 0): successor share at most 2/3. -/
theorem postIssuance_bound_witness :
    CanonicalJointTuple.postIssuanceShares 1 0 (fun _ => (1 : ℝ))
        ![(1 : ℝ), 0] 0 ≤ 2 / 3 ∧ (2 : ℝ) / 3 < 1 := by
  have h := postIssuance_bound (I := Fin 2) (V := 1) (lam := 0)
    (a := fun _ => (1 : ℝ)) (x := ![(1 : ℝ), 0]) 0 zero_le_one le_rfl
    (by norm_num) (fun _ => zero_le_one) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) le_rfl
  norm_num [Fin.sum_univ_two] at h
  exact ⟨h, by norm_num⟩

/-- **NEGATIVE successor triple mismatch.** Shares (3/4, 1/4),
kappa 1/3, wage 1. Dated (V = ph = 1, lam = 1, kappa*m)
gives 3/4; canonical V = escAssets = 2, kappa*(m+w) gives
25/36 at lam = 1 and 49/72 at lam = 1/2. -/
theorem successor_NEGATIVE_triple :
    CanonicalJointTuple.postIssuanceShares 1 1
        (fun i => (1 / 3 : ℝ) * ![3 / 4, 1 / 4] i) ![3 / 4, 1 / 4] 0
      = 3 / 4 ∧
    CanonicalJointTuple.postIssuanceShares 2 1
        (fun i => (1 / 3 : ℝ) * (![3 / 4, 1 / 4] i + 1))
        ![3 / 4, 1 / 4] 0 = 25 / 36 ∧
    CanonicalJointTuple.postIssuanceShares 2 (1 / 2)
        (fun i => (1 / 3 : ℝ) * (![3 / 4, 1 / 4] i + 1))
        ![3 / 4, 1 / 4] 0 = 49 / 72 ∧
    CanonicalJointTuple.postIssuanceShares 1 1
        (fun i => (1 / 3 : ℝ) * ![3 / 4, 1 / 4] i) ![3 / 4, 1 / 4] 0 ≠
      CanonicalJointTuple.postIssuanceShares 2 1
        (fun i => (1 / 3 : ℝ) * (![3 / 4, 1 / 4] i + 1))
        ![3 / 4, 1 / 4] 0 := by
  have hvals : CanonicalJointTuple.postIssuanceShares 1 1
        (fun i => (1 / 3 : ℝ) * ![3 / 4, 1 / 4] i) ![3 / 4, 1 / 4] 0
      = 3 / 4 ∧ CanonicalJointTuple.postIssuanceShares 2 1
        (fun i => (1 / 3 : ℝ) * (![3 / 4, 1 / 4] i + 1))
        ![3 / 4, 1 / 4] 0 = 25 / 36 ∧
      CanonicalJointTuple.postIssuanceShares 2 (1 / 2)
        (fun i => (1 / 3 : ℝ) * (![3 / 4, 1 / 4] i + 1))
        ![3 / 4, 1 / 4] 0 = 49 / 72 := by
    norm_num [CanonicalJointTuple.postIssuanceShares, Fin.sum_univ_two]
  refine ⟨hvals.1, hvals.2.1, hvals.2.2, ?_⟩
  rw [hvals.1, hvals.2.1]
  exact CanonicalObstructionAtlas1798.successor_NEGATIVE

/-- **NEGATIVE transversal.** Factor beta-bar*(alpha*A + 1
- delta) = 2 at beta-bar = alpha = 1/2, A = 6, delta = 0.
Path 2^t satisfies the recursion and has no bound. -/
theorem transversal_NEGATIVE :
    (1 / 2 : ℝ) * ((1 / 2) * 6 + 1 - 0) = 2 ∧
    (∀ t, (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t) ∧
    ¬ ∃ B : ℝ, ∀ t, (2 : ℝ) ^ t ≤ B := by
  refine ⟨by norm_num, fun t => by rw [pow_succ]; ring, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have h1 : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self
  have h2 := hB n
  linarith

/-- **Sufficient transversal restriction.** Growth factor
q = beta-bar*(alpha*A + 1 - delta) with 0 ≤ q ≤ 1 bounds
capital by its initial value. Added hypothesis, not derived
from current primitives. -/
theorem transversal_sufficient {q K0 : ℝ} {K : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1) (hK0 : 0 ≤ K0) (h0 : K 0 = K0)
    (hstep : ∀ t, K (t + 1) = q * K t) : ∃ B : ℝ, ∀ t, K t ≤ B := by
  refine ⟨K0, fun t => ?_⟩
  have key : ∀ t, 0 ≤ K t ∧ K t ≤ K0 := by
    intro t
    induction t with
    | zero => rw [h0]; exact ⟨hK0, le_refl K0⟩
    | succ t ih =>
      rw [hstep t]
      refine ⟨mul_nonneg hq0 ih.1, ?_⟩
      calc q * K t ≤ 1 * K0 := mul_le_mul hq ih.2 ih.1 zero_le_one
        _ = K0 := one_mul K0
  exact (key t).2

/-- **NEGATIVE Strong binding.** Interior shares (1/2, 1/2),
floor 1/8: nobody at cap 7/8; contestability_binds fails. -/
theorem contestability_binds_NEGATIVE :
    ¬ ∃ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i = 1 - 1 / 8 := by
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num at hi

/-- **NEGATIVE Strong Euler.** Corrected witness consumption
4/3, claim gross return 7/4: beta*return*c = 7/6, not 4/3. -/
theorem euler_NEGATIVE :
    ¬ ((toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
          (fun _ => (1 : ℝ)) (stateOf witnessPar (1, fun _ => (1 : ℝ)))).c 0
        = (1 / 2 : ℝ) * CanonicalJointTuple.claimGrossReturn
            (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
              (fun _ => (1 : ℝ))
              (stateOf witnessPar (1, fun _ => (1 : ℝ))))
            (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
              (fun _ => (1 : ℝ))
              (stateOf witnessPar (1, fun _ => (1 : ℝ))))
          * (toCanonicalCorrected witnessPar (fun _ => (10 : ℝ))
              (fun _ => (1 : ℝ))
              (stateOf witnessPar (1, fun _ => (1 : ℝ)))).c 0) := by
  norm_num [toCanonicalCorrected, toCanonical, stateOf, witnessPar,
    focKappa, dividendPool, CanonicalJointTuple.claimGrossReturn]

/-- **NEGATIVE Strong issuance quantity.** Patience 1/10,
alpha = delta = 1/2, A = 2: invK = -7/20, invC = 0, so
issuance_quantity_pos fails by sign. -/
theorem issuance_quantity_NEGATIVE :
    ¬ (0 : ℝ) < (toCanonical
        { witnessPar with β := fun _ : Fin 1 => (1 / 10 : ℝ) }
        (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf { witnessPar with β := fun _ : Fin 1 => (1 / 10 : ℝ) }
          (1, fun _ => (1 : ℝ)))).invK +
      (toCanonical { witnessPar with β := fun _ : Fin 1 => (1 / 10 : ℝ) }
        (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (stateOf { witnessPar with β := fun _ : Fin 1 => (1 / 10 : ℝ) }
          (1, fun _ => (1 : ℝ)))).invC := by
  norm_num [toCanonical, stateOf, witnessPar, sOf, aggPatience]

/-- **Witness.** Stage 1798 dated witness path, composed. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z :=
  CanonicalObstructionAtlas1798.witness_concrete

/-- **Headline PARTIAL.** Assembly: witness exists, mixing
bound strict, successor forms differ, transversal and Strong
binding fail. Entry/contestability pairs are above. -/
theorem headline_PARTIAL :
    (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPar z) ∧
    CanonicalJointTuple.postIssuanceShares 1 0 (fun _ => (1 : ℝ))
        ![(1 : ℝ), 0] 0 ≤ 2 / 3 ∧
    (3 : ℝ) / 4 ≠ 25 / 36 ∧ (¬ ∃ B : ℝ, ∀ t, (2 : ℝ) ^ t ≤ B) ∧
    ¬ ∃ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i = 1 - 1 / 8 :=
  ⟨witness_concrete, postIssuance_bound_witness.1,
    CanonicalObstructionAtlas1798.successor_NEGATIVE,
    transversal_NEGATIVE.2.2, contestability_binds_NEGATIVE⟩

end EntryContestabilityStrong1801

#print axioms EntryContestabilityStrong1801.entry_NEGATIVE_pair
#print axioms EntryContestabilityStrong1801.postIssuance_bound
#print axioms EntryContestabilityStrong1801.successor_NEGATIVE_triple
#print axioms EntryContestabilityStrong1801.transversal_NEGATIVE
#print axioms EntryContestabilityStrong1801.headline_PARTIAL
