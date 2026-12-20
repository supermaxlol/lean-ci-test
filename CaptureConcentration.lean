/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import PowerConcentration
import NoGrantConcentration
import UnequalSaveTakeover
import ControlInheritance

/-!
# Capture and concentration (Stage 1083)

Ownership shares `s i ≥ 0` sum to one over `n` holders. Concentration is measured by the
Herfindahl index `H = ∑ s i ^ 2`.

* `herfindahl_ge`: `H ≥ 1 / n`, the value at equal shares.
* `herfindahl_le_max`: `H` is at most the largest share.
* `herfindahl_le_one`: `H ≤ 1`.
* `majority_floor`: a holder with more than half the shares forces `H > 1 / 4`.

**Built on earlier stages.** Concentration happens without protective rules: with convex
contribution costs the leader's share tends to one (Stage 481, `leader_takes_481`); without the
equal grant the less patient vanish (Stage 903, `less_patient_vanish_903`); under pro-rata issuance
the most frugal saver takes everything (Stage 956, `top_takes_all_956`). A controlling coalition
dissolves under equal issuance (Stage 359, `majority_dissolves_359`) but persists under pro-rata
issuance (`pro_rata_persists_359`).

**Not claimed here.** That a high index means capture of decisions; that link is Stage 1080's wedge.
-/

noncomputable section
open scoped BigOperators

namespace CaptureConcentration

variable {ι : Type*} [Fintype ι]

def herf (s : ι → ℝ) : ℝ := ∑ i, s i ^ 2

theorem herfindahl_ge [Nonempty ι] {s : ι → ℝ} (hs : ∑ i, s i = 1) :
    1 / (Fintype.card ι : ℝ) ≤ herf s := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s)
  rw [hs, Finset.card_univ] at h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]; unfold herf; linarith

theorem herfindahl_le_max {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs : ∑ i, s i = 1) {M : ℝ}
    (hM : ∀ i, s i ≤ M) : herf s ≤ M := by
  unfold herf
  calc ∑ i, s i ^ 2 ≤ ∑ i, M * s i :=
        Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hM i) (hs0 i)
    _ = M := by rw [← Finset.mul_sum, hs, mul_one]

theorem herfindahl_le_one {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs : ∑ i, s i = 1) : herf s ≤ 1 :=
  herfindahl_le_max hs0 hs fun i => by
    rw [← hs]; exact Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)

theorem majority_floor {s : ι → ℝ} {k : ι} (hk : 1 / 2 < s k) : 1 / 4 < herf s := by
  unfold herf
  have : s k ^ 2 ≤ ∑ i, s i ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (s j)) (Finset.mem_univ k)
  nlinarith

alias leader_takes_481 := PowerConcentration.leader_share_tendsto_one
alias less_patient_vanish_903 := NoGrantConcentration.less_patient_vanishes
alias top_takes_all_956 := UnequalSaveTakeover.top_takes_all
alias majority_dissolves_359 := ControlInheritance.majority_dissolves
alias pro_rata_persists_359 := ControlInheritance.pro_rata_majority_persists

/-- Connect witness (Stage 1083): `herfindahl_ge` and `herfindahl_le_one` at
shares `![3 / 4, 1 / 4]`: the index is `5 / 8`, between `1 / 2` and `1`. -/
theorem witness_herfindahl :
    herf ![3 / 4, 1 / 4] = 5 / 8 ∧ 1 / 2 ≤ herf ![3 / 4, 1 / 4] ∧
      herf ![3 / 4, 1 / 4] ≤ 1 := by
  refine ⟨by norm_num [herf, Fin.sum_univ_two], ?_, ?_⟩
  · have h := herfindahl_ge (s := ![3 / 4, 1 / 4]) (by norm_num [Fin.sum_univ_two])
    norm_num at h ⊢
    exact h
  · exact herfindahl_le_one (fun i => by fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two])

/-- Connect NEGATIVE (Stage 1083): dropping the named hypothesis `hs`
(shares sum to one) in the same model breaks `herfindahl_le_one`: shares
`![2, 0]` have index `4 > 1`. -/
theorem herfindahl_le_one_NEGATIVE : ¬ herf ![2, 0] ≤ 1 := by
  norm_num [herf, Fin.sum_univ_two]

end CaptureConcentration

#print axioms CaptureConcentration.herfindahl_ge
#print axioms CaptureConcentration.herfindahl_le_max
#print axioms CaptureConcentration.herfindahl_le_one
#print axioms CaptureConcentration.majority_floor
#print axioms CaptureConcentration.witness_herfindahl
#print axioms CaptureConcentration.herfindahl_le_one_NEGATIVE
