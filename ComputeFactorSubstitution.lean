/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAugmentedProduction
import FirmOptimalComputeDemand
import JointComputeFactorChoice

/-!
# Compute factor substitution (Stage 1170)

Stages 1167–1169 fix Cobb–Douglas shares: substitution elasticity is
identically one and factor shares are constant. This stage makes the
substitution structure explicit, in two regimes stated side by side and
not conflated: (a) Cobb–Douglas (Stage 1167), shares constant, wage level
rising as compute gets cheap; (b) the Leontief bound from Stage 1136
feasibility, where substitution stops at the bottleneck input. A CES
generalisation is future work, not smuggled in.

**Supplied:** shares `α γ`, productivity `A`, fixed factors `K L`, compute
price `p`, input requirements `a` and stocks `X`.
**Derived:** share invariance, wage-level response, bottleneck cap.

* `shares_constant_cd`: at the Stage 1169 optimum the three factor
  payments are exactly the exponent shares of output, for every price.
* `wageC_strictMonoOn_C`, `wage_level_rises_cheap_compute`: cheaper
  compute raises derived demand (Stage 1169) and hence the wage level.
  Labour and compute are complements in levels under Cobb–Douglas
  despite unit elasticity; the wage *share* does not move
  (`shares_not_policy`).
* `leontief_bound`, `leontief_bound_binds`: feasible compute is capped
  by every input, `C ≤ X k / a k`, and goods output is capped at the
  bottleneck quantity.
* `substitution_range`: served compute `min (Cstar p) B` equals derived
  demand below the bottleneck cap `B` and equals `B` above it — the
  price response ranges between the Cobb–Douglas response and zero,
  stated as bounds, not as a CES theorem.
* `no_substitution_past_bottleneck` (NEGATIVE): a missing complementary
  input (`X k = 0`, `a k > 0`) forces feasible compute to zero and goods
  output to zero, however cheap compute is. Cheaper compute cannot
  substitute for missing energy or grid capacity.
* `shares_not_policy` (NEGATIVE): under Cobb–Douglas no compute-price
  policy changes factor shares; distributional claims need the
  value-added stage, not price manipulation within this stage.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`, `wageC`,
`factor_shares`, `output_pos`), Stage 1169
(`FirmOptimalComputeDemand.Cstar`, `cstar_pos`, `demand_derived`,
`demand_strictAntiOn_price`), Stage 1136
(`JointComputeFactorChoice.Feasible` — operator-side feasibility, here
read as the goods-side bottleneck bound; Stage 1151's bottleneck idle is
the same cap on the dispatch side).

**Status: PARTIAL.** Cobb–Douglas share invariance, wage-level response
and Leontief bottleneck bounds are proved as stated. CES substitution,
joint choice of `K L C`, and price clearing are not claimed.

**Not claimed.** Any equilibrium, any number about a real economy.
-/

open Set

namespace ComputeFactorSubstitution

open ComputeAugmentedProduction FirmOptimalComputeDemand

theorem shares_constant_cd (A α γ K L p : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    rentC A α γ K L (Cstar A α γ K L p) * K
        = α * Y A α γ K L (Cstar A α γ K L p) ∧
    wageC A α γ K L (Cstar A α γ K L p) * L
        = (1 - α - γ) * Y A α γ K L (Cstar A α γ K L p) ∧
    p * Cstar A α γ K L p = γ * Y A α γ K L (Cstar A α γ K L p) := by
  have hC : 0 < Cstar A α γ K L p := cstar_pos A α γ K L p hA hK hL hγ hp
  obtain ⟨h1, h2, -⟩ := factor_shares A α γ K L _ hK hL hC
  exact ⟨h1, h2, demand_derived A α γ K L p hA hK hL hγ hγ1 hp⟩

theorem wageC_strictMonoOn_C (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hαγ : α + γ < 1) :
    StrictMonoOn (fun C => wageC A α γ K L C) (Ioi 0) := by
  intro C hC D hD hCD
  have hconst : 0 < (1 - α - γ) * A * K ^ α * L ^ (-α - γ) :=
    mul_pos (mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos hK α))
      (Real.rpow_pos_of_pos hL _)
  unfold wageC
  apply mul_lt_mul_of_pos_left _ hconst
  exact Real.rpow_lt_rpow hC.le hCD hγ

theorem wage_level_rises_cheap_compute (A α γ K L p p' : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hαγ : α + γ < 1)
    (hp : 0 < p) (hp' : 0 < p') (hpp : p' < p) :
    wageC A α γ K L (Cstar A α γ K L p)
      < wageC A α γ K L (Cstar A α γ K L p') := by
  have hdem : Cstar A α γ K L p < Cstar A α γ K L p' :=
    demand_strictAntiOn_price A α γ K L hA hK hL hγ hγ1 hp' hp hpp
  exact wageC_strictMonoOn_C A α γ K L hA hK hL hγ hαγ
    (cstar_pos A α γ K L p hA hK hL hγ hp)
    (cstar_pos A α γ K L p' hA hK hL hγ hp') hdem

theorem shares_not_policy (A α γ K L p p' : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) (hp' : 0 < p') :
    wageC A α γ K L (Cstar A α γ K L p) * L
        / Y A α γ K L (Cstar A α γ K L p)
      = wageC A α γ K L (Cstar A α γ K L p') * L
        / Y A α γ K L (Cstar A α γ K L p') := by
  have h1 := (shares_constant_cd A α γ K L p hA hK hL hγ hγ1 hp).2.1
  have h2 := (shares_constant_cd A α γ K L p' hA hK hL hγ hγ1 hp').2.1
  have hY1 : Y A α γ K L (Cstar A α γ K L p) ≠ 0 :=
    ne_of_gt (output_pos A α γ K L _ hA hK hL
      (cstar_pos A α γ K L p hA hK hL hγ hp))
  have hY2 : Y A α γ K L (Cstar A α γ K L p') ≠ 0 :=
    ne_of_gt (output_pos A α γ K L _ hA hK hL
      (cstar_pos A α γ K L p' hA hK hL hγ hp'))
  rw [h1, h2, mul_div_cancel_right₀ _ hY1, mul_div_cancel_right₀ _ hY2]

theorem leontief_bound {ι : Type*} (a X : ι → ℝ) (C : ℝ) (k : ι)
    (ha : 0 < a k) (hF : JointComputeFactorChoice.Feasible a C X) :
    C ≤ X k / a k := by
  rw [le_div_iff₀ ha, mul_comm]
  exact hF k

theorem output_mono_C (A α γ K L : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) :
    MonotoneOn (fun C => Y A α γ K L C) (Ici 0) := by
  intro C hC D hD hCD
  have hconst : 0 ≤ A * K ^ α * L ^ (1 - α - γ) :=
    le_of_lt (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hK α))
      (Real.rpow_pos_of_pos hL _))
  unfold Y
  apply mul_le_mul_of_nonneg_left _ hconst
  exact Real.rpow_le_rpow hC hCD hγ.le

theorem leontief_bound_binds {ι : Type*} (A α γ K L C : ℝ) (a X : ι → ℝ)
    (k : ι) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (ha : 0 < a k) (hC : 0 ≤ C) (hcap : 0 ≤ X k / a k)
    (hF : JointComputeFactorChoice.Feasible a C X) :
    Y A α γ K L C ≤ Y A α γ K L (X k / a k) :=
  output_mono_C A α γ K L hA hK hL hγ hC hcap
    (leontief_bound a X C k ha hF)

theorem substitution_range (A α γ K L p B : ℝ) :
    min (Cstar A α γ K L p) B ≤ B ∧
    (Cstar A α γ K L p ≤ B → min (Cstar A α γ K L p) B = Cstar A α γ K L p) ∧
    (B ≤ Cstar A α γ K L p → min (Cstar A α γ K L p) B = B) :=
  ⟨min_le_right _ _, fun h => min_eq_left h, fun h => min_eq_right h⟩

theorem no_substitution_past_bottleneck {ι : Type*} (A α γ K L C : ℝ)
    (a X : ι → ℝ) (k : ι) (hγ : 0 < γ) (ha : 0 < a k) (hX : X k = 0)
    (hC : 0 ≤ C) (hF : JointComputeFactorChoice.Feasible a C X) :
    C = 0 ∧ Y A α γ K L C = 0 := by
  have hle : C ≤ 0 := by
    have := leontief_bound a X C k ha hF
    rwa [hX, zero_div] at this
  have hC0 : C = 0 := le_antisymm hle hC
  refine ⟨hC0, ?_⟩
  rw [hC0]
  unfold Y
  rw [Real.zero_rpow (ne_of_gt hγ), mul_zero]

end ComputeFactorSubstitution

#print axioms ComputeFactorSubstitution.shares_constant_cd
#print axioms ComputeFactorSubstitution.wageC_strictMonoOn_C
#print axioms ComputeFactorSubstitution.wage_level_rises_cheap_compute
#print axioms ComputeFactorSubstitution.shares_not_policy
#print axioms ComputeFactorSubstitution.leontief_bound
#print axioms ComputeFactorSubstitution.output_mono_C
#print axioms ComputeFactorSubstitution.leontief_bound_binds
#print axioms ComputeFactorSubstitution.substitution_range
#print axioms ComputeFactorSubstitution.no_substitution_past_bottleneck
