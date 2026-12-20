import LogUniqueness

/-! Stage 429: uniqueness of the stage-414 multi-issue equilibrium WITH cross-price
effects.

Stage 425 proved uniqueness when demand for each issue depends only on its own price. Here
demand for issue `j` may depend on all issue prices. Two conditions:

* `GrossSubst`: raising the price of another issue does not lower demand for `j`
  (gross substitutes);
* `ScaleSpend`: scaling ALL prices up by the same factor `r > 1` does not raise spending on
  any issue (for example fixed total wealth split across issues by relative prices).

(i) `no_rise`: under both, if `q` and `q'` are equilibria then `q' ≤ q` componentwise.
    Proof: take the issue `j` where `q'_j / q_j = r` is largest. If `r > 1`, the price vector
    `r q` is above `q'` and equal to it at `j`, so by gross substitutes and the scale condition
    spending on `j` at `q'` is at most spending at `q`. But issue proceeds `q · min(θq, K)` are
    strictly increasing (stage 421), and at an equilibrium spending equals proceeds.
(ii) `cross_unique`: so the equilibrium is unique.
(iii) CES demand across issues, `D_j(q) = W a_j q_j^(−σ) / Σ_k a_k q_k^(1−σ)` (weights
      `a > 0`, wealth `W ≥ 0`), satisfies both conditions for every `σ ≥ 1`
      (`ces_grossSubst`, `ces_scale`), so (`ces_unique`) its equilibrium is unique. For `σ > 1`
      the issues are genuine substitutes: demand for `j` depends on every other price.

Limits. Existence for the CES case is not proved in this file (stage 414 gives existence
from continuity, a spending bound and a low-price condition; checking the low-price condition
for CES is not done here). Gross complements (`σ < 1`) are not covered. Without the scale
condition uniqueness fails (stage 425 `flat_demand_two_equilibria`, where spending rises with
the price). -/
noncomputable section
open scoped BigOperators
open Set

namespace CrossPriceUniqueness
open JointProduction MultiIssueEquilibrium LogUniqueness

variable {J : Type*} [Fintype J]

/-- Gross substitutes: raising other issues' prices does not lower demand for `j`. -/
def GrossSubst (D : (J → ℝ) → J → ℝ) : Prop :=
  ∀ p p' : J → ℝ, ∀ j, (∀ k, 0 < p k) → p ≤ p' → p j = p' j → D p j ≤ D p' j

/-- Scaling all prices up does not raise spending on any issue. -/
def ScaleSpend (D : (J → ℝ) → J → ℝ) : Prop :=
  ∀ p : J → ℝ, ∀ j, ∀ r : ℝ, (∀ k, 0 < p k) → 1 < r →
    r * p j * D (fun k => r * p k) j ≤ p j * D p j

/-- (i) No price rises from one equilibrium to another. -/
theorem no_rise (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (D : (J → ℝ) → J → ℝ) (hgs : GrossSubst D) (hsc : ScaleSpend D) {q q' : J → ℝ}
    (h : MultiJoint θ K D q) (h' : MultiJoint θ K D q') : ∀ j, q' j ≤ q j := by
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  obtain ⟨j0, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun k => q' k / q k) ⟨j, Finset.mem_univ j⟩
  have hq := h.price_pos
  have hq' := h'.price_pos
  set r := q' j0 / q j0 with hr
  have hr1 : 1 < r := by
    have : 1 < q' j / q j := (one_lt_div (hq j)).2 hj
    exact this.trans_le (hmax j (Finset.mem_univ j))
  have hrq : r * q j0 = q' j0 := div_mul_cancel₀ _ (hq j0).ne'
  have hle : q' ≤ fun k => r * q k := fun k => by
    have := hmax k (Finset.mem_univ k)
    rw [div_le_iff₀ (hq k)] at this
    exact this
  have g := hgs q' (fun k => r * q k) j0 hq' hle hrq.symm
  have s := hsc q j0 r hq hr1
  rw [hrq] at s
  have g' := mul_le_mul_of_nonneg_left g (hq' j0).le
  have hlt : q j0 < q' j0 := by rw [← hrq]; nlinarith [hq j0]
  have rev := revenue_strictMono (hθ j0) (hK j0) (hq j0) hlt
  rw [← h.clears j0, ← h'.clears j0] at rev
  linarith

/-- (ii) Uniqueness with cross-price effects. -/
theorem cross_unique (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (D : (J → ℝ) → J → ℝ) (hgs : GrossSubst D) (hsc : ScaleSpend D) {q q' : J → ℝ}
    (h : MultiJoint θ K D q) (h' : MultiJoint θ K D q') : q = q' :=
  funext fun j => le_antisymm (no_rise θ K hθ hK D hgs hsc h' h j)
    (no_rise θ K hθ hK D hgs hsc h h' j)

/-! ### (iii) CES demand across issues -/

/-- CES price index denominator. -/
def cesDen (σ : ℝ) (a : J → ℝ) (q : J → ℝ) : ℝ := ∑ k, a k * q k ^ (1 - σ)

/-- CES demand: wealth `W` split across issues with weights `a` and elasticity `σ`. -/
def cesDemand (W σ : ℝ) (a : J → ℝ) (q : J → ℝ) (j : J) : ℝ :=
  W * a j * q j ^ (-σ) / cesDen σ a q

theorem cesDen_pos [Nonempty J] {σ : ℝ} {a q : J → ℝ} (ha : ∀ k, 0 < a k)
    (hq : ∀ k, 0 < q k) : 0 < cesDen σ a q :=
  Finset.sum_pos (fun k _ => mul_pos (ha k) (Real.rpow_pos_of_pos (hq k) _))
    Finset.univ_nonempty

theorem ces_grossSubst [Nonempty J] {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ : 1 ≤ σ)
    (ha : ∀ k, 0 < a k) : GrossSubst (cesDemand W σ a) := by
  intro p p' j hp hle hj
  have hp' : ∀ k, 0 < p' k := fun k => (hp k).trans_le (hle k)
  unfold cesDemand
  rw [← hj]
  apply div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg hW (ha j).le) (Real.rpow_nonneg (hp j).le _))
    (cesDen_pos ha hp')
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hp k) (hle k) (by linarith)) (ha k).le

theorem ces_scale [Nonempty J] {W σ : ℝ} {a : J → ℝ} (ha : ∀ k, 0 < a k) :
    ScaleSpend (cesDemand W σ a) := by
  intro p j r hp hr
  have hr0 : 0 < r := by linarith
  apply le_of_eq
  have hden : cesDen σ a (fun k => r * p k) = r ^ (1 - σ) * cesDen σ a p := by
    unfold cesDen
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.mul_rpow hr0.le (hp k).le]
    ring
  have hD := cesDen_pos (σ := σ) ha hp
  have hrs : r ^ (1 - σ) = r * r ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
  have hpos : 0 < r ^ (-σ) := Real.rpow_pos_of_pos hr0 _
  unfold cesDemand
  rw [hden, Real.mul_rpow hr0.le (hp j).le, hrs]
  field_simp

/-- CES across issues (`σ ≥ 1`): unique equilibrium. -/
theorem ces_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : ℝ} {a : J → ℝ} (hW : 0 ≤ W) (hσ : 1 ≤ σ) (ha : ∀ k, 0 < a k) {q q' : J → ℝ}
    (h : MultiJoint θ K (cesDemand W σ a) q) (h' : MultiJoint θ K (cesDemand W σ a) q') :
    q = q' :=
  cross_unique θ K hθ hK _ (ces_grossSubst hW hσ ha) (ces_scale ha) h h'


/-- Witness (Stage 429): `ces_unique` with two issues, `θ = ![1, 2]`,
`K = ![3, 4]`, CES wealth `12`, elasticity `σ = 2`, weights `![1, 3]`:
any two equilibria have the same prices. -/
theorem stage429_witness_ces_unique :
    ∀ q q' : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q →
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (cesDemand (12 : ℝ) (2 : ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ)) q' →
      q = q' := by
  intro q q' h h'
  exact ces_unique _ _ (fun j : Fin 2 => by fin_cases j <;> norm_num)
    (fun j : Fin 2 => by fin_cases j <;> norm_num) (by norm_num) (by norm_num)
    (fun k : Fin 2 => by fin_cases k <;> norm_num) h h'

/-- NEGATIVE (Stage 429): dropping the named hypothesis `hsc`
(`ScaleSpend`) of `cross_unique` in the same two-issue model with
`θ = K = ![1, 1]`: flat demand `1` satisfies `GrossSubst` yet has
equilibria at prices `![1, 1]` and `![2, 2]`, so uniqueness fails. -/
theorem stage429_negative_drop_scale_spend :
    GrossSubst (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) ∧
      MultiJoint ![(1 : ℝ), 1] ![(1 : ℝ), 1]
        (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) ![(1 : ℝ), 1] ∧
      MultiJoint ![(1 : ℝ), 1] ![(1 : ℝ), 1]
        (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) ![(2 : ℝ), 2] ∧
      (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ ![(2 : ℝ), 2] := by
  have hflat : ∀ c : Fin 2 → ℝ, (∀ j : Fin 2, 1 ≤ c j) →
      MultiJoint ![(1 : ℝ), 1] ![(1 : ℝ), 1]
        (fun (_ : Fin 2 → ℝ) (_ : Fin 2) => (1 : ℝ)) c := by
    intro c hc
    refine ⟨fun j : Fin 2 => one_pos.trans_le (hc j),
      fun j : Fin 2 => supply_optimal (by fin_cases j <;> norm_num)
        (by fin_cases j <;> norm_num) (one_pos.trans_le (hc j)),
      fun j : Fin 2 => by
        have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) j = 1 := by
          fin_cases j <;> norm_num
        have hj : (1 : ℝ) ≤ c j := hc j
        simp [supplyAt, h1, min_eq_right hj],
      fun j : Fin 2 => funded (by fin_cases j <;> norm_num)
        (by fin_cases j <;> norm_num) (one_pos.trans_le (hc j))⟩
  refine ⟨fun (_ : Fin 2 → ℝ) (_ : Fin 2 → ℝ) (_ : Fin 2) _ _ _ => by norm_num,
    hflat _ (fun j : Fin 2 => by fin_cases j <;> norm_num),
    hflat _ (fun j : Fin 2 => by fin_cases j <;> norm_num), ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

end CrossPriceUniqueness

#print axioms CrossPriceUniqueness.no_rise
#print axioms CrossPriceUniqueness.cross_unique
#print axioms CrossPriceUniqueness.ces_grossSubst
#print axioms CrossPriceUniqueness.ces_scale
#print axioms CrossPriceUniqueness.ces_unique
#print axioms CrossPriceUniqueness.stage429_witness_ces_unique
#print axioms CrossPriceUniqueness.stage429_negative_drop_scale_spend
