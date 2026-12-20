import BeyondLogUniqueness
import IncompleteMarketsExistence

/-! Stage 426: CRRA households in the stage-414 multi-issue equilibrium.

Stage 414 proved existence of a joint equilibrium of several issues (Brouwer) under three
conditions on aggregate demand: continuity, a spending bound, and excess demand at the lowest
price. Stage 425 proved uniqueness for separable demand, including CRRA saving demand, but used
the CRRA closed form without proving it optimal. Here:

(i) `crra_optimal`: the closed form IS the household's optimum. For any marginal utility
    `c^(−γ)` (`γ > 0`; log is `γ = 1`), wealth `w > 0`, patience `β > 0` and price `q > 0`,
    every interior plan `(c, s)` with `c + q s = w` gives
    `u c + β u s ≤ u c* + β u s*` where `s* = crraSave w β γ q`, `c* = s* (q/β)^(1/γ)`.
    Proof: tangent lines of the concave `u` (stage 382 `concave_le`) and the first-order
    condition (stage 425 `crra_foc`);
(ii) `spend_le`: a CRRA household never spends more than its wealth on the issue;
(iii) `low_point`: at a small enough price, one CRRA household alone demands at least the
      firm's unconstrained supply `θ q`;
(iv) `crra_exists`: so the three stage-414 conditions hold, and a joint equilibrium exists for
     any finite set of issues, each with any finite nonempty set of CRRA households (own `w`,
     `β`, `γ` per household and issue);
(v) `crra_exists_unique`: with stage 425 it is unique.

Limits: separable (segmented) budgets as in stage 425, one-period saving into a unit-payoff
issue, interior plans (consumption and holdings positive). Cross-price substitution between
issues is not covered. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace CRRAMultiIssue
open JointProduction MultiIssueEquilibrium BeyondLogUniqueness

/-- Consumption now at the CRRA optimum. -/
def crraCons (w β γ q : ℝ) : ℝ := crraSave w β γ q * (q / β) ^ (1 / γ)

/-- (i) The closed form is optimal among interior plans on the budget line. -/
theorem crra_optimal {γ : ℝ} (hγ : 0 < γ) (u : ℝ → ℝ)
    (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) {w β q c s : ℝ} (hw : 0 < w) (hβ : 0 < β)
    (hq : 0 < q) (hc : 0 < c) (hs : 0 < s) (hb : c + q * s = w) :
    u c + β * u s ≤ u (crraCons w β γ q) + β * u (crraSave w β γ q) := by
  have hs0 := crraSave_pos (γ := γ) hw hβ hq
  have hc0 : 0 < crraCons w β γ q :=
    mul_pos hs0 (Real.rpow_pos_of_pos (div_pos hq hβ) _)
  have t1 := IncompleteMarketsExistence.concave_le γ hγ u hu hc0 hc
  have t2 := IncompleteMarketsExistence.concave_le γ hγ u hu hs0 hs
  have foc := crra_foc (γ := γ) hs0 hβ hγ hq
  have bud := crra_budget (w := w) (γ := γ) hβ hq
  rw [← crraCons] at foc bud
  have t2' := mul_le_mul_of_nonneg_left t2 hβ.le
  have key : crraCons w β γ q ^ (-γ) * (c - crraCons w β γ q) +
      β * (crraSave w β γ q ^ (-γ) * (s - crraSave w β γ q)) = 0 := by
    have : β * (crraSave w β γ q ^ (-γ) * (s - crraSave w β γ q)) =
        crraCons w β γ q ^ (-γ) * q * (s - crraSave w β γ q) := by
      rw [foc]; ring
    rw [this]
    have e : c - crraCons w β γ q + q * (s - crraSave w β γ q) = 0 := by linarith
    linear_combination crraCons w β γ q ^ (-γ) * e
  linarith

/-- (ii) Spending never exceeds wealth. -/
theorem spend_le {w β γ q : ℝ} (hw : 0 ≤ w) (hβ : 0 < β) (hq : 0 < q) :
    q * crraSave w β γ q ≤ w := by
  unfold crraSave
  have hd := den_pos (γ := γ) hβ hq
  have hr : 0 ≤ (q / β) ^ (1 / γ) := Real.rpow_nonneg (div_pos hq hβ).le _
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith [mul_nonneg hw hr]

/-- (iii) At a small price, demand exceeds unconstrained supply. -/
theorem low_point {θ w β γ : ℝ} (_hθ : 0 < θ) (hw : 0 < w) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ x, 0 < x ∧ x ≤ 1 ∧ θ * x ≤ crraSave w β γ x := by
  set g : ℝ → ℝ := fun x => θ * x * (x + (x / β) ^ (1 / γ)) with hg
  have hp : (0 : ℝ) ≤ 1 / γ := by positivity
  have gc : Continuous g :=
    (continuous_const.mul continuous_id).mul
      (continuous_id.add ((Real.continuous_rpow_const hp).comp (continuous_id.div_const β)))
  have g0 : g 0 = 0 := by simp [hg]
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), g x < w := by
    have := gc.continuousAt (x := 0)
    rw [ContinuousAt, g0] at this
    exact this.eventually (gt_mem_nhds hw)
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds one_pos
  obtain ⟨x, ⟨hgx, hx1⟩, hx0⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hx0' : (0 : ℝ) < x := hx0
  refine ⟨x, hx0', hx1.le, ?_⟩
  unfold crraSave
  rw [le_div_iff₀ (den_pos hβ hx0')]
  simpa [hg] using hgx.le

/-- (iv) Existence of the multi-issue equilibrium with CRRA households. -/
theorem crra_exists {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (w β γ : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hγ : ∀ i j, 0 < γ i j) :
    ∃ q, MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q := by
  set i0 : I := Classical.arbitrary I
  choose lo hlo0 hlo1 hlow using fun j =>
    low_point (hθ j) (hw i0 j) (hβ i0 j) (hγ i0 j)
  set W := ∑ j, ∑ i, w i j with hWdef
  have hWj : ∀ j, ∑ i, w i j ≤ W := fun j =>
    Finset.single_le_sum (f := fun j => ∑ i, w i j)
      (fun k _ => Finset.sum_nonneg fun i _ => (hw i k).le) (Finset.mem_univ j)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hw i j).le
  set hi : J → ℝ := fun j => 1 + W + W / θ j + W / K j with hhidef
  have hhi1 : ∀ j, 1 ≤ hi j := fun j => by
    have := div_nonneg hW0 (hθ j).le; have := div_nonneg hW0 (hK j).le
    simp only [hhidef]; linarith
  have hlh : lo ≤ hi := fun j => (hlo1 j).trans (hhi1 j)
  have qpos : ∀ q ∈ Icc lo hi, ∀ j, 0 < q j := fun q hq j =>
    lt_of_lt_of_le (hlo0 j) (hq.1 j)
  obtain ⟨q, _, hm⟩ := multi_issue_exists θ K hθ hK lo hi hlo0 hlh W
    (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x)
    (fun j => by
      simp only [sepDemand, crraSave]
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine ContinuousOn.div continuousOn_const ?_ fun q hq =>
        (den_pos (hβ i j) (qpos q hq j)).ne'
      exact ((continuous_apply j).add ((Real.continuous_rpow_const
        (by have := hγ i j; positivity)).comp
          ((continuous_apply j).div_const _))).continuousOn)
    (fun q hq j => by
      simp only [sepDemand]
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ =>
        spend_le (hw i j).le (hβ i j) (qpos q hq j)).trans (hWj j))
    (fun q hq j hj => by
      simp only [sepDemand]
      rw [hj]
      have h1 : supplyAt (θ j) (K j) (lo j) ≤ θ j * lo j := supply_le
      have h2 : crraSave (w i0 j) (β i0 j) (γ i0 j) (lo j) ≤
          ∑ i, crraSave (w i j) (β i j) (γ i j) (lo j) :=
        Finset.single_le_sum (f := fun i => crraSave (w i j) (β i j) (γ i j) (lo j))
          (fun i _ => (crraSave_pos (hw i j) (hβ i j) (hlo0 j)).le) (Finset.mem_univ i0)
      linarith [hlow j])
    (fun j => by
      have h1 := hhi1 j
      have hθW : W ≤ θ j * hi j := by
        have : W / θ j ≤ hi j := by
          have := div_nonneg hW0 (hK j).le; simp only [hhidef]; linarith
        rwa [div_le_iff₀ (hθ j), mul_comm] at this
      have hKW : W ≤ K j * hi j := by
        have : W / K j ≤ hi j := by
          have := div_nonneg hW0 (hθ j).le; simp only [hhidef]; linarith
        rwa [div_le_iff₀ (hK j), mul_comm] at this
      unfold supplyAt
      rcases min_choice (θ j * hi j) (K j) with h | h <;> rw [h]
      · nlinarith [mul_pos (hθ j) (by linarith : (0:ℝ) < hi j)]
      · rw [mul_comm]; exact hKW)
  exact ⟨q, hm⟩

/-- (v) Existence and uniqueness. -/
theorem crra_exists_unique {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] (θ K : J → ℝ)
    (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (w β γ : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hγ : ∀ i j, 0 < γ i j) :
    ∃! q, MultiJoint θ K (sepDemand fun j x => ∑ i, crraSave (w i j) (β i j) (γ i j) x) q := by
  obtain ⟨q, hq⟩ := crra_exists θ K hθ hK w β γ hw hβ hγ
  exact ⟨q, hq, fun q' hq' => (crra_unique θ K hθ w β γ hw hβ hγ hq hq').symm⟩


/-- Witness (Stage 426): `crra_exists_unique` with two issues, two CRRA
households per issue, `θ = ![1, 2]`, `K = ![3, 4]` and explicit wealth,
patience and curvature matrices: a unique joint equilibrium exists. -/
theorem stage426_witness_crra_exists_unique :
    ∃! q : Fin 2 → ℝ,
      MultiJoint ![(1 : ℝ), 2] ![(3 : ℝ), 4]
        (sepDemand (fun (j : Fin 2) (x : ℝ) => ∑ i : Fin 2,
          crraSave (![![(2 : ℝ), 3], ![4, 5]] i j) (![![(1 : ℝ), 2], ![3, 4]] i j)
            (![![(2 : ℝ), 1], ![1, 3]] i j) x)) q := by
  exact crra_exists_unique _ _ (fun j : Fin 2 => by fin_cases j <;> norm_num)
    (fun j : Fin 2 => by fin_cases j <;> norm_num) _ _ _
    (fun (i : Fin 2) (j : Fin 2) => by fin_cases i <;> fin_cases j <;> norm_num)
    (fun (i : Fin 2) (j : Fin 2) => by fin_cases i <;> fin_cases j <;> norm_num)
    (fun (i : Fin 2) (j : Fin 2) => by fin_cases i <;> fin_cases j <;> norm_num)

/-- NEGATIVE (Stage 426): dropping the named hypothesis `hθ`
(`θ j > 0` for every issue) in the same two-issue CRRA model, with
`θ = ![0, 2]`: issue `0` supplies `min (0 * q) 3 = 0` while CRRA demand
there is positive, so no equilibrium exists. -/
theorem stage426_negative_drop_theta_pos :
    ¬ ∃ q : Fin 2 → ℝ,
      MultiJoint ![(0 : ℝ), 2] ![(3 : ℝ), 4]
        (sepDemand (fun (j : Fin 2) (x : ℝ) => ∑ i : Fin 2,
          crraSave (![![(2 : ℝ), 3], ![4, 5]] i j) (![![(1 : ℝ), 2], ![3, 4]] i j)
            (![![(2 : ℝ), 1], ![1, 3]] i j) x)) q := by
  rintro ⟨q, hq⟩
  have hc := hq.clears 0
  have hpos : 0 < ∑ i : Fin 2,
      crraSave (![![(2 : ℝ), 3], ![4, 5]] i 0) (![![(1 : ℝ), 2], ![3, 4]] i 0)
        (![![(2 : ℝ), 1], ![1, 3]] i 0) (q 0) :=
    Finset.sum_pos (fun (i : Fin 2) _ =>
      crraSave_pos (by fin_cases i <;> norm_num) (by fin_cases i <;> norm_num)
        (hq.price_pos 0)) Finset.univ_nonempty
  have hsupply : supplyAt (![(0 : ℝ), 2] 0) (![(3 : ℝ), 4] 0) (q 0) = 0 := by
    norm_num [supplyAt]
  rw [hsupply] at hc
  exact (ne_of_gt hpos) hc

end CRRAMultiIssue

#print axioms CRRAMultiIssue.crra_optimal
#print axioms CRRAMultiIssue.spend_le
#print axioms CRRAMultiIssue.low_point
#print axioms CRRAMultiIssue.crra_exists
#print axioms CRRAMultiIssue.crra_exists_unique
#print axioms CRRAMultiIssue.stage426_witness_crra_exists_unique
#print axioms CRRAMultiIssue.stage426_negative_drop_theta_pos
