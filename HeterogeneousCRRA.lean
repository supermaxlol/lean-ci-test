import StateContingentCRRA

/-! Stage 478 (draft): households with different risk aversion and different beliefs.

Stage 477: one CRRA household with relative risk aversion `γ` buys the state-contingent
issues exactly as a CES demander with `σ = 1/γ`. Here there are several households `h`, each
with its own wealth `W_h ≥ 0`, elasticity `σ_h` and weights `a_h > 0` (so its own `γ_h` and
its own beliefs `π_h`). Aggregate demand is the sum of the households' CES demands.

(i) `grossSubst_sum`, `scaleSpend_sum`: the two conditions of stage 429 survive adding demands.
(ii) `hetero_unique`: if every household has `σ_h ≥ 1` the equilibrium is unique.
(iii) `spend_le`: each household spends at most its wealth on any one issue.
(iv) `hetero_exists`: an equilibrium exists for any elasticities, provided one household
     with positive wealth has `σ_h ≥ 0`.
(v) `crra_hetero_exists`, `crra_hetero_unique`: for CRRA households with any `γ_h > 0` and
    any positive beliefs an equilibrium exists; it is unique when every `γ_h ≤ 1`.

Not proved: uniqueness when some households have `γ_h > 1` and the `γ_h` differ (the
single-index argument of stage 471 needs one common elasticity). -/
noncomputable section
open scoped BigOperators
open Set Real

namespace HeterogeneousCRRA
open JointProduction MultiIssueEquilibrium CrossPriceUniqueness

variable {J : Type*} [Fintype J] {Hh : Type*} [Fintype Hh]

/-- Aggregate demand of households with their own CES parameters. -/
def aggDemand (W σ : Hh → ℝ) (a : Hh → J → ℝ) (q : J → ℝ) (j : J) : ℝ :=
  ∑ h, cesDemand (W h) (σ h) (a h) q j

omit [Fintype J] in
theorem grossSubst_sum {D : Hh → (J → ℝ) → J → ℝ} (hD : ∀ h, GrossSubst (D h)) :
    GrossSubst (fun q j => ∑ h, D h q j) := by
  intro p p' j hp hle hj
  exact Finset.sum_le_sum fun h _ => hD h p p' j hp hle hj

omit [Fintype J] in
theorem scaleSpend_sum {D : Hh → (J → ℝ) → J → ℝ} (hD : ∀ h, ScaleSpend (D h)) :
    ScaleSpend (fun q j => ∑ h, D h q j) := by
  intro p j r hp hr
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hD h p j r hp hr

/-- (ii) Uniqueness when every household has `σ_h ≥ 1`. -/
theorem hetero_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : Hh → ℝ} {a : Hh → J → ℝ} (hW : ∀ h, 0 ≤ W h) (hσ : ∀ h, 1 ≤ σ h)
    (ha : ∀ h k, 0 < a h k) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (aggDemand W σ a) q) (h2 : MultiJoint θ K (aggDemand W σ a) q') :
    q = q' :=
  cross_unique θ K hθ hK (aggDemand W σ a)
    (grossSubst_sum fun h => ces_grossSubst (hW h) (hσ h) (ha h))
    (scaleSpend_sum fun h => ces_scale (ha h)) h1 h2

theorem ces_nonneg [Nonempty J] {W σ : ℝ} {a q : J → ℝ} (hW : 0 ≤ W) (ha : ∀ k, 0 < a k)
    (hq : ∀ k, 0 < q k) (j : J) : 0 ≤ cesDemand W σ a q j :=
  div_nonneg (mul_nonneg (mul_nonneg hW (ha j).le) (rpow_nonneg (hq j).le _))
    (cesDen_pos ha hq).le

/-- (iii) Spending on one issue is at most wealth. -/
theorem spend_le [Nonempty J] {W σ : ℝ} {a q : J → ℝ} (hW : 0 ≤ W) (ha : ∀ k, 0 < a k)
    (hq : ∀ k, 0 < q k) (j : J) : q j * cesDemand W σ a q j ≤ W := by
  have hD := cesDen_pos (σ := σ) ha hq
  have hterm : a j * q j ^ (1 - σ) ≤ cesDen σ a q := by
    unfold cesDen
    exact Finset.single_le_sum (f := fun k => a k * q k ^ (1 - σ))
      (fun k _ => (mul_pos (ha k) (rpow_pos_of_pos (hq k) _)).le) (Finset.mem_univ j)
  have e : q j * cesDemand W σ a q j = W * (a j * q j ^ (1 - σ)) / cesDen σ a q := by
    unfold cesDemand
    rw [show (1 - σ) = -σ + 1 by ring, rpow_add (hq j), rpow_one]
    ring
  rw [e, div_le_iff₀ hD]
  exact mul_le_mul_of_nonneg_left hterm hW

theorem ces_continuousOn [Nonempty J] {W σ : ℝ} {a : J → ℝ} (ha : ∀ k, 0 < a k) {s : Set (J → ℝ)}
    (hs : ∀ q ∈ s, ∀ k, 0 < q k) (j : J) :
    ContinuousOn (fun q : J → ℝ => cesDemand W σ a q j) s := by
  unfold cesDemand cesDen
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_const.mul (((continuous_apply j).continuousOn).rpow_const
      fun q hq => Or.inl (hs q hq j).ne')
  · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      (((continuous_apply k).continuousOn).rpow_const fun q hq => Or.inl (hs q hq k).ne')
  · intro q hq
    exact (cesDen_pos ha (hs q hq)).ne'

/-- (iv) Existence for heterogeneous households. -/
theorem hetero_exists [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {W σ : Hh → ℝ} {a : Hh → J → ℝ} (hW : ∀ h, 0 ≤ W h) (ha : ∀ h k, 0 < a h k)
    (h0 : Hh) (hW0 : 0 < W h0) (hσ0 : 0 ≤ σ h0) :
    ∃ q, MultiJoint θ K (aggDemand W σ a) q := by
  set Wt := ∑ h, W h with hWt
  have hWt0 : 0 ≤ Wt := Finset.sum_nonneg fun h _ => hW h
  set hi : J → ℝ := fun j => 1 + Wt + Wt / θ j + Wt / K j with hhidef
  have hd1 : ∀ j, 0 ≤ Wt / θ j := fun j => div_nonneg hWt0 (hθ j).le
  have hd2 : ∀ j, 0 ≤ Wt / K j := fun j => div_nonneg hWt0 (hK j).le
  have hhi1 : ∀ j, 1 ≤ hi j := fun j => by
    simp only [hhidef]; linarith [hd1 j, hd2 j]
  set A0 := ∑ k, a h0 k with hA0
  set B0 := ∑ k, a h0 k * hi k with hB0
  have hA00 : 0 < A0 := Finset.sum_pos (fun k _ => ha h0 k) Finset.univ_nonempty
  have hB00 : 0 < B0 := Finset.sum_pos (fun k _ => mul_pos (ha h0 k)
    (by linarith [hhi1 k])) Finset.univ_nonempty
  set c : J → ℝ := fun j => W h0 * a h0 j / ((A0 + B0) * θ j) with hc
  have hc0 : ∀ j, 0 < c j := fun j =>
    div_pos (mul_pos hW0 (ha h0 j)) (mul_pos (by linarith) (hθ j))
  set ε := min 1 (Finset.univ.inf' Finset.univ_nonempty c) with hεdef
  have hε0 : 0 < ε := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun j _ => hc0 j)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ∀ j, ε ≤ c j := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  -- key: `θ_j ε (A0 + B0) ≤ W_{h0} a_{h0 j}`
  have hkey : ∀ j, θ j * ε * (A0 + B0) ≤ W h0 * a h0 j := fun j => by
    have := hεc j
    simp only [hc] at this
    rw [le_div_iff₀ (mul_pos (by linarith) (hθ j))] at this
    linarith
  set lo : J → ℝ := fun _ => ε with hlodef
  have hpos : ∀ q ∈ Icc lo hi, ∀ k, 0 < q k := fun q hq k => lt_of_lt_of_le hε0 (hq.1 k)
  have hlh : lo ≤ hi := fun j => hε1.trans (hhi1 j)
  obtain ⟨q, -, hq⟩ := multi_issue_exists θ K hθ hK lo hi (fun _ => hε0) hlh Wt
    (aggDemand W σ a)
    (fun j => by
      unfold aggDemand
      exact continuousOn_finsetSum _ fun h _ => ces_continuousOn (ha h) hpos j)
    (fun q hq j => by
      unfold aggDemand
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => spend_le (hW h) (ha h) (hpos q hq) j)
    (fun q hq j hj => by
      have hqp := hpos q hq
      have hqj : q j = ε := hj
      have hs : supplyAt (θ j) (K j) (lo j) ≤ θ j * ε := supply_le
      have hagg : cesDemand (W h0) (σ h0) (a h0) q j ≤ aggDemand W σ a q j := by
        unfold aggDemand
        exact Finset.single_le_sum (f := fun h => cesDemand (W h) (σ h) (a h) q j)
          (fun h _ => ces_nonneg (hW h) (ha h) hqp j) (Finset.mem_univ h0)
      refine hs.trans (le_trans ?_ hagg)
      have hD := cesDen_pos (σ := σ h0) (ha h0) hqp
      unfold cesDemand
      rw [le_div_iff₀ hD, hqj]
      set e := ε ^ (-σ h0) with he
      have he0 : 0 < e := rpow_pos_of_pos hε0 _
      have hθε : 0 ≤ θ j * ε := (mul_pos (hθ j) hε0).le
      have hWa : 0 ≤ W h0 * a h0 j := (mul_pos hW0 (ha h0 j)).le
      rcases le_total (σ h0) 1 with hs1 | hs1
      · -- `σ ≤ 1`: the price index is at most `B0`, and `e ≥ 1`
        have hDen : cesDen (σ h0) (a h0) q ≤ B0 := by
          unfold cesDen
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha h0 k).le
          calc q k ^ (1 - σ h0) ≤ hi k ^ (1 - σ h0) :=
                rpow_le_rpow (hqp k).le (hq.2 k) (by linarith)
            _ ≤ hi k ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (hhi1 k) (by linarith)
            _ = hi k := rpow_one _
        have he1 : 1 ≤ e := one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hDen hθε
        have h2 := mul_le_mul_of_nonneg_left he1 hWa
        nlinarith [hkey j, mul_le_mul_of_nonneg_left hA00.le hθε]
      · -- `σ ≥ 1`: the price index is at most `ε^(1−σ) A0 = ε e A0`
        have hDen : cesDen (σ h0) (a h0) q ≤ ε * e * A0 := by
          unfold cesDen
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have : q k ^ (1 - σ h0) ≤ ε ^ (1 - σ h0) :=
            rpow_le_rpow_of_nonpos hε0 (hq.1 k) (by linarith)
          have hee : ε ^ (1 - σ h0) = ε * e := by
            rw [he, show (1 - σ h0) = -σ h0 + 1 by ring, rpow_add hε0, rpow_one]; ring
          rw [hee] at this
          nlinarith [ha h0 k]
        have hεe : ε * e ≤ e := mul_le_of_le_one_left he0.le hε1
        have h1 := mul_le_mul_of_nonneg_left hDen hθε
        have hk : θ j * ε * A0 ≤ W h0 * a h0 j := by
          nlinarith [hkey j, mul_le_mul_of_nonneg_left hB00.le hθε]
        have h2 := mul_le_mul_of_nonneg_right hk (mul_pos hε0 he0).le
        have h3 := mul_le_mul_of_nonneg_left hεe hWa
        nlinarith)
    (fun j => by
      have h2 : Wt ≤ θ j * hi j := by
        have := div_le_iff₀ (hθ j) |>.1 (show Wt / θ j ≤ hi j by
          simp only [hhidef]; linarith [hd2 j])
        linarith
      have h3 : Wt ≤ hi j * K j := by
        have := div_le_iff₀ (hK j) |>.1 (show Wt / K j ≤ hi j by
          simp only [hhidef]; linarith [hd1 j])
        linarith
      unfold supplyAt
      rcases min_choice (θ j * hi j) (K j) with hm | hm <;> rw [hm]
      · have := mul_le_mul_of_nonneg_right (hhi1 j)
          (mul_pos (hθ j) (by linarith [hhi1 j] : (0 : ℝ) < hi j)).le
        linarith
      · linarith)
  exact ⟨q, hq⟩

open StateContingentCRRA

/-- CRRA households: aggregate demand for the outcome-contingent issues. -/
def crraDemand (S γ : Hh → ℝ) (pb : Hh → J → ℝ) (x : J → ℝ) : (J → ℝ) → J → ℝ :=
  aggDemand S (fun h => 1 / γ h) (fun h => weights (γ h) (pb h) x)

/-- (v) Existence for CRRA households with any risk aversion and any beliefs. -/
theorem crra_hetero_exists [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h) (hγ : ∀ h, 0 < γ h)
    (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) (h0 : Hh) (hS0 : 0 < S h0) :
    ∃ q, MultiJoint θ K (crraDemand S γ pb x) q :=
  hetero_exists θ K hθ hK hS (fun h => weights_pos (γ := γ h) (hpb h) hx) h0 hS0
    (div_pos one_pos (hγ h0)).le

/-- (v) Uniqueness when every household is at most as risk averse as log (`γ_h ≤ 1`). -/
theorem crra_hetero_unique [Nonempty J] (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {S γ : Hh → ℝ} {pb : Hh → J → ℝ} {x : J → ℝ} (hS : ∀ h, 0 ≤ S h) (hγ : ∀ h, 0 < γ h)
    (hγ1 : ∀ h, γ h ≤ 1) (hpb : ∀ h j, 0 < pb h j) (hx : ∀ j, 0 < x j) {q q' : J → ℝ}
    (h1 : MultiJoint θ K (crraDemand S γ pb x) q) (h2 : MultiJoint θ K (crraDemand S γ pb x) q') :
    q = q' :=
  hetero_unique θ K hθ hK hS (fun h => (one_le_div (hγ h)).2 (hγ1 h))
    (fun h => weights_pos (γ := γ h) (hpb h) hx) h1 h2

end HeterogeneousCRRA

end

#print axioms HeterogeneousCRRA.grossSubst_sum
#print axioms HeterogeneousCRRA.scaleSpend_sum
#print axioms HeterogeneousCRRA.hetero_unique
#print axioms HeterogeneousCRRA.spend_le
#print axioms HeterogeneousCRRA.hetero_exists
#print axioms HeterogeneousCRRA.crra_hetero_exists
#print axioms HeterogeneousCRRA.crra_hetero_unique
