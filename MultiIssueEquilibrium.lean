import FixedPointTheorems.brouwer
import JointProduction

/-! Stage 414: joint same-date equilibrium of several issues.

Stage 408 proved joint equilibrium of production and ownership demand for one issue, by the
intermediate value theorem. With several issues at once, demand for one issue can depend on
the prices of all of them, so a one-dimensional argument no longer works. Here we use
Brouwer's fixed-point theorem (the accepted `FixedPointTheorems.brouwer`).

Proved:

(i) `zero_exists` (a box version of the Poincaré–Miranda theorem): on a box of prices
    `lo ≤ q ≤ hi`, if each excess demand `Z j` is continuous, is `≥ 0` whenever issue `j`
    is at its lowest price and `≤ 0` whenever it is at its highest, then some price vector
    makes every excess demand exactly zero. Proof: Brouwer applied to the clamped
    tâtonnement map `q ↦ clamp (q + Z q)`;
(ii) `multi_issue_exists`: several enterprises, each with the convex cost of stage 408
     (`k² / (2θ_j)`, capacity cap `K_j`), and an aggregate household demand `D q j` that may
     depend on every price. Suppose demand is continuous on the box, respects total wealth
     (`q j · D q j ≤ W`), and at the lowest price of an issue is at least that issue's supply.
     Then there are prices at which every enterprise's capacity is optimal at its own price,
     every issue market clears, and every enterprise's cost is funded from its own sale proceeds;
(iii) `logDemand`: households that spend fixed shares of wealth on each issue (log utility)
     satisfy the hypotheses, so a joint equilibrium of all issues exists for them;
(iv) example: two issues, `θ = 1`, `K = 10`, and spending `1` on each issue gives price 1
     and capacity 1 for both.

Not proved: that actual CRRA households with incomplete markets have demand that is
continuous jointly in all prices (stage 380 leaves this open), so (ii) is conditional on that
hypothesis outside the log case. The same-date secondary market is not included as a
coordinate. Uniqueness is not claimed. -/
noncomputable section
open scoped BigOperators
open Set

namespace MultiIssueEquilibrium

/-- A clamp step that fixes a point only where the increment is zero, given boundary signs. -/
theorem clamp_fix {l h x z : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (hfix : max l (min h (x + z)) = x) (hlo : x = l → 0 ≤ z) (hhi : x = h → z ≤ 0) :
    z = 0 := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hx : x = l := by
      simp only [max_def, min_def] at hfix; split_ifs at hfix <;> linarith
    linarith [hlo hx]
  · exact hz
  · have hx : x = h := by
      simp only [max_def, min_def] at hfix; split_ifs at hfix <;> linarith
    linarith [hhi hx]

variable {J : Type*} [Fintype J]

/-- The clamped tâtonnement step. -/
def clampStep (lo hi : J → ℝ) (Z : (J → ℝ) → J → ℝ) (q : J → ℝ) : J → ℝ :=
  fun j => max (lo j) (min (hi j) (q j + Z q j))

omit [Fintype J] in
theorem clampStep_mem {lo hi : J → ℝ} (hlh : lo ≤ hi) (Z : (J → ℝ) → J → ℝ) (q : J → ℝ) :
    clampStep lo hi Z q ∈ Icc lo hi :=
  ⟨fun _ => le_max_left _ _, fun j => max_le (hlh j) (min_le_left _ _)⟩

/-- Box version of Poincaré–Miranda, from Brouwer. -/
theorem zero_exists (lo hi : J → ℝ) (hlh : lo ≤ hi) (Z : (J → ℝ) → J → ℝ)
    (hZ : ∀ j, ContinuousOn (fun q => Z q j) (Icc lo hi))
    (hlo : ∀ q ∈ Icc lo hi, ∀ j, q j = lo j → 0 ≤ Z q j)
    (hhi : ∀ q ∈ Icc lo hi, ∀ j, q j = hi j → Z q j ≤ 0) :
    ∃ q ∈ Icc lo hi, ∀ j, Z q j = 0 := by
  have hcont : Continuous (fun x : Icc lo hi => clampStep lo hi Z x.1) := by
    apply continuous_pi; intro j
    have hz : Continuous (fun x : Icc lo hi => Z x.1 j) :=
      (hZ j).comp_continuous continuous_subtype_val (fun x => x.2)
    have hq : Continuous (fun x : Icc lo hi => x.1 j) :=
      (continuous_apply j).comp continuous_subtype_val
    exact continuous_const.max (continuous_const.min (hq.add hz))
  let f : C(Icc lo hi, Icc lo hi) :=
    ⟨fun x => ⟨clampStep lo hi Z x.1, clampStep_mem hlh Z x.1⟩, hcont.subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (Icc lo hi) (convex_Icc lo hi) isCompact_Icc
    ⟨lo, left_mem_Icc.2 hlh⟩ f
  refine ⟨x.1, x.2, fun j => ?_⟩
  have hj : clampStep lo hi Z x.1 j = x.1 j := congrArg (fun y : Icc lo hi => y.1 j) hx
  exact clamp_fix (x.2.1 j) (x.2.2 j) hj (hlo x.1 x.2 j) (hhi x.1 x.2 j)

open JointProduction

theorem supply_le {θ K q : ℝ} : supplyAt θ K q ≤ θ * q := min_le_left _ _

theorem supply_continuous (θ K : ℝ) : Continuous (supplyAt θ K) :=
  (continuous_const.mul continuous_id).min continuous_const

theorem funded {θ K q : ℝ} (hθ : 0 < θ) (hK : 0 < K) (hq : 0 < q) :
    cost θ (supplyAt θ K q) ≤ q * supplyAt θ K q := by
  have hk0 : 0 ≤ supplyAt θ K q := le_min (by positivity) hK.le
  have hk1 : supplyAt θ K q ≤ θ * q := supply_le
  unfold cost
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Joint equilibrium of several issues. -/
structure MultiJoint (θ K : J → ℝ) (D : (J → ℝ) → J → ℝ) (q : J → ℝ) : Prop where
  price_pos : ∀ j, 0 < q j
  firm_optimal : ∀ j, supplyAt (θ j) (K j) (q j) ∈ Icc 0 (K j) ∧
    ∀ x ∈ Icc 0 (K j), profit (θ j) (q j) x ≤ profit (θ j) (q j) (supplyAt (θ j) (K j) (q j))
  clears : ∀ j, D q j = supplyAt (θ j) (K j) (q j)
  funded : ∀ j, cost (θ j) (supplyAt (θ j) (K j) (q j)) ≤ q j * supplyAt (θ j) (K j) (q j)

theorem multi_issue_exists (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (lo hi : J → ℝ) (hlo0 : ∀ j, 0 < lo j) (hlh : lo ≤ hi) (W : ℝ)
    (D : (J → ℝ) → J → ℝ) (hD : ∀ j, ContinuousOn (fun q => D q j) (Icc lo hi))
    (hbudget : ∀ q ∈ Icc lo hi, ∀ j, q j * D q j ≤ W)
    (hlow : ∀ q ∈ Icc lo hi, ∀ j, q j = lo j → supplyAt (θ j) (K j) (lo j) ≤ D q j)
    (hhigh : ∀ j, W ≤ hi j * supplyAt (θ j) (K j) (hi j)) :
    ∃ q ∈ Icc lo hi, MultiJoint θ K D q := by
  have hpos : ∀ q ∈ Icc lo hi, ∀ j, 0 < q j := fun q hq j =>
    lt_of_lt_of_le (hlo0 j) (hq.1 j)
  obtain ⟨q, hq, hz⟩ := zero_exists lo hi hlh
    (fun q j => D q j - supplyAt (θ j) (K j) (q j))
    (fun j => (hD j).sub ((supply_continuous _ _).comp (continuous_apply j)).continuousOn)
    (fun q hq j hj => by
      show 0 ≤ D q j - supplyAt (θ j) (K j) (q j)
      rw [hj]; linarith [hlow q hq j hj])
    (fun q hq j hj => by
      show D q j - supplyAt (θ j) (K j) (q j) ≤ 0
      have hb := hbudget q hq j
      have hh := hhigh j
      have hhi0 : 0 < hi j := by rw [← hj]; exact hpos q hq j
      rw [hj] at hb ⊢
      have : hi j * D q j ≤ hi j * supplyAt (θ j) (K j) (hi j) := by linarith
      have := le_of_mul_le_mul_left this hhi0
      linarith)
  refine ⟨q, hq, ⟨hpos q hq, fun j => supply_optimal (hθ j) (hK j) (hpos q hq j),
    fun j => sub_eq_zero.mp (hz j), fun j => funded (hθ j) (hK j) (hpos q hq j)⟩⟩

/-! ### Log-utility households: fixed spending shares -/

/-- Aggregate demand when households spend `A j` in total on issue `j`. -/
def logDemand (A : J → ℝ) (q : J → ℝ) (j : J) : ℝ := A j / q j

theorem log_exists (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hA : ∀ j, 0 < A j) :
    ∃ q, MultiJoint θ K (logDemand A) q := by
  -- low price: θ lo² ≤ A; high price: hi · min(θ hi, K) ≥ W = ∑ A.
  set W := ∑ j, A j
  have hW : ∀ j, A j ≤ W := fun j =>
    Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_univ j)
  set lo : J → ℝ := fun j => min 1 (A j / (θ j * (1 + A j))) with hlodef
  set hi : J → ℝ := fun j => 1 + W + W / θ j + W / K j with hhidef
  have hlo0 : ∀ j, 0 < lo j := fun j =>
    lt_min one_pos (div_pos (hA j) (mul_pos (hθ j) (by linarith [hA j])))
  have hlo1 : ∀ j, lo j ≤ 1 := fun j => min_le_left _ _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => (hA j).le
  have hhi1 : ∀ j, 1 ≤ hi j := fun j => by
    have := div_nonneg hW0 (hθ j).le; have := div_nonneg hW0 (hK j).le
    simp only [hhidef]; linarith
  have hlh : lo ≤ hi := fun j => (hlo1 j).trans (hhi1 j)
  obtain ⟨q, _, hm⟩ := multi_issue_exists θ K hθ hK lo hi hlo0 hlh W (logDemand A)
    (fun j => by
      unfold logDemand
      exact ContinuousOn.div continuousOn_const (continuous_apply j).continuousOn
        fun q hq => (lt_of_lt_of_le (hlo0 j) (hq.1 j)).ne')
    (fun q hq j => by
      have hq0 : q j ≠ 0 := (lt_of_lt_of_le (hlo0 j) (hq.1 j)).ne'
      have : q j * (A j / q j) = A j := by field_simp
      unfold logDemand; rw [this]; exact hW j)
    (fun q hq j hj => by
      unfold logDemand; rw [hj]
      have h0 := hlo0 j
      rw [le_div_iff₀ h0]
      have h1 : supplyAt (θ j) (K j) (lo j) ≤ θ j * lo j := supply_le
      have h2 : lo j ≤ A j / (θ j * (1 + A j)) := min_le_right _ _
      have h3 : θ j * lo j ≤ A j := by
        rw [le_div_iff₀ (mul_pos (hθ j) (by linarith [hA j]))] at h2
        nlinarith [mul_pos (mul_pos (hθ j) h0) (hA j)]
      have h5 : 0 ≤ supplyAt (θ j) (K j) (lo j) :=
        le_min (mul_pos (hθ j) h0).le (hK j).le
      have h6 := mul_le_mul_of_nonneg_left (hlo1 j) h5
      linarith)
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

/-! ### Example: two issues, θ = 1, K = 10, spending 1 on each -/

theorem example_two_issues :
    MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 10) (logDemand fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun _ => supply_optimal one_pos (by norm_num) one_pos,
    fun _ => ?_, fun _ => funded one_pos (by norm_num) one_pos⟩
  norm_num [logDemand, supplyAt]


/-- Non-vacuity witness for `log_exists`: two issues with `θ = 1`,
`K = 10` and log-demand weights `A = 1` each. The headline gives a
joint equilibrium price vector, and `example_two_issues` identifies
`q = 1` on both issues as one. -/
theorem witness_log_exists :
    (∃ q : Fin 2 → ℝ, MultiJoint (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (10 : ℝ)) (logDemand (fun _ : Fin 2 => (1 : ℝ))) q) ∧
    MultiJoint (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (10 : ℝ))
      (logDemand (fun _ : Fin 2 => (1 : ℝ))) (fun _ : Fin 2 => (1 : ℝ)) :=
  ⟨log_exists _ _ _ (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num),
    example_two_issues⟩

/-- NEGATIVE for `log_exists`, dropping the named hypothesis
`hA : ∀ j, 0 < A j`. Same `θ = 1`, `K = 10` with demand weights
`A = -1`: log demand `-1 / q j` is negative at any positive price,
while supply `min (q j) 10` is positive, so clearing is impossible
and no joint equilibrium exists. -/
theorem log_exists_NEGATIVE :
    ¬ (∀ _j : Fin 2, 0 < (-1 : ℝ)) ∧
    ¬ ∃ q : Fin 2 → ℝ, MultiJoint (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (10 : ℝ)) (logDemand (fun _ : Fin 2 => (-1 : ℝ))) q := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨q, hj⟩
  have hpos := hj.price_pos 0
  have hclear : (-1 : ℝ) / q 0 = min (q 0) 10 := by
    have h := hj.clears 0
    simpa [logDemand, supplyAt] using h
  have hneg : (-1 : ℝ) / q 0 < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
  have hmin : 0 < min (q 0) 10 := lt_min hpos (by norm_num)
  linarith
end MultiIssueEquilibrium

#print axioms MultiIssueEquilibrium.zero_exists
#print axioms MultiIssueEquilibrium.multi_issue_exists
#print axioms MultiIssueEquilibrium.log_exists
#print axioms MultiIssueEquilibrium.example_two_issues
#print axioms MultiIssueEquilibrium.witness_log_exists
#print axioms MultiIssueEquilibrium.log_exists_NEGATIVE
