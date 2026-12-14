import Mathlib

/-! Stage 659 (draft): risk-neutral households (`δ = −1`) in the stage 517 step, with different beliefs.

Stage 517 covers CRRA `δ > −1` and lists risk neutrality as not covered. At `δ = −1` the log certainty equivalent of
stage 516 is `log` of EXPECTED wealth under the household's own beliefs, so household `k` with savings `B k > 0`
(517's consumption split is unchanged: `Val` is log-homogeneous) chooses holdings `z ≥ 0` of the issues `j ∈ J`
to maximise `log Σ_j v k j z_j` subject to `Σ_j q j z_j ≤ B k`, where `v k j = Σ_s π_k s R s j ≥ 0` is `k`'s
expected payoff per unit of issue `j`. Issues are in unit supply. This is a linear Fisher market.

(i)   `eg_exists`: the Eisenberg–Gale objective `F x = Σ_k B k log (Σ_j v k j x k j)` has a maximiser over feasible
      allocations (`x ≥ 0`, `Σ_k x k j ≤ 1`) at which every household's expected wealth is positive.
(ii)  `first_order`: at the maximiser, moving units of an issue between households, or adding unsold units, cannot
      raise `F` to first order (one-sided derivative argument, as in stage 655).
(iii) `equilibrium`: prices `q j = max_k B k v k j / u k` clear every market, every household spends exactly `B k`,
      and every household's holding maximises its expected wealth among affordable holdings.

So the step of stage 517 has an equilibrium also for risk-neutral households with different beliefs, provided every
household values some issue and every issue is valued by someone. Not claimed: uniqueness of prices (true for
Eisenberg–Gale, not formalised here); mixing risk-neutral with risk-averse households in one market.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace RiskNeutralStep

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Nonempty ι]

/-- Expected wealth of household `k` under allocation `x`. -/
def u (v : ι → J → ℝ) (x : ι → J → ℝ) (k : ι) : ℝ := ∑ j, v k j * x k j

/-- The Eisenberg–Gale objective. -/
def F (B : ι → ℝ) (v : ι → J → ℝ) (x : ι → J → ℝ) : ℝ := ∑ k, B k * Real.log (u v x k)

/-- Feasible allocations. -/
def Feas (x : ι → J → ℝ) : Prop := (∀ k j, 0 ≤ x k j) ∧ ∀ j, ∑ k, x k j ≤ 1

/-- A positive derivative at `0` contradicts maximality on a right neighbourhood. -/
lemma deriv_nonpos {g : ℝ → ℝ} {D ε₀ : ℝ} (hε₀ : 0 < ε₀) (hd : HasDerivAt g D 0)
    (hmax : ∀ ε ∈ Ioo (0 : ℝ) ε₀, g ε ≤ g 0) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  have hsl := hd.tendsto_slope_zero_right
  obtain ⟨z, hz, hzI⟩ := ((hsl.eventually (lt_mem_nhds hD)).and (Ioo_mem_nhdsGT hε₀)).exists
  simp only [zero_add, smul_eq_mul] at hz
  have := hmax z hzI
  have : z⁻¹ * (g z - g 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hzI.1.le) (by linarith)
  linarith

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
/-- The objective along a direction `d`. -/
lemma line_deriv (B : ι → ℝ) (v : ι → J → ℝ) {x d : ι → J → ℝ} (hu : ∀ k, 0 < u v x k) :
    HasDerivAt (fun ε : ℝ => F B v (x + ε • d)) (∑ k, B k * (u v d k / u v x k)) 0 := by
  have hlin : ∀ ε k, u v (x + ε • d) k = u v x k + ε * u v d k := fun ε k => by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun j _ => by ring
  have : (fun ε : ℝ => F B v (x + ε • d)) = fun ε : ℝ => ∑ k, B k * Real.log (u v x k + ε * u v d k) := by
    funext ε; simp only [F, hlin]
  rw [this]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (u v d k)).const_add (u v x k)).log
    (by simpa using (hu k).ne')
  simpa [div_eq_mul_inv] using h.const_mul (B k)

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
lemma u_cont (v : ι → J → ℝ) (k : ι) : Continuous fun y : ι → J → ℝ => u v y k :=
  continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp (continuous_apply k))

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
lemma u_le {v : ι → J → ℝ} (hv : ∀ k j, 0 ≤ v k j) {y : ι → J → ℝ} (hy : Feas y) (k : ι) :
    u v y k ≤ 1 + ∑ k, ∑ j, v k j := by
  have : u v y k ≤ ∑ j, v k j := sum_le_sum fun j _ => by
    have hyk : y k j ≤ 1 :=
      (single_le_sum (f := fun i => y i j) (fun i _ => hy.1 i j) (mem_univ k)).trans (hy.2 j)
    nlinarith [hv k j, hy.1 k j]
  have h2 : ∑ j, v k j ≤ ∑ k, ∑ j, v k j :=
    single_le_sum (f := fun k => ∑ j, v k j) (fun k _ => sum_nonneg fun j _ => hv k j) (mem_univ k)
  linarith

omit [DecidableEq J] in
/-- (i) An Eisenberg–Gale maximiser with positive expected wealth exists. -/
theorem eg_exists {B : ι → ℝ} (hB : ∀ k, 0 < B k) {v : ι → J → ℝ} (hv : ∀ k j, 0 ≤ v k j)
    (hval : ∀ k, ∃ j, 0 < v k j) :
    ∃ x, Feas x ∧ (∀ k, 0 < u v x k) ∧ ∀ y, Feas y → (∀ k, 0 < u v y k) → F B v y ≤ F B v x := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set x₀ : ι → J → ℝ := fun _ _ => 1 / n
  have hx₀ : Feas x₀ := ⟨fun _ _ => by positivity, fun j => by
    simp only [x₀, sum_const, card_univ, nsmul_eq_mul]; field_simp; rfl⟩
  have hu₀ : ∀ k, 0 < u v x₀ k := fun k => by
    obtain ⟨j, hj⟩ := hval k
    exact lt_of_lt_of_le (by positivity : 0 < v k j * (1 / n))
      (single_le_sum (f := fun j => v k j * (1 / n)) (fun j _ => by have := hv k j; positivity) (mem_univ j))
  set U : ℝ := 1 + ∑ k, ∑ j, v k j
  have hU1 : 1 ≤ U := by
    have := sum_nonneg fun k (_ : k ∈ Finset.univ) => sum_nonneg fun j (_ : j ∈ Finset.univ) => hv k j; linarith
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  set Bmin : ℝ := univ.inf' univ_nonempty B
  have hBmin : 0 < Bmin := (lt_inf'_iff _).2 fun k _ => hB k
  have hBk : ∀ k, Bmin ≤ B k := fun k => inf'_le _ (mem_univ k)
  set Btot : ℝ := ∑ k, B k
  set umin : ℝ := univ.inf' univ_nonempty (u v x₀)
  have humin : 0 < umin := (lt_inf'_iff _).2 fun k _ => hu₀ k
  set η : ℝ := min (min 1 umin) (Real.exp ((F B v x₀ - Btot * Real.log U - 1) / Bmin))
  have hη : 0 < η := lt_min (lt_min one_pos humin) (Real.exp_pos _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηu : ∀ k, η ≤ u v x₀ k := fun k => ((min_le_left _ _).trans (min_le_right _ _)).trans (inf'_le _ (mem_univ k))
  have hηlog : Bmin * Real.log η ≤ F B v x₀ - Btot * Real.log U - 1 := by
    have : Real.log η ≤ (F B v x₀ - Btot * Real.log U - 1) / Bmin := by
      rw [← Real.log_exp ((F B v x₀ - Btot * Real.log U - 1) / Bmin)]
      exact Real.log_le_log hη (min_le_right _ _)
    rw [le_div_iff₀ hBmin] at this; linarith
  -- feasible allocations with some `u k < η` are worse than `x₀`
  have hlow : ∀ y, Feas y → (∀ k, 0 < u v y k) → ∀ k, u v y k < η → F B v y < F B v x₀ := by
    intro y hy hpos k hk
    have hk1 : B k * Real.log (u v y k) ≤ Bmin * Real.log η := by
      have hl : Real.log (u v y k) < Real.log η := Real.log_lt_log (hpos k) hk
      have hl0 : Real.log η ≤ 0 := Real.log_nonpos hη.le hη1
      nlinarith [hBk k]
    have hrest : ∀ i, B i * Real.log (u v y i) ≤ B i * Real.log U := fun i =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i) (u_le hv hy i)) (hB i).le
    have hsum : F B v y ≤ B k * Real.log (u v y k) + (Btot * Real.log U - B k * Real.log U) := by
      unfold F
      rw [← add_sum_erase _ _ (mem_univ k)]
      have : ∑ i ∈ univ.erase k, B i * Real.log (u v y i) ≤ ∑ i ∈ univ.erase k, B i * Real.log U :=
        sum_le_sum fun i _ => hrest i
      have e : ∑ i ∈ univ.erase k, B i * Real.log U = Btot * Real.log U - B k * Real.log U := by
        have hB' : Btot = ∑ i, B i := rfl
        rw [hB', ← sum_mul, sum_erase_eq_sub (mem_univ k)]; ring
      linarith
    have : 0 ≤ B k * Real.log U := mul_nonneg (hB k).le hlogU
    linarith
  -- maximise on the compact set where every `u k ≥ η`
  set K : Set (ι → J → ℝ) := (⋂ k, ⋂ j, {y | 0 ≤ y k j}) ∩ (⋂ j, {y | ∑ k, y k j ≤ 1}) ∩
    ⋂ k, {y | η ≤ u v y k}
  have hKmem : ∀ y, y ∈ K ↔ Feas y ∧ ∀ k, η ≤ u v y k := fun y => by
    simp only [K, mem_inter_iff, mem_iInter, mem_ofPred_eq, Feas]
  have hKc : IsCompact K := by
    have hsub : K ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Icc (0 : ℝ) 1 := fun y hy k _ j _ => by
      have hy' := ((hKmem y).1 hy).1
      exact ⟨hy'.1 k j, (single_le_sum (f := fun i => y i j) (fun i _ => hy'.1 i j) (mem_univ k)).trans (hy'.2 j)⟩
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have hc1 : ∀ k j, Continuous fun y : ι → J → ℝ => y k j := fun k j =>
      (continuous_apply j).comp (continuous_apply k)
    refine ((isClosed_iInter fun k => isClosed_iInter fun j => isClosed_le continuous_const
      (hc1 k j)).inter (isClosed_iInter fun j => isClosed_le
      (continuous_finsetSum _ fun k _ => hc1 k j) continuous_const)).inter
      (isClosed_iInter fun k => isClosed_le continuous_const (u_cont v k))
  have hFc : ContinuousOn (F B v) K := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    exact (u_cont v k).continuousOn.log fun y hy => (hη.trans_le (((hKmem y).1 hy).2 k)).ne'
  obtain ⟨x, hxK, hmax⟩ := hKc.exists_isMaxOn ⟨x₀, (hKmem x₀).2 ⟨hx₀, hηu⟩⟩ hFc
  have hxK' := (hKmem x).1 hxK
  refine ⟨x, hxK'.1, fun k => hη.trans_le (hxK'.2 k), fun y hy hpos => ?_⟩
  by_cases hyK : ∀ k, η ≤ u v y k
  · exact hmax ((hKmem y).2 ⟨hy, hyK⟩)
  · push Not at hyK
    obtain ⟨k, hk⟩ := hyK
    exact (hlow y hy hpos k hk).le.trans (hmax ((hKmem x₀).2 ⟨hx₀, hηu⟩))

/-- Unit allocation of issue `j` to household `k`. -/
def e (k : ι) (j : J) : ι → J → ℝ := fun i l => if i = k ∧ l = j then 1 else 0

omit [Fintype ι] [Nonempty ι] in
lemma u_e (v : ι → J → ℝ) (k : ι) (j : J) (i : ι) : u v (e k j) i = if i = k then v k j else 0 := by
  unfold u e
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

variable {B : ι → ℝ} {v : ι → J → ℝ} {x : ι → J → ℝ}

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
/-- Maximality of `x` along a feasible direction for small steps. -/
lemma along {d : ι → J → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hu : ∀ k, 0 < u v x k)
    (hopt : ∀ y, Feas y → (∀ k, 0 < u v y k) → F B v y ≤ F B v x)
    (hfeas : ∀ ε ∈ Ioo (0 : ℝ) ε₀, Feas (x + ε • d) ∧ ∀ k, 0 < u v (x + ε • d) k) :
    ∑ k, B k * (u v d k / u v x k) ≤ 0 := by
  refine deriv_nonpos hε₀ (line_deriv B v hu) fun ε hε => ?_
  simp only [zero_smul, add_zero]
  exact hopt _ (hfeas ε hε).1 (hfeas ε hε).2

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
lemma u_add (v : ι → J → ℝ) (x d : ι → J → ℝ) (ε : ℝ) (k : ι) :
    u v (x + ε • d) k = u v x k + ε * u v d k := by
  simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by ring

/-- (ii a) Transfers: a holder of `j` has the highest weighted marginal value of `j`. -/
theorem transfer (_hB : ∀ k, 0 < B k) (hv : ∀ k j, 0 ≤ v k j) (hx : Feas x) (hu : ∀ k, 0 < u v x k)
    (hopt : ∀ y, Feas y → (∀ k, 0 < u v y k) → F B v y ≤ F B v x) {k k' : ι} {j : J}
    (hkj : 0 < x k j) : B k' * v k' j / u v x k' ≤ B k * v k j / u v x k := by
  by_cases hkk : k' = k
  · subst hkk; exact le_rfl
  set d := e k' j - e k j
  have hud : ∀ i, u v d i = (if i = k' then v k' j else 0) - (if i = k then v k j else 0) := fun i => by
    simp only [d, u, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [← u, ← u, u_e, u_e]
  set ε₀ := min (x k j) (univ.inf' univ_nonempty (fun i => u v x i / (1 + v k j)))
  have hε₀ : 0 < ε₀ := lt_min hkj ((lt_inf'_iff _).2 fun i _ => div_pos (hu i) (by linarith [hv k j]))
  have h := along (B := B) (d := d) hε₀ hu hopt fun ε hε => by
    refine ⟨⟨fun i l => ?_, fun l => ?_⟩, fun i => ?_⟩
    · show 0 ≤ x i l + ε * ((if i = k' ∧ l = j then (1:ℝ) else 0) - (if i = k ∧ l = j then (1:ℝ) else 0))
      have hxl := hx.1 i l
      have hε0 := hε.1
      have hεx : ε < x k j := hε.2.trans_le (min_le_left _ _)
      split_ifs with h1 h2 h2
      · nlinarith
      · nlinarith
      · obtain ⟨rfl, rfl⟩ := h2
        nlinarith
      · nlinarith
    · have : ∑ i, (x + ε • d) i l = ∑ i, x i l := by
        simp only [d, e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          sum_sub_distrib]
        by_cases hl : l = j
        · subst hl; simp [sum_ite_eq']
        · simp [hl]
      rw [this]; exact hx.2 l
    · rw [u_add, hud]
      have hεi : ε * (1 + v k j) < u v x i := by
        have := hε.2.trans_le ((min_le_right _ _).trans (inf'_le _ (mem_univ i)))
        rwa [lt_div_iff₀ (by linarith [hv k j])] at this
      split_ifs <;> nlinarith [hv k' j, hv k j, hu i, hε.1]
  rw [sum_eq_add_of_mem k' k (mem_univ _) (mem_univ _) hkk fun i _ hi => by
    rw [hud, ite_eq_right hi.1, ite_eq_right hi.2]; simp] at h
  rw [hud, hud] at h
  simp only [ite_eq_right hkk, ite_eq_right (Ne.symm hkk), sub_zero, zero_sub, ite_true] at h
  rw [neg_div, mul_neg] at h
  have e1 : B k' * v k' j / u v x k' = B k' * (v k' j / u v x k') := by ring
  have e2 : B k * v k j / u v x k = B k * (v k j / u v x k) := by ring
  have e3 : B k * (-v k j / u v x k) = -(B k * (v k j / u v x k)) := by ring
  rw [e1, e2]; linarith

omit [Nonempty ι] in
/-- (ii b) Unsold units: an issue with spare supply is valued by nobody. -/
theorem unsold (hB : ∀ k, 0 < B k) (hv : ∀ k j, 0 ≤ v k j) (hx : Feas x) (hu : ∀ k, 0 < u v x k)
    (hopt : ∀ y, Feas y → (∀ k, 0 < u v y k) → F B v y ≤ F B v x) {j : J} (hj : ∑ k, x k j < 1)
    (k : ι) : v k j = 0 := by
  have h := along (B := B) (d := e k j) (sub_pos.2 hj) hu hopt fun ε hε => by
    refine ⟨⟨fun i l => ?_, fun l => ?_⟩, fun i => ?_⟩
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> nlinarith [hx.1 i l, hε.1]
    · show ∑ i, (x i l + ε * (if i = k ∧ l = j then (1:ℝ) else 0)) ≤ 1
      rw [sum_add_distrib]
      by_cases hl : l = j
      · have : ∑ i, ε * (if i = k ∧ l = j then (1:ℝ) else 0) = ε := by simp [hl]
        rw [this, hl]; linarith [hε.2]
      · have : ∑ i, ε * (if i = k ∧ l = j then (1:ℝ) else 0) = 0 := by simp [hl]
        rw [this, add_zero]; exact hx.2 l
    · rw [u_add, u_e]; split_ifs <;> nlinarith [hv k j, hu i, hε.1]
  simp only [u_e] at h
  rw [sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)] at h
  simp only at h
  have : 0 ≤ B k * (v k j / u v x k) := mul_nonneg (hB k).le (div_nonneg (hv k j) (hu k).le)
  have h0 : B k * (v k j / u v x k) = 0 := le_antisymm h this
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (hB k).ne'
  · rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (hu k).ne'

/-- Equilibrium prices. -/
def q (B : ι → ℝ) (v : ι → J → ℝ) (x : ι → J → ℝ) (j : J) : ℝ :=
  univ.sup' univ_nonempty fun k => B k * v k j / u v x k

/-- (iii) The Fisher-market equilibrium. -/
theorem equilibrium {B : ι → ℝ} (hB : ∀ k, 0 < B k) {v : ι → J → ℝ} (hv : ∀ k j, 0 ≤ v k j)
    (hval : ∀ k, ∃ j, 0 < v k j) (hvalued : ∀ j, ∃ k, 0 < v k j) :
    ∃ x, Feas x ∧ (∀ j, ∑ k, x k j = 1) ∧ (∀ j, 0 < q B v x j) ∧
      (∀ k, ∑ j, q B v x j * x k j = B k) ∧
      ∀ k (z : J → ℝ), (∀ j, 0 ≤ z j) → ∑ j, q B v x j * z j ≤ B k →
        ∑ j, v k j * z j ≤ u v x k := by
  obtain ⟨x, hx, hu, hopt⟩ := eg_exists hB hv hval
  have hclear : ∀ j, ∑ k, x k j = 1 := fun j => by
    by_contra hne
    obtain ⟨k, hk⟩ := hvalued j
    have := unsold hB hv hx hu hopt (lt_of_le_of_ne (hx.2 j) hne) k
    linarith
  have hqpos : ∀ j, 0 < q B v x j := fun j => by
    obtain ⟨k, hk⟩ := hvalued j
    exact (div_pos (mul_pos (hB k) hk) (hu k)).trans_le (le_sup' (fun k => B k * v k j / u v x k) (mem_univ k))
  have hqeq : ∀ k j, 0 < x k j → q B v x j = B k * v k j / u v x k := fun k j hkj =>
    le_antisymm (sup'_le _ _ fun k' _ => transfer hB hv hx hu hopt hkj)
      (le_sup' (fun k => B k * v k j / u v x k) (mem_univ k))
  refine ⟨x, hx, hclear, hqpos, fun k => ?_, fun k z hz hbud => ?_⟩
  · have : ∀ j, q B v x j * x k j = B k * (v k j * x k j) / u v x k := fun j => by
      rcases (hx.1 k j).lt_or_eq with h | h
      · rw [hqeq k j h]; ring
      · rw [← h]; simp
    simp only [this, ← sum_div, ← mul_sum]
    rw [show ∑ j, v k j * x k j = u v x k from rfl]
    field_simp [(hu k).ne']
  · have hle : ∀ j, v k j ≤ u v x k / B k * q B v x j := fun j => by
      have := le_sup' (fun k => B k * v k j / u v x k) (mem_univ k)
      rw [div_mul_eq_mul_div, le_div_iff₀ (hB k)]
      have h2 := (div_le_iff₀ (hu k)).1 this
      change B k * v k j ≤ q B v x j * u v x k at h2
      linarith
    calc ∑ j, v k j * z j ≤ ∑ j, u v x k / B k * q B v x j * z j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hz j)
      _ = u v x k / B k * ∑ j, q B v x j * z j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ u v x k / B k * B k := mul_le_mul_of_nonneg_left hbud (div_nonneg (hu k).le (hB k).le)
      _ = u v x k := by field_simp [(hB k).ne']

end RiskNeutralStep

end

#print axioms RiskNeutralStep.eg_exists
#print axioms RiskNeutralStep.equilibrium
