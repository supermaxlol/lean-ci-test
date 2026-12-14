import RiskNeutralStep

/-! Stage 661 (draft): one market with risk-neutral and risk-averse households together (659's open item).

Household `k` spends savings `B k > 0` on holdings `z : J → ℝ`, `z ≥ 0`, of issues in unit supply, and values them by
`log (M k z)`, where `M k` is ANY certainty equivalent that is continuous, nonnegative, concave (via supergradients
`g k z`) and homogeneous of degree one on holdings. Both cases in the programme are of this kind:
- risk neutral (659): `M k z = Σ_j v k j z_j`;
- CRRA `δ > −1` (517, 660): `M k z = (Σ_s π_k s (R z)_s^{−δ})^{−1/δ}`, concave by 660 `M_concave`, homogeneous by
  660 `M_smul`.
So households with different risk attitudes AND different beliefs meet in the same market.

(i)   `euler`: homogeneity gives `Σ_j g k z j z_j = M k z`.
(ii)  `eg_exists`: the Eisenberg–Gale objective `Σ_k B k log M k (x k)` has a maximiser with every `M k (x k) > 0`.
(iii) `transfer`, `unsold`: first-order conditions at the maximiser.
(iv)  `equilibrium`: prices `q j = max_k B k g k (x k) j / M k (x k)` clear every market, every budget binds, and every
      household's holding maximises its certainty equivalent among affordable holdings (supergradient + Euler).

Hypotheses are abstract (continuity, supergradient, directional derivative at points with positive value); for the
CRRA certainty equivalent they hold where state wealth is positive (on paper; with risk aversion at least one this is
automatic at positive value, below one it needs the usual Inada argument). Not claimed: price uniqueness.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace MixedFisher

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Nonempty ι]

/-- Nonnegative holdings. -/
def C : Set (J → ℝ) := {z | ∀ j, 0 ≤ z j}

/-- The assumptions on the certainty equivalents. -/
structure CE (M : ι → (J → ℝ) → ℝ) (g : ι → (J → ℝ) → J → ℝ) : Prop where
  cont : ∀ k, ContinuousOn (M k) C
  nonneg : ∀ k z, z ∈ C → 0 ≤ M k z
  hom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z
  sup : ∀ k z, z ∈ C → 0 < M k z → ∀ z' ∈ C, M k z' ≤ M k z + ∑ j, g k z j * (z' j - z j)
  deriv : ∀ k z, z ∈ C → 0 < M k z → ∀ d : J → ℝ,
    HasDerivAt (fun ε : ℝ => M k (z + ε • d)) (∑ j, g k z j * d j) 0
  gnn : ∀ k z j, z ∈ C → 0 < M k z → 0 ≤ g k z j
  one : ∀ k, 0 < M k (fun _ => 1)

variable {M : ι → (J → ℝ) → ℝ} {g : ι → (J → ℝ) → J → ℝ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
/-- (i) Euler's identity. -/
theorem euler (hM : CE M g) {k : ι} {z : J → ℝ} (hz : z ∈ C) (hpos : 0 < M k z) :
    ∑ j, g k z j * z j = M k z := by
  have h1 := hM.deriv k z hz hpos z
  have h2 : HasDerivAt (fun ε : ℝ => (1 + ε) * M k z) (M k z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (M k z)
  have heq : (fun ε : ℝ => M k (z + ε • z)) =ᶠ[𝓝 0] fun ε => (1 + ε) * M k z := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with ε hε
    rw [show z + ε • z = (1 + ε) • z by rw [add_smul, one_smul]]
    exact hM.hom k z (1 + ε) hz (by linarith [show (-1 : ℝ) < ε from hε])
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- Feasible allocations. -/
def Feas (x : ι → J → ℝ) : Prop := (∀ k, x k ∈ C) ∧ ∀ j, ∑ k, x k j ≤ 1

/-- Eisenberg–Gale objective. -/
def F (B : ι → ℝ) (M : ι → (J → ℝ) → ℝ) (x : ι → J → ℝ) : ℝ := ∑ k, B k * Real.log (M k (x k))

omit [Fintype J] [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
lemma feas_le {x : ι → J → ℝ} (hx : Feas x) (k : ι) (j : J) : x k j ≤ 1 :=
  (single_le_sum (f := fun i => x i j) (fun i _ => hx.1 i j) (Finset.mem_univ k)).trans (hx.2 j)

omit [Fintype J] [DecidableEq J] in
/-- (ii) An Eisenberg–Gale maximiser with positive values exists (uses only continuity, homogeneity and `M k 1 > 0`). -/
theorem eg_exists_of (hcont : ∀ k, ContinuousOn (M k) C)
    (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z) (hone : ∀ k, 0 < M k (fun _ => 1))
    {B : ι → ℝ} (hB : ∀ k, 0 < B k) :
    ∃ x, Feas x ∧ (∀ k, 0 < M k (x k)) ∧ ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set x₀ : ι → J → ℝ := fun _ => (1 / n) • fun _ => 1
  have hC1 : (fun _ => (1 : ℝ)) ∈ (C : Set (J → ℝ)) := fun _ => zero_le_one
  have hx₀ : Feas x₀ := ⟨fun k j => by simp [x₀]; positivity, fun j => by
    simp only [x₀, Pi.smul_apply, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_one_div_cancel hn.ne']⟩
  have hu₀ : ∀ k, 0 < M k (x₀ k) := fun k => by
    simp only [x₀]; rw [hhom k _ _ hC1 (by positivity)]; exact mul_pos (by positivity) (hone k)
  -- the feasible set is compact
  set Kf : Set (ι → J → ℝ) := {y | Feas y}
  have hKf : IsCompact Kf := by
    have hsub : Kf ⊆ Set.pi univ fun _ => Set.pi univ fun _ => Icc (0 : ℝ) 1 := fun y hy k _ j _ =>
      ⟨hy.1 k j, feas_le hy k j⟩
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have : Kf = (⋂ k, ⋂ j, {y : ι → J → ℝ | 0 ≤ y k j}) ∩ ⋂ j, {y | ∑ k, y k j ≤ 1} := by
      ext y; simp [Kf, Feas, C]
    rw [this]
    exact (isClosed_iInter fun k => isClosed_iInter fun j => isClosed_le continuous_const
      (continuous_apply_apply k j)).inter (isClosed_iInter fun j => isClosed_le
      (continuous_finsetSum _ fun k _ => continuous_apply_apply k j) continuous_const)
  have hMc : ∀ k, ContinuousOn (fun y : ι → J → ℝ => M k (y k)) Kf := fun k =>
    (hcont k).comp (continuous_apply k).continuousOn fun y hy => hy.1 k
  -- an upper bound `U ≥ 1` on every value
  have hU : ∃ U : ℝ, 1 ≤ U ∧ ∀ y ∈ Kf, ∀ k, M k (y k) ≤ U := by
    have : ∀ k, ∃ Uk, ∀ y ∈ Kf, M k (y k) ≤ Uk := fun k => by
      obtain ⟨y, -, hy⟩ := hKf.exists_isMaxOn ⟨x₀, hx₀⟩ (hMc k)
      exact ⟨_, fun z hz => hy hz⟩
    choose Uk hUk using this
    exact ⟨1 + ∑ k, |Uk k|, by linarith [sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (Uk k)],
      fun y hy k => (hUk k y hy).trans ((le_abs_self _).trans (by
        linarith [single_le_sum (f := fun k => |Uk k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)]))⟩
  obtain ⟨U, hU1, hUb⟩ := hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  set Bmin : ℝ := univ.inf' univ_nonempty B
  have hBmin : 0 < Bmin := (lt_inf'_iff _).2 fun k _ => hB k
  have hBk : ∀ k, Bmin ≤ B k := fun k => inf'_le _ (Finset.mem_univ k)
  set Btot : ℝ := ∑ k, B k
  set umin : ℝ := univ.inf' univ_nonempty fun k => M k (x₀ k)
  have humin : 0 < umin := (lt_inf'_iff _).2 fun k _ => hu₀ k
  set η : ℝ := min (min 1 umin) (Real.exp ((F B M x₀ - Btot * Real.log U - 1) / Bmin))
  have hη : 0 < η := lt_min (lt_min one_pos humin) (Real.exp_pos _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηu : ∀ k, η ≤ M k (x₀ k) := fun k =>
    ((min_le_left _ _).trans (min_le_right _ _)).trans (inf'_le (fun k => M k (x₀ k)) (Finset.mem_univ k))
  have hηlog : Bmin * Real.log η ≤ F B M x₀ - Btot * Real.log U - 1 := by
    have : Real.log η ≤ (F B M x₀ - Btot * Real.log U - 1) / Bmin := by
      rw [← Real.log_exp ((F B M x₀ - Btot * Real.log U - 1) / Bmin)]
      exact Real.log_le_log hη (min_le_right _ _)
    rw [le_div_iff₀ hBmin] at this; linarith
  have hlow : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → ∀ k, M k (y k) < η → F B M y < F B M x₀ := by
    intro y hy hpos k hk
    have hk1 : B k * Real.log (M k (y k)) ≤ Bmin * Real.log η := by
      have hl : Real.log (M k (y k)) < Real.log η := Real.log_lt_log (hpos k) hk
      have hl0 : Real.log η ≤ 0 := Real.log_nonpos hη.le hη1
      nlinarith [hBk k]
    have hrest : ∀ i ∈ univ.erase k, B i * Real.log (M i (y i)) ≤ B i * Real.log U := fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i) (hUb y hy i)) (hB i).le
    have hs1 := sum_le_sum hrest
    have hsplit : F B M y = B k * Real.log (M k (y k)) + ∑ i ∈ univ.erase k, B i * Real.log (M i (y i)) :=
      (add_sum_erase _ _ (Finset.mem_univ k)).symm
    have hsplitU : Btot * Real.log U = B k * Real.log U + ∑ i ∈ univ.erase k, B i * Real.log U := by
      simp only [Btot, sum_mul]; exact (add_sum_erase _ _ (Finset.mem_univ k)).symm
    have : 0 ≤ B k * Real.log U := mul_nonneg (hB k).le hlogU
    linarith
  set K : Set (ι → J → ℝ) := Kf ∩ ⋂ k, {y | η ≤ M k (y k)}
  have hKc : IsCompact K := by
    refine hKf.of_isClosed_subset ?_ inter_subset_left
    have hcl : IsClosed (⋂ k, Kf ∩ (fun y : ι → J → ℝ => M k (y k)) ⁻¹' Ici η) :=
      isClosed_iInter fun k => (hMc k).preimage_isClosed_of_isClosed hKf.isClosed isClosed_Ici
    have heq : K = ⋂ k, Kf ∩ (fun y : ι → J → ℝ => M k (y k)) ⁻¹' Ici η := by
      ext y
      simp only [K, mem_inter_iff, mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
      exact ⟨fun h k => ⟨h.1, h.2 k⟩, fun h => ⟨(h (Classical.arbitrary ι)).1, fun k => (h k).2⟩⟩
    rw [heq]; exact hcl
  have hFc : ContinuousOn (F B M) K := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    exact ((hMc k).mono inter_subset_left).log fun y hy =>
      (hη.trans_le (mem_iInter.1 hy.2 k)).ne'
  have hx₀K : x₀ ∈ K := ⟨hx₀, mem_iInter.2 hηu⟩
  obtain ⟨x, hxK, hmax⟩ := hKc.exists_isMaxOn ⟨x₀, hx₀K⟩ hFc
  refine ⟨x, hxK.1, fun k => hη.trans_le (mem_iInter.1 hxK.2 k), fun y hy hpos => ?_⟩
  by_cases hyK : ∀ k, η ≤ M k (y k)
  · exact hmax ⟨hy, mem_iInter.2 hyK⟩
  · push Not at hyK
    obtain ⟨k, hk⟩ := hyK
    exact (hlow y hy hpos k hk).le.trans (hmax hx₀K)

omit [DecidableEq J] in
/-- (ii) for the `CE` structure. -/
theorem eg_exists (hM : CE M g) {B : ι → ℝ} (hB : ∀ k, 0 < B k) :
    ∃ x, Feas x ∧ (∀ k, 0 < M k (x k)) ∧ ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x :=
  eg_exists_of hM.cont hM.hom hM.one hB

/-- Positive derivative contradicts maximality on a right neighbourhood. -/
lemma deriv_nonpos {φ : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt φ D 0) (hmax : ∀ᶠ ε in 𝓝[>] 0, φ ε ≤ φ 0) :
    D ≤ 0 := by
  by_contra hD
  push Not at hD
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1 hd.hasDerivWithinAt
  obtain ⟨z, hz, hzm, hzp⟩ := ((hsl.eventually (lt_mem_nhds hD)).and
    (hmax.and self_mem_nhdsWithin)).exists
  rw [slope_def_field, sub_zero] at hz
  have : (φ z - φ 0) / z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hzp)
  linarith

variable {B : ι → ℝ} {x : ι → J → ℝ}

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
/-- The objective along a direction moves only through the households whose holdings move. -/
lemma line_deriv (hM : CE M g) (hx : Feas x) (hu : ∀ k, 0 < M k (x k)) (d : ι → J → ℝ) :
    HasDerivAt (fun ε : ℝ => F B M (x + ε • d)) (∑ k, B k * ((∑ j, g k (x k) j * d k j) / M k (x k))) 0 := by
  unfold F
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hM.deriv k (x k) (hx.1 k) (hu k) (d k)).log (by simpa using (hu k).ne')
  have h' : HasDerivAt (fun ε : ℝ => M k ((x + ε • d) k)) (∑ j, g k (x k) j * d k j) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply] using hM.deriv k (x k) (hx.1 k) (hu k) (d k)
  simpa [div_eq_mul_inv] using (h'.log (by simpa using (hu k).ne')).const_mul (B k)

omit [DecidableEq ι] [DecidableEq J] [Nonempty ι] in
/-- Values stay positive for small steps. -/
lemma pos_near (hM : CE M g) (hx : Feas x) (hu : ∀ k, 0 < M k (x k)) (d : ι → J → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, 0 < M k ((x + ε • d) k) := by
  refine eventually_all.2 fun k => ?_
  have hc := (hM.deriv k (x k) (hx.1 k) (hu k) (d k)).continuousAt
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < M k (x k + ε • d k) :=
    hc.eventually (lt_mem_nhds (by simpa using hu k))
  simpa [Pi.add_apply, Pi.smul_apply] using this

/-- Unit allocation. -/
def e (k : ι) (j : J) : ι → J → ℝ := fun i l => if i = k ∧ l = j then 1 else 0

omit [Nonempty ι] in
/-- (iii a) A holder of `j` has the highest weighted marginal value of `j`. -/
theorem transfer (hM : CE M g) (_hB : ∀ k, 0 < B k) (hx : Feas x) (hu : ∀ k, 0 < M k (x k))
    (hopt : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x) {k k' : ι} {j : J}
    (hkj : 0 < x k j) : B k' * g k' (x k') j / M k' (x k') ≤ B k * g k (x k) j / M k (x k) := by
  by_cases hkk : k' = k
  · subst hkk; exact le_rfl
  set d := e k' j - e k j
  have hfe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Feas (x + ε • d) := by
    filter_upwards [Ioo_mem_nhdsGT hkj] with ε hε
    refine ⟨fun i l => ?_, fun l => ?_⟩
    · show 0 ≤ x i l + ε * (e k' j i l - e k j i l)
      have hε0 := hε.1
      unfold e
      by_cases h1 : i = k' ∧ l = j <;> by_cases h2 : i = k ∧ l = j
      · exact absurd (h1.1.symm.trans h2.1) hkk
      · rw [ite_eq_left h1, ite_eq_right h2]; nlinarith [hx.1 i l]
      · rw [ite_eq_right h1, ite_eq_left h2]; obtain ⟨rfl, rfl⟩ := h2; linarith [hε.2]
      · rw [ite_eq_right h1, ite_eq_right h2]; nlinarith [hx.1 i l]
    · have : ∑ i, (x + ε • d) i l = ∑ i, x i l := by
        simp only [d, e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
          sum_sub_distrib]
        by_cases hl : l = j
        · subst hl; simp [sum_ite_eq']
        · simp [hl]
      rw [this]; exact hx.2 l
  have h := deriv_nonpos (line_deriv (B := B) hM hx hu d) (by
    filter_upwards [hfe, nhdsWithin_le_nhds (pos_near hM hx hu d)] with ε h1 h2
    simpa using hopt _ h1 h2)
  have hdk : ∀ i, ∑ l, g i (x i) l * d i l =
      (if i = k' then g k' (x k') j else 0) - (if i = k then g k (x k) j else 0) := fun i => by
    have he : ∀ k0, ∑ l, g i (x i) l * e k0 j i l = if i = k0 then g k0 (x k0) j else 0 := fun k0 => by
      by_cases hi : i = k0
      · subst hi; simp [e]
      · simp [e, hi]
    show ∑ l, g i (x i) l * (e k' j - e k j) i l = _
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, he]
  have hsum : ∑ i, B i * ((∑ l, g i (x i) l * d i l) / M i (x i)) =
      B k' * g k' (x k') j / M k' (x k') - B k * g k (x k) j / M k (x k) := by
    simp only [hdk, sub_div, mul_sub, sum_sub_distrib, ite_div, zero_div, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsum] at h
  linarith

omit [Nonempty ι] in
/-- (iii b) An issue with spare supply has zero marginal value for everyone. -/
theorem unsold (hM : CE M g) (hB : ∀ k, 0 < B k) (hx : Feas x) (hu : ∀ k, 0 < M k (x k))
    (hopt : ∀ y, Feas y → (∀ k, 0 < M k (y k)) → F B M y ≤ F B M x) {j : J} (hj : ∑ k, x k j < 1)
    (k : ι) : g k (x k) j = 0 := by
  have hfe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Feas (x + ε • e k j) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hj)] with ε hε
    refine ⟨fun i l => ?_, fun l => ?_⟩
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> nlinarith [hx.1 i l, hε.1]
    · simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib]
      by_cases hl : l = j
      · subst hl; simp only [and_true, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
        linarith [hε.2]
      · simp only [hl, and_false, ite_false, mul_zero, sum_const_zero, add_zero]; exact hx.2 l
  have h := deriv_nonpos (line_deriv (B := B) hM hx hu (e k j)) (by
    filter_upwards [hfe, nhdsWithin_le_nhds (pos_near hM hx hu (e k j))] with ε h1 h2
    simpa using hopt _ h1 h2)
  have hdk : ∀ i, ∑ l, g i (x i) l * e k j i l = if i = k then g k (x k) j else 0 := fun i => by
    by_cases hi : i = k
    · subst hi; simp [e]
    · simp [e, hi]
  simp only [hdk, mul_ite, mul_zero, ite_div, zero_div, sum_ite_eq', Finset.mem_univ, ite_true] at h
  have h0 : 0 ≤ B k * (g k (x k) j / M k (x k)) :=
    mul_nonneg (hB k).le (div_nonneg (hM.gnn k _ j (hx.1 k) (hu k)) (hu k).le)
  have : B k * (g k (x k) j / M k (x k)) = 0 := le_antisymm (by simpa [mul_div_assoc] using h) h0
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (hB k).ne'
  · rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (hu k).ne'

/-- Equilibrium prices. -/
def q (B : ι → ℝ) (M : ι → (J → ℝ) → ℝ) (g : ι → (J → ℝ) → J → ℝ) (x : ι → J → ℝ) (j : J) : ℝ :=
  univ.sup' univ_nonempty fun k => B k * g k (x k) j / M k (x k)

/-- (iv) The equilibrium of the mixed market. -/
theorem equilibrium (hM : CE M g) (hB : ∀ k, 0 < B k)
    (hvalued : ∀ j, ∀ x : ι → J → ℝ, Feas x → (∀ k, 0 < M k (x k)) → ∃ k, 0 < g k (x k) j) :
    ∃ x, Feas x ∧ (∀ j, ∑ k, x k j = 1) ∧ (∀ j, 0 < q B M g x j) ∧
      (∀ k, ∑ j, q B M g x j * x k j = B k) ∧
      ∀ k, ∀ z ∈ C, ∑ j, q B M g x j * z j ≤ B k → M k z ≤ M k (x k) := by
  obtain ⟨x, hx, hu, hopt⟩ := eg_exists hM hB
  have hclear : ∀ j, ∑ k, x k j = 1 := fun j => by
    by_contra hne
    obtain ⟨k, hk⟩ := hvalued j x hx hu
    have := unsold hM hB hx hu hopt (lt_of_le_of_ne (hx.2 j) hne) k
    linarith
  have hqpos : ∀ j, 0 < q B M g x j := fun j => by
    obtain ⟨k, hk⟩ := hvalued j x hx hu
    exact (div_pos (mul_pos (hB k) hk) (hu k)).trans_le
      (le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k))
  have hqeq : ∀ k j, 0 < x k j → q B M g x j = B k * g k (x k) j / M k (x k) := fun k j hkj =>
    le_antisymm (sup'_le _ _ fun k' _ => transfer hM hB hx hu hopt hkj)
      (le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k))
  have hle : ∀ k j, g k (x k) j ≤ M k (x k) / B k * q B M g x j := fun k j => by
    have := le_sup' (fun k => B k * g k (x k) j / M k (x k)) (Finset.mem_univ k)
    change B k * g k (x k) j / M k (x k) ≤ q B M g x j at this
    rw [div_le_iff₀ (hu k)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (hB k)]
    linarith
  refine ⟨x, hx, hclear, hqpos, fun k => ?_, fun k z hz hbud => ?_⟩
  · have : ∀ j, q B M g x j * x k j = B k / M k (x k) * (g k (x k) j * x k j) := fun j => by
      rcases (hx.1 k j).lt_or_eq with h | h
      · rw [hqeq k j h]; ring
      · rw [← h]; simp
    simp only [this, ← mul_sum, euler hM (hx.1 k) (hu k)]
    field_simp [(hu k).ne']
  · have hs := hM.sup k (x k) (hx.1 k) (hu k) z hz
    have he := euler hM (hx.1 k) (hu k)
    have hgz : ∑ j, g k (x k) j * (z j - x k j) = ∑ j, g k (x k) j * z j - M k (x k) := by
      rw [← he, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    have hgz2 : ∑ j, g k (x k) j * z j ≤ M k (x k) / B k * ∑ j, q B M g x j * z j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_right (hle k j) (hz j)
        linarith [show M k (x k) / B k * q B M g x j * z j = M k (x k) / B k * (q B M g x j * z j) by ring]
    have hfin : M k (x k) / B k * ∑ j, q B M g x j * z j ≤ M k (x k) := by
      calc M k (x k) / B k * ∑ j, q B M g x j * z j ≤ M k (x k) / B k * B k :=
            mul_le_mul_of_nonneg_left hbud (div_nonneg (hu k).le (hB k).le)
        _ = M k (x k) := by field_simp [(hB k).ne']
    linarith

end MixedFisher

end

#print axioms MixedFisher.euler
#print axioms MixedFisher.equilibrium
