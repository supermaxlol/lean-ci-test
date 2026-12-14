import Mathlib

/-! Stage 564 (draft): uniqueness survives small issuance (the abstract steps of open-problems finding 52).

Gap B asks for path uniqueness with issuance (`g > 0`) and households of different patience. Stage 397 proves
uniqueness without issuance (`e = 0`) for any patience. Finding 52 (paper) extends this to small issuance by a
perturbation argument. Here its general steps are machine-checked, for any equilibrium system `Φ (x, e) = 0` with `x`
the path and `e ≥ 0` the issuance level:

(i) `local_unique`: if `Φ` is strictly differentiable at `(ρ, 0)` and its derivative in `x` is bounded below
    (`c ‖v‖ ≤ ‖Φ' (v, 0)‖`, i.e. the linearised system has only the zero solution), then near `(ρ, 0)` two solutions
    with the same `e` coincide.
(ii) `small_unique`: if moreover `Φ` is continuous, all solutions with `e ∈ [0, 1]` lie in a fixed compact set, and
     `ρ` is the only solution at `e = 0`, then there is `ē > 0` such that the solution is unique for every `e < ē`.
(iii) `gronwall`: the discrete Gronwall bound used to build the compact set (`y t ≤ 1 + A ∑_{j<t} y j` implies
      `y t ≤ (1 + A)^t`).

Status: (i)–(iii) PROVED. The model-specific inputs are later stages: the box (565 `lower_box`, 569 `box`),
the reduction of stage 364 to the cohort form (568–569) and the derivative with its lower bound (566, 570). Not yet
done: the household-to-class merge and a version of (ii) on the open positive region (Lean's `x/0 = 0` makes the
model map discontinuous where a tail vanishes). The threshold `ē` is not computed, and the general issuance case (all
`e`) is untouched. -/
noncomputable section
open Filter Topology Set

namespace SmallIssuance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- (i) Local uniqueness from a nondegenerate linearisation. -/
theorem local_unique {Φ : E × ℝ → F} {Φ' : E × ℝ →L[ℝ] F} {ρ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (ρ, 0)) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖) :
    ∃ δ > 0, ∀ x y : E, ∀ e : ℝ, dist (x, e) (ρ, (0 : ℝ)) < δ → dist (y, e) (ρ, (0 : ℝ)) < δ →
      Φ (x, e) = Φ (y, e) → x = y := by
  have h := hΦ.isLittleO.def (half_pos hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun x y e hx hy hxy => ?_⟩
  have hd : dist (((x, e), (y, e)) : (E × ℝ) × (E × ℝ)) ((ρ, 0), (ρ, 0)) < δ := by
    rw [Prod.dist_eq]; exact max_lt hx hy
  have h1 := hball hd
  simp only [hxy, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk] at h1
  have hn : ‖((x - y, (0 : ℝ)) : E × ℝ)‖ = ‖x - y‖ := by simp [Prod.norm_def]
  rw [hn] at h1
  have h2 := hA (x - y)
  have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- (ii) Compactness turns local uniqueness at `e = 0` into uniqueness for all small `e`. -/
theorem small_unique {Φ : E × ℝ → F} (hc : Continuous Φ) {K : Set E} (hK : IsCompact K) {ρ : E}
    (hsol : ∀ x e, e ∈ Icc (0 : ℝ) 1 → Φ (x, e) = 0 → x ∈ K) (h0 : ∀ x, Φ (x, 0) = 0 → x = ρ)
    {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ x y : E, ∀ e : ℝ, dist (x, e) (ρ, (0 : ℝ)) < δ → dist (y, e) (ρ, (0 : ℝ)) < δ →
      Φ (x, e) = Φ (y, e) → x = y) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x y, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  let C : Set (E × ℝ) := (K ×ˢ Icc 0 1) ∩ {p | Φ p = 0} ∩ (Metric.ball (ρ, 0) δ)ᶜ
  have hC : IsCompact C :=
    ((hK.prod isCompact_Icc).inter_right (isClosed_eq hc continuous_const)).inter_right
      Metric.isOpen_ball.isClosed_compl
  have hpos : ∀ p ∈ C, 0 < p.2 := by
    rintro ⟨x, e⟩ ⟨⟨⟨_, he⟩, hz⟩, hb⟩
    rcases eq_or_lt_of_le he.1 with h | h
    · exfalso
      subst h
      have hx : x = ρ := h0 x hz
      rw [hx] at hb
      exact hb (Metric.mem_ball_self hδ)
    · exact h
  have key : ∃ ē > 0, ∀ p ∈ C, ē ≤ p.2 := by
    by_cases hne : C.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨p.2, hpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨ē0, hē0, hC'⟩ := key
  refine ⟨min ē0 1, lt_min hē0 one_pos, fun e he0 he x y hx hy => ?_⟩
  have heI : e ∈ Icc (0 : ℝ) 1 := ⟨he0, (lt_of_lt_of_le he (min_le_right _ _)).le⟩
  have inball : ∀ z, Φ (z, e) = 0 → dist (z, e) (ρ, (0 : ℝ)) < δ := fun z hz => by
    by_contra hnot
    have hm : (z, e) ∈ C := ⟨⟨⟨hsol z e heI hz, heI⟩, hz⟩, by simpa [Metric.mem_ball] using hnot⟩
    have := hC' _ hm
    simp only at this
    linarith [min_le_left ē0 1]
  exact hloc x y e (inball x hx) (inball y hy) (by rw [hx, hy])

/-- (i) + (ii): uniqueness for small issuance. -/
theorem unique_small_issuance {Φ : E × ℝ → F} {Φ' : E × ℝ →L[ℝ] F} {ρ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (ρ, 0)) {c : ℝ} (hc0 : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖) (hc : Continuous Φ) {K : Set E} (hK : IsCompact K)
    (hsol : ∀ x e, e ∈ Icc (0 : ℝ) 1 → Φ (x, e) = 0 → x ∈ K) (h0 : ∀ x, Φ (x, 0) = 0 → x = ρ) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x y, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  obtain ⟨δ, hδ, hloc⟩ := local_unique hΦ hc0 hA
  exact small_unique hc hK hsol h0 hδ hloc

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- (ii') As (ii), but `Φ` need only be continuous on `K × [0,1]` (stage 572). This is the form used for the
cohort model: `K` is the closed box of stage 569, inside the open positive region where `Φ` is smooth, so the
`x / 0 = 0` convention never enters. -/
theorem small_unique_on {Φ : E × ℝ → F} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn Φ (K ×ˢ Icc (0 : ℝ) 1)) {ρ : E}
    (hsol : ∀ x e, e ∈ Icc (0 : ℝ) 1 → Φ (x, e) = 0 → x ∈ K) (h0 : ∀ x, Φ (x, 0) = 0 → x = ρ)
    {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ x y : E, ∀ e : ℝ, dist (x, e) (ρ, (0 : ℝ)) < δ → dist (y, e) (ρ, (0 : ℝ)) < δ →
      Φ (x, e) = Φ (y, e) → x = y) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x y, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  have hS : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have hcl : IsClosed ((K ×ˢ Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) :=
    hc.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  let C : Set (E × ℝ) := ((K ×ˢ Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) ∩ (Metric.ball (ρ, 0) δ)ᶜ
  have hC : IsCompact C :=
    (hS.of_isClosed_subset hcl inter_subset_left).inter_right Metric.isOpen_ball.isClosed_compl
  have hpos : ∀ p ∈ C, 0 < p.2 := by
    rintro ⟨x, e⟩ ⟨⟨⟨_, he⟩, hz⟩, hb⟩
    rcases eq_or_lt_of_le he.1 with h | h
    · exfalso
      subst h
      have hx : x = ρ := h0 x (by simpa using hz)
      rw [hx] at hb
      exact hb (Metric.mem_ball_self hδ)
    · exact h
  have key : ∃ ē > 0, ∀ p ∈ C, ē ≤ p.2 := by
    by_cases hne : C.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨p.2, hpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨ē0, hē0, hC'⟩ := key
  refine ⟨min ē0 1, lt_min hē0 one_pos, fun e he0 he x y hx hy => ?_⟩
  have heI : e ∈ Icc (0 : ℝ) 1 := ⟨he0, (lt_of_lt_of_le he (min_le_right _ _)).le⟩
  have inball : ∀ z, Φ (z, e) = 0 → dist (z, e) (ρ, (0 : ℝ)) < δ := fun z hz => by
    by_contra hnot
    have hm : (z, e) ∈ C :=
      ⟨⟨⟨hsol z e heI hz, heI⟩, by simpa using hz⟩, by simpa [Metric.mem_ball] using hnot⟩
    have := hC' _ hm
    simp only at this
    linarith [min_le_left ē0 1]
  exact hloc x y e (inball x hx) (inball y hy) (by rw [hx, hy])

/-- (i) + (ii'): uniqueness for small issuance, continuity only on `K × [0,1]`. -/
theorem unique_small_issuance_on {Φ : E × ℝ → F} {Φ' : E × ℝ →L[ℝ] F} {ρ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (ρ, 0)) {c : ℝ} (hc0 : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖) {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn Φ (K ×ˢ Icc (0 : ℝ) 1))
    (hsol : ∀ x e, e ∈ Icc (0 : ℝ) 1 → Φ (x, e) = 0 → x ∈ K) (h0 : ∀ x, Φ (x, 0) = 0 → x = ρ) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x y, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  obtain ⟨δ, hδ, hloc⟩ := local_unique hΦ hc0 hA
  exact small_unique_on hK hc hsol h0 hδ hloc

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Uniqueness inside `K` for small issuance: no claim about zeros outside `K`. The caller shows that the
solutions it cares about (for the model: positive paths) lie in `K`. -/
theorem small_unique_in {Φ : E × ℝ → F} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn Φ (K ×ˢ Icc (0 : ℝ) 1)) {ρ : E}
    (h0 : ∀ x ∈ K, Φ (x, 0) = 0 → x = ρ)
    {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ x y : E, ∀ e : ℝ, dist (x, e) (ρ, (0 : ℝ)) < δ → dist (y, e) (ρ, (0 : ℝ)) < δ →
      Φ (x, e) = Φ (y, e) → x = y) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x ∈ K, ∀ y ∈ K, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  have hS : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have hcl : IsClosed ((K ×ˢ Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) :=
    hc.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  let C : Set (E × ℝ) := ((K ×ˢ Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) ∩ (Metric.ball (ρ, 0) δ)ᶜ
  have hC : IsCompact C :=
    (hS.of_isClosed_subset hcl inter_subset_left).inter_right Metric.isOpen_ball.isClosed_compl
  have hpos : ∀ p ∈ C, 0 < p.2 := by
    rintro ⟨x, e⟩ ⟨⟨⟨hxK, he⟩, hz⟩, hb⟩
    rcases eq_or_lt_of_le he.1 with h | h
    · exfalso
      subst h
      have hx : x = ρ := h0 x hxK (by simpa using hz)
      rw [hx] at hb
      exact hb (Metric.mem_ball_self hδ)
    · exact h
  have key : ∃ ē > 0, ∀ p ∈ C, ē ≤ p.2 := by
    by_cases hne : C.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨p.2, hpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨ē0, hē0, hC'⟩ := key
  refine ⟨min ē0 1, lt_min hē0 one_pos, fun e he0 he x hxK y hyK hx hy => ?_⟩
  have heI : e ∈ Icc (0 : ℝ) 1 := ⟨he0, (lt_of_lt_of_le he (min_le_right _ _)).le⟩
  have inball : ∀ z ∈ K, Φ (z, e) = 0 → dist (z, e) (ρ, (0 : ℝ)) < δ := fun z hzK hz => by
    by_contra hnot
    have hm : (z, e) ∈ C :=
      ⟨⟨⟨hzK, heI⟩, by simpa using hz⟩, by simpa [Metric.mem_ball] using hnot⟩
    have := hC' _ hm
    simp only at this
    linarith [min_le_left ē0 1]
  exact hloc x y e (inball x hxK hx) (inball y hyK hy) (by rw [hx, hy])

/-- (i) + (ii''): uniqueness inside `K` for small issuance. -/
theorem unique_small_issuance_in {Φ : E × ℝ → F} {Φ' : E × ℝ →L[ℝ] F} {ρ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (ρ, 0)) {c : ℝ} (hc0 : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖) {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn Φ (K ×ˢ Icc (0 : ℝ) 1)) (h0 : ∀ x ∈ K, Φ (x, 0) = 0 → x = ρ) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ x ∈ K, ∀ y ∈ K, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  obtain ⟨δ, hδ, hloc⟩ := local_unique hΦ hc0 hA
  exact small_unique_in hK hc h0 hδ hloc

/-- (iii) Discrete Gronwall. -/
theorem gronwall {y : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hy : ∀ t, y t ≤ 1 + A * ∑ j ∈ Finset.range t, y j) (t : ℕ) : y t ≤ (1 + A) ^ t := by
  have h : ∀ t, 1 + A * ∑ j ∈ Finset.range t, y j ≤ (1 + A) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (hy n) hA,
        mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + A)]
  exact (hy t).trans (h t)

end SmallIssuance

end

#print axioms SmallIssuance.local_unique
#print axioms SmallIssuance.small_unique
#print axioms SmallIssuance.unique_small_issuance
#print axioms SmallIssuance.gronwall
#print axioms SmallIssuance.small_unique_on
#print axioms SmallIssuance.unique_small_issuance_on
#print axioms SmallIssuance.small_unique_in
#print axioms SmallIssuance.unique_small_issuance_in
