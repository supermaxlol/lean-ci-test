import SmallIssuanceModel

/-! Stage 580: Gap B for every issuance level, reduced to a pointwise linear condition.

Stage 573 gives uniqueness for small issuance only. Here it is continued to any interval `[0, ē]`,
under one extra hypothesis that is checked point by point: at every positive equilibrium with
`e ∈ [0, ē]` the Jacobian of the system in the price variables is injective (nondegenerate).

(1) `bound_of_inj`, `local_unique_at`: an injective `x`-derivative gives local uniqueness at any
    zero `(x₀, e₀)`, not only at `e = 0` (stage 564 (i), moved to a general point).
(2) `persist`: an injective `x`-derivative also makes the zero persist. Apply the inverse function
    theorem (`map_nhds_eq_of_surj`) to `G(x, e) = (Φ(x, e), e)`. In finite dimensions an injective
    `E → E` map is surjective, so `G'` is onto, and every `e` near `e₀` has a zero near `x₀`.
(3) `unique_all`: let `e*` be the least issuance level with two distinct zeros. Zeros at levels
    tending to `e*` have limits (compact box). The limits are distinct, by (1), so `e*` itself has
    two zeros, and `e* > 0`. By (2) both persist slightly below `e*`, in disjoint balls, which
    contradicts minimality. Hence at most one zero at every level in `[0, ē]`.
(4) `box_gen`, `unique_all_model`: for stage 570's class map, stage 573's box works on any
    `[0, ē]`. So if `∂Φ/∂x` is injective at every positive zero with `0 ≤ e ≤ ē`, the positive
    solution is unique for every `e ∈ [0, ē]`.

What stays open: the nondegeneracy hypothesis itself. Numerically (open_problems/gB_jacobian*.py,
150 cases, γ ∈ [1.2, 50]) the Jacobian is `pI − M` with spectral radius of `M` below `0.986 p`,
so it is invertible at every equilibrium found. That is evidence, not a proof.

Status: PROVED as a conditional theorem (Lean-clean 2026-11-29, axioms
propext/Classical.choice/Quot.sound). The nondegeneracy hypothesis is OPEN. -/

noncomputable section

open Filter Topology Set Finset FrechetLink

namespace IssuanceContinuation

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- (1a) An injective `x`-derivative is bounded below (finite dimensions). -/
theorem bound_of_inj [FiniteDimensional ℝ E] (Φ' : E × ℝ →L[ℝ] F)
    (h : Function.Injective fun v : E => Φ' (v, 0)) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖ := by
  let L : E →L[ℝ] F := Φ'.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hLinj : Function.Injective (L : E →ₗ[ℝ] F) := fun x y hxy => h (by simpa [L] using hxy)
  obtain ⟨K, hK, hA⟩ := (L : E →ₗ[ℝ] F).injective_iff_antilipschitz.1 hLinj
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 (by exact_mod_cast hK), fun v => ?_⟩
  have := hA.mul_le_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at this
  simpa [L] using this

/-- (1b) Local uniqueness at any point `(x₀, e₀)`. -/
theorem local_unique_at {Φ : E × ℝ → F} {Φ' : E × ℝ →L[ℝ] F} {x₀ : E} {e₀ : ℝ}
    (hΦ : HasStrictFDerivAt Φ Φ' (x₀, e₀)) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖Φ' (v, 0)‖) :
    ∃ δ > 0, ∀ x y : E, ∀ e : ℝ, dist (x, e) (x₀, e₀) < δ → dist (y, e) (x₀, e₀) < δ →
      Φ (x, e) = Φ (y, e) → x = y := by
  have h := hΦ.isLittleO.def (half_pos hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun x y e hx hy hxy => ?_⟩
  have hd : dist (((x, e), (y, e)) : (E × ℝ) × (E × ℝ)) ((x₀, e₀), (x₀, e₀)) < δ := by
    rw [Prod.dist_eq]; exact max_lt hx hy
  have h1 := hball hd
  simp only [hxy, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk] at h1
  have hn : ‖((x - y, (0 : ℝ)) : E × ℝ)‖ = ‖x - y‖ := by simp [Prod.norm_def]
  rw [hn] at h1
  have h2 := hA (x - y)
  have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

end Abstract

section Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- (2) A nondegenerate zero persists: every `e` near `e₀` has a zero inside any given
neighbourhood of `(x₀, e₀)`. -/
theorem persist {Φ : E × ℝ → E} {Φ' : E × ℝ →L[ℝ] E} {x₀ : E} {e₀ : ℝ}
    (hΦ : HasStrictFDerivAt Φ Φ' (x₀, e₀)) (hinj : Function.Injective fun v : E => Φ' (v, 0))
    (hz : Φ (x₀, e₀) = 0) {U : Set (E × ℝ)} (hU : U ∈ 𝓝 (x₀, e₀)) :
    ∀ᶠ e in 𝓝 e₀, ∃ x, (x, e) ∈ U ∧ Φ (x, e) = 0 := by
  let G : E × ℝ → E × ℝ := fun q => (Φ q, q.2)
  let G' : E × ℝ →L[ℝ] E × ℝ := Φ'.prod (ContinuousLinearMap.snd ℝ E ℝ)
  have hG : HasStrictFDerivAt G G' (x₀, e₀) := hΦ.prodMk (hasStrictFDerivAt_snd)
  let L : E →L[ℝ] E := Φ'.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hLinj : Function.Injective (L : E →ₗ[ℝ] E) := fun x y hxy => hinj (by simpa [L] using hxy)
  have hLsurj := LinearMap.injective_iff_surjective.1 hLinj
  have hsurj : Function.Surjective G' := by
    rintro ⟨w, t⟩
    obtain ⟨v, hv⟩ := hLsurj (w - Φ' (0, t))
    have hv' : Φ' (v, 0) = w - Φ' (0, t) := by simpa [L] using hv
    refine ⟨(v, t), ?_⟩
    have hsplit : Φ' (v, t) = Φ' (v, 0) + Φ' (0, t) := by
      rw [← map_add]; simp
    simp only [G', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
    rw [hsplit, hv', sub_add_cancel]
  have hmap := hG.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  have hGU : G '' U ∈ 𝓝 (G (x₀, e₀)) := hmap ▸ image_mem_map hU
  have hG0 : G (x₀, e₀) = (0, e₀) := by simp [G, hz]
  rw [hG0] at hGU
  have ht : Tendsto (fun e : ℝ => ((0 : E), e)) (𝓝 e₀) (𝓝 ((0 : E), e₀)) :=
    (continuous_const.prodMk continuous_id).tendsto e₀
  filter_upwards [ht hGU] with e he
  obtain ⟨⟨x, e'⟩, hxU, hxe⟩ := he
  simp only [G, Prod.mk.injEq] at hxe
  obtain ⟨h1, h2⟩ := hxe
  subst h2
  exact ⟨x, hxU, h1⟩

/-- (3) **Continuation.** Zeros of `Φ(·, e)` in the open set `D` lie in the compact `K ⊆ D` for
`e ∈ [0, ē]`; `Φ` is continuous on `K × [0, ē]`; at every such zero `Φ` has a strict derivative
whose `x`-part is injective; and at `e = 0` there is at most one zero. Then there is at most one
zero at every `e ∈ [0, ē]`. -/
theorem unique_all {Φ : E × ℝ → E} {D K : Set E} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ē : ℝ} (hc : ContinuousOn Φ (K ×ˢ Icc 0 ē))
    (hsol : ∀ x ∈ D, ∀ e ∈ Icc (0 : ℝ) ē, Φ (x, e) = 0 → x ∈ K)
    (hnd : ∀ x ∈ K, ∀ e ∈ Icc (0 : ℝ) ē, Φ (x, e) = 0 → ∃ Φ' : E × ℝ →L[ℝ] E,
      HasStrictFDerivAt Φ Φ' (x, e) ∧ Function.Injective fun v : E => Φ' (v, 0))
    (h0 : ∀ x ∈ K, ∀ y ∈ K, Φ (x, 0) = 0 → Φ (y, 0) = 0 → x = y) :
    ∀ e ∈ Icc (0 : ℝ) ē, ∀ x ∈ D, ∀ y ∈ D, Φ (x, e) = 0 → Φ (y, e) = 0 → x = y := by
  intro e he x hxD y hyD hzx hzy
  by_contra hxy
  set B : Set ℝ := {e | ∃ x ∈ K, ∃ y ∈ K, e ∈ Icc (0 : ℝ) ē ∧ x ≠ y ∧ Φ (x, e) = 0 ∧
    Φ (y, e) = 0} with hBdef
  have hBne : B.Nonempty :=
    ⟨e, x, hsol x hxD e he hzx, y, hsol y hyD e he hzy, he, hxy, hzx, hzy⟩
  have hBbdd : BddBelow B := ⟨0, fun e' he' => by
    obtain ⟨_, _, _, _, hI, _⟩ := he'
    exact hI.1⟩
  set s := sInf B with hsdef
  obtain ⟨u, -, hu, huB⟩ := exists_seq_tendsto_sInf hBne hBbdd
  choose xs hxK ys hyK hI hne hzxs hzys using huB
  have hs : s ∈ Icc (0 : ℝ) ē := isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall hI)
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, φ, hφ, hab⟩ :=
    (hK.prod hK).tendsto_subseq (x := fun n => (xs n, ys n)) fun n => ⟨hxK n, hyK n⟩
  have hxa : Tendsto (fun n => xs (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto (a, b)).comp hab
  have hyb : Tendsto (fun n => ys (φ n)) atTop (𝓝 b) := (continuous_snd.tendsto (a, b)).comp hab
  have hus : Tendsto (fun n => u (φ n)) atTop (𝓝 s) := hu.comp hφ.tendsto_atTop
  -- limits of zeros are zeros
  have hlim : ∀ (z : ℕ → E) (a : E), a ∈ K → (∀ n, z n ∈ K) →
      Tendsto (fun n => z (φ n)) atTop (𝓝 a) → (∀ n, Φ (z n, u n) = 0) → Φ (a, s) = 0 := by
    intro z a haK hzK hza hz0
    have hpt : Tendsto (fun n => (z (φ n), u (φ n))) atTop (𝓝[K ×ˢ Icc 0 ē] (a, s)) :=
      tendsto_nhdsWithin_iff.2 ⟨hza.prodMk_nhds hus,
        Eventually.of_forall fun n => ⟨hzK (φ n), hI (φ n)⟩⟩
    have h1 := (hc (a, s) ⟨haK, hs⟩).tendsto.comp hpt
    have h2 : (Φ ∘ fun n => (z (φ n), u (φ n))) = fun _ => (0 : E) := by
      funext n; exact hz0 (φ n)
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hza : Φ (a, s) = 0 := hlim xs a haK hxK hxa hzxs
  have hzb : Φ (b, s) = 0 := hlim ys b hbK hyK hyb hzys
  -- the two limits are distinct
  have hab' : a ≠ b := by
    intro heq
    subst heq
    obtain ⟨Φ', hS, hinj⟩ := hnd a haK s hs hza
    obtain ⟨c, hc0, hA⟩ := bound_of_inj Φ' hinj
    obtain ⟨δ, hδ, hloc⟩ := local_unique_at hS hc0 hA
    have hX : ∀ᶠ n in atTop, dist (xs (φ n), u (φ n)) (a, s) < δ :=
      (hxa.prodMk_nhds hus).eventually (Metric.ball_mem_nhds _ hδ)
    have hY : ∀ᶠ n in atTop, dist (ys (φ n), u (φ n)) (a, s) < δ :=
      (hyb.prodMk_nhds hus).eventually (Metric.ball_mem_nhds _ hδ)
    obtain ⟨n, hxn, hyn⟩ := (hX.and hY).exists
    exact hne (φ n) (hloc _ _ _ hxn hyn (by rw [hzxs, hzys]))
  have hsB : s ∈ B := ⟨a, haK, b, hbK, hs, hab', hza, hzb⟩
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exfalso
      rw [← h] at hza hzb
      exact hab' (h0 a haK b hbK hza hzb)
    · exact h
  -- both zeros persist slightly below `s`, in disjoint balls
  set r := dist a b / 2 with hrdef
  have hr : 0 < r := half_pos (dist_pos.2 hab')
  have hUa : (Metric.ball a r ∩ D) ×ˢ (univ : Set ℝ) ∈ 𝓝 (a, s) :=
    prod_mem_nhds (inter_mem (Metric.ball_mem_nhds a hr) (hD.mem_nhds (hKD haK))) univ_mem
  have hUb : (Metric.ball b r ∩ D) ×ˢ (univ : Set ℝ) ∈ 𝓝 (b, s) :=
    prod_mem_nhds (inter_mem (Metric.ball_mem_nhds b hr) (hD.mem_nhds (hKD hbK))) univ_mem
  obtain ⟨Φa, hSa, hinja⟩ := hnd a haK s hs hza
  obtain ⟨Φb, hSb, hinjb⟩ := hnd b hbK s hs hzb
  have hPa := (persist hSa hinja hza hUa).filter_mono (nhdsWithin_le_nhds (s := Iio s))
  have hPb := (persist hSb hinjb hzb hUb).filter_mono (nhdsWithin_le_nhds (s := Iio s))
  have hP0 : ∀ᶠ e in 𝓝[<] s, 0 < e := nhdsWithin_le_nhds (lt_mem_nhds hs0)
  have hPl : ∀ᶠ e in 𝓝[<] s, e < s := self_mem_nhdsWithin
  obtain ⟨e', ⟨xa, ⟨⟨hxa1, hxa2⟩, -⟩, hzxa⟩, ⟨xb, ⟨⟨hxb1, hxb2⟩, -⟩, hzxb⟩, he0, hes⟩ :=
    (hPa.and (hPb.and (hP0.and hPl))).exists
  have he' : e' ∈ Icc (0 : ℝ) ē := ⟨he0.le, hes.le.trans hs.2⟩
  have hneq : xa ≠ xb := by
    intro heq
    rw [heq] at hxa1
    rw [Metric.mem_ball] at hxa1 hxb1
    have := dist_triangle a xb b
    rw [dist_comm a xb] at this
    linarith
  have he'B : e' ∈ B := ⟨xa, hsol xa hxa2 e' he' hzxa, xb, hsol xb hxb2 e' he' hzxb, he', hneq,
    hzxa, hzxb⟩
  exact absurd (csInf_le hBbdd he'B) (not_le.2 hes)

end Square

/-! ## (4) The class map of stage 570 -/
section Model

open SmallIssuanceModel

variable {N m : ℕ}

/-- Stage 573's box, on any issuance interval `[0, ē]`. -/
theorem box_gen {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē) :
    ∃ m₀ > 0, ∃ M₀, ∀ x : Fin (N + 1) → ℝ, ∀ e, 0 ≤ e → e ≤ ē → (∀ i, 0 < x i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 → ∀ i, m₀ ≤ x i ∧ x i ≤ M₀ := by
  set πh : Hs m n → ℝ := fun h => π h.1 / n h.1 with hπhdef
  set bh : Hs m n → ℝ := fun h => B h.1 with hbhdef
  have hbh : ∀ h, 0 < bh h := fun h => hB h.1 h.1.2
  have hπh : ∀ h, 0 ≤ πh h := fun h => div_nonneg (hπ _ h.1.2) (Nat.cast_nonneg _)
  have hW : ∑ h, πh h = ∑ j ∈ range m, π j := by
    rw [hπhdef, sum_sigma_fin n (fun j => π j / n j)]
    refine sum_congr rfl fun j hj => ?_
    have hn0 : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn j (mem_range.1 hj)).ne'
    field_simp
  have hWp : 0 < ∑ h, πh h := hW ▸ hπp
  set W := ∑ h, πh h with hWdef
  set M0 := max 1 W * (1 + ē * (Fintype.card (Hs m n) : ℝ)) ^ N with hM0def
  have hcard : (0 : ℝ) ≤ Fintype.card (Hs m n) := Nat.cast_nonneg _
  have hMe : ∀ e, 0 ≤ e → e ≤ ē →
      0 < max 1 W * (1 + e * Fintype.card (Hs m n)) ^ N ∧
      max 1 W * (1 + e * Fintype.card (Hs m n)) ^ N ≤ M0 := fun e he0 he1 => by
    have h1 : 0 < 1 + e * (Fintype.card (Hs m n) : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg he0 hcard)
    have hmax : 0 < max 1 W := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨mul_pos hmax (pow_pos h1 N), mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h1.le (by nlinarith) N) hmax.le⟩
  have hM0 : 0 < M0 := lt_of_lt_of_le (hMe 0 le_rfl hē).1 (hMe 0 le_rfl hē).2
  set c1 := CohortBox.cl N πh bh M0 with hc1def
  have hc1 : 0 < c1 := CohortBox.cl_pos hbh hπh hWp hM0
  refine ⟨min 1 ((c1 * c1 ^ (p - 1)⁻¹) ^ p⁻¹),
    lt_min one_pos (Real.rpow_pos_of_pos (mul_pos hc1 (Real.rpow_pos_of_pos hc1 _)) _), M0, ?_⟩
  intro x e he0 he1 hx hzx i
  have hf := zero_isFix hn hx hzx
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  rw [← ext_fin x i]
  refine ⟨?_, (CohortBox.le_M hbh hπh le_rfl he0 hp hf hiN).trans (hMe e he0 he1).2⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, hf.1]; exact min_le_left _ _
  · obtain ⟨-, hlb⟩ := CohortBox.lower_box hbh hπh le_rfl hWp he0 hp hf hN hpos hiN
    refine le_trans (min_le_right _ _) (le_trans (g_mono hp hc1 ?_) hlb)
    exact cl_anti hbh hπh (hMe e he0 he1).1 (hMe e he0 he1).2

/-- **Gap B on `[0, ē]`, conditional on nondegeneracy.** If at every positive zero of the
class map with `0 ≤ e ≤ ē` the price-Jacobian `v ↦ DΦ(x, e)(v, 0)` is injective, then for every
`e ∈ [0, ē]` the system has at most one positive solution. -/
theorem unique_all_model {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē)
    (hnd : ∀ x : Fin (N + 1) → ℝ, ∀ e, (∀ i, 0 < x i) → 0 ≤ e → e ≤ ē →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Function.Injective fun v => fderiv ℝ (Φ N m B π (fun j => (n j : ℝ)) p) (x, e) (v, 0)) :
    ∀ e, 0 ≤ e → e ≤ ē → ∀ x y : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y := by
  obtain ⟨m₀, hm₀, M₀, hbox⟩ := box_gen (n := n) (N := N) hp hN hB hπ hπp hn hē
  set D : Set (Fin (N + 1) → ℝ) := {x | ∀ i, 0 < x i} with hDdef
  have hD : IsOpen D := by
    have : D = ⋂ i, {x : Fin (N + 1) → ℝ | 0 < x i} := by ext; simp [D]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  set K : Set (Fin (N + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc m₀ M₀ with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKpos : ∀ x ∈ K, ∀ i, 0 < x i := fun x hx i => lt_of_lt_of_le hm₀ (hx i (Set.mem_univ _)).1
  have hKD : K ⊆ D := fun x hx => hKpos x hx
  have hcont : ContinuousOn (Φ N m B π (fun j => (n j : ℝ)) p) (K ×ˢ Set.Icc (0 : ℝ) ē) :=
    fun q hq => (cd_Φ hB (hKpos q.1 hq.1) q.2).continuousAt.continuousWithinAt
  have hsol : ∀ x ∈ D, ∀ e ∈ Icc (0 : ℝ) ē, Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      x ∈ K := fun x hx e he hz i _ => hbox x e he.1 he.2 hx hz i
  have hnd' : ∀ x ∈ K, ∀ e ∈ Icc (0 : ℝ) ē, Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      ∃ Φ' : ((Fin (N + 1) → ℝ) × ℝ) →L[ℝ] (Fin (N + 1) → ℝ),
        HasStrictFDerivAt (Φ N m B π (fun j => (n j : ℝ)) p) Φ' (x, e) ∧
        Function.Injective fun v => Φ' (v, 0) := fun x hx e he hz =>
    ⟨_, (cd_Φ hB (hKpos x hx) e).hasStrictFDerivAt one_ne_zero,
      hnd x e (hKpos x hx) he.1 he.2 hz⟩
  have hp0 : 0 < p := by linarith
  have h0 : ∀ x ∈ K, ∀ y ∈ K, Φ N m B π (fun j => (n j : ℝ)) p (x, 0) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, 0) = 0 → x = y := by
    intro x hxK y hyK hzx hzy
    have hfx := to_noiss hp0 (zero_isFix hn (hKpos x hxK) hzx)
    have hfy := to_noiss hp0 (zero_isFix hn (hKpos y hyK) hzy)
    have hκ1 : p⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hp0]; exact hp
    have hu := PathUniquenessGeneral.unique_fix_general N _ _
      (fun h : Hs m n => hB h.1 h.1.2) (fun h => div_nonneg (hπ _ h.1.2) (Nat.cast_nonneg _))
      p⁻¹ (inv_pos.2 hp0) hκ1 _ _ hfy hfx
    funext i
    have := hu i (Nat.lt_succ_iff.1 i.2)
    rwa [ext_fin, ext_fin] at this
  intro e he0 he1 x y hx hy hzx hzy
  exact unique_all hD hK hKD hcont hsol hnd' h0 e ⟨he0, he1⟩ x hx y hy hzx hzy

end Model

end IssuanceContinuation

end

#print axioms IssuanceContinuation.unique_all
#print axioms IssuanceContinuation.unique_all_model
