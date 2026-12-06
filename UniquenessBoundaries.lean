import StepMultiState
import ForwardUnique
import LogPlusOverlap

/-!
# Stage 851: Sharp uniqueness boundaries for multi-state steps, antitone forward maps, and non-CRRA overlap markets

Closes three open uniqueness boundaries from `docs/ROADMAP.md` in one consolidated module:

1. **Sharpness of Stage 836's multi-state step uniqueness bound (`multi_state_bound_sharp`).**
   Stage 785 proved that with one state the sharp bound is `Σ_h k_h / (1 + γ_h) < 1`; Stage 836
   proved `Σ_h k_h < 1` is sufficient with several states and left sharpness open. Here we prove
   that `Σ_h k_h < 1` is **sharp** across state distributions for every `γ > 0`: for every `γ > 0`
   and every `k > 1` (including `1 < k < 1 + γ`, strictly inside Stage 785's one-state uniqueness
   domain), there exists a two-state economy with slope bound `k` and two distinct strictly
   positive step equilibria `A₁ = 1 < 2 = A₂`.

2. **Multi-state antitone forward fixed points (`fixed_unique_anti_multi`,
   `forward_unique_anti_multi`, `anti_multi_not_unique`).**
   Stage 837 proved uniqueness for monotone strictly sub-homogeneous maps in any finite state space
   and for antitone maps in one state (`[Subsingleton S]`). Here we establish the sharp boundary
   in arbitrary finite state spaces `S`:
   * **Positive:** every antitone map `Φ` satisfying strict sub-inverse-homogeneity
     `∀ V > 0, ∀ μ ∈ (0, 1), ∀ s, μ * Φ (μ • V) s < Φ V s` has at most one positive fixed point
     (and hence a unique forward-looking equilibrium `(V, p, a)`).
   * **Sharp boundary counterexample:** on `S = Bool`, `Φ (v₁, v₂) = (1 / v₂, 1 / v₁)` is antitone,
     satisfies the boundary equality `μ * Φ (μ • V) = Φ V`, and admits a continuum `{(t, 1 / t)}`
     of strictly positive fixed points.

3. **Uniqueness for non-CRRA overlapping-payoff equilibria (`logplus_overlap_unique`).**
   Stage 780 (`LogPlusOverlap`) proved existence for non-homothetic utilities `v_h(w) = log w + g_h(w)`
   and left uniqueness open. Here we prove that whenever each household's elasticity `w ↦ w * g_h'(w)`
   is non-decreasing on `(0, ∞)` (equivalently `RRA ≤ 1`, satisfied e.g. by `g_h(w) = β log(1 + w)`):
   * every household satisfies the exact law-of-demand monotonicity
     `∑_j (u_j - u'_j)(q_j - q'_j) ≤ 0`, with equality iff `W R u s = W R u' s` in every state `s`;
   * any two Stage 780 equilibria `(q, u)` and `(q', u')` give every household the **exact same
     state-wealth profile** `W R (u h) = W R (u' h)` and agree on every active issue's price `q j`
     (and on all prices `q = q'` when `c j = 0`).

Not claimed: uniqueness of `LogPlusOverlap` when `w ↦ w * g_h'(w)` decreases (`RRA > 1`); or
uniqueness of unit holdings across redundant issues (already known to fail by Stage 483).
-/

noncomputable section
open scoped BigOperators
open Set Finset

namespace UniquenessBoundaries

/-! ### Part 1: Sharpness of `Σ k_h < 1` for multi-state foreseen-surplus steps (Stage 836) -/

section MultiStateStepSharp

open StepMultiState

/-- If `φ γ π r y x = 0` at `x ∈ [0, y)`, then `x` is optimal for `W γ π r y`. -/
theorem isOpt_of_phi_eq_zero {T : Type*} [Fintype T] {γ : ℝ} (hγ : 0 ≤ γ) {π r : T → ℝ}
    (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t) {y x : ℝ} (hx : x ∈ Ico (0 : ℝ) y)
    (hφ : φ γ π r y x = 0) : IsOpt γ π r y x := by
  refine ⟨hx, fun z hz => ?_⟩
  have h := tang hγ hπ hr hz hx
  rw [hφ, mul_zero] at h
  linarith

/-- **Sharpness of Stage 836's multi-state bound `Σ k_h < 1`:**
for every `γ > 0` and every `k > 1` (including `1 < k < 1 + γ`, where Stage 785 guarantees
uniqueness for one state), there exists a two-state distribution `π`, income `y > 0`, and
positive ratio profile `r : ℝ → Bool → ℝ` with slope bound `k` admitting two distinct strictly
positive step equilibria `A₁ = 1 < 2 = A₂`. -/
theorem multi_state_bound_sharp {γ k : ℝ} (hγ : 0 < γ) (hk : 1 < k) :
    ∃ (π : Bool → ℝ) (y : ℝ) (r : ℝ → Bool → ℝ),
      (∀ t, 0 ≤ π t) ∧ (∑ t, π t = 1) ∧ 0 < y ∧
      (∀ A t, 0 < r A t) ∧
      (∀ A B, A ≤ B → ∀ t, r A t - r B t ≤ k * (B - A)) ∧
      IsOpt γ π (r 1) y 1 ∧ IsOpt γ π (r 2) y 2 := by
  set δ : ℝ := min (1 / 2) ((k - 1) / (2 * γ)) with hδdef
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_kγ : δ < (k - 1) / γ := by
    have h1 : δ ≤ (k - 1) / (2 * γ) := min_le_right _ _
    have h2 : (k - 1) / (2 * γ) < (k - 1) / γ := by
      have hpos : 0 < (k - 1) / γ := div_pos (by linarith) hγ
      have e : (k - 1) / (2 * γ) = ((k - 1) / γ) / 2 := by ring
      linarith
    exact lt_of_le_of_lt h1 h2
  have h1δ_ge : 1 / 2 ≤ 1 - δ := by linarith
  set s : ℝ := 4 + 2 * ((k - 1) / γ) with hsdef
  have hs_ge4 : 4 ≤ s := by
    have : 0 < (k - 1) / γ := div_pos (by linarith) hγ
    linarith
  have hs_pos : 0 < s := by linarith
  set u₁ : ℝ := k + s with hu1def
  set u₂ : ℝ := 1 + s with hu2def
  have hu1_gt : s < u₁ := by linarith
  have hu2_gt : s < u₂ := by linarith
  have hu1_pos : 0 < u₁ := by linarith
  have hu2_pos : 0 < u₂ := by linarith
  have hu_diff : u₁ - u₂ = k - 1 := by simp only [u₁, u₂]; ring
  set gap : ℝ := (k - 1) / γ - δ with hgapdef
  have hgap_pos : 0 < gap := by linarith
  set disc : ℝ := δ ^ 2 * (u₁ + u₂) ^ 2 + 4 * u₁ * u₂ * δ * gap with hdiscdef
  have hdisc_gt : δ ^ 2 * (u₁ + u₂) ^ 2 < disc := by
    have h4 : 0 < 4 * u₁ * u₂ * δ * gap := by positivity
    linarith
  have hdisc_nonneg : 0 ≤ disc := by positivity
  set c : ℝ := (-δ * (u₁ + u₂) + Real.sqrt disc) / (2 * u₁ * u₂) with hcdef
  have hsqrt_gt : δ * (u₁ + u₂) < Real.sqrt disc := by
    have h1 : δ * (u₁ + u₂) = Real.sqrt (δ ^ 2 * (u₁ + u₂) ^ 2) := by
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
    rw [h1]
    exact Real.sqrt_lt_sqrt (by positivity) hdisc_gt
  have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
  have hc_quad : c ^ 2 + δ * (u₁ + u₂) / (u₁ * u₂) * c = δ * gap / (u₁ * u₂) := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have hden : 2 * u₁ * u₂ ≠ 0 := by positivity
    have hu12 : u₁ * u₂ ≠ 0 := by positivity
    rw [hcdef]
    field_simp [hden, hu12]
    nlinarith [hsq]
  have hc_lt_quarter : c < 1 / 4 := by
    have hcsq : c ^ 2 < δ * gap / (u₁ * u₂) := by
      have hmid : 0 < δ * (u₁ + u₂) / (u₁ * u₂) * c := by positivity
      linarith
    have hgap_le : gap < (k - 1) / γ := by linarith
    have h1 : δ * gap < s / 4 := by
      have h2 : (k - 1) / γ < s / 2 := by linarith
      nlinarith
    have h2 : s ^ 2 < u₁ * u₂ := by nlinarith
    have h3 : δ * gap / (u₁ * u₂) < 1 / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  set L : ℝ := (1 - δ) / c with hLdef
  have hL_gt2 : 2 < L := by
    rw [hLdef, lt_div_iff₀ hc_pos]
    linarith
  set π : Bool → ℝ := fun t => if t then δ else 1 - δ
  set S₁ : ℝ := γ * (δ / u₁ + c)
  set S₂ : ℝ := γ * (δ / u₂ + c)
  have hS1_pos : 0 < S₁ := by positivity
  have hS2_pos : 0 < S₂ := by positivity
  have hS_inv : 1 / S₁ - 1 / S₂ = 1 := by
    have hprod : (δ / u₁ + c) * (δ / u₂ + c) = δ * (k - 1) / (γ * u₁ * u₂) := by
      have h1 : (δ / u₁ + c) * (δ / u₂ + c)
          = c ^ 2 + δ * (u₁ + u₂) / (u₁ * u₂) * c + δ ^ 2 / (u₁ * u₂) := by
        field_simp [hu1_pos.ne', hu2_pos.ne']; ring
      rw [h1, hc_quad]
      simp only [gap]
      field_simp [hu1_pos.ne', hu2_pos.ne', hγ.ne']
      ring
    have hnum : (δ / u₂ + c) - (δ / u₁ + c) = δ * (k - 1) / (u₁ * u₂) := by
      rw [← hu_diff]
      field_simp [hu1_pos.ne', hu2_pos.ne']
      ring
    have hS1n : S₁ ≠ 0 := hS1_pos.ne'
    have hS2n : S₂ ≠ 0 := hS2_pos.ne'
    have hd1 : δ / u₁ + c ≠ 0 := by positivity
    have hd2 : δ / u₂ + c ≠ 0 := by positivity
    rw [div_sub_div _ _ hS1n hS2n, one_mul, mul_one, div_eq_one_iff_eq (mul_ne_zero hS1n hS2n)]
    change γ * (δ / u₂ + c) - γ * (δ / u₁ + c) = γ * (δ / u₁ + c) * (γ * (δ / u₂ + c))
    calc γ * (δ / u₂ + c) - γ * (δ / u₁ + c)
        = γ * ((δ / u₂ + c) - (δ / u₁ + c)) := by ring
      _ = γ * (δ * (k - 1) / (u₁ * u₂)) := by rw [hnum]
      _ = γ * γ * (δ * (k - 1) / (γ * u₁ * u₂)) := by field_simp [hγ.ne']
      _ = γ * γ * ((δ / u₁ + c) * (δ / u₂ + c)) := by rw [hprod]
      _ = γ * (δ / u₁ + c) * (γ * (δ / u₂ + c)) := by ring
  set y : ℝ := 1 + 1 / S₁ with hydef
  have hy_eq2 : y = 2 + 1 / S₂ := by linarith only [hydef, hSdiff]
  have hy_gt2 : 2 < y := by
    have hinv2 : 0 < 1 / S₂ := one_div_pos.2 hS2_pos
    linarith only [hy_eq2, hinv2]
  set r : ℝ → Bool → ℝ := fun A t =>
    if t then max (s - 1) (s - 1 + k * (2 - A)) else max (L - 2) (L - 2 + (2 - A))
  have hr_pos : ∀ A t, 0 < r A t := fun A t => by
    cases t
    · simp only [r, Bool.false_eq_true, ite_false]
      exact lt_of_lt_of_le (by linarith only [hL_gt2]) (le_max_left _ _)
    · simp only [r, ite_true]
      exact lt_of_lt_of_le (by linarith only [hs_ge4]) (le_max_left _ _)
  have hr_slope : ∀ A B, A ≤ B → ∀ t, r A t - r B t ≤ k * (B - A) := fun A B hAB t => by
    have hkBA : 0 ≤ k * (B - A) := mul_nonneg (by linarith only [hk]) (by linarith only [hAB])
    have hBA_le : B - A ≤ k * (B - A) := by
      have := mul_le_mul_of_nonneg_right hk.le (show 0 ≤ B - A by linarith only [hAB])
      linarith only [this]
    cases t
    · simp only [r, Bool.false_eq_true, ite_false]
      have h1 : L - 2 ≤ max (L - 2) (L - 2 + (2 - B)) := le_max_left _ _
      have h2 : L - 2 + (2 - B) ≤ max (L - 2) (L - 2 + (2 - B)) := le_max_right _ _
      rcases le_total (L - 2) (L - 2 + (2 - A)) with hm | hm
      · rw [max_eq_right hm]; linarith only [h2, hBA_le]
      · rw [max_eq_left hm]; linarith only [h1, hkBA]
    · simp only [r, ite_true]
      have h1 : s - 1 ≤ max (s - 1) (s - 1 + k * (2 - B)) := le_max_left _ _
      have h2 : s - 1 + k * (2 - B) ≤ max (s - 1) (s - 1 + k * (2 - B)) := le_max_right _ _
      rcases le_total (s - 1) (s - 1 + k * (2 - A)) with hm | hm
      · rw [max_eq_right hm]; linarith only [h2]
      · rw [max_eq_left hm]; linarith only [h1, hkBA]
  have hc_eq : (1 - δ) / L = c := by
    have h1δ_ne : 1 - δ ≠ 0 := by linarith only [h1δ_ge]
    rw [hLdef]; field_simp [hc_pos.ne', h1δ_ne]
  have hφ1 : φ γ π (r 1) y 1 = 0 := by
    unfold φ
    rw [Fintype.sum_bool]
    have ht : r 1 true = s - 1 + k := by
      simp only [r, ite_true]; rw [max_eq_right (by linarith only [hk])]; ring
    have hf : r 1 false = L - 1 := by
      simp only [r, Bool.false_eq_true, ite_false]; rw [max_eq_right (by norm_num)]; ring
    have hπt : π true = δ := rfl
    have hπf : π false = 1 - δ := rfl
    rw [hπt, hπf, ht, hf]
    have h1t : (1 : ℝ) + (s - 1 + k) = u₁ := by rw [hu1def]; ring
    have h1f : (1 : ℝ) + (L - 1) = L := by ring
    have hy1 : y - 1 = 1 / S₁ := by linarith only [hydef]
    rw [h1t, h1f, hc_eq, hy1, one_div_one_div]
    change γ * (δ / u₁ + c) - γ * (δ / u₁ + c) = 0
    ring
  have hφ2 : φ γ π (r 2) y 2 = 0 := by
    unfold φ
    rw [Fintype.sum_bool]
    have ht : r 2 true = s - 1 := by simp [r]
    have hf : r 2 false = L - 2 := by simp [r]
    have hπt : π true = δ := rfl
    have hπf : π false = 1 - δ := rfl
    rw [hπt, hπf, ht, hf]
    have h2t : (2 : ℝ) + (s - 1) = u₂ := by rw [hu2def]; ring
    have h2f : (2 : ℝ) + (L - 2) = L := by ring
    have hy2 : y - 2 = 1 / S₂ := by linarith only [hy_eq2]
    rw [h2t, h2f, hc_eq, hy2, one_div_one_div]
    change γ * (δ / u₂ + c) - γ * (δ / u₂ + c) = 0
    ring
  have hπ0 : ∀ t, 0 ≤ π t := fun t => by
    cases t
    · show 0 ≤ 1 - δ; linarith only [h1δ_ge]
    · show 0 ≤ δ; linarith only [hδ_pos]
  have hπ1 : ∑ t, π t = 1 := by rw [Fintype.sum_bool]; simp [π]
  exact ⟨π, y, r, hπ0, hπ1, by linarith only [hy_gt2], hr_pos, hr_slope,
    isOpt_of_phi_eq_zero hγ.le hπ0 (hr_pos 1) ⟨by norm_num, by linarith only [hy_gt2]⟩ hφ1,
    isOpt_of_phi_eq_zero hγ.le hπ0 (hr_pos 2) ⟨by norm_num, hy_gt2⟩ hφ2⟩

end MultiStateStepSharp

/-! ### Part 2: Multi-state antitone forward fixed points (Stage 837 boundary) -/

section MultiStateAntitone

open ForwardFormation PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

/-- **Positive multi-state antitone uniqueness:** for any finite state space `S`, an antitone map
`Φ` satisfying strict sub-inverse-homogeneity `μ * Φ (μ • V) s < Φ V s` for all `V > 0` and
`μ ∈ (0, 1)` has at most one strictly positive fixed point. -/
theorem fixed_unique_anti_multi {S : Type*} [Fintype S] [Nonempty S]
    {Φ : (S → ℝ) → (S → ℝ)}
    (hanti : ∀ V W : S → ℝ, V ≤ W → Φ W ≤ Φ V)
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∀ s, μ * Φ (μ • V) s < Φ V s)
    {V W : S → ℝ} (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s)
    (hVf : Φ V = V) (hWf : Φ W = W) : V = W := by
  obtain ⟨s1, -, hs1⟩ := Finset.exists_min_image Finset.univ (fun s => W s / V s) Finset.univ_nonempty
  obtain ⟨s2, -, hs2⟩ := Finset.exists_min_image Finset.univ (fun s => V s / W s) Finset.univ_nonempty
  set μ1 := W s1 / V s1
  set μ2 := V s2 / W s2
  set μ := min μ1 μ2
  have hμ_pos : 0 < μ := lt_min (div_pos (hW s1) (hV s1)) (div_pos (hV s2) (hW s2))
  have hμVW : μ • V ≤ W := fun s => by
    show μ * V s ≤ W s
    have h1 : μ ≤ W s / V s := (min_le_left _ _).trans (hs1 s (Finset.mem_univ s))
    rwa [le_div_iff₀ (hV s)] at h1
  have hμWV : μ • W ≤ V := fun s => by
    show μ * W s ≤ V s
    have h1 : μ ≤ V s / W s := (min_le_right _ _).trans (hs2 s (Finset.mem_univ s))
    rwa [le_div_iff₀ (hW s)] at h1
  by_cases h1 : 1 ≤ μ
  · funext s
    have a1 := hμVW s
    have a2 := hμWV s
    simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
    have hVs := hV s
    have hWs := hW s
    nlinarith
  · push Not at h1
    exfalso
    have hA : ∀ s, μ * W s < V s := fun s => by
      have ha := hanti (μ • V) W hμVW s
      have hb := hsub V hV μ hμ_pos h1 s
      rw [hWf] at ha
      rw [hVf] at hb
      have hm := mul_le_mul_of_nonneg_left ha hμ_pos.le
      linarith
    have hB : ∀ s, μ * V s < W s := fun s => by
      have ha := hanti (μ • W) V hμWV s
      have hb := hsub W hW μ hμ_pos h1 s
      rw [hVf] at ha
      rw [hWf] at hb
      have hm := mul_le_mul_of_nonneg_left ha hμ_pos.le
      linarith
    rcases le_total μ1 μ2 with hle | hle
    · have hμeq : μ = W s1 / V s1 := min_eq_left hle
      have hlt := hB s1
      rw [hμeq, div_mul_cancel₀ _ (hV s1).ne'] at hlt
      exact lt_irrefl _ hlt
    · have hμeq : μ = V s2 / W s2 := min_eq_right hle
      have hlt := hA s2
      rw [hμeq, div_mul_cancel₀ _ (hW s2).ne'] at hlt
      exact lt_irrefl _ hlt

/-- **Multi-state antitone uniqueness for Stage 795's forward-looking equilibrium.** -/
theorem forward_unique_anti_multi {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    (hanti : ∀ V W : S → ℝ, V ≤ W → C (hold Pl E M W) ≤ C (hold Pl E M V))
    (hsub : ∀ V : S → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∀ s, μ * C (hold Pl E M (μ • V)) s < C (hold Pl E M V) s)
    {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ}
    (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C W q b)
    (hV : ∀ s, 0 < V s) (hW : ∀ s, 0 < W s) :
    V = W ∧ p = q ∧ a = b := by
  obtain ⟨hp, ha, hVf⟩ := forward_value_fixed h1
  obtain ⟨hq, hb, hWf⟩ := forward_value_fixed h2
  have hVW : V = W := fixed_unique_anti_multi (Φ := fun V => C (hold Pl E M V))
    hanti hsub hV hW hVf hWf
  subst hVW
  exact ⟨rfl, hp.trans hq.symm, ha.trans hb.symm⟩

/-- **Sharp boundary counterexample:** with two states (`S = Bool`), the antitone map
`Φ (v₁, v₂) = (1 / v₂, 1 / v₁)` satisfies the boundary equality `μ * Φ (μ • V) = Φ V` and has a
continuum `{(t, 1 / t) : t > 0}` of strictly positive fixed points. -/
theorem anti_multi_not_unique :
    let Φ : (Bool → ℝ) → (Bool → ℝ) := fun V s => 1 / V (!s)
    (∀ V W : Bool → ℝ, (∀ s, 0 < V s) → V ≤ W → Φ W ≤ Φ V) ∧
    (∀ V : Bool → ℝ, (∀ s, 0 < V s) → ∀ μ : ℝ, 0 < μ → ∀ s, μ * Φ (μ • V) s = Φ V s) ∧
    (∀ t : ℝ, 0 < t →
      let Vt : Bool → ℝ := fun s => if s then t else 1 / t
      (∀ s, 0 < Vt s) ∧ Φ Vt = Vt) ∧
    ∃ V₁ V₂ : Bool → ℝ, (∀ s, 0 < V₁ s) ∧ (∀ s, 0 < V₂ s) ∧
      Φ V₁ = V₁ ∧ Φ V₂ = V₂ ∧ V₁ ≠ V₂ := by
  intro Φ
  refine ⟨fun V W hV hVW s => one_div_le_one_div_of_le (hV (!s)) (hVW (!s)),
    fun V hV μ hμ s => ?_, fun t ht => ?_, ?_⟩
  · simp only [Φ, Pi.smul_apply, smul_eq_mul]
    field_simp [hμ.ne', (hV (!s)).ne']
  · refine ⟨fun s => by cases s <;> simp [ht], ?_⟩
    funext s
    cases s <;> simp [Φ]
  · refine ⟨fun s => if s then 1 else 1, fun s => if s then 2 else 1 / 2,
      fun s => by cases s <;> norm_num, fun s => by cases s <;> norm_num,
      by funext s; cases s <;> norm_num [Φ], by funext s; cases s <;> norm_num [Φ],
      fun h => by have := congrFun h true; norm_num at this⟩

end MultiStateAntitone

/-! ### Part 3: Uniqueness for non-CRRA overlapping-payoff equilibria (Stage 780) -/

section NonCRRAOverlapUniqueness

open LogPlusOverlap OverlapUniqueness OverlapHeteroExistence

/-- Core 4-variable algebraic identity driving the law of demand under `RRA ≤ 1`:
for all `P, Q, R₁, R₂, S₁ ≥ 0` with `P + Q > 0`, `P + R₂ > 0`, and `R₁ * S₁ ≥ P²`,
`(R₁ + R₂) / (P + Q) + (S₁ + Q) / (P + R₂) ≥ 2`, with equality forcing `R₁ = P`, `R₂ = Q`,
and `R₁ * S₁ = P²`. -/
theorem law_of_demand_core {P Q R₁ R₂ S₁ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR1 : 0 ≤ R₁)
    (hR2 : 0 ≤ R₂) (hS1 : 0 ≤ S₁) (hPQ : 0 < P + Q) (hPR2 : 0 < P + R₂)
    (hCS : P ^ 2 ≤ R₁ * S₁) :
    2 ≤ (R₁ + R₂) / (P + Q) + (S₁ + Q) / (P + R₂) ∧
    ((R₁ + R₂) / (P + Q) + (S₁ + Q) / (P + R₂) = 2 →
      R₂ = Q ∧ R₁ = P ∧ R₁ * S₁ = P ^ 2) := by
  -- Work with the cleared numerator N = (R₁ + R₂)(P + R₂) + (S₁ + Q)(P + Q) - 2(P + Q)(P + R₂)
  have hden : 0 < (P + Q) * (P + R₂) := mul_pos hPQ hPR2
  set N := (R₁ + R₂) * (P + R₂) + (S₁ + Q) * (P + Q) - 2 * (P + Q) * (P + R₂)
  have hfrac : (R₁ + R₂) / (P + Q) + (S₁ + Q) / (P + R₂) - 2 = N / ((P + Q) * (P + R₂)) := by
    field_simp [hPQ.ne', hPR2.ne']
    ring
  have hN_nn : 0 ≤ N := by
    rcases hP.eq_or_lt with rfl | hPpos
    · have h1 : N = (R₂ - Q) ^ 2 + R₁ * R₂ + S₁ * Q := by simp only [N]; ring
      rw [h1]; positivity
    · have hR1pos : 0 < R₁ := by
        by_contra h
        push Not at h
        have h0 : R₁ = 0 := le_antisymm h hR1
        rw [h0, zero_mul] at hCS
        nlinarith
      set a := Real.sqrt (R₁ * (P + R₂))
      set b := Real.sqrt ((P ^ 2 / R₁) * (P + Q))
      set u := Real.sqrt (P * (P + R₂))
      set v := Real.sqrt (P * (P + Q))
      have ha2 : a ^ 2 = R₁ * (P + R₂) := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (P ^ 2 / R₁) * (P + Q) := Real.sq_sqrt (by positivity)
      have hu2 : u ^ 2 = P * (P + R₂) := Real.sq_sqrt (by positivity)
      have hv2 : v ^ 2 = P * (P + Q) := Real.sq_sqrt (by positivity)
      have hab : a * b = u * v := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hR1pos.ne']
      have hS1_ge : P ^ 2 / R₁ ≤ S₁ := (div_le_iff₀ hR1pos).2 (by linarith)
      have hN_ge : R₁ * (P + R₂) + (P ^ 2 / R₁) * (P + Q) + R₂ * (P + R₂) + Q * (P + Q)
          - 2 * (P + Q) * (P + R₂) ≤ N := by
        have hm := mul_le_mul_of_nonneg_right hS1_ge hPQ.le
        simp only [N]; linarith
      have hid : R₁ * (P + R₂) + (P ^ 2 / R₁) * (P + Q) + R₂ * (P + R₂) + Q * (P + Q)
            - 2 * (P + Q) * (P + R₂)
          = (a - b) ^ 2 + (R₂ - Q) ^ 2 - (u - v) ^ 2 := by
        nlinarith [ha2, hb2, hu2, hv2, hab]
      have huv_ge : 2 * P ≤ u + v := by
        have hu_ge : P ≤ u := by
          have : P ^ 2 ≤ P * (P + R₂) := by nlinarith
          have hsq : P = Real.sqrt (P ^ 2) := (Real.sqrt_sq hPpos.le).symm
          rw [hsq]; exact Real.sqrt_le_sqrt this
        have hv_ge : P ≤ v := by
          have : P ^ 2 ≤ P * (P + Q) := by nlinarith
          have hsq : P = Real.sqrt (P ^ 2) := (Real.sqrt_sq hPpos.le).symm
          rw [hsq]; exact Real.sqrt_le_sqrt this
        linarith
      have hdiff_eq : P * (R₂ - Q) = (u - v) * (u + v) := by nlinarith [hu2, hv2]
      have hsq_ge : (u - v) ^ 2 ≤ (R₂ - Q) ^ 2 := by
        have h1 : P ^ 2 * (u - v) ^ 2 ≤ (u + v) ^ 2 * (u - v) ^ 2 := by
          have : P ^ 2 ≤ (u + v) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg (u - v))
        have h2 : P ^ 2 * (R₂ - Q) ^ 2 = (u - v) ^ 2 * (u + v) ^ 2 := by
          have := congrArg (· ^ 2) hdiff_eq; linarith
        exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hPpos)
      have hsq_ab : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      linarith
  refine ⟨by rw [← sub_nonneg, hfrac]; exact div_nonneg hN_nn hden.le, fun heq => ?_⟩
  have hN0 : N = 0 := by
    have h0 : N / ((P + Q) * (P + R₂)) = 0 := by linarith [hfrac]
    exact (div_eq_zero_iff.1 h0).resolve_right hden.ne'
  rcases hP.eq_or_lt with rfl | hPpos
  · have h1 : (R₂ - Q) ^ 2 + R₁ * R₂ + S₁ * Q = 0 := by
      have hN' : N = (R₂ - Q) ^ 2 + R₁ * R₂ + S₁ * Q := by dsimp only [N]; ring
      linarith
    have hsq : 0 ≤ (R₂ - Q) ^ 2 := sq_nonneg (R₂ - Q)
    have h12 : 0 ≤ R₁ * R₂ := mul_nonneg hR1 hR2
    have hsqQ : 0 ≤ S₁ * Q := mul_nonneg hS1 hQ
    have hsq0 : (R₂ - Q) ^ 2 = 0 := by linarith
    have hRQ : R₂ = Q := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hR1R2 : R₁ * R₂ = 0 := by linarith
    have hQpos : 0 < Q := by linarith
    have hR2pos : 0 < R₂ := by linarith
    have hR10 : R₁ = 0 := (mul_eq_zero.1 hR1R2).resolve_right hR2pos.ne'
    exact ⟨hRQ, hR10, by simp [hR10]⟩
  · have hR1pos : 0 < R₁ := by
      by_contra h
      push Not at h
      have h0 : R₁ = 0 := le_antisymm h hR1
      rw [h0, zero_mul] at hCS
      have hP2 : 0 < P ^ 2 := sq_pos_of_pos hPpos
      linarith
    set a := Real.sqrt (R₁ * (P + R₂))
    set b := Real.sqrt ((P ^ 2 / R₁) * (P + Q))
    set u := Real.sqrt (P * (P + R₂))
    set v := Real.sqrt (P * (P + Q))
    have ha2 : a ^ 2 = R₁ * (P + R₂) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (P ^ 2 / R₁) * (P + Q) := Real.sq_sqrt (by positivity)
    have hu2 : u ^ 2 = P * (P + R₂) := Real.sq_sqrt (by positivity)
    have hv2 : v ^ 2 = P * (P + Q) := Real.sq_sqrt (by positivity)
    have hab : a * b = u * v := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hR1pos.ne']
    have hS1_ge : P ^ 2 / R₁ ≤ S₁ := (div_le_iff₀ hR1pos).2 (by rw [mul_comm]; exact hCS)
    have hgap_nn : 0 ≤ (S₁ - P ^ 2 / R₁) * (P + Q) := mul_nonneg (sub_nonneg.2 hS1_ge) hPQ.le
    have hN_split : N = (S₁ - P ^ 2 / R₁) * (P + Q) + (a - b) ^ 2 + ((R₂ - Q) ^ 2 - (u - v) ^ 2) := by
      have e1 : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
      have e2 : (u - v) ^ 2 = u ^ 2 - 2 * (u * v) + v ^ 2 := by ring
      rw [e1, e2, ha2, hb2, hu2, hv2, hab]
      dsimp only [N]
      ring
    have huv_ge : 2 * P ≤ u + v := by
      have hu_ge : P ≤ u := by
        rw [← Real.sqrt_sq hPpos.le]
        exact Real.sqrt_le_sqrt (by rw [sq]; have := mul_nonneg hPpos.le hR2; linarith only [this])
      have hv_ge : P ≤ v := by
        rw [← Real.sqrt_sq hPpos.le]
        exact Real.sqrt_le_sqrt (by rw [sq]; have := mul_nonneg hPpos.le hQ; linarith only [this])
      linarith only [hu_ge, hv_ge]
    have hdiff_eq : P * (R₂ - Q) = (u - v) * (u + v) := by
      have : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
      rw [this, hu2, hv2]; ring
    have hsq_strict : 3 * (u - v) ^ 2 ≤ (R₂ - Q) ^ 2 - (u - v) ^ 2 := by
      have h1 : 4 * P ^ 2 ≤ (u + v) ^ 2 := by
        rw [sq, show 4 * P ^ 2 = (2 * P) * (2 * P) by ring]
        exact mul_le_mul huv_ge huv_ge (by linarith only [hPpos]) (by linarith only [hPpos, huv_ge])
      have h2 : 4 * P ^ 2 * (u - v) ^ 2 ≤ (u - v) ^ 2 * (u + v) ^ 2 := by
        rw [mul_comm ((u - v) ^ 2)]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg (u - v))
      have h3 : P ^ 2 * (R₂ - Q) ^ 2 = (u - v) ^ 2 * (u + v) ^ 2 := by
        have h := congrArg (· ^ 2) hdiff_eq
        rw [mul_pow, mul_pow] at h
        exact h
      have h4 : P ^ 2 * (3 * (u - v) ^ 2) ≤ P ^ 2 * ((R₂ - Q) ^ 2 - (u - v) ^ 2) := by
        have e1 : P ^ 2 * (3 * (u - v) ^ 2) = 4 * P ^ 2 * (u - v) ^ 2 - P ^ 2 * (u - v) ^ 2 := by ring
        have e2 : P ^ 2 * ((R₂ - Q) ^ 2 - (u - v) ^ 2) = P ^ 2 * (R₂ - Q) ^ 2 - P ^ 2 * (u - v) ^ 2 := by ring
        linarith only [h2, h3, e1, e2]
      exact le_of_mul_le_mul_left h4 (sq_pos_of_pos hPpos)
    have hsq_ab : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have hsq_uv : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    have huv_sq0 : (u - v) ^ 2 = 0 := by linarith only [hN0, hN_split, hgap_nn, hsq_ab, hsq_strict, hsq_uv]
    have huv0 : u = v := sub_eq_zero.1 (sq_eq_zero_iff.1 huv_sq0)
    have hRQ : R₂ = Q := by
      have h0 : P * (R₂ - Q) = 0 := by rw [hdiff_eq, huv0]; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hPpos.ne')
    have hab_sq0 : (a - b) ^ 2 = 0 := by linarith only [hN0, hN_split, hgap_nn, hsq_ab, hsq_strict, hsq_uv]
    have hab0 : a = b := sub_eq_zero.1 (sq_eq_zero_iff.1 hab_sq0)
    have hR1P : R₁ = P := by
      have h1 : R₁ * (P + R₂) = (P ^ 2 / R₁) * (P + Q) := by rw [← ha2, ← hb2, hab0]
      rw [hRQ] at h1
      have h2 : R₁ = P ^ 2 / R₁ := mul_right_cancel₀ hPQ.ne' h1
      have h3 : R₁ ^ 2 = P ^ 2 := by rw [sq]; exact (eq_div_iff hR1pos.ne').1 h2
      have hdiff : (R₁ - P) * (R₁ + P) = 0 := by
        have e : (R₁ - P) * (R₁ + P) = R₁ ^ 2 - P ^ 2 := by ring
        linarith only [h3, e]
      exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right (by linarith only [hR1pos, hPpos]))
    have hCS_eq : R₁ * S₁ = P ^ 2 := by
      have h1 : (S₁ - P ^ 2 / R₁) * (P + Q) = 0 := by
        rw [huv0, hab0, hRQ] at hN_split
        simp only [sub_self, zero_pow two_ne_zero, add_zero] at hN_split
        linarith only [hN0, hN_split]
      have h2 : S₁ = P ^ 2 / R₁ := by
        have h0 := (mul_eq_zero.1 h1).resolve_right hPQ.ne'
        linarith only [h0]
      rw [h2, mul_div_cancel₀ _ hR1pos.ne']
    exact ⟨hRQ, hR1P, hCS_eq⟩

/-- **Weighted sum inequality under `RRA ≤ 1`:**
if `a s > 0`, `r s > 0`, and `b s` lies between `a s` and `a s * r s` (with strict separation from
`a s * r s` whenever `r s ≠ 1`), then `(∑ a s * r s) / (∑ a s) + (∑ b s / r s) / (∑ b s) ≥ 2`,
with equality forcing `r s = 1` for every `s`. -/
theorem rra_le_one_sum_bound {Sx : Type*} [Fintype Sx] [Nonempty Sx] {a b r : Sx → ℝ}
    (ha : ∀ s, 0 < a s) (hr : ∀ s, 0 < r s)
    (hmid : ∀ s, (1 ≤ r s → a s ≤ b s ∧ b s ≤ a s * r s) ∧
      (r s ≤ 1 → a s * r s ≤ b s ∧ b s ≤ a s))
    (hstrict : ∀ s, r s ≠ 1 → b s ≠ a s * r s) :
    2 ≤ (∑ s, a s * r s) / (∑ s, a s) + (∑ s, b s / r s) / (∑ s, b s) ∧
    ((∑ s, a s * r s) / (∑ s, a s) + (∑ s, b s / r s) / (∑ s, b s) = 2 → ∀ s, r s = 1) := by
  let lam : Sx → ℝ := fun s =>
    if r s = 1 then 0 else (b s - a s) / (a s * (r s - 1))
  have hlam : ∀ s, 0 ≤ lam s ∧ lam s ≤ 1 ∧ (r s ≠ 1 → lam s < 1) := by
    intro s
    by_cases h1 : r s = 1
    · simp [lam, h1]
    · simp only [lam, h1, ite_false]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hm := (hmid s).2 hlt.le
        have hden : a s * (r s - 1) < 0 := mul_neg_of_pos_of_neg (ha s) (by linarith)
        have h0 : 0 ≤ (b s - a s) / (a s * (r s - 1)) :=
          div_nonneg_of_nonpos (by linarith [hm.2]) hden.le
        have hlt1 : (b s - a s) / (a s * (r s - 1)) < 1 := by
          rw [div_lt_one_of_neg hden]
          have hne : b s ≠ a s * r s := hstrict s h1
          have hle : a s * r s ≤ b s := hm.1
          linarith [lt_of_le_of_ne hle hne.symm]
        exact ⟨h0, hlt1.le, fun _ => hlt1⟩
      · have hm := (hmid s).1 hgt.le
        have hden : 0 < a s * (r s - 1) := mul_pos (ha s) (by linarith)
        have h0 : 0 ≤ (b s - a s) / (a s * (r s - 1)) :=
          div_nonneg (by linarith [hm.1]) hden.le
        have hlt1 : (b s - a s) / (a s * (r s - 1)) < 1 := by
          rw [div_lt_one hden]
          have hne : b s ≠ a s * r s := hstrict s h1
          have hle : b s ≤ a s * r s := hm.2
          linarith [lt_of_le_of_ne hle hne]
        exact ⟨h0, hlt1.le, fun _ => hlt1⟩
  have hb_eq : ∀ s, b s = (1 - lam s) * a s + lam s * (a s * r s) := by
    intro s
    by_cases h1 : r s = 1
    · have hm := (hmid s).1 h1.ge
      simp only [h1, mul_one] at hm
      simp only [lam, h1, ite_true, sub_zero, one_mul, zero_mul, add_zero]
      exact le_antisymm hm.2 hm.1
    · simp only [lam, h1, ite_false]
      have hne : r s - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp [(ha s).ne', hne]
      ring
  have hb_div : ∀ s, b s / r s = (1 - lam s) * (a s / r s) + lam s * a s := fun s => by
    rw [hb_eq s]
    field_simp [(hr s).ne']
  set P := ∑ s, (1 - lam s) * a s
  set Q := ∑ s, lam s * a s
  set R₁ := ∑ s, (1 - lam s) * (a s * r s)
  set R₂ := ∑ s, lam s * (a s * r s)
  set S₁ := ∑ s, (1 - lam s) * (a s / r s)
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [(hlam s).2.1]) (ha s).le
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun s _ => mul_nonneg (hlam s).1 (ha s).le
  have hR10 : 0 ≤ R₁ := Finset.sum_nonneg fun s _ =>
    mul_nonneg (by linarith [(hlam s).2.1]) (mul_pos (ha s) (hr s)).le
  have hR20 : 0 ≤ R₂ := Finset.sum_nonneg fun s _ =>
    mul_nonneg (hlam s).1 (mul_pos (ha s) (hr s)).le
  have hS10 : 0 ≤ S₁ := Finset.sum_nonneg fun s _ =>
    mul_nonneg (by linarith [(hlam s).2.1]) (div_pos (ha s) (hr s)).le
  have hA_eq : ∑ s, a s = P + Q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hB_eq : ∑ s, b s = P + R₂ := by
    simp_rw [hb_eq, Finset.sum_add_distrib]; rfl
  have hAR_eq : ∑ s, a s * r s = R₁ + R₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hBR_eq : ∑ s, b s / r s = S₁ + Q := by
    simp_rw [hb_div, Finset.sum_add_distrib]; rfl
  have hA_pos : 0 < P + Q := by
    rw [← hA_eq]; exact Finset.sum_pos (fun s _ => ha s) Finset.univ_nonempty
  have hb_pos : ∀ s, 0 < b s := fun s => by
    rcases le_total 1 (r s) with h | h
    · exact (ha s).trans_le ((hmid s).1 h).1
    · exact (mul_pos (ha s) (hr s)).trans_le ((hmid s).2 h).1
  have hB_pos : 0 < P + R₂ := by
    rw [← hB_eq]; exact Finset.sum_pos (fun s _ => hb_pos s) Finset.univ_nonempty
  have hCS : P ^ 2 ≤ R₁ * S₁ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Sx)
      (fun s => Real.sqrt ((1 - lam s) * (a s * r s)))
      (fun s => Real.sqrt ((1 - lam s) * (a s / r s)))
    have h1 : ∀ s, Real.sqrt ((1 - lam s) * (a s * r s)) * Real.sqrt ((1 - lam s) * (a s / r s))
        = (1 - lam s) * a s := fun s => by
      have h1l : 0 ≤ 1 - lam s := by linarith [(hlam s).2.1]
      rw [← Real.sqrt_mul (mul_nonneg h1l (mul_pos (ha s) (hr s)).le)]
      have e : (1 - lam s) * (a s * r s) * ((1 - lam s) * (a s / r s)) = ((1 - lam s) * a s) ^ 2 := by
        field_simp [(hr s).ne']
      rw [e, Real.sqrt_sq (mul_nonneg h1l (ha s).le)]
    have h2 : ∀ s, Real.sqrt ((1 - lam s) * (a s * r s)) ^ 2 = (1 - lam s) * (a s * r s) := fun s =>
      Real.sq_sqrt (mul_nonneg (by linarith [(hlam s).2.1]) (mul_pos (ha s) (hr s)).le)
    have h3 : ∀ s, Real.sqrt ((1 - lam s) * (a s / r s)) ^ 2 = (1 - lam s) * (a s / r s) := fun s =>
      Real.sq_sqrt (mul_nonneg (by linarith [(hlam s).2.1]) (div_pos (ha s) (hr s)).le)
    simp_rw [h1, h2, h3] at hcs
    exact hcs
  rw [hA_eq, hB_eq, hAR_eq, hBR_eq]
  have hcore := law_of_demand_core hP0 hQ0 hR10 hR20 hS10 hA_pos hB_pos hCS
  refine ⟨hcore.1, fun heq => ?_⟩
  obtain ⟨_, hR1P, hCSeq⟩ := hcore.2 heq
  intro s
  by_contra hne
  have h1l : 0 < 1 - lam s := by linarith [(hlam s).2.2 hne]
  have hdiff_pos : 0 < (1 - lam s) * a s * (r s - 1) ^ 2 / r s := by
    have hsq : 0 < (r s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    exact div_pos (mul_pos (mul_pos h1l (ha s)) hsq) (hr s)
  have hsum_eq : ∑ t, (1 - lam t) * a t * (r t - 1) ^ 2 / r t = R₁ + S₁ - 2 * P := by
    have ht : ∀ t, (1 - lam t) * a t * (r t - 1) ^ 2 / r t
        = (1 - lam t) * (a t * r t) + (1 - lam t) * (a t / r t) - 2 * ((1 - lam t) * a t) := fun t => by
      field_simp [(hr t).ne']; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsum_pos : 0 < R₁ + S₁ - 2 * P := by
    rw [← hsum_eq]
    exact Finset.sum_pos' (fun t _ => div_nonneg (mul_nonneg (mul_nonneg
      (by linarith [(hlam t).2.1]) (ha t).le) (sq_nonneg _)) (hr t).le)
      ⟨s, Finset.mem_univ s, hdiff_pos⟩
  have hPpos : 0 < P :=
    Finset.sum_pos' (fun t _ => mul_nonneg (by linarith [(hlam t).2.1]) (ha t).le)
      ⟨s, Finset.mem_univ s, mul_pos h1l (ha s)⟩
  have hS1P : S₁ = P := by
    rw [hR1P] at hCSeq
    nlinarith
  linarith

/-- Directional derivative of household `V π R g` at an optimal portfolio yields the exact
first-order expenditure inequality (without requiring a separate Lagrange-multiplier hypothesis). -/
theorem opt_spend_bound {Sx J : Type*} [Fintype Sx] [Fintype J] [Nonempty Sx]
    {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    {g g' : ℝ → ℝ} {B : ℝ} (hb : Bonus g g' B) {S : ℝ} (hS : 0 < S)
    {q u v : J → ℝ} (hu : ∀ j, 0 ≤ u j) (hWu : ∀ s, 0 < W R u s)
    (hbud : ∑ j, q j * u j = S)
    (hopt : ∀ v' : J → ℝ, (∀ j, 0 ≤ v' j) → (∀ s, 0 < W R v' s) → ∑ j, q j * v' j ≤ S →
      V π R g v' ≤ V π R g u)
    (hv : ∀ j, 0 ≤ v j) (hv_pos : 0 < ∑ j, q j * v j) :
    (∑ s, π s * mu g' (W R u s) * W R v s) / (∑ s, π s * mu g' (W R u s) * W R u s)
      ≤ (∑ j, q j * v j) / S := by
  set qv := ∑ j, q j * v j
  set c := S / qv
  have hc0 : 0 < c := div_pos hS hv_pos
  let vt : ℝ → J → ℝ := fun t j => (1 - t) * u j + t * (c * v j)
  have hW_vt : ∀ t s, W R (vt t) s = W R u s + t * (c * W R v s - W R u s) := fun t s => by
    unfold W vt
    have h1 : ∀ j, R s j * ((1 - t) * u j + t * (c * v j))
        = R s j * u j + t * (c * (R s j * v j) - R s j * u j) := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hWv_nn : ∀ s, 0 ≤ W R v s := fun s =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hv j)
  have hV_le : ∀ t ∈ Ioo (0 : ℝ) 1, V π R g (vt t) ≤ V π R g u := by
    intro t ht
    refine hopt (vt t) (fun j => add_nonneg (mul_nonneg (by linarith [ht.2]) (hu j))
      (mul_nonneg ht.1.le (mul_nonneg hc0.le (hv j)))) (fun s => ?_) ?_
    · rw [hW_vt t s]
      have h1 : 0 < (1 - t) * W R u s := mul_pos (by linarith [ht.2]) (hWu s)
      have h2 : 0 ≤ t * (c * W R v s) := mul_nonneg ht.1.le (mul_nonneg hc0.le (hWv_nn s))
      linarith
    · have h1 : ∀ j, q j * vt t j = (1 - t) * (q j * u j) + t * c * (q j * v j) := fun j => by
        simp only [vt]; ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hbud]
      have hcqv : c * qv = S := div_mul_cancel₀ S hv_pos.ne'
      change (1 - t) * S + t * c * qv ≤ S
      rw [mul_assoc, hcqv]
      linarith
  have hderiv : HasDerivAt (fun t => V π R g (vt t))
      (∑ s, π s * mu g' (W R u s) * (c * W R v s - W R u s)) 0 := by
    have ht : ∀ s, HasDerivAt (fun t => π s * (Real.log (W R (vt t) s) + g (W R (vt t) s)))
        (π s * mu g' (W R u s) * (c * W R v s - W R u s)) 0 := by
      intro s
      have hlin : HasDerivAt (fun t => W R (vt t) s) (c * W R v s - W R u s) 0 := by
        have e : (fun t => W R (vt t) s) = (fun t => W R u s + t * (c * W R v s - W R u s)) :=
          funext fun t => hW_vt t s
        rw [e]
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (c * W R v s - W R u s) |>.const_add (W R u s)
      have hW0 : W R (vt 0) s = W R u s := by rw [hW_vt 0 s]; ring
      have hlog : HasDerivAt (fun t => Real.log (W R (vt t) s))
          ((c * W R v s - W R u s) / W R u s) 0 := by
        have h1 := hlin.log (by rw [hW0]; exact (hWu s).ne')
        rwa [hW0] at h1
      have hg : HasDerivAt (fun t => g (W R (vt t) s))
          (g' (W R u s) * (c * W R v s - W R u s)) 0 := by
        have hg0 : HasDerivAt g (g' (W R u s)) (W R (vt 0) s) :=
          hW0.symm ▸ hb.deriv (W R u s) (hWu s)
        exact hg0.comp 0 hlin
      have hsum := (hlog.add hg).const_mul (π s)
      convert hsum using 1
      unfold mu; ring
    simpa [V] using HasDerivAt.fun_sum (u := (Finset.univ : Finset Sx)) (fun s _ => ht s)
  have hd_nonpos : ∑ s, π s * mu g' (W R u s) * (c * W R v s - W R u s) ≤ 0 := by
    have h0 : V π R g (vt 0) = V π R g u := by
      unfold V; refine Finset.sum_congr rfl fun s _ => by rw [hW_vt 0 s]; simp only [zero_mul, add_zero]
    have hslope := hderiv.tendsto_slope_zero_right
    have hnonpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        t⁻¹ * (V π R g (vt t) - V π R g (vt 0)) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [h0]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (sub_nonpos.2 (hV_le t ht))
    exact le_of_tendsto (by simpa [smul_eq_mul] using hslope) hnonpos
  have hsplit : ∑ s, π s * mu g' (W R u s) * (c * W R v s - W R u s)
      = c * (∑ s, π s * mu g' (W R u s) * W R v s) - ∑ s, π s * mu g' (W R u s) * W R u s := by
    have h1 : ∀ s, π s * mu g' (W R u s) * (c * W R v s - W R u s)
        = c * (π s * mu g' (W R u s) * W R v s) - π s * mu g' (W R u s) * W R u s := fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hden_pos : 0 < ∑ s, π s * mu g' (W R u s) * W R u s :=
    Finset.sum_pos (fun s _ => mul_pos (mul_pos (hπ s) (mu_pos hb (hWu s))) (hWu s))
      Finset.univ_nonempty
  rw [hsplit] at hd_nonpos
  rw [div_le_iff₀ hden_pos]
  have hc_mul : c * (∑ s, π s * mu g' (W R u s) * W R v s) ≤ ∑ s, π s * mu g' (W R u s) * W R u s := by
    linarith
  have h1 : (∑ s, π s * mu g' (W R u s) * W R v s) ≤ (qv / S) * ∑ s, π s * mu g' (W R u s) * W R u s := by
    have := mul_le_mul_of_nonneg_left hc_mul (div_pos hv_pos hS).le
    have e : qv / S * (c * ∑ s, π s * mu g' (W R u s) * W R v s)
        = ∑ s, π s * mu g' (W R u s) * W R v s := by
      simp only [c]; field_simp [hS.ne', hv_pos.ne']
    linarith
  linarith

/-- **Uniqueness for non-CRRA overlapping-payoff equilibria (Stage 780):**
in Stage 780 (`LogPlusOverlap.GEq`), whenever each household's elasticity `w ↦ w * g_h'(w)` is
non-decreasing on `(0, ∞)` (`RRA ≤ 1`, covering e.g. `g_h(w) = β log(1 + w)`), any two equilibria
`(q, u)` and `(q', u')` give every household the exact same state-wealth profile `W R (u h) = W R (u' h)`,
and agree on every active issue's price `q j` (and on all prices `q = q'` when `c j = 0`). -/
theorem logplus_overlap_unique {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
    [Nonempty Sx] [DecidableEq J]
    {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hR : ∀ s j, 0 ≤ R s j)
    {g g' : Hh → ℝ → ℝ} {B : ℝ} (hb : ∀ h, Bonus (g h) (g' h) B)
    (hRRA : ∀ h, MonotoneOn (fun w => w * g' h w) (Ioi 0))
    {q q' : J → ℝ} {u u' : Hh → J → ℝ}
    (heq1 : GEq θ K c π R g S q u) (heq2 : GEq θ K c π R g S q' u') :
    (∀ h s, W R (u h) s = W R (u' h) s) ∧
    (∀ j, (0 < ∑ h, u h j ∨ 0 < ∑ h, u' h j ∨ c j = 0) → q j = q' j) := by
  have hhouse : ∀ h, ∑ j, (u h j - u' h j) * (q j - q' j) ≤ 0 ∧
      (∑ j, (u h j - u' h j) * (q j - q' j) = 0 → ∀ s, W R (u h) s = W R (u' h) s) := by
    intro h
    have hE : ∑ j, (u h j - u' h j) * (q j - q' j)
        = 2 * S h - (∑ j, q j * u' h j) - (∑ j, q' j * u h j) := by
      have e : ∀ j, (u h j - u' h j) * (q j - q' j)
          = q j * u h j + q' j * u' h j - q j * u' h j - q' j * u h j := fun j => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, heq1.budget h, heq2.budget h]
      ring
    have hqu'_pos : 0 < ∑ j, q j * u' h j := by
      by_contra hle
      push Not at hle
      have h0 : ∑ j, q j * u' h j = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun j _ => mul_nonneg (heq1.price_pos j).le (heq2.feas.1 h j))
      have hu'0 : ∀ j, u' h j = 0 := fun j => by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (heq1.price_pos k).le (heq2.feas.1 h k)).1 h0 j (Finset.mem_univ j)
        exact (mul_eq_zero.1 hterm).resolve_left (heq1.price_pos j).ne'
      have hbud := heq2.budget h
      simp [hu'0] at hbud
      linarith [hS h]
    have hq'u_pos : 0 < ∑ j, q' j * u h j := by
      by_contra hle
      push Not at hle
      have h0 : ∑ j, q' j * u h j = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun j _ => mul_nonneg (heq2.price_pos j).le (heq1.feas.1 h j))
      have hu0 : ∀ j, u h j = 0 := fun j => by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (heq2.price_pos k).le (heq1.feas.1 h k)).1 h0 j (Finset.mem_univ j)
        exact (mul_eq_zero.1 hterm).resolve_left (heq2.price_pos j).ne'
      have hbud := heq1.budget h
      simp [hu0] at hbud
      linarith [hS h]
    have hb1 := opt_spend_bound (hπ h) hR (hb h) (hS h) (heq1.feas.1 h)
      (heq1.wpos h) (heq1.budget h) (heq1.optimal h) (heq2.feas.1 h) hqu'_pos
    have hb2 := opt_spend_bound (hπ h) hR (hb h) (hS h) (heq2.feas.1 h)
      (heq2.wpos h) (heq2.budget h) (heq2.optimal h) (heq1.feas.1 h) hq'u_pos
    let a : Sx → ℝ := fun s => π h s * mu (g' h) (W R (u h) s) * W R (u h) s
    let b : Sx → ℝ := fun s => π h s * mu (g' h) (W R (u' h) s) * W R (u' h) s
    let r : Sx → ℝ := fun s => W R (u' h) s / W R (u h) s
    have ha_pos : ∀ s, 0 < a s := fun s =>
      mul_pos (mul_pos (hπ h s) (mu_pos (hb h) (heq1.wpos h s))) (heq1.wpos h s)
    have hr_pos : ∀ s, 0 < r s := fun s => div_pos (heq2.wpos h s) (heq1.wpos h s)
    have hmu_anti : StrictAntiOn (mu (g' h)) (Ioi 0) := by
      intro x hx y hy hxy
      unfold mu
      have h1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
      have hg_anti : g' h y ≤ g' h x := by
        have t1 := LogPlusOverlap.tangent (hb h) hx hy.le
        have t2 := LogPlusOverlap.tangent (hb h) hy hx.le
        nlinarith
      linarith
    have hmid : ∀ s, (1 ≤ r s → a s ≤ b s ∧ b s ≤ a s * r s) ∧
        (r s ≤ 1 → a s * r s ≤ b s ∧ b s ≤ a s) := by
      intro s
      have hw1 := heq1.wpos h s
      have hw2 := heq2.wpos h s
      have ha_eq : a s = π h s * (1 + W R (u h) s * g' h (W R (u h) s)) := by
        simp only [a, mu]; field_simp [hw1.ne']
      have hb_eq' : b s = π h s * (1 + W R (u' h) s * g' h (W R (u' h) s)) := by
        simp only [b, mu]; field_simp [hw2.ne']
      have har_eq : a s * r s = π h s * mu (g' h) (W R (u h) s) * W R (u' h) s := by
        simp only [a, r]; field_simp [hw1.ne']
      constructor
      · intro hr1
        have hle : W R (u h) s ≤ W R (u' h) s := by rwa [one_le_div hw1] at hr1
        refine ⟨?_, ?_⟩
        · rw [ha_eq, hb_eq']
          have hm := hRRA h hw1 hw2 hle
          exact mul_le_mul_of_nonneg_left (by linarith) (hπ h s).le
        · rw [har_eq]
          have hm : mu (g' h) (W R (u' h) s) ≤ mu (g' h) (W R (u h) s) :=
            hmu_anti.antitoneOn hw1 hw2 hle
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (hπ h s).le) hw2.le
      · intro hr1
        have hle : W R (u' h) s ≤ W R (u h) s := by rwa [div_le_one hw1] at hr1
        refine ⟨?_, ?_⟩
        · rw [har_eq]
          have hm : mu (g' h) (W R (u h) s) ≤ mu (g' h) (W R (u' h) s) :=
            hmu_anti.antitoneOn hw2 hw1 hle
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (hπ h s).le) hw2.le
        · rw [ha_eq, hb_eq']
          have hm := hRRA h hw2 hw1 hle
          exact mul_le_mul_of_nonneg_left (by linarith) (hπ h s).le
    have hstrict : ∀ s, r s ≠ 1 → b s ≠ a s * r s := by
      intro s hne
      have hw1 := heq1.wpos h s
      have hw2 := heq2.wpos h s
      have hWne : W R (u' h) s ≠ W R (u h) s := fun e => hne (by simp [r, e, hw1.ne'])
      have hmu_ne : mu (g' h) (W R (u' h) s) ≠ mu (g' h) (W R (u h) s) := by
        rcases lt_or_gt_of_ne hWne with hlt | hgt
        · exact (hmu_anti hw2 hw1 hlt).ne'
        · exact (hmu_anti hw1 hw2 hgt).ne
      intro heq
      have har_eq : a s * r s = π h s * mu (g' h) (W R (u h) s) * W R (u' h) s := by
        simp only [a, r]; field_simp [hw1.ne']
      rw [har_eq] at heq
      have h1 := mul_right_cancel₀ hw2.ne' heq
      have h2 := mul_left_cancel₀ (hπ h s).ne' h1
      exact hmu_ne h2
    have hsum := rra_le_one_sum_bound ha_pos hr_pos hmid hstrict
    have har_sum : ∑ s, a s * r s = ∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u' h) s :=
      Finset.sum_congr rfl fun s _ => by simp only [a, r]; field_simp [(heq1.wpos h s).ne']
    have hbr_sum : ∑ s, b s / r s = ∑ s, π h s * mu (g' h) (W R (u' h) s) * W R (u h) s :=
      Finset.sum_congr rfl fun s _ => by simp only [b, r]; field_simp [(heq1.wpos h s).ne', (heq2.wpos h s).ne']
    rw [har_sum, hbr_sum] at hsum
    have h2le : 2 ≤ (∑ j, q j * u' h j) / S h + (∑ j, q' j * u h j) / S h := by linarith [hsum.1, hb1, hb2]
    have h2S : 2 * S h ≤ (∑ j, q j * u' h j) + (∑ j, q' j * u h j) := by
      rw [← add_div, le_div_iff₀ (hS h)] at h2le; linarith
    refine ⟨by linarith, fun h0 s => ?_⟩
    have hsum2 : (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u' h) s) / (∑ s, a s)
        + (∑ s, π h s * mu (g' h) (W R (u' h) s) * W R (u h) s) / (∑ s, b s) = 2 := by
      have hdiv2 : (∑ j, q j * u' h j) / S h + (∑ j, q' j * u h j) / S h = 2 := by
        rw [← add_div, div_eq_iff (hS h).ne']; linarith
      linarith [hsum.1, hb1, hb2]
    have hr1 := hsum.2 hsum2 s
    exact ((div_eq_one_iff_eq (heq1.wpos h s).ne').1 hr1).symm
  have hsup : ∀ j, 0 ≤ (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) := by
    intro j
    rw [heq1.clears j, heq2.clears j]
    unfold supplyC
    have hmono : Monotone (fun p : ℝ => min (θ j * max (p - c j) 0) (K j)) := by
      intro p₁ p₂ hp
      exact min_le_min_right _ (mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) (hθ j).le)
    rcases le_total (q j) (q' j) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmono hle)) (sub_nonpos.2 hle)
    · exact mul_nonneg (sub_nonneg.2 (hmono hle)) (sub_nonneg.2 hle)
  have htot_ge : 0 ≤ ∑ h, ∑ j, (u h j - u' h j) * (q j - q' j) := by
    rw [Finset.sum_comm]
    have he : ∀ j, ∑ h, (u h j - u' h j) * (q j - q' j) = (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) :=
      fun j => by rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp_rw [he]
    exact Finset.sum_nonneg fun j _ => hsup j
  have htot_le : ∑ h, ∑ j, (u h j - u' h j) * (q j - q' j) ≤ 0 :=
    Finset.sum_nonpos fun h _ => (hhouse h).1
  have htot_eq : ∑ h, ∑ j, (u h j - u' h j) * (q j - q' j) = 0 := le_antisymm htot_le htot_ge
  have hW_eq : ∀ h s, W R (u h) s = W R (u' h) s := by
    intro h s
    have h0 : ∑ j, (u h j - u' h j) * (q j - q' j) = 0 := by
      have hneg : ∑ k, -(∑ j, (u k j - u' k j) * (q j - q' j)) = 0 := by
        rw [Finset.sum_neg_distrib, htot_eq, neg_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        neg_nonneg.2 (hhouse k).1).1 hneg h (Finset.mem_univ h)
      linarith
    exact (hhouse h).2 h0 s
  -- Deduce price equality on every active issue
  have hresv_le : ∀ h j, S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j)
        / (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) ≤ q j := by
    intro h j
    let e : J → ℝ := Pi.single j 1
    have he0 : ∀ k, 0 ≤ e k := fun k => by
      simp only [e, Pi.single_apply]; split_ifs <;> norm_num
    have hqe : ∑ k, q k * e k = q j := by
      simp [e, Pi.single_apply]
    have hWe : ∀ s, W R e s = R s j := fun s => by
      simp [W, e, Pi.single_apply]
    have hb := opt_spend_bound (hπ h) hR (hb h) (hS h) (heq1.feas.1 h)
      (heq1.wpos h) (heq1.budget h) (heq1.optimal h) he0 (by rw [hqe]; exact heq1.price_pos j)
    simp_rw [hWe, hqe] at hb
    rw [le_div_iff₀ (hS h)] at hb
    have e1 : (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j) /
          (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) * S h
        = S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j) /
          (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) := by ring
    linarith
  have hresv_le' : ∀ h j, S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j)
        / (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) ≤ q' j := by
    intro h j
    let e : J → ℝ := Pi.single j 1
    have he0 : ∀ k, 0 ≤ e k := fun k => by
      simp only [e, Pi.single_apply]; split_ifs <;> norm_num
    have hqe : ∑ k, q' k * e k = q' j := by
      simp [e, Pi.single_apply]
    have hWe : ∀ s, W R e s = R s j := fun s => by
      simp [W, e, Pi.single_apply]
    have hb := opt_spend_bound (hπ h) hR (hb h) (hS h) (heq2.feas.1 h)
      (heq2.wpos h) (heq2.budget h) (heq2.optimal h) he0 (by rw [hqe]; exact heq2.price_pos j)
    simp_rw [hWe, hqe, ← hW_eq h] at hb
    rw [le_div_iff₀ (hS h)] at hb
    have e1 : (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j) /
          (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) * S h
        = S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j) /
          (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) := by ring
    linarith
  have hresv_eq_of_pos : ∀ h j, 0 < u h j →
      S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j)
        / (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) = q j := by
    intro h j huj
    set A := ∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s
    have hApos : 0 < A :=
      Finset.sum_pos (fun s _ => mul_pos (mul_pos (hπ h s) (mu_pos (hb h) (heq1.wpos h s)))
        (heq1.wpos h s)) Finset.univ_nonempty
    have hdot : ∑ k, (S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u h k = S h := by
      have h1 : ∀ k, (S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u h k
          = (S h / A) * ∑ s, π h s * mu (g' h) (W R (u h) s) * (R s k * u h k) := fun k => by
        rw [div_mul_eq_mul_div, mul_assoc, mul_div_right_comm, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∑ s, ∑ k, π h s * mu (g' h) (W R (u h) s) * (R s k * u h k) = A := by
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; rfl
      rw [h2, div_mul_cancel₀ _ hApos.ne']
    have hdiff : ∑ k, (q k - S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u h k = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, heq1.budget h, hdot, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.2 (hresv_le h k)) (heq1.feas.1 h k)).1 hdiff j (Finset.mem_univ j)
    have h0 := (mul_eq_zero.1 hterm).resolve_right huj.ne'
    linarith
  have hresv_eq_of_pos' : ∀ h j, 0 < u' h j →
      S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s j)
        / (∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s) = q' j := by
    intro h j huj
    set A := ∑ s, π h s * mu (g' h) (W R (u h) s) * W R (u h) s
    have hApos : 0 < A :=
      Finset.sum_pos (fun s _ => mul_pos (mul_pos (hπ h s) (mu_pos (hb h) (heq1.wpos h s)))
        (heq1.wpos h s)) Finset.univ_nonempty
    have hdot : ∑ k, (S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u' h k = S h := by
      have h1 : ∀ k, (S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u' h k
          = (S h / A) * ∑ s, π h s * mu (g' h) (W R (u h) s) * (R s k * u' h k) := fun k => by
        rw [div_mul_eq_mul_div, mul_assoc, mul_div_right_comm, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∑ s, ∑ k, π h s * mu (g' h) (W R (u h) s) * (R s k * u' h k) = A := by
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; show _ * W R (u' h) s = _; rw [← hW_eq h s]
      rw [h2, div_mul_cancel₀ _ hApos.ne']
    have hdiff : ∑ k, (q' k - S h * (∑ s, π h s * mu (g' h) (W R (u h) s) * R s k) / A) * u' h k = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, heq2.budget h, hdot, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.2 (hresv_le' h k)) (heq2.feas.1 h k)).1 hdiff j (Finset.mem_univ j)
    have h0 := (mul_eq_zero.1 hterm).resolve_right huj.ne'
    linarith
  refine ⟨hW_eq, fun j hact => ?_⟩
  have hpos_of_c0 : c j = 0 → 0 < ∑ h, u h j := fun hc0 => by
    rw [heq1.clears j]
    unfold supplyC
    rw [hc0, sub_zero]
    exact lt_min (mul_pos (hθ j) (lt_max_of_lt_left (heq1.price_pos j))) (hK j)
  have hact' : 0 < ∑ h, u h j ∨ 0 < ∑ h, u' h j := by
    rcases hact with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inl (hpos_of_c0 h3)
  have hle1 : 0 < ∑ h, u h j → q j ≤ q' j := fun hpos => by
    have hex : ∃ h, 0 < u h j := by
      by_contra hall
      push Not at hall
      have hle : ∑ h, u h j ≤ 0 := Finset.sum_nonpos fun h _ => hall h
      linarith
    obtain ⟨h, hh⟩ := hex
    rw [← hresv_eq_of_pos h j hh]
    exact hresv_le' h j
  have hle2 : 0 < ∑ h, u' h j → q' j ≤ q j := fun hpos => by
    have hex : ∃ h, 0 < u' h j := by
      by_contra hall
      push Not at hall
      have hle : ∑ h, u' h j ≤ 0 := Finset.sum_nonpos fun h _ => hall h
      linarith
    obtain ⟨h, hh⟩ := hex
    rw [← hresv_eq_of_pos' h j hh]
    exact hresv_le h j
  have hsup_eq : (∑ h, u h j - ∑ h, u' h j) * (q j - q' j) = 0 := by
    have hsum0 : ∑ k, (∑ h, u h k - ∑ h, u' h k) * (q k - q' k) = 0 := by
      have e : ∀ k, (∑ h, u h k - ∑ h, u' h k) * (q k - q' k) = ∑ h, (u h k - u' h k) * (q k - q' k) :=
        fun k => by rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp_rw [e]; rw [Finset.sum_comm]; exact htot_eq
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hsup k).1 hsum0 j (Finset.mem_univ j)
  rcases mul_eq_zero.1 hsup_eq with hsum_eq | hq_eq
  · have heq_sum : ∑ h, u h j = ∑ h, u' h j := sub_eq_zero.1 hsum_eq
    rcases hact' with h1 | h2
    · exact le_antisymm (hle1 h1) (hle2 (heq_sum ▸ h1))
    · exact le_antisymm (hle1 (heq_sum.symm ▸ h2)) (hle2 h2)
  · exact sub_eq_zero.1 hq_eq

end NonCRRAOverlapUniqueness

end UniquenessBoundaries

#print axioms UniquenessBoundaries.multi_state_bound_sharp
#print axioms UniquenessBoundaries.fixed_unique_anti_multi
#print axioms UniquenessBoundaries.forward_unique_anti_multi
#print axioms UniquenessBoundaries.anti_multi_not_unique
#print axioms UniquenessBoundaries.law_of_demand_core
#print axioms UniquenessBoundaries.rra_le_one_sum_bound
#print axioms UniquenessBoundaries.logplus_overlap_unique
